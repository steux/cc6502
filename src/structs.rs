/*
    cc6502 - a subset of C compiler for the 6502 processor
    Copyright (C) 2026 JCV

    This program is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with this program.  If not, see <https://www.gnu.org/licenses/>.
*/

//! Structures.
//!
//! Structures are lowered after preprocessing into plain variables, one per
//! field ("structure of arrays"), which is what suits the 6502 best:
//!
//! ```c
//! struct obj { unsigned char x, y; short speed; };
//! struct obj enemies[8];        // unsigned char enemies__x[8], enemies__y[8];
//!                               // short enemies__speed[8];
//! enemies[i].x = 3;             // enemies__x[i] = 3;
//! ```
//!
//! Pointers to structures. The global variables of a structure type used
//! through pointers are gathered in one pool per type (one array per field):
//! one pool in RAM, and one in ROM for the const variables. A pointer is the
//! 8 bits index of a structure in its pool, so that p->x is obj__x[p]:
//!
//! ```c
//! struct obj enemies[4], player;   // pool obj: enemies = 1..4, player = 5
//! struct obj *p = &player;         // unsigned char p = 5;
//! p->x = 1;                        // obj__x[p] = 1;
//! p++;                             // next structure of the pool
//! ```
//!
//! "const struct obj *" points to the ROM pool. Pointer fields are allowed
//! (struct node { struct node *next; }). Index 0 of every pool is reserved:
//! it is the NULL pointer. Structures passed by value to a function are
//! passed field by field. A function returning a structure writes it to its
//! return area (global variables NAME__ret<field>), read by the caller.
//!
//! Not supported: the address of a local
//! structure or of a structure placed in a specific memory (superchip,
//! display, bankN...), array fields in structures used through pointers.
//!
//! Line breaks are preserved, so that error messages keep pointing to the
//! right line of the right file.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::error::Error;

type MappedLines = Vec<(Rc<String>, u32, Option<(Rc<String>, u32)>)>;

#[derive(Debug, Clone, PartialEq)]
// Token kinds. Opaque is the included assembler blob: we never look inside it,
// it just goes through untouched.
enum Kind {
    Ident,
    Number,
    Punct,
    Space,
    Opaque,
}

#[derive(Debug, Clone)]
// pos is a byte offset in the preprocessed text. Keep it, error messages and
// the line mapping both depend on it.
struct Token {
    kind: Kind,
    text: String,
    pos: usize,
}

/// Memory of a pool: RAM, or ROM for const structures
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Class {
    Ram,
    Rom,
}

#[derive(Debug, Clone)]
// What a field can be. Nested structs get flattened later (see leaves()), and a
// pointer field is just one byte: the index in the pool of the pointed type.
enum FieldType {
    Scalar { type_text: String, bytes: usize },
    Struct(String),
    Pointer(String, Class),
}

#[derive(Debug, Clone)]
// array is Some(n) for fields like `unsigned char frames[4];`
struct Field {
    name: String,
    field_type: FieldType,
    array: Option<usize>,
}

#[derive(Debug, Clone)]
// Fields in declaration order. The order matters, it's also the order of the
// generated variables (and of their RAM addresses).
struct StructDef {
    fields: Vec<Field>,
}

/// A scalar variable produced by a structure: name suffix, C type, size of
/// its own array (array field), size in bytes of one element, and pointed
/// structure for pointer fields
#[derive(Debug, Clone)]
struct Leaf {
    suffix: String,
    type_text: String,
    array: Option<usize>,
    bytes: usize,
    pointer: Option<(String, Class)>,
}

/// What a name designates
#[derive(Debug, Clone)]
struct VarInfo {
    ty: String,
    count: Option<usize>,         // array size
    pointer: Option<Class>,       // pointer (index) to a structure of the pool
    pool: Option<(Class, usize)>, // structure stored in a pool, at this offset
}

#[derive(Debug, Clone)]
// An initializer as written: one value or a {...} list. Lists nest for arrays
// of structs, e.g. { {1, 2}, {3, 4} }.
enum Init {
    Value(String),
    List(Vec<Init>),
}

/// Piece of an index expression: text, or a range of source tokens (the
/// content of a subscript) that is lowered when the expression is written
#[derive(Debug, Clone)]
enum Piece {
    Text(String),
    Raw(usize, usize),
}

/// A reference to a structure or to a field of a structure
#[derive(Debug, Clone)]
struct StructRef {
    flat: String,                // lowered variable (NAME__f1__f2, or pool field)
    sub: Option<Vec<Piece>>,     // its subscript
    whole: Option<String>,       // structure type if it designates a whole structure
    address: Option<Vec<Piece>>, // index of the structure in its pool
    decay: Option<usize>,        // pooled array used as a value: index of its first element
    end: usize,                  // index after the reference
    call: Option<Vec<Piece>>,    // call of a function returning a structure, made before reading
}

#[derive(Debug, Clone)]
// One global struct (or array of structs) that lives in a pool.
// key = (scope, name). values is only filled for const structs, since the ROM
// pool needs the actual bytes.
struct PoolInstance {
    key: (usize, String),
    count: Option<usize>,
    values: Option<Vec<Vec<String>>>,
}

#[derive(Debug, Clone)]
// Every struct of one type that can be pointed to. offsets tells where each
// instance starts in the pool arrays; size counts slot 0 too (that's NULL).
struct Pool {
    leaves: Vec<Leaf>,
    instances: Vec<PoolInstance>,
    offsets: HashMap<(usize, String), usize>,
    size: usize,
}

// scope id used in the PoolInstance keys for globals
const GLOBAL: usize = usize::MAX;

// longest punctuators first, otherwise `<<=` comes out as `<<` and `=`
const PUNCT3: [&str; 3] = ["<<=", ">>=", "..."];
const PUNCT2: [&str; 19] = [
    "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=", "&=",
    "|=", "^=", "%=",
];

// A tiny C tokenizer. It doesn't need to be clever: the real parser runs later on
// the lowered text, here we only need enough to spot the struct stuff and rewrite
// it. Whitespace is kept as tokens so the output keeps the same line breaks.
fn tokenize(src: &str) -> Vec<Token> {
    let bytes = src.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    let begin = "=== ASSEMBLER BEGIN ===";
    let end = "==== ASSEMBLER END ====";
    while i < bytes.len() {
        let c = bytes[i] as char;
        let start = i;
        let kind;
        if src[i..].starts_with(begin) {
            // Included assembler is copied as is
            i = match src[i..].find(end) {
                Some(e) => i + e + end.len(),
                None => bytes.len(),
            };
            kind = Kind::Opaque;
        } else if c.is_ascii_whitespace() {
            while i < bytes.len() && (bytes[i] as char).is_ascii_whitespace() {
                i += 1;
            }
            kind = Kind::Space;
        } else if c.is_ascii_alphabetic() || c == '_' {
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_')
            {
                i += 1;
            }
            kind = Kind::Ident;
        } else if c.is_ascii_digit() {
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_')
            {
                i += 1;
            }
            kind = Kind::Number;
        } else if c == '\'' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'\'' {
                if bytes[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i = (i + 1).min(bytes.len());
            kind = Kind::Opaque;
        } else if c == '@' {
            // String literal placeholder (@n@) produced by the preprocessor
            i += 1;
            while i < bytes.len() && bytes[i] != b'@' {
                i += 1;
            }
            i = (i + 1).min(bytes.len());
            kind = Kind::Opaque;
        } else if !c.is_ascii() {
            i += src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
            kind = Kind::Opaque;
        } else {
            let rest = &src[i..];
            if let Some(p) = PUNCT3.iter().find(|p| rest.starts_with(*p)) {
                i += p.len();
            } else if let Some(p) = PUNCT2.iter().find(|p| rest.starts_with(*p)) {
                i += p.len();
            } else {
                i += 1;
            }
            kind = Kind::Punct;
        }
        tokens.push(Token {
            kind,
            text: src[start..i].to_string(),
            pos: start,
        });
    }
    tokens
}

// Storage and memory qualifiers that can show up before a type. bankN is checked
// by hand at the end since N can be anything.
fn is_qualifier(t: &str) -> bool {
    matches!(
        t,
        "const"
            | "static"
            | "extern"
            | "superchip"
            | "ramchip"
            | "ramplus"
            | "display"
            | "frequency"
            | "reversed"
            | "holeydma"
            | "noholeydma"
            | "screencode"
            | "nopagecross"
            | "aligned"
            | "scattered"
    ) || (t.starts_with("bank") && t.len() > 4 && t[4..].chars().all(|c| c.is_ascii_digit()))
}

// RAM pool keeps the type name, the ROM one gets a __rom suffix: const structs
// can't share the RAM arrays.
fn pool_name(ty: &str, class: Class) -> String {
    match class {
        Class::Ram => ty.to_string(),
        Class::Rom => format!("{}__rom", ty),
    }
}

// The qualifiers that move a variable to some special memory. Those variables
// can't go into a pool, the pool arrays live in plain RAM / ROM.
fn is_memory_qualifier(t: &str) -> bool {
    is_qualifier(t) && !matches!(t, "const" | "static" | "extern")
}

/// Struct types used through pointers (struct NAME *, or TYPEDEF *)
fn pooled_types(tokens: &[Token]) -> HashSet<String> {
    let sig: Vec<&Token> = tokens.iter().filter(|t| t.kind != Kind::Space).collect();
    let mut typedefs = HashMap::<String, String>::new();
    let mut i = 0;
    while i < sig.len() {
        if sig[i].text == "typedef" && i + 1 < sig.len() && sig[i + 1].text == "struct" {
            let mut k = i + 2;
            let mut tag = None;
            if k < sig.len() && sig[k].kind == Kind::Ident {
                tag = Some(sig[k].text.clone());
                k += 1;
            }
            if k < sig.len() && sig[k].text == "{" {
                let mut depth = 0;
                while k < sig.len() {
                    if sig[k].text == "{" {
                        depth += 1;
                    } else if sig[k].text == "}" {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    k += 1;
                }
                k += 1;
            }
            if k < sig.len() && sig[k].kind == Kind::Ident {
                let name = sig[k].text.clone();
                typedefs.insert(name.clone(), tag.unwrap_or(name));
            }
        }
        i += 1;
    }
    let mut pooled = HashSet::new();
    for i in 0..sig.len().saturating_sub(1) {
        if sig[i].text == "struct"
            && i + 2 < sig.len()
            && sig[i + 1].kind == Kind::Ident
            && sig[i + 2].text == "*"
        {
            pooled.insert(sig[i + 1].text.clone());
        } else if sig[i + 1].text == "*" && i > 0 && sig[i - 1].text != "struct" {
            if let Some(s) = typedefs.get(&sig[i].text) {
                pooled.insert(s.clone());
            }
        }
    }
    pooled
}

// State of one pass over the source. When pointers are involved we go twice: the
// first pass only collects who goes into each pool, the second one knows the final
// offsets and writes the code (see lower_structures at the bottom).
struct Lowering<'a> {
    src: &'a str,
    mapped_lines: &'a MappedLines,
    tokens: Vec<Token>,
    structs: HashMap<String, StructDef>,
    typedefs: HashMap<String, String>,
    scopes: Vec<HashMap<String, VarInfo>>,
    pooled: HashSet<String>,
    pools: HashMap<(String, Class), Pool>,
    final_pass: bool,
    unit: usize,
    pending_params: Option<HashMap<String, VarInfo>>,
    // Functions returning a pointer to a structure
    returns_pointer: HashMap<String, (String, Class)>,
    // Functions returning a structure (through their return area NAME__ret...)
    returns_struct: HashMap<String, String>,
    pending_fn: Option<String>,
    current_fn: Option<String>,
}

impl<'a> Lowering<'a> {
    fn error(&self, pos: usize, msg: &str) -> Error {
        let line = self.src[..pos.min(self.src.len())].matches('\n').count();
        match self.mapped_lines.get(line) {
            Some((file, l, included)) => Error::Syntax {
                filename: file.to_string(),
                included_in: included.as_ref().map(|(f, l)| (f.to_string(), *l)),
                line: *l,
                msg: msg.to_string(),
            },
            None => Error::Syntax {
                filename: "unknown".into(),
                included_in: None,
                line: line as u32 + 1,
                msg: msg.to_string(),
            },
        }
    }

    /// Index of the next non space token, starting at i
    fn next(&self, i: usize) -> usize {
        let mut j = i;
        while j < self.tokens.len() && self.tokens[j].kind == Kind::Space {
            j += 1;
        }
        j
    }

    fn text(&self, i: usize) -> &str {
        self.tokens.get(i).map(|t| t.text.as_str()).unwrap_or("")
    }

    fn is_ident(&self, i: usize) -> bool {
        self.tokens
            .get(i)
            .map(|t| t.kind == Kind::Ident)
            .unwrap_or(false)
    }

    fn pos(&self, i: usize) -> usize {
        self.tokens.get(i).map(|t| t.pos).unwrap_or(self.src.len())
    }

    /// Index of the token closing the bracket opened at i
    fn matching(&self, i: usize) -> Result<usize, Error> {
        let open = self.text(i).to_string();
        let close = match open.as_str() {
            "(" => ")",
            "[" => "]",
            "{" => "}",
            _ => unreachable!(),
        };
        let mut depth = 0;
        let mut j = i;
        while j < self.tokens.len() {
            let t = self.text(j);
            if t == open {
                depth += 1;
            } else if t == close {
                depth -= 1;
                if depth == 0 {
                    return Ok(j);
                }
            }
            j += 1;
        }
        Err(self.error(self.pos(i), &format!("Missing '{}'", close)))
    }

    /// Text of tokens [a, b[ on one line
    fn span(&self, a: usize, b: usize) -> String {
        let mut s = String::new();
        for t in &self.tokens[a..b.min(self.tokens.len())] {
            if t.kind == Kind::Space {
                s.push(' ');
            } else {
                s.push_str(&t.text);
            }
        }
        s.trim().to_string()
    }

    /// Line breaks of tokens [a, b[ (added after a one line replacement)
    fn newlines(&self, a: usize, b: usize) -> String {
        self.tokens[a..b.min(self.tokens.len())]
            .iter()
            .map(|t| "\n".repeat(t.text.matches('\n').count()))
            .collect()
    }

    fn lookup(&self, name: &str) -> Option<VarInfo> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    /// Struct name designated by the type starting at token i (struct NAME or a
    /// typedef name), and the index following the type
    fn struct_type_at(&self, i: usize) -> Option<(String, usize)> {
        let t = self.text(i);
        if t == "struct" {
            let n = self.next(i + 1);
            let name = self.text(n).to_string();
            if self.structs.contains_key(&name) {
                return Some((name, n + 1));
            }
        } else if let Some(s) = self.typedefs.get(t) {
            return Some((s.clone(), i + 1));
        }
        None
    }

    fn parse_number(&self, i: usize) -> Result<usize, Error> {
        let t = self.text(i);
        let v = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            usize::from_str_radix(h, 16).ok()
        } else {
            t.parse::<usize>().ok()
        };
        v.ok_or_else(|| self.error(self.pos(i), "Constant array size expected in structure"))
    }

    fn leaves(&self, name: &str) -> Vec<Leaf> {
        let mut out = Vec::new();
        for f in &self.structs[name].fields {
            match &f.field_type {
                FieldType::Scalar { type_text, bytes } => out.push(Leaf {
                    suffix: format!("__{}", f.name),
                    type_text: type_text.clone(),
                    array: f.array,
                    bytes: *bytes,
                    pointer: None,
                }),
                FieldType::Pointer(s, class) => out.push(Leaf {
                    suffix: format!("__{}", f.name),
                    type_text: "unsigned char".into(),
                    array: f.array,
                    bytes: 1,
                    pointer: Some((s.clone(), *class)),
                }),
                FieldType::Struct(s) => {
                    for l in self.leaves(s) {
                        out.push(Leaf {
                            suffix: format!("__{}{}", f.name, l.suffix),
                            ..l
                        });
                    }
                }
            }
        }
        out
    }

    fn struct_size(&self, name: &str) -> usize {
        self.leaves(name)
            .iter()
            .map(|l| l.bytes * l.array.unwrap_or(1))
            .sum()
    }

    /// Parses a structure body starting at the '{' at index i. `own` is the
    /// name of the structure being defined (for pointers to itself). Returns
    /// the definition and the index following the '}'
    fn parse_body(&self, i: usize, own: Option<&str>) -> Result<(StructDef, usize), Error> {
        let end = self.matching(i)?;
        let mut fields = Vec::new();
        let mut j = self.next(i + 1);
        while j < end {
            // Field type
            let mut type_words = Vec::new();
            let mut struct_field = None;
            let mut is_const = false;
            while self.text(j) == "const" {
                is_const = true;
                j = self.next(j + 1);
            }
            if let Some((s, k)) = self.struct_type_at(j) {
                struct_field = Some(s);
                j = self.next(k);
            } else if self.text(j) == "struct" && self.is_ident(self.next(j + 1)) {
                // Pointer to a structure not defined yet (or to itself)
                let n = self.next(j + 1);
                let name = self.text(n).to_string();
                let k = self.next(n + 1);
                if self.text(k) != "*" {
                    return Err(self.error(self.pos(n), &format!("Unknown structure {}", name)));
                }
                let _ = own;
                struct_field = Some(name);
                j = k;
            } else {
                while matches!(
                    self.text(j),
                    "signed" | "unsigned" | "char" | "short" | "int" | "const"
                ) {
                    if self.text(j) != "const" {
                        type_words.push(self.text(j).to_string());
                    }
                    j = self.next(j + 1);
                }
                if type_words.is_empty() {
                    return Err(self.error(
                        self.pos(j),
                        &format!("Unsupported structure field type '{}'", self.text(j)),
                    ));
                }
            }
            let base_bytes = if type_words.iter().any(|w| w == "short" || w == "int") {
                2
            } else {
                1
            };
            // Declarators
            loop {
                let mut pointer = false;
                while self.text(j) == "*" {
                    if pointer {
                        return Err(
                            self.error(self.pos(j), "Unsupported pointer type in structure")
                        );
                    }
                    pointer = true;
                    j = self.next(j + 1);
                }
                if !self.is_ident(j) {
                    return Err(self.error(self.pos(j), "Structure field name expected"));
                }
                let name = self.text(j).to_string();
                j = self.next(j + 1);
                let mut array = None;
                if self.text(j) == "[" {
                    let n = self.next(j + 1);
                    array = Some(self.parse_number(n)?);
                    let close = self.next(n + 1);
                    if self.text(close) != "]" {
                        return Err(self
                            .error(self.pos(close), "Constant array size expected in structure"));
                    }
                    j = self.next(close + 1);
                    if struct_field.is_some() && !pointer {
                        return Err(self.error(
                            self.pos(n),
                            "Arrays of structures inside structures are not supported",
                        ));
                    }
                }
                let field_type = match (&struct_field, pointer) {
                    (Some(s), true) => FieldType::Pointer(
                        s.clone(),
                        if is_const { Class::Rom } else { Class::Ram },
                    ),
                    (Some(s), false) => {
                        if !self.structs.contains_key(s) {
                            return Err(
                                self.error(self.pos(j), &format!("Unknown structure {}", s))
                            );
                        }
                        FieldType::Struct(s.clone())
                    }
                    (None, _) => FieldType::Scalar {
                        type_text: format!(
                            "{}{}",
                            type_words.join(" "),
                            if pointer { " *" } else { "" }
                        ),
                        bytes: if pointer { 2 } else { base_bytes },
                    },
                };
                if fields.iter().any(|f: &Field| f.name == name) {
                    return Err(
                        self.error(self.pos(j), &format!("Duplicate structure field {}", name))
                    );
                }
                fields.push(Field {
                    name,
                    field_type,
                    array,
                });
                match self.text(j) {
                    "," => j = self.next(j + 1),
                    ";" => {
                        j = self.next(j + 1);
                        break;
                    }
                    _ => return Err(self.error(self.pos(j), "';' expected after structure field")),
                }
            }
        }
        if fields.is_empty() {
            return Err(self.error(self.pos(i), "Empty structure"));
        }
        Ok((StructDef { fields }, end + 1))
    }

    /// Parses an initializer starting at i, up to ',' or ';' (outside braces)
    fn parse_init(&self, i: usize) -> Result<(Init, usize), Error> {
        let i = self.next(i);
        if self.text(i) == "{" {
            let end = self.matching(i)?;
            let mut items = Vec::new();
            let mut j = self.next(i + 1);
            while j < end {
                let (item, k) = self.parse_init(j)?;
                items.push(item);
                j = self.next(k);
                if self.text(j) == "," {
                    j = self.next(j + 1);
                }
            }
            Ok((Init::List(items), end + 1))
        } else {
            let j = self.expression_end(i);
            Ok((Init::Value(self.span(i, j)), j))
        }
    }

    /// End of an expression starting at i: first ',' ';' '}' or ')' outside brackets
    fn expression_end(&self, i: usize) -> usize {
        let mut j = i;
        let mut depth = 0;
        while j < self.tokens.len() {
            match self.text(j) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" if depth > 0 => depth -= 1,
                "," | ";" | "}" | ")" if depth == 0 => break,
                _ => (),
            }
            j += 1;
        }
        j
    }

    /// Values of each leaf of a structure for an initializer
    fn split_init(
        &self,
        name: &str,
        init: &Init,
        pos: usize,
        out: &mut Vec<Vec<String>>,
    ) -> Result<(), Error> {
        let items = match init {
            Init::List(items) => items.clone(),
            Init::Value(_) => {
                return Err(self.error(pos, "Structure initializer must be enclosed in braces"))
            }
        };
        if items.len() > self.structs[name].fields.len() {
            return Err(self.error(pos, "Too many values in structure initializer"));
        }
        for (k, f) in self.structs[name].fields.iter().enumerate() {
            let item = items.get(k);
            match &f.field_type {
                FieldType::Struct(s) => {
                    let empty = Init::List(Vec::new());
                    let mut sub = Vec::new();
                    self.split_init(s, item.unwrap_or(&empty), pos, &mut sub)?;
                    out.extend(sub);
                }
                FieldType::Scalar { .. } | FieldType::Pointer(..) => {
                    let mut values = Vec::new();
                    match (f.array, item) {
                        (None, Some(Init::Value(v))) => values.push(v.clone()),
                        (None, None) => values.push("0".into()),
                        (Some(n), Some(Init::List(l))) => {
                            for k in 0..n {
                                match l.get(k) {
                                    Some(Init::Value(v)) => values.push(v.clone()),
                                    None => values.push("0".into()),
                                    _ => return Err(self.error(pos, "Bad array field initializer")),
                                }
                            }
                        }
                        (Some(n), None) => values.extend((0..n).map(|_| "0".to_string())),
                        _ => {
                            return Err(
                                self.error(pos, &format!("Bad initializer for field {}", f.name))
                            )
                        }
                    }
                    out.push(values);
                }
            }
        }
        Ok(())
    }

    /// Value of a pointer field initializer: 0, &name or &name[k]
    fn pointer_init(&self, value: &str, pos: usize) -> Result<String, Error> {
        let v: String = value.chars().filter(|c| !c.is_whitespace()).collect();
        if v == "NULL" {
            return Ok("0".into());
        }
        if v.chars().all(|c| c.is_ascii_digit()) {
            return Ok(v);
        }
        if let Some(rest) = v.strip_prefix('&') {
            let (name, index) = match rest.find('[') {
                Some(b) if rest.ends_with(']') => (
                    &rest[..b],
                    rest[b + 1..rest.len() - 1].parse::<usize>().ok(),
                ),
                _ => (rest, Some(0)),
            };
            if let Some(k) = index {
                if !self.final_pass {
                    return Ok("0".into());
                }
                for pool in self.pools.values() {
                    let found = pool
                        .offsets
                        .get(&(self.unit, name.to_string()))
                        .or_else(|| pool.offsets.get(&(GLOBAL, name.to_string())));
                    if let Some(off) = found {
                        return Ok((off + k).to_string());
                    }
                }
            }
        }
        Err(self.error(
            pos,
            &format!(
                "Unsupported pointer initializer '{}' (use 0, &name or &name[constant])",
                value
            ),
        ))
    }

    /// Lowers a parameter list starting at the '(' at index `open`. Returns
    /// the replacement (on one line), the index after the ')' and the scope of
    /// the structure parameters
    fn lower_params(
        &mut self,
        open: usize,
    ) -> Result<(String, usize, HashMap<String, VarInfo>), Error> {
        let close = self.matching(open)?;
        let mut params = Vec::new();
        let mut scope = HashMap::new();
        let mut a = self.next(open + 1);
        let mut index = 0;
        while a < close {
            // [a, b[ is one parameter
            let mut b = a;
            let mut depth = 0;
            while b < close {
                match self.text(b) {
                    "(" | "[" => depth += 1,
                    ")" | "]" => depth -= 1,
                    "," if depth == 0 => break,
                    _ => (),
                }
                b += 1;
            }
            let mut j = a;
            let mut is_const = false;
            while self.text(j) == "const" {
                is_const = true;
                j = self.next(j + 1);
            }
            if let Some((ty, after)) = self.struct_type_at(j) {
                let mut k = self.next(after);
                let pointer = self.text(k) == "*";
                if pointer {
                    k = self.next(k + 1);
                }
                let name = if k < b && self.is_ident(k) {
                    let n = self.text(k).to_string();
                    k = self.next(k + 1);
                    n
                } else {
                    format!("__arg{}", index)
                };
                if k < b {
                    return Err(self.error(self.pos(k), "Unsupported structure parameter"));
                }
                if pointer {
                    params.push(format!("unsigned char {}", name));
                    scope.insert(
                        name,
                        VarInfo {
                            ty,
                            count: None,
                            pointer: Some(if is_const { Class::Rom } else { Class::Ram }),
                            pool: None,
                        },
                    );
                } else {
                    let leaves = self.leaves(&ty);
                    if leaves.iter().any(|l| l.array.is_some()) {
                        return Err(self.error(
                            self.pos(j),
                            "Structures with array fields can't be passed by value",
                        ));
                    }
                    for l in &leaves {
                        params.push(format!("{} {}{}", l.type_text, name, l.suffix));
                    }
                    scope.insert(
                        name,
                        VarInfo {
                            ty,
                            count: None,
                            pointer: None,
                            pool: None,
                        },
                    );
                }
            } else {
                params.push(self.span(a, b));
            }
            index += 1;
            a = if b < close { self.next(b + 1) } else { close };
        }
        let text = format!("({})", params.join(", "));
        Ok((text, close + 1, scope))
    }

    /// Lowers a declaration of structure variables (or of pointers to
    /// structures). `i` is the first token of the declaration (first
    /// qualifier), `t` the index after the type. Returns the replacement and
    /// the index after the declaration
    fn lower_declaration(
        &mut self,
        i: usize,
        t: usize,
        struct_name: &str,
    ) -> Result<(String, usize), Error> {
        let prefix = self.span(i, self.type_start(i));
        let words: Vec<String> = prefix
            .split(|c: char| c.is_whitespace() || c == '(')
            .map(|s| s.to_string())
            .collect();
        let is_const = words.iter().any(|w| w == "const");
        let is_static = words.iter().any(|w| w == "static");
        let is_extern = words.iter().any(|w| w == "extern");
        let memory = words.iter().any(|w| is_memory_qualifier(w));
        let top_level = self.scopes.len() == 1;
        let prefix_no_const = words
            .iter()
            .filter(|w| *w != "const")
            .cloned()
            .collect::<Vec<_>>()
            .join(" ");
        let mut out = String::new();
        let mut j = self.next(t);
        let leaves = self.leaves(struct_name);
        loop {
            let pointer = self.text(j) == "*";
            if pointer {
                j = self.next(j + 1);
            }
            if !self.is_ident(j) {
                return Err(self.error(self.pos(j), "Variable name expected"));
            }
            let var = self.text(j).to_string();
            let var_pos = self.pos(j);
            j = self.next(j + 1);
            if self.text(j) == "(" {
                if !top_level {
                    return Err(self.error(var_pos, "Unexpected function declaration"));
                }
                if !pointer {
                    // Function returning a structure: the structure is returned in
                    // global variables NAME__ret<field>, and the function returns void
                    self.returns_struct
                        .insert(var.clone(), struct_name.to_string());
                    let storage = if is_static { "static " } else { "" };
                    for leaf in &leaves {
                        out.push_str(&format!(
                            "{}{} {}__ret{}",
                            storage, leaf.type_text, var, leaf.suffix
                        ));
                        if let Some(n) = leaf.array {
                            out.push_str(&format!("[{}]", n));
                        }
                        out.push_str("; ");
                    }
                    let (params, end, scope) = self.lower_params(j)?;
                    self.pending_params = Some(scope);
                    self.pending_fn = Some(var.clone());
                    out.push_str(format!("{} void {}{}", prefix, var, params).trim_start());
                    return Ok((out, end));
                }
                // Function returning a pointer to a structure
                self.returns_pointer.insert(
                    var.clone(),
                    (
                        struct_name.to_string(),
                        if is_const { Class::Rom } else { Class::Ram },
                    ),
                );
                let (params, end, scope) = self.lower_params(j)?;
                self.pending_params = Some(scope);
                self.pending_fn = Some(var.clone());
                out.push_str(format!("{} unsigned char {}{}", prefix, var, params).trim_start());
                return Ok((out, end));
            }
            let mut count: Option<Option<usize>> = None; // Some(None): []
            let mut subscript_start = j;
            if self.text(j) == "[" {
                let n = self.next(j + 1);
                if self.text(n) == "]" {
                    count = Some(None);
                    j = self.next(n + 1);
                } else {
                    count = Some(Some(self.parse_number(n)?));
                    let close = self.next(n + 1);
                    if self.text(close) != "]" {
                        return Err(self.error(self.pos(close), "Constant array size expected"));
                    }
                    j = self.next(close + 1);
                }
            } else {
                subscript_start = 0;
            }
            let _ = subscript_start;

            if pointer {
                // Pointer to a structure: an index in the pool of the structure type
                let class = if is_const { Class::Rom } else { Class::Ram };
                let mut decl = format!("{} unsigned char {}", prefix_no_const, var);
                if let Some(n) = count {
                    match n {
                        Some(n) => decl.push_str(&format!("[{}]", n)),
                        None => return Err(self.error(var_pos, "Array size expected")),
                    }
                }
                if self.text(j) == "=" {
                    let start = self.next(j + 1);
                    let end = self.expression_end(start);
                    let value = self.run_range(start, end)?.replace('\n', " ");
                    decl.push_str(&format!(" = {}", value.trim()));
                    j = self.next(end);
                }
                decl.push_str("; ");
                out.push_str(decl.trim_start());
                self.scopes.last_mut().unwrap().insert(
                    var,
                    VarInfo {
                        ty: struct_name.to_string(),
                        count: count.flatten(),
                        pointer: Some(class),
                        pool: None,
                    },
                );
            } else {
                let mut values: Option<Vec<Vec<String>>> = None;
                if self.text(j) == "=" {
                    let (init, k) = self.parse_init(j + 1)?;
                    let mut per_leaf: Vec<Vec<String>> = vec![Vec::new(); leaves.len()];
                    match count {
                        None => {
                            let mut v = Vec::new();
                            self.split_init(struct_name, &init, var_pos, &mut v)?;
                            per_leaf = v;
                        }
                        Some(n) => {
                            let items = match &init {
                                Init::List(items) => items.clone(),
                                _ => {
                                    return Err(self.error(
                                        var_pos,
                                        "Array initializer must be enclosed in braces",
                                    ))
                                }
                            };
                            let n = n.unwrap_or(items.len());
                            if items.len() > n {
                                return Err(
                                    self.error(var_pos, "Too many values in array initializer")
                                );
                            }
                            count = Some(Some(n));
                            for e in 0..n {
                                let empty = Init::List(Vec::new());
                                let mut v = Vec::new();
                                self.split_init(
                                    struct_name,
                                    items.get(e).unwrap_or(&empty),
                                    var_pos,
                                    &mut v,
                                )?;
                                for (l, vals) in v.into_iter().enumerate() {
                                    per_leaf[l].extend(vals);
                                }
                            }
                        }
                    }
                    values = Some(per_leaf);
                    j = self.next(k);
                }
                let count = match count {
                    Some(None) => {
                        if !is_extern {
                            return Err(self.error(var_pos, "Array size or initializer expected"));
                        }
                        Some(0)
                    }
                    Some(Some(n)) => Some(n),
                    None => None,
                };
                if count.is_some() && leaves.iter().any(|l| l.array.is_some()) {
                    return Err(self.error(
                        var_pos,
                        "Arrays of structures with array fields are not supported",
                    ));
                }
                let pooled = self.pooled.contains(struct_name) && top_level && !memory;
                if pooled {
                    // Stored in the pool of its type
                    let class = if is_const { Class::Rom } else { Class::Ram };
                    if leaves.iter().any(|l| l.array.is_some()) {
                        return Err(self.error(
                            var_pos,
                            "Structures used through pointers can't have array fields",
                        ));
                    }
                    let key = (if is_static { self.unit } else { GLOBAL }, var.clone());
                    if !is_extern {
                        if class == Class::Ram && values.is_some() {
                            return Err(self.error(
                                var_pos,
                                "Non constant global structure can't be statically initialized",
                            ));
                        }
                        if class == Class::Rom && values.is_none() {
                            return Err(
                                self.error(var_pos, "Constant structure without initializer")
                            );
                        }
                    }
                    let pool = self
                        .pools
                        .entry((struct_name.to_string(), class))
                        .or_insert(Pool {
                            leaves: leaves.clone(),
                            instances: Vec::new(),
                            offsets: HashMap::new(),
                            size: 0,
                        });
                    let offset = if self.final_pass {
                        match pool
                            .offsets
                            .get(&key)
                            .or_else(|| pool.offsets.get(&(GLOBAL, var.clone())))
                        {
                            Some(o) => *o,
                            None => {
                                return Err(self.error(
                                    var_pos,
                                    &format!("Structure {} declared but not defined", var),
                                ))
                            }
                        }
                    } else {
                        if !is_extern && !pool.instances.iter().any(|x| x.key == key) {
                            pool.instances.push(PoolInstance {
                                key: key.clone(),
                                count,
                                values: values.clone(),
                            });
                        }
                        0
                    };
                    self.scopes.last_mut().unwrap().insert(
                        var,
                        VarInfo {
                            ty: struct_name.to_string(),
                            count,
                            pointer: None,
                            pool: Some((class, offset)),
                        },
                    );
                } else {
                    for (l, leaf) in leaves.iter().enumerate() {
                        let size = count.or(leaf.array);
                        let mut decl =
                            format!("{} {} {}{}", prefix, leaf.type_text, var, leaf.suffix);
                        if let Some(n) = size {
                            if n > 0 {
                                decl.push_str(&format!("[{}]", n));
                            } else {
                                decl.push_str("[]");
                            }
                        }
                        if let Some(v) = &values {
                            let vals: Vec<String> = if leaf.pointer.is_some() {
                                v[l].iter()
                                    .map(|x| self.pointer_init(x, var_pos))
                                    .collect::<Result<_, _>>()?
                            } else {
                                v[l].clone()
                            };
                            if size.is_some() {
                                decl.push_str(&format!(" = {{{}}}", vals.join(", ")));
                            } else {
                                decl.push_str(&format!(" = {}", vals[0]));
                            }
                        }
                        decl.push_str("; ");
                        out.push_str(decl.trim_start());
                    }
                    self.scopes.last_mut().unwrap().insert(
                        var,
                        VarInfo {
                            ty: struct_name.to_string(),
                            count,
                            pointer: None,
                            pool: None,
                        },
                    );
                }
            }
            match self.text(j) {
                "," => j = self.next(j + 1),
                ";" => return Ok((out, j + 1)),
                _ => return Err(self.error(self.pos(j), "';' expected")),
            }
        }
    }

    /// Index of the type in a declaration starting at i (after the qualifiers)
    fn type_start(&self, i: usize) -> usize {
        let mut j = self.next(i);
        while is_qualifier(self.text(j)) {
            let k = self.next(j + 1);
            if self.text(k) == "(" {
                j = self.next(self.matching(k).unwrap_or(k) + 1);
            } else {
                j = k;
            }
        }
        j
    }

    /// Reference to a structure starting at i:
    /// NAME, NAME[...], NAME.f1.f2, NAME[...].f1, P->f, P->f.g, P->next->f, *P
    fn struct_ref(&self, i: usize) -> Result<Option<StructRef>, Error> {
        let deref = self.text(i) == "*";
        let id = if deref { self.next(i + 1) } else { i };
        if !self.is_ident(id) {
            return Ok(None);
        }
        let name = self.text(id).to_string();
        let mut j = self.next(id + 1);
        // Call of a function returning a structure: f(...), f(...).field
        if !deref && self.text(j) == "(" {
            if let Some(ty) = self.returns_struct.get(&name).cloned() {
                let close = self.matching(j)?;
                let a = self.next(close + 1);
                let call = vec![
                    Piece::Text(format!("{}(", name)),
                    Piece::Raw(j, close),
                    Piece::Text(")".into()),
                ];
                let r = self.fields(
                    ty,
                    format!("{}__ret", name),
                    None,
                    None,
                    a,
                    close + 1,
                    false,
                )?;
                return Ok(r.map(|mut r| {
                    r.call = Some(call);
                    r
                }));
            }
        }
        // Call of a function returning a pointer to a structure: f(...)->field
        if !deref && self.text(j) == "(" {
            if let Some((ty, class)) = self.returns_pointer.get(&name).cloned() {
                let close = self.matching(j)?;
                let a = self.next(close + 1);
                if self.text(a) == "->" {
                    let e = vec![
                        Piece::Text(format!("{}(", name)),
                        Piece::Raw(j, close),
                        Piece::Text(")".into()),
                    ];
                    return self.fields(
                        ty.clone(),
                        pool_name(&ty, class),
                        Some(e.clone()),
                        Some(e),
                        a,
                        close + 1,
                        true,
                    );
                }
            }
            return Ok(None);
        }
        let mut raw = None;
        let mut end = id + 1;
        if self.text(j) == "[" {
            let close = self.matching(j)?;
            raw = Some((j, close));
            end = close + 1;
            j = self.next(close + 1);
        }
        let info = match self.lookup(&name) {
            Some(v) => v,
            None => {
                if self.text(j) == "." || self.text(j) == "->" {
                    return Err(self.error(self.pos(id), &format!("{} is not a structure", name)));
                }
                if deref {
                    return Ok(None);
                }
                return Ok(None);
            }
        };
        let raw_piece = raw.map(|(o, c)| Piece::Raw(o, c));

        let ty = info.ty.clone();
        let flat;
        let sub: Option<Vec<Piece>>;
        let address: Option<Vec<Piece>>;
        let mut arrow_ok = false;

        if let Some(class) = info.pointer {
            // Index expression of the pointed structure
            let e: Vec<Piece> = match (info.count, &raw_piece) {
                (Some(_), Some(r)) => vec![
                    Piece::Text(format!("{}[", name)),
                    r.clone(),
                    Piece::Text("]".into()),
                ],
                (Some(_), None) => return Ok(None), // array of pointers used as a value
                (None, Some(r)) => vec![
                    Piece::Text(format!("({} + (", name)),
                    r.clone(),
                    Piece::Text("))".into()),
                ],
                (None, None) => vec![Piece::Text(name.clone())],
            };
            flat = pool_name(&ty, class);
            if deref {
                if info.count.is_none() && raw.is_some() {
                    return Err(self.error(self.pos(i), "Unsupported dereference"));
                }
                return Ok(Some(StructRef {
                    call: None,
                    flat,
                    sub: Some(e.clone()),
                    whole: Some(ty),
                    address: Some(e),
                    decay: None,
                    end,
                }));
            }
            let pointer_element = info.count.is_none() && raw.is_some(); // p[i]
            if self.text(j) == "->" && !pointer_element {
                arrow_ok = true;
            } else if !(pointer_element && self.text(j) == ".") {
                if pointer_element {
                    return Ok(Some(StructRef {
                        call: None,
                        flat,
                        sub: Some(e.clone()),
                        whole: Some(ty),
                        address: Some(e),
                        decay: None,
                        end,
                    }));
                }
                return Ok(None); // pointer used as a value
            }
            sub = Some(e.clone());
            address = Some(e);
        } else {
            if deref {
                return Err(self.error(self.pos(i), &format!("{} is not a pointer", name)));
            }
            if info.count.is_some() && raw.is_none() {
                if self.text(j) == "." || self.text(j) == "->" {
                    return Err(self.error(
                        self.pos(id),
                        &format!("{} is an array of structures: an index is needed", name),
                    ));
                }
                if let Some((_, k)) = info.pool {
                    return Ok(Some(StructRef {
                        call: None,
                        flat: name,
                        sub: None,
                        whole: None,
                        address: None,
                        decay: Some(k),
                        end,
                    }));
                }
                return Err(self.error(
                    self.pos(id),
                    &format!("Structure array {} used as a value", name),
                ));
            }
            if info.count.is_none() && raw.is_some() {
                return Err(self.error(self.pos(id), &format!("{} is not an array", name)));
            }
            if self.text(j) == "->" {
                return Err(
                    self.error(self.pos(j), &format!("{} is not a pointer (use '.')", name))
                );
            }
            match info.pool {
                Some((class, k)) => {
                    flat = pool_name(&ty, class);
                    let e = match &raw_piece {
                        Some(r) if k == 0 => vec![r.clone()],
                        Some(r) => vec![
                            Piece::Text(format!("{} + (", k)),
                            r.clone(),
                            Piece::Text(")".into()),
                        ],
                        None => vec![Piece::Text(k.to_string())],
                    };
                    sub = Some(e.clone());
                    address = Some(e);
                }
                None => {
                    flat = name.clone();
                    sub = raw_piece.map(|r| vec![r]);
                    address = None;
                }
            }
        }

        self.fields(ty, flat, sub, address, j, end, arrow_ok)
    }

    /// Follows the fields (.f, ->f) of a reference starting at token j
    #[allow(clippy::too_many_arguments)]
    fn fields(
        &self,
        mut ty: String,
        mut flat: String,
        mut sub: Option<Vec<Piece>>,
        mut address: Option<Vec<Piece>>,
        mut j: usize,
        mut end: usize,
        mut arrow_ok: bool,
    ) -> Result<Option<StructRef>, Error> {
        loop {
            let op = self.text(j).to_string();
            if op == "." || (op == "->" && arrow_ok) {
                arrow_ok = false;
                let f = self.next(j + 1);
                let fname = self.text(f).to_string();
                let field = match self
                    .structs
                    .get(&ty)
                    .and_then(|s| s.fields.iter().find(|x| x.name == fname))
                {
                    Some(x) => x.clone(),
                    None => {
                        return Err(self.error(
                            self.pos(f),
                            &format!("No field {} in structure {}", fname, ty),
                        ))
                    }
                };
                flat.push_str("__");
                flat.push_str(&fname);
                address = None;
                end = f + 1;
                j = self.next(f + 1);
                match field.field_type {
                    FieldType::Struct(s) => ty = s,
                    FieldType::Scalar { .. } => {
                        return Ok(Some(StructRef {
                            call: None,
                            flat,
                            sub,
                            whole: None,
                            address: None,
                            decay: None,
                            end,
                        }));
                    }
                    FieldType::Pointer(t2, c2) => {
                        if self.text(j) == "->" {
                            let mut e = vec![Piece::Text(flat.clone())];
                            if let Some(s) = &sub {
                                e.push(Piece::Text("[".into()));
                                e.extend(s.iter().cloned());
                                e.push(Piece::Text("]".into()));
                            }
                            ty = t2;
                            flat = pool_name(&ty, c2);
                            sub = Some(e.clone());
                            address = Some(e);
                            arrow_ok = true;
                        } else {
                            return Ok(Some(StructRef {
                                call: None,
                                flat,
                                sub,
                                whole: None,
                                address: None,
                                decay: None,
                                end,
                            }));
                        }
                    }
                }
            } else if op == "->" {
                return Err(self.error(self.pos(j), "'->' needs a pointer to a structure"));
            } else {
                return Ok(Some(StructRef {
                    call: None,
                    flat,
                    sub,
                    whole: Some(ty),
                    address,
                    decay: None,
                    end,
                }));
            }
        }
    }

    /// Writes an index expression, lowering the source subscripts it contains
    fn render(&mut self, pieces: &[Piece]) -> Result<String, Error> {
        let mut s = String::new();
        for p in pieces {
            match p {
                Piece::Text(t) => s.push_str(t),
                Piece::Raw(open, close) => {
                    let inner = self.run_range(*open + 1, *close)?;
                    s.push_str(inner.replace('\n', " ").trim());
                }
            }
        }
        Ok(s)
    }

    fn render_sub(&mut self, sub: &Option<Vec<Piece>>) -> Result<String, Error> {
        match sub {
            Some(p) => Ok(format!("[{}]", self.render(p)?)),
            None => Ok(String::new()),
        }
    }

    /// Lowers the tokens [start, end[
    fn run_range(&mut self, start: usize, end: usize) -> Result<String, Error> {
        let mut out = String::new();
        let mut i = start;
        let mut statement_start = start == 0;
        let mut last_value = false; // previous token is a value (binary operator follows)
                                    // Previous significant token (the '(' of a call when lowering its arguments)
        let mut prev = String::new();
        let mut k = start;
        while k > 0 {
            k -= 1;
            if self.tokens[k].kind != Kind::Space {
                prev = self.tokens[k].text.clone();
                break;
            }
        }
        while i < end {
            let tok = self.tokens[i].clone();
            if tok.kind == Kind::Space || tok.kind == Kind::Opaque {
                out.push_str(&tok.text);
                if tok.kind == Kind::Opaque {
                    if tok.text.starts_with("===") {
                        statement_start = true;
                    } else {
                        last_value = true;
                    }
                }
                i += 1;
                continue;
            }

            // New translation unit: structure types and variables are per unit
            if tok.text == "__CC6502_UNIT__" {
                self.structs.clear();
                self.typedefs.clear();
                self.scopes = vec![HashMap::new()];
                self.unit += 1;
            }

            // struct / typedef struct definitions
            if statement_start && (tok.text == "struct" || tok.text == "typedef") {
                let mut j = i;
                let typedef = tok.text == "typedef";
                if typedef {
                    j = self.next(j + 1);
                }
                if self.text(j) == "struct" {
                    let mut k = self.next(j + 1);
                    let mut tag = None;
                    if self.is_ident(k) {
                        tag = Some(self.text(k).to_string());
                        k = self.next(k + 1);
                    }
                    if self.text(k) == "{" {
                        let (def, after) = self.parse_body(k, tag.as_deref())?;
                        let mut a = self.next(after);
                        // An anonymous typedef structure is named after its type name
                        let name = match (&tag, typedef && self.is_ident(a)) {
                            (Some(t), _) => t.clone(),
                            (None, true) => self.text(a).to_string(),
                            (None, false) => format!("__anon{}", self.structs.len()),
                        };
                        if self.structs.contains_key(&name) {
                            return Err(
                                self.error(tok.pos, &format!("Structure {} already defined", name))
                            );
                        }
                        self.structs.insert(name.clone(), def);
                        if typedef {
                            if !self.is_ident(a) {
                                return Err(self.error(
                                    self.pos(a),
                                    "Type name expected after typedef struct",
                                ));
                            }
                            let tname = self.text(a).to_string();
                            self.typedefs.insert(tname, name);
                            a = self.next(a + 1);
                            if self.text(a) != ";" {
                                return Err(self.error(self.pos(a), "';' expected"));
                            }
                            out.push_str(&self.newlines(i, a + 1));
                            i = a + 1;
                            continue;
                        }
                        if self.text(a) == ";" {
                            out.push_str(&self.newlines(i, a + 1));
                            i = a + 1;
                            continue;
                        }
                        // struct NAME { ... } variables;
                        let (decl, e) = self.lower_declaration(i, after, &name)?;
                        out.push_str(&decl);
                        out.push_str(&self.newlines(i, e));
                        i = e;
                        continue;
                    } else if typedef {
                        if let Some(tagname) = tag {
                            if self.structs.contains_key(&tagname) && self.is_ident(k) {
                                let tname = self.text(k).to_string();
                                self.typedefs.insert(tname, tagname);
                                let a = self.next(k + 1);
                                out.push_str(&self.newlines(i, a + 1));
                                i = a + 1;
                                continue;
                            }
                        }
                    }
                }
            }

            // Declarations of structure variables, pointers to structures, and
            // functions returning a pointer to a structure
            if statement_start {
                let t = self.type_start(i);
                if let Some((name, after)) = self.struct_type_at(t) {
                    let (decl, e) = self.lower_declaration(i, after, &name)?;
                    out.push_str(&decl);
                    out.push_str(&self.newlines(i, e));
                    i = e;
                    statement_start = true;
                    last_value = false;
                    continue;
                }
            }

            // Function declarators: structure parameters
            if self.scopes.len() == 1
                && tok.kind == Kind::Ident
                && !is_qualifier(&tok.text)
                && tok.text != "sizeof"
                && self.text(self.next(i + 1)) == "("
            {
                let open = self.next(i + 1);
                let (params, e, scope) = self.lower_params(open)?;
                self.pending_params = Some(scope);
                self.pending_fn = Some(tok.text.clone());
                out.push_str(&tok.text);
                out.push_str(&params);
                out.push_str(&self.newlines(i, e));
                i = e;
                statement_start = false;
                last_value = true;
                continue;
            }

            // sizeof(struct NAME), sizeof(typedef), sizeof(variable)
            if tok.text == "sizeof" {
                let p = self.next(i + 1);
                if self.text(p) == "(" {
                    let close = self.matching(p)?;
                    let inner = self.next(p + 1);
                    let mut size = None;
                    if let Some((name, after)) = self.struct_type_at(inner) {
                        if self.next(after) == close {
                            size = Some(self.struct_size(&name));
                        }
                    } else if let Some(v) = self.lookup(self.text(inner)) {
                        let after = self.next(inner + 1);
                        if v.pointer.is_some() {
                            if after == close {
                                size = Some(v.count.unwrap_or(1));
                            }
                        } else if after == close {
                            size = Some(self.struct_size(&v.ty) * v.count.unwrap_or(1));
                        } else if self.text(after) == "["
                            && self.next(self.matching(after)? + 1) == close
                        {
                            size = Some(self.struct_size(&v.ty));
                        }
                    }
                    if let Some(n) = size {
                        out.push_str(&n.to_string());
                        out.push_str(&self.newlines(i, close + 1));
                        i = close + 1;
                        statement_start = false;
                        last_value = true;
                        continue;
                    }
                }
            }

            // NULL pointer: index 0 (reserved in every pool)
            if tok.text == "NULL" && self.lookup("NULL").is_none() {
                out.push('0');
                i += 1;
                statement_start = false;
                last_value = true;
                prev = "0".into();
                continue;
            }

            // return of a structure: copied to the return area of the function
            if tok.text == "return" {
                if let Some(f) = self.current_fn.clone() {
                    if let Some(ty) = self.returns_struct.get(&f).cloned() {
                        let v = self.next(i + 1);
                        if self.text(v) == ";" {
                            out.push_str("return");
                            i += 1;
                            continue;
                        }
                        let r = self.struct_ref(v)?;
                        let r = match r {
                            Some(r)
                                if r.whole.as_ref() == Some(&ty)
                                    && r.decay.is_none()
                                    && self.text(self.next(r.end)) == ";" =>
                            {
                                r
                            }
                            _ => {
                                return Err(self.error(
                                    tok.pos,
                                    &format!("{} must return a structure of type {}", f, ty),
                                ))
                            }
                        };
                        let semicolon = self.next(r.end);
                        let rsub = self.render_sub(&r.sub)?;
                        let mut parts = Vec::new();
                        if let Some(c) = &r.call {
                            parts.push(self.render(c)?);
                        }
                        for leaf in self.leaves(&ty) {
                            match leaf.array {
                                None => parts.push(format!(
                                    "{}__ret{} = {}{}{}",
                                    f, leaf.suffix, r.flat, leaf.suffix, rsub
                                )),
                                Some(k) => {
                                    for e in 0..k {
                                        parts.push(format!(
                                            "{}__ret{}[{}] = {}{}{}[{}]",
                                            f, leaf.suffix, e, r.flat, leaf.suffix, rsub, e
                                        ));
                                    }
                                }
                            }
                        }
                        out.push_str(&format!("{{ {}; return; }}", parts.join(", ")));
                        out.push_str(&self.newlines(i, semicolon + 1));
                        i = semicolon + 1;
                        statement_start = true;
                        last_value = false;
                        continue;
                    }
                }
            }

            // &structure: index of the structure in its pool
            if tok.text == "&" && !last_value {
                let n = self.next(i + 1);
                if let Some(r) = self.struct_ref(n)? {
                    let text = if let Some(k) = r.decay {
                        k.to_string()
                    } else if r.whole.is_some() {
                        match &r.address {
                            Some(a) => format!("({})", self.render(a)?),
                            None => {
                                return Err(self.error(
                                    tok.pos,
                                    "Only the address of a global structure (in RAM or const) can be taken",
                                ))
                            }
                        }
                    } else {
                        return Err(
                            self.error(tok.pos, "The address of a structure field can't be taken")
                        );
                    };
                    out.push_str(&text);
                    out.push_str(&self.newlines(i, r.end));
                    i = r.end;
                    statement_start = false;
                    last_value = true;
                    continue;
                }
            }

            // References to structures: fields, whole structures, *pointer
            if tok.kind == Kind::Ident || (tok.text == "*" && !last_value) {
                if let Some(r) = self.struct_ref(i)? {
                    if let Some(k) = r.decay {
                        // Pooled array used as a value: pointer to its first element
                        out.push_str(&k.to_string());
                        out.push_str(&self.newlines(i, r.end));
                        i = r.end;
                        statement_start = false;
                        last_value = true;
                        continue;
                    }
                    match r.whole.clone() {
                        None => {
                            let s = self.render_sub(&r.sub)?;
                            if let Some(c) = &r.call {
                                // f().field: (f(), f__ret__field)
                                let c = self.render(c)?;
                                out.push_str(&format!("({}, {}{})", c, r.flat, s));
                                out.push_str(&self.newlines(i, r.end));
                                i = r.end;
                                statement_start = false;
                                last_value = true;
                                continue;
                            }
                            out.push_str(&r.flat);
                            out.push_str(&s);
                            out.push_str(&self.newlines(i, r.end));
                            i = r.end;
                            statement_start = false;
                            last_value = true;
                            continue;
                        }
                        Some(st) => {
                            let after = self.next(r.end);
                            if let Some(c) = &r.call {
                                // Call of a function returning a structure, result unused
                                if statement_start && self.text(after) == ";" {
                                    let c = self.render(c)?;
                                    out.push_str(&c);
                                    out.push_str(&self.newlines(i, r.end));
                                    i = r.end;
                                    statement_start = false;
                                    last_value = true;
                                    continue;
                                }
                            }
                            // Whole structure assignment: a = b; *p = c[i]; ...
                            if statement_start && self.text(after) == "=" {
                                let rhs_start = self.next(after + 1);
                                if let Some(rhs) = self.struct_ref(rhs_start)? {
                                    let semicolon = self.next(rhs.end);
                                    if rhs.whole.as_ref() == Some(&st)
                                        && rhs.decay.is_none()
                                        && self.text(semicolon) == ";"
                                    {
                                        let lsub = self.render_sub(&r.sub)?;
                                        let rsub = self.render_sub(&rhs.sub)?;
                                        let mut parts = Vec::new();
                                        if let Some(c) = &rhs.call {
                                            parts.push(self.render(c)?);
                                        }
                                        for leaf in self.leaves(&st) {
                                            match leaf.array {
                                                None => parts.push(format!(
                                                    "{}{}{} = {}{}{}",
                                                    r.flat,
                                                    leaf.suffix,
                                                    lsub,
                                                    rhs.flat,
                                                    leaf.suffix,
                                                    rsub
                                                )),
                                                Some(k) => {
                                                    for e in 0..k {
                                                        parts.push(format!(
                                                            "{}{}{}[{}] = {}{}{}[{}]",
                                                            r.flat,
                                                            leaf.suffix,
                                                            lsub,
                                                            e,
                                                            rhs.flat,
                                                            leaf.suffix,
                                                            rsub,
                                                            e
                                                        ));
                                                    }
                                                }
                                            }
                                        }
                                        out.push_str(&parts.join(", "));
                                        out.push_str(&self.newlines(i, semicolon));
                                        i = semicolon;
                                        statement_start = false;
                                        last_value = true;
                                        continue;
                                    }
                                }
                                return Err(self.error(tok.pos, "Only a structure of the same type can be assigned to a structure"));
                            }
                            // Structure passed by value: one argument per field
                            if (prev == "(" || prev == ",")
                                && (self.text(after) == "," || self.text(after) == ")")
                            {
                                let leaves = self.leaves(&st);
                                if leaves.iter().any(|l| l.array.is_some()) {
                                    return Err(self.error(
                                        tok.pos,
                                        "Structures with array fields can't be passed by value",
                                    ));
                                }
                                let s = self.render_sub(&r.sub)?;
                                let mut args: Vec<String> = leaves
                                    .iter()
                                    .map(|l| format!("{}{}{}", r.flat, l.suffix, s))
                                    .collect();
                                if let Some(c) = &r.call {
                                    // g(f()): the call is made with the first argument
                                    let c = self.render(c)?;
                                    args[0] = format!("({}, {})", c, args[0]);
                                }
                                out.push_str(&args.join(", "));
                                out.push_str(&self.newlines(i, r.end));
                                i = r.end;
                                statement_start = false;
                                last_value = true;
                                prev = "value".into();
                                continue;
                            }
                            return Err(self.error(tok.pos, "Structure used as a value"));
                        }
                    }
                }
            }

            if tok.text == "struct" {
                return Err(self.error(tok.pos, "Structures can only be used in declarations"));
            }

            // Scopes and statement boundaries
            match tok.text.as_str() {
                "{" => {
                    let scope = if self.scopes.len() == 1 {
                        self.current_fn = self.pending_fn.take();
                        self.pending_params.take().unwrap_or_default()
                    } else {
                        HashMap::new()
                    };
                    self.scopes.push(scope);
                }
                "}" => {
                    if self.scopes.len() > 1 {
                        self.scopes.pop();
                        if self.scopes.len() == 1 {
                            self.current_fn = None;
                        }
                    }
                }
                ";" if self.scopes.len() == 1 => {
                    self.pending_params = None;
                    self.pending_fn = None;
                }
                _ => (),
            }
            statement_start = matches!(tok.text.as_str(), ";" | "{" | "}" | ")" | ":" | "else");
            last_value = matches!(tok.kind, Kind::Ident | Kind::Number)
                || tok.text == ")"
                || tok.text == "]";
            if matches!(tok.text.as_str(), "return" | "case" | "else") {
                last_value = false;
            }
            prev = tok.text.clone();
            out.push_str(&tok.text);
            i += 1;
        }
        Ok(out)
    }

    /// Declarations of the pools, written before the program
    fn pool_declarations(&mut self) -> Result<String, Error> {
        let mut keys: Vec<(String, Class)> = self.pools.keys().cloned().collect();
        keys.sort();
        let mut out = String::new();
        for key in keys {
            let pool = self.pools[&key].clone();
            if pool.size == 0 {
                continue;
            }
            let base = pool_name(&key.0, key.1);
            for (l, leaf) in pool.leaves.iter().enumerate() {
                match key.1 {
                    Class::Ram => out.push_str(&format!(
                        "{} {}{}[{}]; ",
                        leaf.type_text, base, leaf.suffix, pool.size
                    )),
                    Class::Rom => {
                        let mut values = vec!["0".to_string(); pool.size];
                        for inst in &pool.instances {
                            let off = pool.offsets[&inst.key];
                            let n = inst.count.unwrap_or(1);
                            let v = inst
                                .values
                                .as_ref()
                                .map(|v| v[l].clone())
                                .unwrap_or_default();
                            for e in 0..n {
                                let x = v.get(e).cloned().unwrap_or_else(|| "0".into());
                                values[off + e] = if leaf.pointer.is_some() {
                                    self.pointer_init(&x, 0)?
                                } else {
                                    x
                                };
                            }
                        }
                        out.push_str(&format!(
                            "const {} {}{}[{}] = {{{}}}; ",
                            leaf.type_text,
                            base,
                            leaf.suffix,
                            pool.size,
                            values.join(", ")
                        ));
                    }
                }
            }
        }
        Ok(out)
    }
}

/// Lowers the structures of a preprocessed program. Programs without the
/// struct keyword are returned unchanged.
// Entry point, called from compile() right after the preprocessor.
// Returns None if there isn't a single `struct` in the program, so code without
// structs goes through untouched and compiles exactly as before.
pub fn lower_structures(src: &str, mapped_lines: &MappedLines) -> Result<Option<String>, Error> {
    let tokens = tokenize(src);
    if !tokens
        .iter()
        .any(|t| t.kind == Kind::Ident && t.text == "struct")
    {
        return Ok(None);
    }
    let pooled = pooled_types(&tokens);
    let new = |pools: HashMap<(String, Class), Pool>, final_pass: bool| Lowering {
        src,
        mapped_lines,
        tokens: tokens.clone(),
        structs: HashMap::new(),
        typedefs: HashMap::new(),
        scopes: vec![HashMap::new()],
        pooled: pooled.clone(),
        pools,
        final_pass,
        unit: 0,
        pending_params: None,
        returns_pointer: HashMap::new(),
        returns_struct: HashMap::new(),
        pending_fn: None,
        current_fn: None,
    };
    if pooled.is_empty() {
        let mut lowering = new(HashMap::new(), true);
        let n = lowering.tokens.len();
        return lowering.run_range(0, n).map(Some);
    }
    // First pass: find the structures of each pool
    let mut first = new(HashMap::new(), false);
    let n = first.tokens.len();
    first.run_range(0, n)?;
    let mut pools = first.pools;
    // Arrays first (offset 0 for the first one: faster access), then single structures
    for pool in pools.values_mut() {
        let mut offset = 1; // index 0 is the NULL pointer
        let mut order: Vec<usize> = (0..pool.instances.len()).collect();
        order.sort_by_key(|&k| (pool.instances[k].count.is_none(), k));
        for k in order {
            let inst = &pool.instances[k];
            pool.offsets.insert(inst.key.clone(), offset);
            offset += inst.count.unwrap_or(1);
        }
        pool.size = offset;
    }
    // a pointer is one byte, so 255 structs + NULL is the hard limit
    if let Some(p) = pools.values().find(|p| p.size > 256) {
        let _ = p;
        return Err(Error::Configuration {
            error: "A pool of structures used through pointers can't have more than 255 elements"
                .into(),
        });
    }
    // Second pass: generate the code
    let mut second = new(pools, true);
    let code = second.run_range(0, n)?;
    let declarations = second.pool_declarations()?;
    Ok(Some(declarations + &code))
}
