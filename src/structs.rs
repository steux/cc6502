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
//! Supported: struct and typedef definitions, nested structures, array fields
//! (in structures that are not arrays), arrays of structures, initializers,
//! memory qualifiers (they apply to every field), sizeof, and whole structure
//! assignment (a = b, a[i] = b[j]). Not supported: pointers to structures,
//! structures as function parameters or return values.
//!
//! Line breaks are preserved, so that error messages keep pointing to the
//! right line of the right file.

use std::collections::HashMap;
use std::rc::Rc;

use crate::error::Error;

type MappedLines = Vec<(Rc<String>, u32, Option<(Rc<String>, u32)>)>;

#[derive(Debug, Clone, PartialEq)]
enum Kind {
    Ident,
    Number,
    Punct,
    Space,
    Opaque,
}

#[derive(Debug, Clone)]
struct Token {
    kind: Kind,
    text: String,
    pos: usize,
}

#[derive(Debug, Clone)]
enum FieldType {
    Scalar { type_text: String, bytes: usize },
    Struct(String),
}

#[derive(Debug, Clone)]
struct Field {
    name: String,
    field_type: FieldType,
    array: Option<usize>,
}

#[derive(Debug, Clone)]
struct StructDef {
    fields: Vec<Field>,
}

/// A scalar variable produced by a structure: name suffix, C type, size of
/// its own array (array field) and size in bytes of one element
#[derive(Debug, Clone)]
struct Leaf {
    suffix: String,
    type_text: String,
    array: Option<usize>,
    bytes: usize,
}

/// A reference to a structure, or to a field of a structure
#[derive(Debug, Clone)]
struct StructRef {
    name: String,
    flat: String,            // name of the lowered variable (NAME__f1__f2)
    subscript: String,       // subscript of an array of structures ("[i]")
    whole: Option<String>,   // structure type if it designates a whole structure
    members: usize,          // index of the first '.'
    end: usize,              // index after the reference
}

#[derive(Debug, Clone)]
enum Init {
    Value(String),
    List(Vec<Init>),
}

const PUNCT3: [&str; 3] = ["<<=", ">>=", "..."];
const PUNCT2: [&str; 19] = [
    "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=",
    "&=", "|=", "^=", "%=",
];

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
            while i < bytes.len() && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            kind = Kind::Ident;
        } else if c.is_ascii_digit() {
            while i < bytes.len() && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_') {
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

struct Lowering<'a> {
    src: &'a str,
    mapped_lines: &'a MappedLines,
    tokens: Vec<Token>,
    structs: HashMap<String, StructDef>,
    typedefs: HashMap<String, String>,
    // Structure variables, by scope (name -> (struct name, array size))
    scopes: Vec<HashMap<String, (String, Option<usize>)>>,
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

    /// Text of tokens [a, b[ with line breaks removed (they are added back
    /// at the end of the replacement)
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

    fn newlines(&self, a: usize, b: usize) -> String {
        self.tokens[a..b.min(self.tokens.len())]
            .iter()
            .map(|t| "\n".repeat(t.text.matches('\n').count()))
            .collect()
    }

    fn lookup(&self, name: &str) -> Option<(String, Option<usize>)> {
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

    /// Parses a structure body starting at the '{' at index i. Returns the
    /// definition and the index following the '}'
    fn parse_body(&self, i: usize) -> Result<(StructDef, usize), Error> {
        let end = self.matching(i)?;
        let mut fields = Vec::new();
        let mut j = self.next(i + 1);
        while j < end {
            // Field type
            let mut type_words = Vec::new();
            let mut struct_field = None;
            if let Some((s, k)) = self.struct_type_at(j) {
                struct_field = Some(s);
                j = self.next(k);
            } else {
                while matches!(self.text(j), "signed" | "unsigned" | "char" | "short" | "int" | "const") {
                    if self.text(j) != "const" {
                        type_words.push(self.text(j).to_string());
                    }
                    j = self.next(j + 1);
                }
                if type_words.is_empty() {
                    return Err(self.error(self.pos(j), &format!("Unsupported structure field type '{}'", self.text(j))));
                }
            }
            let base_bytes = if type_words.iter().any(|w| w == "short" || w == "int") { 2 } else { 1 };
            // Declarators
            loop {
                let mut pointer = false;
                while self.text(j) == "*" {
                    if pointer || struct_field.is_some() {
                        return Err(self.error(self.pos(j), "Unsupported pointer type in structure"));
                    }
                    pointer = true;
                    j = self.next(j + 1);
                }
                if self.tokens.get(j).map(|t| t.kind != Kind::Ident).unwrap_or(true) {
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
                        return Err(self.error(self.pos(close), "Constant array size expected in structure"));
                    }
                    j = self.next(close + 1);
                    if struct_field.is_some() {
                        return Err(self.error(self.pos(n), "Arrays of structures inside structures are not supported"));
                    }
                }
                let field_type = match &struct_field {
                    Some(s) => FieldType::Struct(s.clone()),
                    None => FieldType::Scalar {
                        type_text: format!("{}{}", type_words.join(" "), if pointer { " *" } else { "" }),
                        bytes: if pointer { 2 } else { base_bytes },
                    },
                };
                if fields.iter().any(|f: &Field| f.name == name) {
                    return Err(self.error(self.pos(j), &format!("Duplicate structure field {}", name)));
                }
                fields.push(Field { name, field_type, array });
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
            let mut j = i;
            let mut depth = 0;
            while j < self.tokens.len() {
                match self.text(j) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" if depth > 0 => depth -= 1,
                    "," | ";" | "}" if depth == 0 => break,
                    _ => (),
                }
                j += 1;
            }
            Ok((Init::Value(self.span(i, j)), j))
        }
    }

    /// Values of each leaf of a structure for an initializer
    fn split_init(&self, name: &str, init: &Init, pos: usize, out: &mut Vec<Vec<String>>) -> Result<(), Error> {
        let items = match init {
            Init::List(items) => items.clone(),
            Init::Value(_) => return Err(self.error(pos, "Structure initializer must be enclosed in braces")),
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
                FieldType::Scalar { .. } => {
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
                        _ => return Err(self.error(pos, &format!("Bad initializer for field {}", f.name))),
                    }
                    out.push(values);
                }
            }
        }
        Ok(())
    }

    /// Lowers a declaration of structure variables. `i` is the first token
    /// of the declaration (first qualifier), `t` the index after the type.
    /// Returns the replacement and the index after the ';'
    fn lower_declaration(&mut self, i: usize, t: usize, struct_name: &str) -> Result<(String, usize), Error> {
        let prefix = self.span(i, self.type_start(i));
        let mut out = String::new();
        let mut j = self.next(t);
        let leaves = self.leaves(struct_name);
        loop {
            if self.text(j) == "*" {
                return Err(self.error(self.pos(j), "Pointers to structures are not supported (use an index)"));
            }
            if self.tokens.get(j).map(|t| t.kind != Kind::Ident).unwrap_or(true) {
                return Err(self.error(self.pos(j), "Variable name expected"));
            }
            let var = self.text(j).to_string();
            let var_pos = self.pos(j);
            j = self.next(j + 1);
            if self.text(j) == "(" {
                return Err(self.error(var_pos, "Structures can't be returned by functions"));
            }
            let mut count: Option<Option<usize>> = None; // Some(None): []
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
            }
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
                            _ => return Err(self.error(var_pos, "Array initializer must be enclosed in braces")),
                        };
                        let n = n.unwrap_or(items.len());
                        if items.len() > n {
                            return Err(self.error(var_pos, "Too many values in array initializer"));
                        }
                        count = Some(Some(n));
                        for e in 0..n {
                            let empty = Init::List(Vec::new());
                            let mut v = Vec::new();
                            self.split_init(struct_name, items.get(e).unwrap_or(&empty), var_pos, &mut v)?;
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
                Some(None) => return Err(self.error(var_pos, "Array size or initializer expected")),
                Some(Some(n)) => Some(n),
                None => None,
            };
            if count.is_some() && leaves.iter().any(|l| l.array.is_some()) {
                return Err(self.error(var_pos, "Arrays of structures with array fields are not supported"));
            }
            for (l, leaf) in leaves.iter().enumerate() {
                let size = count.or(leaf.array);
                let mut decl = format!("{} {} {}{}", prefix, leaf.type_text, var, leaf.suffix);
                if let Some(n) = size {
                    decl.push_str(&format!("[{}]", n));
                }
                if let Some(v) = &values {
                    if size.is_some() {
                        decl.push_str(&format!(" = {{{}}}", v[l].join(", ")));
                    } else {
                        decl.push_str(&format!(" = {}", v[l][0]));
                    }
                }
                decl.push_str("; ");
                out.push_str(decl.trim_start());
            }
            self.scopes
                .last_mut()
                .unwrap()
                .insert(var, (struct_name.to_string(), count));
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

    /// Parses an lvalue NAME or NAME[...] at i. Returns (name, subscript text,
    /// index after it)
    fn lvalue(&self, i: usize) -> Option<(String, String, usize)> {
        if self.tokens.get(i).map(|t| t.kind != Kind::Ident).unwrap_or(true) {
            return None;
        }
        let name = self.text(i).to_string();
        let j = self.next(i + 1);
        if self.text(j) == "[" {
            let close = self.matching(j).ok()?;
            Some((name, self.span(j, close + 1), close + 1))
        } else {
            Some((name, String::new(), i + 1))
        }
    }

    /// Reference to a structure variable starting at i:
    /// NAME, NAME[...], NAME.f1.f2, NAME[...].f1 ...
    fn struct_ref(&self, i: usize) -> Result<Option<StructRef>, Error> {
        let (name, subscript, after) = match self.lvalue(i) {
            Some(v) => v,
            None => return Ok(None),
        };
        let (st, count) = match self.lookup(&name) {
            Some(v) => v,
            None => {
                let n = self.next(after);
                if self.text(n) == "." {
                    return Err(self.error(self.pos(i), &format!("{} is not a structure", name)));
                }
                return Ok(None);
            }
        };
        if count.is_some() && subscript.is_empty() {
            let n = self.next(after);
            if self.text(n) == "." || self.text(n) == "=" {
                return Err(self.error(self.pos(i), &format!("{} is an array of structures: an index is needed", name)));
            }
            return Err(self.error(self.pos(i), &format!("Structure array {} used as a value", name)));
        }
        if count.is_none() && !subscript.is_empty() {
            return Err(self.error(self.pos(i), &format!("{} is not an array", name)));
        }
        let mut current = st;
        let mut flat = name.clone();
        let members = self.next(after);
        let mut j = members;
        if self.text(j) == "->" {
            return Err(self.error(self.pos(j), "Pointers to structures are not supported (use '.')"));
        }
        let mut end = after;
        while self.text(j) == "." {
            let f = self.next(j + 1);
            let fname = self.text(f).to_string();
            let field = match self.structs[&current].fields.iter().find(|x| x.name == fname) {
                Some(x) => x.clone(),
                None => return Err(self.error(self.pos(f), &format!("No field {} in structure {}", fname, current))),
            };
            flat.push_str("__");
            flat.push_str(&fname);
            end = f + 1;
            j = self.next(f + 1);
            match field.field_type {
                FieldType::Struct(sub) => current = sub,
                FieldType::Scalar { .. } => {
                    return Ok(Some(StructRef { name, flat, subscript, whole: None, members, end }));
                }
            }
        }
        Ok(Some(StructRef { name, flat, subscript, whole: Some(current), members, end }))
    }

    fn run(&mut self) -> Result<String, Error> {
        let mut out = String::new();
        let mut i = 0;
        let mut statement_start = true;
        while i < self.tokens.len() {
            let tok = self.tokens[i].clone();
            if tok.kind == Kind::Space || tok.kind == Kind::Opaque {
                out.push_str(&tok.text);
                if tok.kind == Kind::Opaque && tok.text.starts_with("===") {
                    statement_start = true;
                }
                i += 1;
                continue;
            }

            // New translation unit: structure types and variables are per unit
            if tok.text == "__CC6502_UNIT__" {
                self.structs.clear();
                self.typedefs.clear();
                self.scopes = vec![HashMap::new()];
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
                    if self.tokens.get(k).map(|t| t.kind == Kind::Ident).unwrap_or(false) {
                        tag = Some(self.text(k).to_string());
                        k = self.next(k + 1);
                    }
                    if self.text(k) == "{" {
                        let (def, after) = self.parse_body(k)?;
                        let name = tag.clone().unwrap_or_else(|| format!("__anon{}", self.structs.len()));
                        if self.structs.contains_key(&name) {
                            return Err(self.error(tok.pos, &format!("Structure {} already defined", name)));
                        }
                        self.structs.insert(name.clone(), def);
                        let mut a = self.next(after);
                        if typedef {
                            let tname = self.text(a).to_string();
                            if self.tokens.get(a).map(|t| t.kind != Kind::Ident).unwrap_or(true) {
                                return Err(self.error(self.pos(a), "Type name expected after typedef struct"));
                            }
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
                        // struct NAME { ... } variables; : keep "struct NAME" and lower the variables
                        let (decl, end) = self.lower_declaration(i, after, &name)?;
                        out.push_str(&decl);
                        out.push_str(&self.newlines(i, end));
                        i = end;
                        continue;
                    } else if typedef {
                        if let Some(tagname) = tag {
                            if self.structs.contains_key(&tagname) {
                                let a = self.next(k);
                                if self.text(a + 0) == ";" {
                                    return Err(self.error(self.pos(a), "Type name expected"));
                                }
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

            // Declarations of structure variables
            if statement_start {
                let t = self.type_start(i);
                if let Some((name, after)) = self.struct_type_at(t) {
                    let (decl, end) = self.lower_declaration(i, after, &name)?;
                    out.push_str(&decl);
                    out.push_str(&self.newlines(i, end));
                    i = end;
                    statement_start = true;
                    continue;
                }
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
                    } else if let Some((s, count)) = self.lookup(self.text(inner)) {
                        let after = self.next(inner + 1);
                        if after == close {
                            size = Some(self.struct_size(&s) * count.unwrap_or(1));
                        } else if self.text(after) == "[" && self.next(self.matching(after)? + 1) == close {
                            size = Some(self.struct_size(&s));
                        }
                    }
                    if let Some(n) = size {
                        out.push_str(&n.to_string());
                        out.push_str(&self.newlines(i, close + 1));
                        i = close + 1;
                        statement_start = false;
                        continue;
                    }
                }
            }

            if tok.kind == Kind::Ident {
                if let Some(r) = self.struct_ref(i)? {
                    match &r.whole {
                        None => {
                            // Member access: NAME[...].f1.f2 -> NAME__f1__f2[...]. The
                            // member tokens are removed (line breaks kept), and the
                            // subscript is processed normally (it can contain other
                            // structure accesses). An array field keeps its own
                            // subscript: NAME.f[k] -> NAME__f[k]
                            for k in r.members..r.end {
                                let nl = "\n".repeat(self.tokens[k].text.matches('\n').count());
                                self.tokens[k] = Token { kind: Kind::Space, text: nl, pos: self.tokens[k].pos };
                            }
                            out.push_str(&r.flat);
                            i += 1;
                            statement_start = false;
                            continue;
                        }
                        Some(st) => {
                            // Whole structure assignment: a = b; a[i].p = c.q; ...
                            let eq = self.next(r.end);
                            if statement_start && self.text(eq) == "=" {
                                if let Some(rhs) = self.struct_ref(self.next(eq + 1))? {
                                    let semicolon = self.next(rhs.end);
                                    if rhs.whole.as_ref() == Some(st) && self.text(semicolon) == ";" {
                                        let mut parts = Vec::new();
                                        for leaf in self.leaves(st) {
                                            match leaf.array {
                                                None => parts.push(format!(
                                                    "{}{}{} = {}{}{}",
                                                    r.flat, leaf.suffix, r.subscript, rhs.flat, leaf.suffix, rhs.subscript
                                                )),
                                                Some(k) => {
                                                    for e in 0..k {
                                                        parts.push(format!(
                                                            "{}{}{}[{}] = {}{}{}[{}]",
                                                            r.flat, leaf.suffix, r.subscript, e, rhs.flat, leaf.suffix, rhs.subscript, e
                                                        ));
                                                    }
                                                }
                                            }
                                        }
                                        out.push_str(&parts.join(", "));
                                        out.push_str(&self.newlines(i, semicolon));
                                        i = semicolon;
                                        statement_start = false;
                                        continue;
                                    }
                                }
                                return Err(self.error(tok.pos, "Only a structure of the same type can be assigned to a structure"));
                            }
                            return Err(self.error(tok.pos, &format!("Structure {} used as a value", r.name)));
                        }
                    }
                }
            }

            if tok.text == "struct" {
                return Err(self.error(tok.pos, "Structures can only be used in variable declarations"));
            }

            // Scopes and statement boundaries
            match tok.text.as_str() {
                "{" => self.scopes.push(HashMap::new()),
                "}" => {
                    if self.scopes.len() > 1 {
                        self.scopes.pop();
                    }
                }
                _ => (),
            }
            statement_start = matches!(tok.text.as_str(), ";" | "{" | "}" | ")" | ":" | "else");
            out.push_str(&tok.text);
            i += 1;
        }
        Ok(out)
    }
}

/// Lowers the structures of a preprocessed program. Programs without the
/// struct keyword are returned unchanged.
pub fn lower_structures(src: &str, mapped_lines: &MappedLines) -> Result<Option<String>, Error> {
    let tokens = tokenize(src);
    if !tokens.iter().any(|t| t.kind == Kind::Ident && t.text == "struct") {
        return Ok(None);
    }
    let mut lowering = Lowering {
        src,
        mapped_lines,
        tokens,
        structs: HashMap::new(),
        typedefs: HashMap::new(),
        scopes: vec![HashMap::new()],
    };
    lowering.run().map(Some)
}
