/*
    cc6502 - a subset of C compiler for the 6502 processor
    Copyright (C) 2023 Bruno STEUX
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

    Contact info: bruno.steux@gmail.com
*/

use log::{debug, info};
use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::io::Write;

use crate::assemble::{AsmInstruction, AsmMnemonic, AsmMnemonic::*, AssemblyCode};
use crate::compile::*;
use crate::error::Error;

use super::{ExprType, FlagsState, GeneratorState};

impl<'a> GeneratorState<'a> {
    pub fn new(
        compiler_state: &'a CompilerState,
        writer: &'a mut dyn Write,
        insert_code: bool,
        warnings: Vec<String>,
        bankswitching_scheme: &'a str,
    ) -> GeneratorState<'a> {
        GeneratorState {
            compiler_state,
            insert_code,
            warnings,
            last_included_line_number: 0,
            last_included_position: 0,
            last_included_char: compiler_state.preprocessed_utf8.chars(),
            writer,
            local_label_counter_for: 0,
            local_label_counter_if: 0,
            local_label_counter_while: 0,
            inline_label_counter: 0,
            loops: Vec::new(),
            flags: FlagsState::Unknown,
            carry_flag_ok: false,
            acc_in_use: false,
            tmp_in_use: false,
            whitespaces_regex: Regex::new(r"\s+").unwrap(),
            deferred_plusplus: Vec::new(),
            current_bank: 0,
            functions_code: HashMap::new(),
            functions_call_tree: HashMap::new(),
            functions_actually_in_use: HashSet::new(),
            current_function: None,
            bankswitching_scheme,
            protected: false,
            carry_propagation_error: false,
            saved_y: false,
            saved_x: false,
            x_indexed: false,
            y_indexed: false,
            uses_ccsavx: false,
            cdfj_constants: HashMap::new(),
            sub_output: None,
        }
    }

    pub(crate) fn sasm(&mut self, mnemonic: AsmMnemonic) -> Result<bool, Error> {
        self.asm(mnemonic, &ExprType::Nothing, 0, false)
    }

    pub(crate) fn sasm_protected(&mut self, mnemonic: AsmMnemonic) -> Result<bool, Error> {
        self.protected = true;
        let ret = self.asm(mnemonic, &ExprType::Nothing, 0, false);
        self.protected = false;
        ret
    }

    pub(crate) fn asm(
        &mut self,
        mnemonic: AsmMnemonic,
        operand: &ExprType,
        pos: usize,
        high_byte: bool,
    ) -> Result<bool, Error> {
        let dasm_operand: String;
        let signed;
        let nb_bytes;

        let mut cycles = match mnemonic {
            // needed for the PHP/PLP pair we put around index restores
            // (see restore_index_registers_keep_flags)
            PHA | PLA | PHP => 3,
            PLP => 4,
            INC | DEC => 4,
            RTS => 6,
            _ => 2,
        };
        let mut cycles_alt = None;

        match operand {
            ExprType::Label(l) => {
                nb_bytes = match mnemonic {
                    JMP | JSR => 3,
                    _ => 2,
                };
                cycles = match mnemonic {
                    JMP => 3,
                    JSR => 6,
                    _ => {
                        cycles_alt = Some(3);
                        2
                    }
                };
                signed = false;
                dasm_operand = (*l).to_string();
            }
            ExprType::Immediate(v) => {
                nb_bytes = 2;
                let vx = match high_byte {
                    false => v & 0xff,
                    true => (v >> 8) & 0xff,
                };
                signed = false;
                dasm_operand = format!("#{}", vx);
            }
            ExprType::Tmp(s) => {
                dasm_operand = "cctmp".to_string();
                cycles += 1;
                nb_bytes = 2;
                signed = *s;
            }
            ExprType::A(s) => {
                if mnemonic == LDA {
                    return Ok(*s);
                }
                if mnemonic == LDX {
                    return self.asm(TAX, &ExprType::Nothing, pos, high_byte);
                }
                if mnemonic == LDY {
                    return self.asm(TAY, &ExprType::Nothing, pos, high_byte);
                }
                return Err(self
                    .compiler_state
                    .syntax_error("Unexpected expression type", pos));
            }
            ExprType::Absolute(variable, eight_bits, off) => {
                let v = self.compiler_state.get_variable(variable);
                signed = v.signed;
                let offset = if v.memory == VariableMemory::Superchip {
                    match mnemonic {
                        STA | STX | STY => *off,
                        _ => off + 0x80,
                    }
                } else if let VariableMemory::MemoryOnChip(_) = v.memory {
                    if self.bankswitching_scheme == "3E" {
                        match mnemonic {
                            STA | STX | STY => off + 0x400,
                            _ => *off,
                        }
                    } else if self.bankswitching_scheme == "3EP" {
                        match mnemonic {
                            STA | STX | STY => off + 0x200,
                            _ => *off,
                        }
                    } else {
                        *off
                    }
                } else {
                    *off
                };
                match v.var_type {
                    VariableType::Char => {
                        if !*eight_bits {
                            if high_byte {
                                if offset != 0 {
                                    dasm_operand = format!("#>({}+{})", variable, offset);
                                } else {
                                    dasm_operand = format!("#>{}", variable);
                                }
                            } else if offset != 0 {
                                dasm_operand = format!("#<({}+{})", variable, offset);
                            } else {
                                dasm_operand = format!("#<{}", variable);
                            }
                            nb_bytes = 2;
                        } else if high_byte {
                            dasm_operand = "#0".to_string();
                            nb_bytes = 2;
                        } else {
                            if offset > 0 {
                                dasm_operand = format!("{}+{}", variable, offset);
                            } else {
                                dasm_operand = variable.to_string();
                            }
                            if v.memory == VariableMemory::Zeropage {
                                cycles += 1;
                                nb_bytes = 2;
                            } else {
                                cycles += 2;
                                nb_bytes = 3;
                            }
                        }
                    }
                    VariableType::Short => {
                        if *eight_bits && high_byte {
                            dasm_operand = "#0".to_string();
                            nb_bytes = 2;
                        } else {
                            let off = if high_byte { offset + 1 } else { offset };
                            if off != 0 {
                                dasm_operand = format!("{}+{}", variable, off);
                            } else {
                                dasm_operand = variable.to_string();
                            }
                            if v.memory == VariableMemory::Zeropage {
                                cycles += 1;
                                nb_bytes = 2;
                            } else {
                                cycles += 2;
                                nb_bytes = 3;
                            }
                        }
                    }
                    VariableType::CharPtr => {
                        if !*eight_bits && v.var_const {
                            if high_byte {
                                if offset != 0 {
                                    dasm_operand = format!("#>({}+{})", variable, offset);
                                } else {
                                    dasm_operand = format!("#>{}", variable);
                                }
                            } else if offset != 0 {
                                dasm_operand = format!("#<({}+{})", variable, offset);
                            } else {
                                dasm_operand = format!("#<{}", variable);
                            }
                            nb_bytes = 2;
                        } else if high_byte && *eight_bits {
                            dasm_operand = "#0".to_string();
                            nb_bytes = 2;
                        } else if *eight_bits && !v.var_const {
                            // This is indirect addressing, but in a mode not possible by 6502
                            // (constant offset)
                            return Err(self.compiler_state.syntax_error("Indirect adressing mode is only available with Y (use Y as array index)", pos));
                        } else {
                            let off = if high_byte { offset + 1 } else { offset };
                            if off != 0 {
                                dasm_operand = format!("{}+{}", variable, off);
                            } else {
                                dasm_operand = variable.to_string();
                            }
                            if v.memory == VariableMemory::Zeropage {
                                cycles += 1;
                                nb_bytes = 2;
                            } else {
                                cycles += 2;
                                nb_bytes = 3;
                            }
                        }
                    }
                    VariableType::CharPtrPtr | VariableType::ShortPtr => {
                        let v = self.compiler_state.get_variable(variable);
                        let off = offset + if high_byte { v.size as i32 } else { 0 };
                        if off > 0 {
                            dasm_operand = format!("{}+{}", variable, off);
                        } else {
                            dasm_operand = variable.to_string();
                        }
                        cycles += 2;
                        if v.memory == VariableMemory::Zeropage {
                            nb_bytes = 2;
                        } else {
                            nb_bytes = 3;
                        }
                    }
                }
            }
            ExprType::AbsoluteY(variable) => {
                let mut indirect = false;
                let v = self.compiler_state.get_variable(variable);
                signed = v.signed;
                let offset = if v.memory == VariableMemory::Superchip {
                    match mnemonic {
                        STA | STX | STY => 0,
                        _ => 0x80,
                    }
                } else if let VariableMemory::MemoryOnChip(_) = v.memory {
                    if self.bankswitching_scheme == "3E" {
                        match mnemonic {
                            STA | STX | STY => 0x400,
                            _ => 0,
                        }
                    } else if self.bankswitching_scheme == "3EP" {
                        match mnemonic {
                            STA | STX | STY => 0x200,
                            _ => 0,
                        }
                    } else {
                        0
                    }
                } else {
                    0
                };
                if v.var_type == VariableType::CharPtrPtr || v.var_type == VariableType::ShortPtr {
                    let off = offset + if high_byte { v.size } else { 0 };
                    if off > 0 {
                        dasm_operand = format!("{}+{},Y", variable, off);
                    } else {
                        dasm_operand = format!("{},Y", variable);
                    }
                    cycles += 2;
                    if v.memory == VariableMemory::Zeropage {
                        match mnemonic {
                            STX | LDX => {
                                nb_bytes = 2;
                            }
                            _ => {
                                nb_bytes = 3;
                            }
                        }
                    } else {
                        nb_bytes = 3;
                    }
                    match mnemonic {
                        STA => cycles += 1,
                        STY | LDY | CPY => {
                            return Err(self
                                .compiler_state
                                .syntax_error("Can't use Y addressing on Y operation", pos))
                        }
                        CPX => {
                            return Err(self.compiler_state.syntax_error(
                                "Can't use Y addressing on compare with X operation",
                                pos,
                            ))
                        }
                        STX => {
                            if v.memory != VariableMemory::Zeropage {
                                return Err(self.compiler_state.syntax_error("Can't use Y addressing on a non zeropage variable with X storage", pos));
                            }
                        }
                        _ => (),
                    }
                } else if high_byte {
                    dasm_operand = "#0".to_string();
                    nb_bytes = 2;
                } else if v.var_type == VariableType::CharPtr && !v.var_const {
                    if v.size == 1 {
                        if offset > 0 {
                            dasm_operand = format!("({}+{}),Y", variable, offset);
                        } else {
                            dasm_operand = format!("({}),Y", variable);
                        }
                        if v.memory != VariableMemory::Zeropage {
                            return Err(self.compiler_state.syntax_error(
                                "Y indirect addressing works only on zeropage variables",
                                pos,
                            ));
                        }
                        nb_bytes = 2;
                        cycles = if mnemonic == STA { 6 } else { 5 };
                        indirect = true;
                        match mnemonic {
                            STX | STY | LDX | LDY | CPX | CPY => {
                                return Err(self.compiler_state.syntax_error(
                                    "Can't use Y indirect addressing on X or Y operation",
                                    pos,
                                ))
                            }
                            _ => (),
                        }
                    } else {
                        return Err(self.compiler_state.syntax_error(
                            "X-Indirect adressing mode not available with Y register",
                            pos,
                        ));
                    }
                } else {
                    if offset > 0 {
                        dasm_operand = format!("{}+{},Y", variable, offset);
                    } else {
                        dasm_operand = format!("{},Y", variable);
                    }
                    cycles += 2;
                    if v.memory == VariableMemory::Zeropage {
                        match mnemonic {
                            STX | LDX => {
                                nb_bytes = 2;
                            }
                            _ => {
                                nb_bytes = 3;
                            }
                        }
                    } else {
                        nb_bytes = 3;
                    }
                    match mnemonic {
                        STA => cycles += 1,
                        STY | LDY | CPY => {
                            return Err(self
                                .compiler_state
                                .syntax_error("Can't use Y addressing on Y operation", pos))
                        }
                        CPX => {
                            return Err(self.compiler_state.syntax_error(
                                "Can't use Y addressing on compare with X operation",
                                pos,
                            ))
                        }
                        STX => {
                            if v.memory != VariableMemory::Zeropage {
                                return Err(self.compiler_state.syntax_error("Can't use Y addressing on a non zeropage variable with X storage", pos));
                            }
                        }
                        _ => (),
                    }
                }
                if v.memory != VariableMemory::Zeropage || indirect {
                    cycles_alt = Some(cycles + 1);
                }
            }
            ExprType::AbsoluteX(variable) => {
                let v = self.compiler_state.get_variable(variable);
                signed = v.signed;
                let offset = if v.memory == VariableMemory::Superchip {
                    match mnemonic {
                        STA | STX | STY => 0,
                        _ => 0x80,
                    }
                } else if let VariableMemory::MemoryOnChip(_) = v.memory {
                    if self.bankswitching_scheme == "3E" {
                        match mnemonic {
                            STA | STX | STY => 0x400,
                            _ => 0,
                        }
                    } else if self.bankswitching_scheme == "3EP" {
                        match mnemonic {
                            STA | STX | STY => 0x200,
                            _ => 0,
                        }
                    } else {
                        0
                    }
                } else {
                    0
                };
                if v.var_type == VariableType::CharPtr && !v.var_const && v.size == 1 {
                    return Err(self.compiler_state.syntax_error(
                        "Y-Indirect adressing mode not available with X register",
                        pos,
                    ));
                }
                let off = if v.var_type == VariableType::CharPtrPtr
                    || v.var_type == VariableType::ShortPtr
                {
                    offset + if high_byte { v.size } else { 0 }
                } else {
                    offset
                };
                if high_byte
                    && v.var_type != VariableType::CharPtrPtr
                    && v.var_type != VariableType::ShortPtr
                {
                    dasm_operand = "#0".to_string();
                    nb_bytes = 2;
                } else {
                    if off > 0 {
                        dasm_operand = format!("{}+{},X", variable, off);
                    } else {
                        dasm_operand = format!("{},X", variable);
                    }
                    cycles += 2;
                    if v.memory == VariableMemory::Zeropage {
                        nb_bytes = 2;
                    } else {
                        if mnemonic == STA {
                            cycles += 1;
                        }
                        nb_bytes = 3;
                    }
                    match mnemonic {
                        STX | LDX | CPX => {
                            return Err(self
                                .compiler_state
                                .syntax_error("Can't use X addressing on X operation", pos))
                        }
                        CPY => {
                            return Err(self.compiler_state.syntax_error(
                                "Can't use X addressing on compare with Y operation",
                                pos,
                            ))
                        }
                        STY => {
                            if v.memory != VariableMemory::Zeropage {
                                return Err(self.compiler_state.syntax_error("Can't use X addressing on a non zeropage variable with Y storage", pos));
                            }
                        }
                        _ => (),
                    }
                }
                if v.memory != VariableMemory::Zeropage {
                    cycles_alt = Some(cycles + 1);
                }
            }
            ExprType::Nothing => {
                dasm_operand = "".to_string();
                signed = false;
                nb_bytes = 1;
            }
            _ => unreachable!(),
        }

        let mut s = mnemonic.to_string();
        if !dasm_operand.is_empty() {
            s += " ";
            s += &dasm_operand;
        }

        // CDFJ: an immediate load of a datastream symbol (DS0DATA..DS31DATA,
        // DSCOMM, DSJMP1, DSJMP2, AMPLITUDE) is a fast fetch: it must never be
        // optimized out nor rewritten.
        let protected = self.protected
            || (mnemonic == LDA
                && self.bankswitching_scheme.starts_with("CDFJ")
                && is_cdfj_fetcher_operand(&dasm_operand));

        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            let instruction = AsmInstruction {
                mnemonic,
                dasm_operand,
                cycles,
                cycles_alt,
                nb_bytes,
                protected,
            };
            code.append_asm(instruction);
        }
        Ok(signed)
    }

    pub(crate) fn inline(&mut self, s: &str, size: Option<u32>) -> Result<(), Error> {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            code.append_inline(s.to_string(), size);
        }
        Ok(())
    }

    pub(crate) fn comment(&mut self, s: &str) -> Result<(), Error> {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            code.append_comment(s.trim_end().to_string());
        }
        Ok(())
    }

    pub(crate) fn label(&mut self, l: &str) -> Result<(), Error> {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            code.append_label(l.to_string());
            self.flags = FlagsState::Unknown;
            self.carry_flag_ok = false;
        }
        Ok(())
    }

    pub(crate) fn dummy(&mut self) -> Option<usize> {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            Some(code.append_dummy())
        } else {
            None
        }
    }

    pub(crate) fn asm_save_y(&mut self, line: usize) {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            let instruction = AsmInstruction {
                mnemonic: STY,
                dasm_operand: "cctmp".into(),
                cycles: 3,
                cycles_alt: None,
                nb_bytes: 2,
                protected: false,
            };
            code.set(line, instruction);
        }
    }

    pub(crate) fn asm_restore_y(&mut self) {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            let instruction = AsmInstruction {
                mnemonic: LDY,
                dasm_operand: "cctmp".into(),
                cycles: 3,
                cycles_alt: None,
                nb_bytes: 2,
                protected: false,
            };
            code.append_asm(instruction);
        }
    }

    /// Saves X into ccsavx. The STX goes into a line that was reserved before the
    /// subscript code was generated: we only find out that X has to come back later.
    pub(crate) fn asm_save_x(&mut self, line: usize) {
        self.uses_ccsavx = true;
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            let instruction = AsmInstruction {
                mnemonic: STX,
                dasm_operand: "ccsavx".into(),
                cycles: 3,
                cycles_alt: None,
                nb_bytes: 2,
                protected: false,
            };
            code.set(line, instruction);
        }
    }

    /// LDX ccsavx, at the current end of the function
    pub(crate) fn asm_restore_x(&mut self) {
        if let Some(f) = &self.current_function {
            let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
            let instruction = AsmInstruction {
                mnemonic: LDX,
                dasm_operand: "ccsavx".into(),
                cycles: 3,
                cycles_alt: None,
                nb_bytes: 2,
                protected: false,
            };
            code.append_asm(instruction);
        }
    }

    /// Restores the index registers saved for subscripts (Y in cctmp, X in
    /// ccsavx). Used after an assignment or at the end of a statement.
    pub(crate) fn restore_index_registers(&mut self) {
        self.x_indexed = false;
        self.y_indexed = false;
        if self.saved_y {
            self.asm_restore_y();
            self.saved_y = false;
            self.tmp_in_use = false;
            self.flags = FlagsState::Y;
            self.carry_flag_ok = false;
        }
        if self.saved_x {
            self.asm_restore_x();
            self.saved_x = false;
            self.flags = FlagsState::X;
            self.carry_flag_ok = false;
        }
    }

    /// Same as restore_index_registers, but keeps the processor flags: used
    /// between a comparison and its branch instruction.
    pub(crate) fn restore_index_registers_keep_flags(&mut self) -> Result<(), Error> {
        self.x_indexed = false;
        self.y_indexed = false;
        if self.saved_y || self.saved_x {
            // LDY / LDX would change N and Z, and the branch right after needs them.
            // PHP/PLP costs 7 cycles, but it's the only safe way to do it.
            self.sasm(PHP)?;
            if self.saved_y {
                self.asm_restore_y();
                self.saved_y = false;
                self.tmp_in_use = false;
            }
            if self.saved_x {
                self.asm_restore_x();
                self.saved_x = false;
            }
            self.sasm(PLP)?;
        }
        Ok(())
    }

    // Inline code
    pub(crate) fn push_code(&mut self, f: &str, pos: usize) -> Result<(), Error> {
        self.inline_label_counter += 1;
        if let Some(fx) = &self.current_function {
            let code2: AssemblyCode = match self.functions_code.get(f) {
                None => {
                    return Err(self
                        .compiler_state
                        .syntax_error("Inline function must be defined before use", pos))
                }
                Some(c) => c.clone(),
            };
            let code: &mut AssemblyCode = self.functions_code.get_mut(fx).unwrap();
            code.append_code(&code2, self.inline_label_counter);
            code.append_label(format!(".endofinline{}", self.inline_label_counter))
        }
        Ok(())
    }

    /// True if the code of the function ends with an unconditional jump
    pub fn function_ends_with_jump(&self, f: &str) -> bool {
        self.functions_code
            .get(f)
            .map(|c| c.ends_with_jump())
            .unwrap_or(false)
    }

    pub fn write_function(&mut self, f: &str) -> Result<usize, std::io::Error> {
        let code: &AssemblyCode = self.functions_code.get(f).unwrap();
        code.write(self.writer, self.insert_code)
    }

    /// Starts the generation of a new function: the code generator must not assume
    /// anything about the registers or the flags on entry, since they are what the
    /// caller left, not what the previous generated function left.
    pub fn start_function(&mut self, f: &str, bank: u32) {
        self.local_label_counter_for = 0;
        self.local_label_counter_if = 0;
        self.flags = FlagsState::Unknown;
        self.carry_flag_ok = false;
        self.acc_in_use = false;
        self.tmp_in_use = false;
        self.functions_code.insert(f.to_string(), AssemblyCode::new());
        self.current_function = Some(f.to_string());
        self.current_bank = bank;
    }

    pub fn optimize_function(&mut self, f: &str) -> u32 {
        let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
        let nb = code.optimize();
        if nb > 0 {
            info!("#{} optimized out instructions in function {}", nb, f);
        }
        nb
    }

    /// CDFJ: constants loaded in A are read from a pool of constants stored
    /// in the bank of the function (one byte per distinct value: CDFJ_K<bank>_<n>)
    pub fn cdfj_protect_immediate_loads(&mut self, f: &str) -> u32 {
        let bank = self
            .compiler_state
            .functions
            .get(f)
            .map(|x| x.bank)
            .unwrap_or(0);
        let pool = self.cdfj_constants.entry(bank).or_default();
        let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
        let nb = code.cdfj_protect_immediate_loads(&mut |value: &str| {
            let n = match pool.iter().position(|v| v == value) {
                Some(n) => n,
                None => {
                    pool.push(value.to_string());
                    pool.len() - 1
                }
            };
            // the label itself is written by the cartridge builder, right after the code
            // of the bank
            format!("CDFJ_K{}_{}", bank, n)
        });
        if nb > 0 {
            info!(
                "#{} immediate loads protected against CDFJ fast fetch in function {}",
                nb, f
            );
        }
        nb
    }

    pub fn check_branches(&mut self, f: &str) -> u32 {
        let code: &mut AssemblyCode = self.functions_code.get_mut(f).unwrap();
        let nb = code.check_branches();
        if nb > 0 {
            info!("#{} too far relative branch fixes in function {}", nb, f);
        }
        nb
    }

    pub fn write(&mut self, s: &str) -> Result<usize, std::io::Error> {
        self.writer.write(s.as_bytes())
    }

    fn function_is_actually_in_use(
        &self,
        f: &str,
        functions_actually_in_use: &mut HashSet<String>,
    ) {
        if functions_actually_in_use.get(f).is_none() {
            functions_actually_in_use.insert(f.to_string());
            if let Some(v) = self.functions_call_tree.get(f) {
                for fx in v {
                    self.function_is_actually_in_use(fx, functions_actually_in_use);
                }
            }
            // Functions referenced by inline assembler (asm("jmp name"))
            // without this, a C function that is only reached from asm("...") gets dropped
            // as unused and dasm stops with an undefined label (the SpaceHive kernel did
            // exactly that)
            if let Some(code) = self.functions_code.get(f) {
                for w in code.inline_words() {
                    if w != f && self.compiler_state.functions.contains_key(&w) {
                        self.function_is_actually_in_use(&w, functions_actually_in_use);
                    }
                }
            }
        }
    }

    pub fn compute_functions_actually_in_use(&mut self) -> Result<(), Error> {
        let mut functions_actually_in_use = HashSet::<String>::new();
        self.function_is_actually_in_use("main", &mut functions_actually_in_use);
        // Functions referenced by included assembler code (jmp name, jsr name)
        // same thing for #include "kernel.asm": the asm can jsr / jmp into C code
        let mut referenced = Vec::new();
        for a in &self.compiler_state.included_assembler {
            for line in a.0.lines() {
                let code = line.split(';').next().unwrap_or("");
                for word in code.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                    if self.compiler_state.functions.contains_key(word) {
                        referenced.push(word.to_string());
                    }
                }
            }
        }
        for f in referenced {
            self.function_is_actually_in_use(&f, &mut functions_actually_in_use);
        }
        for i in &self.compiler_state.functions {
            if i.1.interrupt {
                self.function_is_actually_in_use(i.0, &mut functions_actually_in_use);
            }
        }
        debug!("Functions actually in use: {:?}", functions_actually_in_use);
        self.functions_actually_in_use = functions_actually_in_use;
        Ok(())
    }
}

/// Returns true if a dasm operand is an immediate datastream fetcher symbol
/// (as defined in cc2600's cdfj.h header).
pub fn is_cdfj_fetcher_operand(op: &str) -> bool {
    match op.strip_prefix('#') {
        Some(n) => is_cdfj_fetcher_name(n.strip_prefix('<').unwrap_or(n)),
        None => false,
    }
}

/// Returns true if a symbol is a CDFJ datastream fetcher (DS0DATA..DS31DATA,
/// DSCOMM, DSJMP, DSJMP1, DSJMP2, AMPLITUDE)
pub fn is_cdfj_fetcher_name(name: &str) -> bool {
    if matches!(name, "DSCOMM" | "DSJMP" | "DSJMP1" | "DSJMP2" | "AMPLITUDE") {
        return true;
    }
    // DS0DATA .. DS31DATA. Anything else (DS32DATA, DSXDATA...) is a normal symbol
    if let Some(n) = name.strip_prefix("DS").and_then(|n| n.strip_suffix("DATA")) {
        return n.parse::<u32>().map(|v| v < 32).unwrap_or(false);
    }
    false
}
