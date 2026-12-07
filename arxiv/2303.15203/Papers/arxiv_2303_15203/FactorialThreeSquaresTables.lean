module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Anatoly Zavyalov,
   "Transduction of Automatic Sequences and Applications", arXiv:2303.15203 (v2),
   https://arxiv.org/abs/2303.15203v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Transducer
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Computability.DFAO

/-!
# Automata and Transducer Tables for Factorials as Sums of Three Squares

Explicit finite-state automata and transducers from Section 5.1 and Appendix `RUNPROD1357` of
Jeffrey Shallit and Anatoly Zavyalov, *Transduction of Automatic Sequences and Applications*
(`arXiv:2303.15203v2`), formalized under standard Lean axioms:

1. `threesqDFAO` / `threesqDFA`: 6-state msd-2 automaton accepting `(N)₂` iff `N ∈ S₃`.
2. `nuMod2DFAO`: 3-state msd-2 DFAO `NU_MOD2` computing `ν₂(n) mod 2`.
3. `g8LsdDFAO`: 8-state lsd-2 DFAO `G8` computing `g(n) mod 8`.
4. `gMod8DFAO`: 12-state msd-2 DFAO `G_MOD8` computing `g(n) mod 8`.
5. `runProd1357Transducer`: 4-state `1`-uniform transducer `RUNPROD1357` on `(ZMod 8)ˣ`.
6. `nuRunsumDFAO`: 4-state msd-2 DFAO `NU_RUNSUM` computing `ν₂(n!) mod 2`.
7. `gRunprodDFAO`: 16-state msd-2 DFAO `G_RUNPROD` computing `g(n!) mod 8`.
8. `nfacInSDFAO` / `nfacInSDFA`: 32-state msd-2 automaton accepting `n` iff `n! ∈ S₃`.
9. `nfacInSReverseDFAO` / `nfacInSReverseDFA`: 35-state lsd-2 automaton accepting `n` iff `n! ∉ S₃`.
-/

@[expose] public section

namespace Papers.arxiv_2303_15203

open PaperLib Computability TauCeti

/-! ### 1. Six-state msd-2 automaton `threesq` for `S₃` -/

section ThreeSqTable

/-- Transition function of `threesqDFAO` (Figure `threesq`). -/
def threesqStep (q : Fin 6) (d : Fin 2) : Fin 6 :=
  match q.1, d.1 with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 0 | 1, _ => 2
  | 2, 0 => 0 | 2, _ => 3
  | 3, 0 => 4 | 3, _ => 3
  | 4, 0 => 5 | 4, _ => 1
  | _, 0 => 4 | _, _ => 1

/-- Output predicate of `threesqDFAO`: accepting states `{0, 1, 2, 4}`. -/
def threesqOutput (q : Fin 6) : Bool :=
  match q.1 with
  | 3 | 5 => false
  | _ => true

/-- Six-state msd-2 DFAO recognizing numbers representable as sums of three squares. -/
def threesqDFAO : DFAO (Fin 2) (Fin 6) Bool where
  step := threesqStep
  start := 0
  output := threesqOutput

/-- Six-state msd-2 DFA obtained from `threesqDFAO`. -/
def threesqDFA : DFA (Fin 2) (Fin 6) := threesqDFAO.toDFA {true}

/-- Unfolded constructor identity for `threesqDFAO`. -/
theorem threesqDFAO_def : threesqDFAO = ⟨threesqStep, 0, threesqOutput⟩ := rfl
/-- Initial state of `threesqDFAO`. -/
@[simp, grind =] theorem threesqDFAO_start : threesqDFAO.start = 0 := rfl
/-- Transition function of `threesqDFAO`. -/
@[simp, grind =] theorem threesqDFAO_step (q : Fin 6) (d : Fin 2) :
    threesqDFAO.step q d = threesqStep q d := rfl
/-- Output function of `threesqDFAO`. -/
@[simp, grind =] theorem threesqDFAO_output (q : Fin 6) :
    threesqDFAO.output q = threesqOutput q := rfl
/-- Acceptance equivalence between `threesqDFA` and `threesqDFAO`. -/
theorem mem_accepts_threesqDFA (w : List (Fin 2)) :
    w ∈ threesqDFA.accepts ↔ threesqDFAO.output (threesqDFAO.eval w) = true :=
  (DFAO.mem_accepts_toDFA threesqDFAO).trans Set.mem_singleton_iff

end ThreeSqTable

/-! ### 2. Three-state msd-2 DFAO `NU_MOD2` for `ν₂(n) mod 2` -/

section NuMod2Table

/-- Transition function of `nuMod2DFAO` (Figure `NU_MOD2`). -/
def nuMod2Step (q : Fin 3) (d : Fin 2) : Fin 3 :=
  match q.1, d.1 with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 1
  | _, 0 => 1 | _, _ => 1

/-- Output function of `nuMod2DFAO`: `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`. -/
def nuMod2Output (q : Fin 3) : ℕ :=
  match q.1 with
  | 2 => 1
  | _ => 0

/-- Three-state msd-2 DFAO `NU_MOD2` computing `ν₂(n) mod 2`. -/
def nuMod2DFAO : DFAO (Fin 2) (Fin 3) ℕ where
  step := nuMod2Step
  start := 0
  output := nuMod2Output

/-- Unfolded constructor identity for `nuMod2DFAO`. -/
theorem nuMod2DFAO_def : nuMod2DFAO = ⟨nuMod2Step, 0, nuMod2Output⟩ := rfl
/-- Initial state of `nuMod2DFAO`. -/
@[simp, grind =] theorem nuMod2DFAO_start : nuMod2DFAO.start = 0 := rfl
/-- Transition function of `nuMod2DFAO`. -/
@[simp, grind =] theorem nuMod2DFAO_step (q : Fin 3) (d : Fin 2) :
    nuMod2DFAO.step q d = nuMod2Step q d := rfl
/-- Output function of `nuMod2DFAO`. -/
@[simp, grind =] theorem nuMod2DFAO_output (q : Fin 3) :
    nuMod2DFAO.output q = nuMod2Output q := rfl

end NuMod2Table

/-! ### 3. Eight-state lsd-2 DFAO `G8` for `g(n) mod 8` -/

section G8LsdTable

/-- Transition function of `g8LsdDFAO` (Figure `G8`, lsd-first). -/
def g8LsdStep (q : Fin 8) (d : Fin 2) : Fin 8 :=
  match q.1, d.1 with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 4 | 2, _ => 5
  | 3, 0 => 6 | 3, _ => 7
  | 4, _ => 4
  | 5, _ => 5
  | 6, _ => 6
  | _, _ => 7

/-- Output function of `g8LsdDFAO`: `0..7 ↦ 1, 1, 1, 3, 1, 5, 3, 7`. -/
def g8LsdOutput (q : Fin 8) : ℕ :=
  match q.1 with
  | 0 | 1 | 2 | 4 => 1
  | 3 | 6 => 3
  | 5 => 5
  | _ => 7

/-- Eight-state lsd-2 DFAO computing `g(n) mod 8`. -/
def g8LsdDFAO : DFAO (Fin 2) (Fin 8) ℕ where
  step := g8LsdStep
  start := 0
  output := g8LsdOutput

/-- Unfolded constructor identity for `g8LsdDFAO`. -/
theorem g8LsdDFAO_def : g8LsdDFAO = ⟨g8LsdStep, 0, g8LsdOutput⟩ := rfl
/-- Initial state of `g8LsdDFAO`. -/
@[simp, grind =] theorem g8LsdDFAO_start : g8LsdDFAO.start = 0 := rfl
/-- Transition function of `g8LsdDFAO`. -/
@[simp, grind =] theorem g8LsdDFAO_step (q : Fin 8) (d : Fin 2) :
    g8LsdDFAO.step q d = g8LsdStep q d := rfl
/-- Output function of `g8LsdDFAO`. -/
@[simp, grind =] theorem g8LsdDFAO_output (q : Fin 8) :
    g8LsdDFAO.output q = g8LsdOutput q := rfl

end G8LsdTable

/-! ### 4. Twelve-state msd-2 DFAO `G_MOD8` for `g(n) mod 8` -/

section GMod8Table

/-- Transition function of `gMod8DFAO` (Figure `G_MOD8`, msd-first). -/
def gMod8Step (q : Fin 12) (d : Fin 2) : Fin 12 :=
  match q.1, d.1 with
  | 0, 0 => 0   | 0, _ => 1
  | 1, 0 => 2   | 1, _ => 3
  | 2, 0 => 0   | 2, _ => 4
  | 3, 0 => 5   | 3, _ => 6
  | 4, 0 => 7   | 4, _ => 3
  | 5, 0 => 8   | 5, _ => 4
  | 6, 0 => 9   | 6, _ => 6
  | 7, 0 => 10  | 7, _ => 4
  | 8, 0 => 8   | 8, _ => 1
  | 9, 0 => 11  | 9, _ => 4
  | 10, 0 => 10 | 10, _ => 1
  | _, 0 => 11  | _, _ => 1

/-- Output function of `gMod8DFAO`. -/
def gMod8Output (q : Fin 12) : ℕ :=
  match q.1 with
  | 0 | 1 | 2 => 1
  | 3 | 5 | 8 => 3
  | 4 | 7 | 10 => 5
  | _ => 7

/-- Twelve-state msd-2 DFAO `G_MOD8` computing `g(n) mod 8`. -/
def gMod8DFAO : DFAO (Fin 2) (Fin 12) ℕ where
  step := gMod8Step
  start := 0
  output := gMod8Output

/-- Unfolded constructor identity for `gMod8DFAO`. -/
theorem gMod8DFAO_def : gMod8DFAO = ⟨gMod8Step, 0, gMod8Output⟩ := rfl
/-- Initial state of `gMod8DFAO`. -/
@[simp, grind =] theorem gMod8DFAO_start : gMod8DFAO.start = 0 := rfl
/-- Transition function of `gMod8DFAO`. -/
@[simp, grind =] theorem gMod8DFAO_step (q : Fin 12) (d : Fin 2) :
    gMod8DFAO.step q d = gMod8Step q d := rfl
/-- Output function of `gMod8DFAO`. -/
@[simp, grind =] theorem gMod8DFAO_output (q : Fin 12) :
    gMod8DFAO.output q = gMod8Output q := rfl

end GMod8Table

/-! ### 5. Four-state transducer `RUNPROD1357` on `(ZMod 8)ˣ` -/

section RunProd1357Table

/-- Odd unit `1` in `(ZMod 8)ˣ`. -/
def oddUnit1 : (ZMod 8)ˣ := ⟨1, 1, rfl, rfl⟩
/-- Odd unit `3` in `(ZMod 8)ˣ`. -/
def oddUnit3 : (ZMod 8)ˣ := ⟨3, 3, rfl, rfl⟩
/-- Odd unit `5` in `(ZMod 8)ˣ`. -/
def oddUnit5 : (ZMod 8)ˣ := ⟨5, 5, rfl, rfl⟩
/-- Odd unit `7` in `(ZMod 8)ˣ`. -/
def oddUnit7 : (ZMod 8)ˣ := ⟨7, 7, rfl, rfl⟩

/-- Canonical map `Fin 4 → (ZMod 8)ˣ` sending `k ↦ 2 * k + 1`. -/
def oddUnitOfFin4 (k : Fin 4) : (ZMod 8)ˣ :=
  match k.1 with
  | 0 => oddUnit1
  | 1 => oddUnit3
  | 2 => oddUnit5
  | _ => oddUnit7

/-- Canonical inverse `(ZMod 8)ˣ → Fin 4` sending `2 * k + 1 ↦ k`. -/
def fin4OfOddUnit (u : (ZMod 8)ˣ) : Fin 4 :=
  ⟨u.1.val / 2, by have := ZMod.val_lt u.1; omega⟩

/-- Conversion from `{1, 3, 5, 7}` modulo `8` in `ℕ` to `(ZMod 8)ˣ`. -/
def oddUnitOfMod8 (n : ℕ) : (ZMod 8)ˣ :=
  match n % 8 with
  | 1 => oddUnit1
  | 3 => oddUnit3
  | 5 => oddUnit5
  | 7 => oddUnit7
  | _ => oddUnit1

/-- Transition function of `runProd1357Transducer` (Figure `RUNPROD1357` and Appendix). -/
def runProd1357Step (s : Fin 4) (a : (ZMod 8)ˣ) : Fin 4 :=
  match s.1, a.1.val with
  | 0, 1 => 0 | 0, 3 => 1 | 0, 5 => 2 | 0, _ => 3
  | 1, 1 => 1 | 1, 3 => 0 | 1, 5 => 3 | 1, _ => 2
  | 2, 1 => 2 | 2, 3 => 3 | 2, 5 => 0 | 2, _ => 1
  | _, 1 => 3 | _, 3 => 2 | _, 5 => 1 | _, _ => 0

/-- Output function of `runProd1357Transducer` (Figure `RUNPROD1357` and Appendix). -/
def runProd1357Output (s : Fin 4) (a : (ZMod 8)ˣ) : (ZMod 8)ˣ :=
  match s.1, a.1.val with
  | 0, 1 => oddUnit1 | 0, 3 => oddUnit3 | 0, 5 => oddUnit5 | 0, _ => oddUnit7
  | 1, 1 => oddUnit3 | 1, 3 => oddUnit1 | 1, 5 => oddUnit7 | 1, _ => oddUnit5
  | 2, 1 => oddUnit5 | 2, 3 => oddUnit7 | 2, 5 => oddUnit1 | 2, _ => oddUnit3
  | _, 1 => oddUnit7 | _, 3 => oddUnit5 | _, 5 => oddUnit3 | _, _ => oddUnit1

/-- Four-state `1`-uniform transducer `RUNPROD1357` computing running products modulo `8` on
`{1, 3, 5, 7} = (ZMod 8)ˣ`. -/
def runProd1357Transducer : UniformTransducer (Fin 4) (ZMod 8)ˣ (ZMod 8)ˣ where
  step := runProd1357Step
  start := 0
  output := runProd1357Output

/-- Unfolded constructor identity for `runProd1357Transducer`. -/
theorem runProd1357Transducer_def :
    runProd1357Transducer = ⟨runProd1357Step, 0, runProd1357Output⟩ := rfl
/-- Initial state of `runProd1357Transducer`. -/
@[simp, grind =] theorem runProd1357Transducer_start : runProd1357Transducer.start = 0 := rfl
/-- Transition function of `runProd1357Transducer`. -/
@[simp, grind =] theorem runProd1357Transducer_step (s : Fin 4) (a : (ZMod 8)ˣ) :
    runProd1357Transducer.step s a = runProd1357Step s a := rfl
/-- Output function of `runProd1357Transducer`. -/
@[simp, grind =] theorem runProd1357Transducer_output (s : Fin 4) (a : (ZMod 8)ˣ) :
    runProd1357Transducer.output s a = runProd1357Output s a := rfl

/-- Explicit 16-entry transition and output table verification for `runProd1357Transducer`. -/
theorem runProd1357Transducer_equations :
    (runProd1357Transducer.step 0 oddUnit1 = 0 ∧
      runProd1357Transducer.step 0 oddUnit3 = 1 ∧
      runProd1357Transducer.step 0 oddUnit5 = 2 ∧
      runProd1357Transducer.step 0 oddUnit7 = 3 ∧
      runProd1357Transducer.step 1 oddUnit1 = 1 ∧
      runProd1357Transducer.step 1 oddUnit3 = 0 ∧
      runProd1357Transducer.step 1 oddUnit5 = 3 ∧
      runProd1357Transducer.step 1 oddUnit7 = 2 ∧
      runProd1357Transducer.step 2 oddUnit1 = 2 ∧
      runProd1357Transducer.step 2 oddUnit3 = 3 ∧
      runProd1357Transducer.step 2 oddUnit5 = 0 ∧
      runProd1357Transducer.step 2 oddUnit7 = 1 ∧
      runProd1357Transducer.step 3 oddUnit1 = 3 ∧
      runProd1357Transducer.step 3 oddUnit3 = 2 ∧
      runProd1357Transducer.step 3 oddUnit5 = 1 ∧
      runProd1357Transducer.step 3 oddUnit7 = 0) ∧
    (runProd1357Transducer.output 0 oddUnit1 = oddUnit1 ∧
      runProd1357Transducer.output 0 oddUnit3 = oddUnit3 ∧
      runProd1357Transducer.output 0 oddUnit5 = oddUnit5 ∧
      runProd1357Transducer.output 0 oddUnit7 = oddUnit7 ∧
      runProd1357Transducer.output 1 oddUnit1 = oddUnit3 ∧
      runProd1357Transducer.output 1 oddUnit3 = oddUnit1 ∧
      runProd1357Transducer.output 1 oddUnit5 = oddUnit7 ∧
      runProd1357Transducer.output 1 oddUnit7 = oddUnit5 ∧
      runProd1357Transducer.output 2 oddUnit1 = oddUnit5 ∧
      runProd1357Transducer.output 2 oddUnit3 = oddUnit7 ∧
      runProd1357Transducer.output 2 oddUnit5 = oddUnit1 ∧
      runProd1357Transducer.output 2 oddUnit7 = oddUnit3 ∧
      runProd1357Transducer.output 3 oddUnit1 = oddUnit7 ∧
      runProd1357Transducer.output 3 oddUnit3 = oddUnit5 ∧
      runProd1357Transducer.output 3 oddUnit5 = oddUnit3 ∧
      runProd1357Transducer.output 3 oddUnit7 = oddUnit1) := by
  decide

end RunProd1357Table

/-! ### 6. Four-state msd-2 DFAO `NU_RUNSUM` for `ν₂(n!) mod 2` -/

section NuRunsumTable

/-- Transition function of `nuRunsumDFAO` (Figure `NU_RUNSUM`). -/
def nuRunsumStep (q : Fin 4) (d : Fin 2) : Fin 4 :=
  match q.1, d.1 with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 2 | 2, _ => 3
  | _, 0 => 0 | _, _ => 1

/-- Output function of `nuRunsumDFAO`: `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`, `3 ↦ 1`. -/
def nuRunsumOutput (q : Fin 4) : ℕ :=
  match q.1 with
  | 0 | 1 => 0
  | _ => 1

/-- Four-state msd-2 DFAO `NU_RUNSUM` computing the running sum mod `2` of `NU_MOD2`. -/
def nuRunsumDFAO : DFAO (Fin 2) (Fin 4) ℕ where
  step := nuRunsumStep
  start := 0
  output := nuRunsumOutput

/-- Unfolded constructor identity for `nuRunsumDFAO`. -/
theorem nuRunsumDFAO_def : nuRunsumDFAO = ⟨nuRunsumStep, 0, nuRunsumOutput⟩ := rfl
/-- Initial state of `nuRunsumDFAO`. -/
@[simp, grind =] theorem nuRunsumDFAO_start : nuRunsumDFAO.start = 0 := rfl
/-- Transition function of `nuRunsumDFAO`. -/
@[simp, grind =] theorem nuRunsumDFAO_step (q : Fin 4) (d : Fin 2) :
    nuRunsumDFAO.step q d = nuRunsumStep q d := rfl
/-- Output function of `nuRunsumDFAO`. -/
@[simp, grind =] theorem nuRunsumDFAO_output (q : Fin 4) :
    nuRunsumDFAO.output q = nuRunsumOutput q := rfl

end NuRunsumTable

/-! ### 7. Sixteen-state msd-2 DFAO `G_RUNPROD` for `g(n!) mod 8` -/

section GRunprodTable

/-- Transition function of `gRunprodDFAO` (Figure `G_RUNPROD`). -/
def gRunprodStep (q : Fin 16) (d : Fin 2) : Fin 16 :=
  match q.1, d.1 with
  | 0, 0 => 0   | 0, _ => 1
  | 1, 0 => 2   | 1, _ => 3
  | 2, 0 => 4   | 2, _ => 5
  | 3, 0 => 6   | 3, _ => 3
  | 4, 0 => 4   | 4, _ => 7
  | 5, 0 => 8   | 5, _ => 9
  | 6, 0 => 10  | 6, _ => 7
  | 7, 0 => 11  | 7, _ => 12
  | 8, 0 => 13  | 8, _ => 1
  | 9, 0 => 11  | 9, _ => 9
  | 10, 0 => 10 | 10, _ => 5
  | 11, 0 => 0  | 11, _ => 14
  | 12, 0 => 8  | 12, _ => 12
  | 13, 0 => 13 | 13, _ => 14
  | 14, 0 => 6  | 14, _ => 15
  | _, 0 => 2   | _, _ => 15

/-- Output function of `gRunprodDFAO`. -/
def gRunprodOutput (q : Fin 16) : ℕ :=
  match q.1 with
  | 0 | 1 | 2 | 12 => 1
  | 3 | 4 | 7 | 11 => 3
  | 6 | 9 | 13 | 14 => 5
  | _ => 7

/-- Sixteen-state msd-2 DFAO `G_RUNPROD` computing the running product mod `8` of `G_MOD8`. -/
def gRunprodDFAO : DFAO (Fin 2) (Fin 16) ℕ where
  step := gRunprodStep
  start := 0
  output := gRunprodOutput

/-- Unfolded constructor identity for `gRunprodDFAO`. -/
theorem gRunprodDFAO_def : gRunprodDFAO = ⟨gRunprodStep, 0, gRunprodOutput⟩ := rfl
/-- Initial state of `gRunprodDFAO`. -/
@[simp, grind =] theorem gRunprodDFAO_start : gRunprodDFAO.start = 0 := rfl
/-- Transition function of `gRunprodDFAO`. -/
@[simp, grind =] theorem gRunprodDFAO_step (q : Fin 16) (d : Fin 2) :
    gRunprodDFAO.step q d = gRunprodStep q d := rfl
/-- Output function of `gRunprodDFAO`. -/
@[simp, grind =] theorem gRunprodDFAO_output (q : Fin 16) :
    gRunprodDFAO.output q = gRunprodOutput q := rfl

end GRunprodTable

/-! ### 8. Thirty-two-state msd-2 automaton `nfac_in_s` for `{n | n! ∈ S₃}` -/

section NfacInSTable

/-- Transition function of `nfacInSDFAO` (Figure `nfac_in_s`). -/
def nfacInSStep (q : Fin 32) (d : Fin 2) : Fin 32 :=
  match q.1, d.1 with
  | 0, 0 => 0   | 0, _ => 1   | 1, 0 => 2   | 1, _ => 3
  | 2, 0 => 4   | 2, _ => 5   | 3, 0 => 6   | 3, _ => 7
  | 4, 0 => 4   | 4, _ => 8   | 5, 0 => 9   | 5, _ => 10
  | 6, 0 => 11  | 6, _ => 12  | 7, 0 => 13  | 7, _ => 3
  | 8, 0 => 14  | 8, _ => 15  | 9, 0 => 16  | 9, _ => 1
  | 10, 0 => 17 | 10, _ => 18 | 11, 0 => 11 | 11, _ => 19
  | 12, 0 => 17 | 12, _ => 20 | 13, 0 => 21 | 13, _ => 8
  | 14, 0 => 0  | 14, _ => 22 | 15, 0 => 23 | 15, _ => 20
  | 16, 0 => 16 | 16, _ => 22 | 17, 0 => 24 | 17, _ => 25
  | 18, 0 => 14 | 18, _ => 10 | 19, 0 => 23 | 19, _ => 18
  | 20, 0 => 9  | 20, _ => 15 | 21, 0 => 21 | 21, _ => 5
  | 22, 0 => 13 | 22, _ => 26 | 23, 0 => 27 | 23, _ => 28
  | 24, 0 => 24 | 24, _ => 28 | 25, 0 => 6  | 25, _ => 29
  | 26, 0 => 30 | 26, _ => 29 | 27, 0 => 27 | 27, _ => 25
  | 28, 0 => 30 | 28, _ => 7  | 29, 0 => 2  | 29, _ => 26
  | 30, 0 => 31 | 30, _ => 19 | _, 0 => 31  | _, _ => 12

/-- Output predicate of `nfacInSDFAO`: every state except `{9, 11, 19, 29}` accepts. -/
def nfacInSOutput (q : Fin 32) : Bool :=
  match q.1 with
  | 9 | 11 | 19 | 29 => false
  | _ => true

/-- Thirty-two-state msd-2 DFAO recognizing `{n | n! ∈ S₃}`. -/
def nfacInSDFAO : DFAO (Fin 2) (Fin 32) Bool where
  step := nfacInSStep
  start := 0
  output := nfacInSOutput

/-- Thirty-two-state msd-2 DFA obtained from `nfacInSDFAO`. -/
def nfacInSDFA : DFA (Fin 2) (Fin 32) := nfacInSDFAO.toDFA {true}

/-- Unfolded constructor identity for `nfacInSDFAO`. -/
theorem nfacInSDFAO_def : nfacInSDFAO = ⟨nfacInSStep, 0, nfacInSOutput⟩ := rfl
/-- Initial state of `nfacInSDFAO`. -/
@[simp, grind =] theorem nfacInSDFAO_start : nfacInSDFAO.start = 0 := rfl
/-- Transition function of `nfacInSDFAO`. -/
@[simp, grind =] theorem nfacInSDFAO_step (q : Fin 32) (d : Fin 2) :
    nfacInSDFAO.step q d = nfacInSStep q d := rfl
/-- Output function of `nfacInSDFAO`. -/
@[simp, grind =] theorem nfacInSDFAO_output (q : Fin 32) :
    nfacInSDFAO.output q = nfacInSOutput q := rfl
/-- Acceptance equivalence between `nfacInSDFA` and `nfacInSDFAO`. -/
theorem mem_accepts_nfacInSDFA (w : List (Fin 2)) :
    w ∈ nfacInSDFA.accepts ↔ nfacInSDFAO.output (nfacInSDFAO.eval w) = true :=
  (DFAO.mem_accepts_toDFA nfacInSDFAO).trans Set.mem_singleton_iff

end NfacInSTable

/-! ### 9. Thirty-five-state lsd-2 automaton `nfac_in_s_reverse` for `{n | n! ∉ S₃}` -/

section NfacInSReverseTable

/-- Transition function of `nfacInSReverseDFAO` (Figure `nfac_in_s_reverse`, lsd-first). -/
def nfacInSReverseStep (q : Fin 35) (d : Fin 2) : Fin 35 :=
  match q.1, d.1 with
  | 0, 0 => 1   | 0, _ => 2   | 1, 0 => 3   | 1, _ => 4
  | 2, 0 => 5   | 2, _ => 6   | 3, 0 => 3   | 3, _ => 7
  | 4, 0 => 8   | 4, _ => 9   | 5, 0 => 3   | 5, _ => 10
  | 6, 0 => 11  | 6, _ => 12  | 7, 0 => 11  | 7, _ => 13
  | 8, 0 => 14  | 8, _ => 15  | 9, 0 => 16  | 9, _ => 17
  | 10, 0 => 18 | 10, _ => 12 | 11, 0 => 19 | 11, _ => 20
  | 12, 0 => 21 | 12, _ => 6  | 13, 0 => 22 | 13, _ => 23
  | 14, 0 => 14 | 14, _ => 24 | 15, 0 => 22 | 15, _ => 6
  | 16, 0 => 25 | 16, _ => 7  | 17, 0 => 26 | 17, _ => 9
  | 18, 0 => 27 | 18, _ => 28 | 19, 0 => 19 | 19, _ => 28
  | 20, 0 => 16 | 20, _ => 29 | 21, 0 => 30 | 21, _ => 31
  | 22, 0 => 32 | 22, _ => 4  | 23, 0 => 18 | 23, _ => 13
  | 24, 0 => 21 | 24, _ => 23 | 25, 0 => 25 | 25, _ => 10
  | 26, 0 => 33 | 26, _ => 24 | 27, 0 => 27 | 27, _ => 20
  | 28, 0 => 5  | 28, _ => 17 | 29, 0 => 8  | 29, _ => 34
  | 30, 0 => 30 | 30, _ => 4  | 31, 0 => 26 | 31, _ => 34
  | 32, 0 => 32 | 32, _ => 31 | 33, 0 => 33 | 33, _ => 15
  | _, 0 => 5   | _, _ => 29

/-- Output predicate of `nfacInSReverseDFAO`: accepting states `{13, 15, 22, 32}`. -/
def nfacInSReverseOutput (q : Fin 35) : Bool :=
  match q.1 with
  | 13 | 15 | 22 | 32 => true
  | _ => false

/-- Thirty-five-state lsd-2 DFAO recognizing `{n | n! ∉ S₃}`. -/
def nfacInSReverseDFAO : DFAO (Fin 2) (Fin 35) Bool where
  step := nfacInSReverseStep
  start := 0
  output := nfacInSReverseOutput

/-- Thirty-five-state lsd-2 DFA obtained from `nfacInSReverseDFAO`. -/
def nfacInSReverseDFA : DFA (Fin 2) (Fin 35) := nfacInSReverseDFAO.toDFA {true}

/-- Unfolded constructor identity for `nfacInSReverseDFAO`. -/
theorem nfacInSReverseDFAO_def :
    nfacInSReverseDFAO = ⟨nfacInSReverseStep, 0, nfacInSReverseOutput⟩ := rfl
/-- Initial state of `nfacInSReverseDFAO`. -/
@[simp, grind =] theorem nfacInSReverseDFAO_start : nfacInSReverseDFAO.start = 0 := rfl
/-- Transition function of `nfacInSReverseDFAO`. -/
@[simp, grind =] theorem nfacInSReverseDFAO_step (q : Fin 35) (d : Fin 2) :
    nfacInSReverseDFAO.step q d = nfacInSReverseStep q d := rfl
/-- Output function of `nfacInSReverseDFAO`. -/
@[simp, grind =] theorem nfacInSReverseDFAO_output (q : Fin 35) :
    nfacInSReverseDFAO.output q = nfacInSReverseOutput q := rfl
/-- Acceptance equivalence between `nfacInSReverseDFA` and `nfacInSReverseDFAO`. -/
theorem mem_accepts_nfacInSReverseDFA (w : List (Fin 2)) :
    w ∈ nfacInSReverseDFA.accepts ↔
      nfacInSReverseDFAO.output (nfacInSReverseDFAO.eval w) = true :=
  (DFAO.mem_accepts_toDFA nfacInSReverseDFAO).trans Set.mem_singleton_iff

end NfacInSReverseTable

end Papers.arxiv_2303_15203
