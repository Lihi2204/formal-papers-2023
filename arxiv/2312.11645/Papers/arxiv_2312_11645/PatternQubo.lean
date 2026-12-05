module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Münch, Fritz Schinkel, Sebastian
   Zielinski, Stefan Walter, "Transformation-Dependent Performance-Enhancement of Digital
   Annealer for 3-SAT", arXiv:2312.11645, https://arxiv.org/abs/2312.11645. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11645.Chancellor
public import Papers.arxiv_2312_11645.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automated Pattern QUBOs and AlgorithmQUBO

This module formalizes Section 2.3 ("Automated Pattern QUBOs", Table 1 `tab:patterns`,
`main.tex:163–256`) of `arXiv:2312.11645`.

## Main definitions

* `Papers.arxiv_2312_11645.ClauseType`, `Papers.arxiv_2312_11645.canonicalizeClause`:
  reordering any 3-SAT clause into one of the four canonical clause types (`Type 0`–`Type 3`).
* `Papers.arxiv_2312_11645.IsValidPatternQubo`, `Papers.arxiv_2312_11645.PatternQuboSuite`:
  validity of a `4 × 4` upper-triangular pattern QUBO and a suite of four pattern QUBOs.
* `Papers.arxiv_2312_11645.patternFormulaQubo`,
  `Papers.arxiv_2312_11645.patternFormulaGroundEnergy`: superposition of pattern QUBOs over an
  `m`-clause, `n`-variable 3-SAT formula using `m` ancilla variables.
* `Papers.arxiv_2312_11645.algQuboType0`–`Papers.arxiv_2312_11645.algQuboType3`,
  `Papers.arxiv_2312_11645.algQuboSuite`, `Papers.arxiv_2312_11645.algorithmQubo`: the four
  explicit `AlgorithmQUBO` pattern matrices from Table 1 (`tab:patterns`).
* `Papers.arxiv_2312_11645.chanPatternSuite`: Chancellor's transformation packaged as a valid
  `PatternQuboSuite` for every `J ≥ 1` (`main.tex:174`).

## Main results

* `Papers.arxiv_2312_11645.canonicalizeClause_eval`: reordering preserves clause semantics.
* `Papers.arxiv_2312_11645.upperTriangular4_entry_count`: a `4 × 4` upper-triangular pattern
  QUBO has `10` free upper-triangular entries (`main.tex:174`).
* `Papers.arxiv_2312_11645.patternFormulaQubo_satisfiable_iff`,
  `Papers.arxiv_2312_11645.patternFormulaQubo_groundState_satisfies`: superposition of any
  valid `PatternQuboSuite` faithfully reduces 3-SAT to QUBO ground-state search.
* `Papers.arxiv_2312_11645.algQubo_valid`, `Papers.arxiv_2312_11645.algQubo_excited_gap`,
  `Papers.arxiv_2312_11645.algQubo_groundState_card`: all four `AlgorithmQUBO` matrices from
  Table 1 are valid with excited-state gap `+1` and `9` ground states per clause (explaining the
  elevated ground-state degeneracy observed in Section 4.1).
-/

public section

namespace Papers.arxiv_2312_11645

open Cslib.Logic.PL

/-! ### Four Canonical Clause Types (`main.tex:165–172`) -/

/-- The four canonical 3-SAT clause types obtained by moving all negated literals to the end
(`main.tex:167–170`):
* `type0`: `a ∨ b ∨ c`,
* `type1`: `a ∨ b ∨ ¬c`,
* `type2`: `a ∨ ¬b ∨ ¬c`,
* `type3`: `¬a ∨ ¬b ∨ ¬c`. -/
inductive ClauseType : Type
  | type0
  | type1
  | type2
  | type3
  deriving DecidableEq

/-- Literal polarities `(b₁, b₂, b₃)` corresponding to each canonical clause type. -/
def ClauseType.polarities : ClauseType → Bool × Bool × Bool
  | .type0 => (true, true, true)
  | .type1 => (true, true, false)
  | .type2 => (true, false, false)
  | .type3 => (false, false, false)

/-- Boolean evaluation of a canonical clause type on three variable assignments `(a, b, c)`. -/
def ClauseType.eval (t : ClauseType) (x : Fin 3 → Bool) : Bool :=
  match t with
  | .type0 => x 0 || x 1 || x 2
  | .type1 => x 0 || x 1 || !x 2
  | .type2 => x 0 || !x 1 || !x 2
  | .type3 => !x 0 || !x 1 || !x 2

/-- Reorder the three literals of a `ThreeClause n` so that positive literals come first and
negated literals come last, returning the resulting `ClauseType` and variable tuple. -/
def canonicalizeClause {n : ℕ} (cl : ThreeClause n) : ClauseType × (Fin 3 → Fin n) :=
  match cl.l₁.2, cl.l₂.2, cl.l₃.2 with
  | true, true, true => (.type0, ![cl.l₁.1, cl.l₂.1, cl.l₃.1])
  | true, true, false => (.type1, ![cl.l₁.1, cl.l₂.1, cl.l₃.1])
  | true, false, true => (.type1, ![cl.l₁.1, cl.l₃.1, cl.l₂.1])
  | false, true, true => (.type1, ![cl.l₂.1, cl.l₃.1, cl.l₁.1])
  | true, false, false => (.type2, ![cl.l₁.1, cl.l₂.1, cl.l₃.1])
  | false, true, false => (.type2, ![cl.l₂.1, cl.l₁.1, cl.l₃.1])
  | false, false, true => (.type2, ![cl.l₃.1, cl.l₁.1, cl.l₂.1])
  | false, false, false => (.type3, ![cl.l₁.1, cl.l₂.1, cl.l₃.1])

/-- Canonical reordering into one of the four clause types preserves clause evaluation exactly
(`main.tex:172`). -/
theorem canonicalizeClause_eval {n : ℕ} (cl : ThreeClause n) (σ : Fin n → Bool) :
    (canonicalizeClause cl).1.eval (σ ∘ (canonicalizeClause cl).2) = cl.toClause.eval σ := by
  rcases cl with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩⟩
  rw [ThreeClause.eval_toClause]
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [canonicalizeClause, ClauseType.eval, Function.comp_apply, Literal.eval_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    cases σ v₁ <;> cases σ v₂ <;> cases σ v₃ <;> decide

/-! ### Pattern QUBO Validity and Superposition (`main.tex:172–176, 255`) -/

/-- Append a single ancilla bit `k` to a 3-bit clause assignment `x : Fin 3 → Bool`. -/
def appendBit (x : Fin 3 → Bool) (k : Bool) : Fin 4 → Bool :=
  ![x 0, x 1, x 2, k]

/-- A `4 × 4` upper-triangular QUBO matrix has exactly `10` entries on or above the diagonal
(`main.tex:174`). -/
theorem upperTriangular4_entry_count :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≤ p.2).card = 10 := by
  decide

/-- A `4 × 4` matrix `P` is a valid Pattern QUBO for clause type `t` with ground energy `E₀`
(`main.tex:172–174`) if it is upper triangular, every satisfying 3-bit assignment has minimal
energy `E₀` achieved by at least one ancilla value `k`, and the non-satisfying assignment has
strictly higher energy `> E₀` for both ancilla values. -/
def IsValidPatternQubo (t : ClauseType) (P : Matrix (Fin 4) (Fin 4) ℝ) (E₀ : ℝ) : Prop :=
  IsUpperTriangular P ∧
    (∀ x : Fin 3 → Bool, t.eval x = true →
      (∀ k : Bool, E₀ ≤ quboEnergy P (appendBit x k)) ∧
        ∃ k : Bool, quboEnergy P (appendBit x k) = E₀) ∧
    (∀ x : Fin 3 → Bool, t.eval x = false →
      ∀ k : Bool, E₀ < quboEnergy P (appendBit x k))

/-- Every valid Pattern QUBO has energy at least its ground energy `E₀`. -/
theorem IsValidPatternQubo.ge_groundEnergy {t : ClauseType} {P : Matrix (Fin 4) (Fin 4) ℝ}
    {E₀ : ℝ} (hP : IsValidPatternQubo t P E₀) (x : Fin 3 → Bool) (k : Bool) :
    E₀ ≤ quboEnergy P (appendBit x k) := by
  cases h : t.eval x
  · exact (hP.2.2 x h k).le
  · exact (hP.2.1 x h).1 k

/-- Achieving ground energy `E₀` in a valid Pattern QUBO guarantees clause satisfaction. -/
theorem IsValidPatternQubo.eval_eq_true_of_eq {t : ClauseType} {P : Matrix (Fin 4) (Fin 4) ℝ}
    {E₀ : ℝ} (hP : IsValidPatternQubo t P E₀) {x : Fin 3 → Bool} {k : Bool}
    (heq : quboEnergy P (appendBit x k) = E₀) : t.eval x = true := by
  cases h : t.eval x
  · exfalso
    linarith [hP.2.2 x h k]
  · rfl

/-- A suite of four valid `4 × 4` Pattern QUBOs, one for each canonical clause type
(`main.tex:172`). -/
@[ext]
structure PatternQuboSuite where
  /-- The `4 × 4` upper-triangular QUBO matrix for each clause type. -/
  matrix : ClauseType → Matrix (Fin 4) (Fin 4) ℝ
  /-- Ground-state energy of each pattern QUBO. -/
  groundEnergy : ClauseType → ℝ
  /-- Proof that each of the four pattern QUBOs is valid for its clause type. -/
  valid : ∀ t : ClauseType, IsValidPatternQubo t (matrix t) (groundEnergy t)

/-- Index map embedding canonicalized clause `k` and its dedicated ancilla `n + k` into
`Fin (n + m)` (`main.tex:172, 255`). -/
def patternClauseIdx {n : ℕ} (φ : ThreeFormula n) (k : Fin φ.length) :
    Fin 4 → Fin (n + φ.length) :=
  let vars := (canonicalizeClause φ[k]).2
  ![Fin.castAdd φ.length (vars 0),
    Fin.castAdd φ.length (vars 1),
    Fin.castAdd φ.length (vars 2),
    Fin.natAdd n k]

/-- Superposition of pattern QUBOs across all `m` clauses of `φ`, producing an `(n + m) × (n + m)`
upper-triangular QUBO matrix (`main.tex:172, 255`). -/
def patternFormulaQubo {n : ℕ} (suite : PatternQuboSuite) (φ : ThreeFormula n) :
    Matrix (Fin (n + φ.length)) (Fin (n + φ.length)) ℝ :=
  ∑ k : Fin φ.length,
    embedUpperTriangular (patternClauseIdx φ k) (suite.matrix (canonicalizeClause φ[k]).1)

/-- Sum of per-clause ground energies for `patternFormulaQubo suite φ`. -/
def patternFormulaGroundEnergy {n : ℕ} (suite : PatternQuboSuite) (φ : ThreeFormula n) : ℝ :=
  ∑ k : Fin φ.length, suite.groundEnergy (canonicalizeClause φ[k]).1

/-- `patternFormulaQubo` is upper triangular. -/
theorem isUpperTriangular_patternFormulaQubo {n : ℕ} (suite : PatternQuboSuite)
    (φ : ThreeFormula n) : IsUpperTriangular (patternFormulaQubo suite φ) :=
  isUpperTriangular_finset_sum _ _ fun _ _ ↦ isUpperTriangular_embedUpperTriangular _ _

/-- Superposition energy decomposes as the sum of clause pattern energies. -/
theorem quboEnergy_patternFormulaQubo {n : ℕ} (suite : PatternQuboSuite) (φ : ThreeFormula n)
    (z : Fin (n + φ.length) → Bool) :
    quboEnergy (patternFormulaQubo suite φ) z =
      ∑ k : Fin φ.length,
        quboEnergy (suite.matrix (canonicalizeClause φ[k]).1)
          (appendBit (restrictVar z ∘ (canonicalizeClause φ[k]).2) (restrictAux z k)) := by
  rw [patternFormulaQubo, quboEnergy_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quboEnergy_embedUpperTriangular]
  congr 1
  funext i
  fin_cases i <;> simp [patternClauseIdx, appendBit, restrictVar_apply, restrictAux_apply]

/-- Pointwise lower bound: every configuration has energy at least
`patternFormulaGroundEnergy suite φ`. -/
theorem patternFormulaQubo_ge_groundEnergy {n : ℕ} (suite : PatternQuboSuite)
    (φ : ThreeFormula n) (z : Fin (n + φ.length) → Bool) :
    patternFormulaGroundEnergy suite φ ≤ quboEnergy (patternFormulaQubo suite φ) z := by
  rw [patternFormulaGroundEnergy, quboEnergy_patternFormulaQubo]
  exact Finset.sum_le_sum fun k _ ↦
    (suite.valid (canonicalizeClause φ[k]).1).ge_groundEnergy _ _

/-- Any configuration attaining `patternFormulaGroundEnergy suite φ` satisfies every clause
of `φ`. -/
theorem patternFormulaQubo_eq_groundEnergy_implies_sat {n : ℕ} (suite : PatternQuboSuite)
    (φ : ThreeFormula n) {z : Fin (n + φ.length) → Bool}
    (heq : quboEnergy (patternFormulaQubo suite φ) z = patternFormulaGroundEnergy suite φ) :
    φ.toCNF.eval (restrictVar z) = true := by
  rw [ThreeFormula.eval_toCNF_eq_true_iff]
  intro cl hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
  let k : Fin φ.length := ⟨i, hi⟩
  have hterm_eq :
      quboEnergy (suite.matrix (canonicalizeClause φ[k]).1)
        (appendBit (restrictVar z ∘ (canonicalizeClause φ[k]).2) (restrictAux z k)) =
      suite.groundEnergy (canonicalizeClause φ[k]).1 := by
    by_contra hne
    have hge : ∀ j : Fin φ.length,
        suite.groundEnergy (canonicalizeClause φ[j]).1 ≤
          quboEnergy (suite.matrix (canonicalizeClause φ[j]).1)
            (appendBit (restrictVar z ∘ (canonicalizeClause φ[j]).2) (restrictAux z j)) :=
      fun j ↦ (suite.valid (canonicalizeClause φ[j]).1).ge_groundEnergy _ _
    have hlt := lt_of_le_of_ne (hge k) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨k, Finset.mem_univ k, hlt⟩
    rw [← quboEnergy_patternFormulaQubo, ← patternFormulaGroundEnergy] at hsum_lt
    linarith
  have hcanon := (suite.valid (canonicalizeClause φ[k]).1).eval_eq_true_of_eq hterm_eq
  rw [canonicalizeClause_eval] at hcanon
  exact hcanon

/-- Every satisfying assignment `σ` of `φ` extends to an ancilla vector `a` attaining
`patternFormulaGroundEnergy suite φ`. -/
theorem exists_ancilla_patternFormulaQubo_eq {n : ℕ} (suite : PatternQuboSuite)
    (φ : ThreeFormula n) {σ : Fin n → Bool} (hσ : φ.toCNF.eval σ = true) :
    ∃ a : Fin φ.length → Bool,
      quboEnergy (patternFormulaQubo suite φ) (combineVar σ a) =
        patternFormulaGroundEnergy suite φ := by
  have hex : ∀ k : Fin φ.length, ∃ b : Bool,
      quboEnergy (suite.matrix (canonicalizeClause φ[k]).1)
        (appendBit (σ ∘ (canonicalizeClause φ[k]).2) b) =
      suite.groundEnergy (canonicalizeClause φ[k]).1 := by
    intro k
    have hk : (φ[k]).toClause.eval σ = true :=
      (ThreeFormula.eval_toCNF_eq_true_iff φ σ).mp hσ φ[k] (List.getElem_mem k.isLt)
    rw [← canonicalizeClause_eval] at hk
    exact ((suite.valid (canonicalizeClause φ[k]).1).2.1 _ hk).2
  choose a ha using hex
  refine ⟨a, ?_⟩
  rw [quboEnergy_patternFormulaQubo, patternFormulaGroundEnergy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using ha k

/-- **Pattern QUBO Superposition Theorem (`main.tex:172`)**: For any valid `PatternQuboSuite`,
a 3-SAT formula `φ` is satisfiable iff `patternFormulaQubo suite φ` attains
`patternFormulaGroundEnergy suite φ`. -/
theorem patternFormulaQubo_satisfiable_iff {n : ℕ} (suite : PatternQuboSuite)
    (φ : ThreeFormula n) :
    φ.toCNF.Satisfiable ↔
      ∃ z : Fin (n + φ.length) → Bool,
        quboEnergy (patternFormulaQubo suite φ) z = patternFormulaGroundEnergy suite φ := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, ha⟩ := exists_ancilla_patternFormulaQubo_eq suite φ hσ
    exact ⟨combineVar σ a, ha⟩
  · rintro ⟨z, hz⟩
    exact ⟨restrictVar z, patternFormulaQubo_eq_groundEnergy_implies_sat suite φ hz⟩

/-- Every QUBO ground state of `patternFormulaQubo suite φ` restricts to a satisfying assignment
of `φ` whenever `φ` is satisfiable. -/
theorem patternFormulaQubo_groundState_satisfies {n : ℕ} (suite : PatternQuboSuite)
    (φ : ThreeFormula n) (hsat : φ.toCNF.Satisfiable) {z : Fin (n + φ.length) → Bool}
    (hgs : IsQuboGroundState (patternFormulaQubo suite φ) z) :
    φ.toCNF.eval (restrictVar z) = true := by
  obtain ⟨z₀, hz₀⟩ := (patternFormulaQubo_satisfiable_iff suite φ).mp hsat
  have hle : quboEnergy (patternFormulaQubo suite φ) z ≤ patternFormulaGroundEnergy suite φ := by
    linarith [isQuboGroundState_iff.mp hgs z₀]
  have hge := patternFormulaQubo_ge_groundEnergy suite φ z
  exact patternFormulaQubo_eq_groundEnergy_implies_sat suite φ (le_antisymm hle hge)

/-! ### Explicit `AlgorithmQUBO` Pattern Matrices (Table 1, `tab:patterns`, `main.tex:178–253`) -/

/-- Type 0 (`a ∨ b ∨ c`) Pattern QUBO from Table 1 (`main.tex:180–193`). -/
def algQuboType0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 0 ∧ j = 3 then -1
    else if i = 1 ∧ j = 3 then -1
    else if i = 2 ∧ j = 2 then -1
    else if i = 2 ∧ j = 3 then 1
    else 0

/-- Type 1 (`a ∨ b ∨ ¬c`) Pattern QUBO from Table 1 (`main.tex:198–211`). -/
def algQuboType1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 then -1
    else if i = 1 ∧ j = 2 then -1
    else if i = 1 ∧ j = 3 then 1
    else if i = 2 ∧ j = 2 then 1
    else if i = 2 ∧ j = 3 then -1
    else if i = 3 ∧ j = 3 then 1
    else 0

/-- Type 2 (`a ∨ ¬b ∨ ¬c`) Pattern QUBO from Table 1 (`main.tex:217–230`). -/
def algQuboType2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1
    else if i = 0 ∧ j = 3 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 3 then -1
    else if i = 2 ∧ j = 3 then 1
    else 0

/-- Type 3 (`¬a ∨ ¬b ∨ ¬c`) Pattern QUBO from Table 1 (`main.tex:235–248`). -/
def algQuboType3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 then 1
    else if i = 1 ∧ j = 2 then 1
    else if i = 1 ∧ j = 3 then -1
    else if i = 2 ∧ j = 3 then -1
    else if i = 3 ∧ j = 3 then 1
    else 0

/-- Lookup table for the four `AlgorithmQUBO` pattern matrices (Table 1). -/
def algQuboMatrix : ClauseType → Matrix (Fin 4) (Fin 4) ℝ
  | .type0 => algQuboType0
  | .type1 => algQuboType1
  | .type2 => algQuboType2
  | .type3 => algQuboType3

/-- Ground-state energies `(-1, 0, 0, 0)` of the four `AlgorithmQUBO` pattern matrices. -/
def algQuboGroundEnergy : ClauseType → ℝ
  | .type0 => -1
  | .type1 => 0
  | .type2 => 0
  | .type3 => 0

private theorem quboEnergy_algQuboType0 (a b c k : Bool) :
    quboEnergy algQuboType0 ![a, b, c, k] =
      bitVal a * bitVal b - bitVal c + bitVal k * (-bitVal a - bitVal b + bitVal c) := by
  rw [quboEnergy_fin4]
  simp only [algQuboType0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  ring

private theorem quboEnergy_algQuboType1 (a b c k : Bool) :
    quboEnergy algQuboType1 ![a, b, c, k] =
      -bitVal b * bitVal c + bitVal c + bitVal k * (-bitVal a + bitVal b - bitVal c + 1) := by
  rw [quboEnergy_fin4]
  simp only [algQuboType1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  ring

private theorem quboEnergy_algQuboType2 (a b c k : Bool) :
    quboEnergy algQuboType2 ![a, b, c, k] =
      -bitVal a * bitVal b + bitVal b + bitVal k * (bitVal a - bitVal b + bitVal c) := by
  rw [quboEnergy_fin4]
  simp only [algQuboType2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  ring

private theorem quboEnergy_algQuboType3 (a b c k : Bool) :
    quboEnergy algQuboType3 ![a, b, c, k] =
      bitVal b * bitVal c + bitVal k * (bitVal a - bitVal b - bitVal c + 1) := by
  rw [quboEnergy_fin4]
  simp only [algQuboType3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  ring

private theorem isUpperTriangular_algQuboMatrix (t : ClauseType) :
    IsUpperTriangular (algQuboMatrix t) := by
  rw [isUpperTriangular_iff]
  intro i j hij
  cases t <;> fin_cases i <;> fin_cases j <;>
    simp_all [algQuboMatrix, algQuboType0, algQuboType1, algQuboType2, algQuboType3]

/-- **AlgorithmQUBO Table 1 Validity Theorem (`tab:patterns`, `main.tex:178–253`)**: All four
pattern matrices of `AlgorithmQUBO` are valid Pattern QUBOs with ground-state energies
`(-1, 0, 0, 0)`. -/
theorem algQubo_valid (t : ClauseType) :
    IsValidPatternQubo t (algQuboMatrix t) (algQuboGroundEnergy t) := by
  refine ⟨isUpperTriangular_algQuboMatrix t, ?_, ?_⟩
  · intro x hx
    cases t
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType0]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType1]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType2]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType3]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
  · intro x hx k
    cases t
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType0]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType1]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType2]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
    · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType3]
      simp only [ClauseType.eval] at hx
      cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all

/-- Exact excited-state gap `+1` of every `AlgorithmQUBO` pattern matrix on the unique
non-satisfying assignment (for both ancilla values `k ∈ {false, true}`). -/
theorem algQubo_excited_gap (t : ClauseType) (x : Fin 3 → Bool) (hx : t.eval x = false)
    (k : Bool) :
    quboEnergy (algQuboMatrix t) (appendBit x k) = algQuboGroundEnergy t + 1 := by
  cases t
  · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType0]
    simp only [ClauseType.eval] at hx
    cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
  · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType1]
    simp only [ClauseType.eval] at hx
    cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
  · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType2]
    simp only [ClauseType.eval] at hx
    cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all
  · simp only [algQuboMatrix, algQuboGroundEnergy, appendBit, quboEnergy_algQuboType3]
    simp only [ClauseType.eval] at hx
    cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all

/-- The `AlgorithmQUBO` suite from Table 1 (`tab:patterns`). -/
def algQuboSuite : PatternQuboSuite where
  matrix := algQuboMatrix
  groundEnergy := algQuboGroundEnergy
  valid := algQubo_valid

/-- Full `(n + m) × (n + m)` QUBO matrix of `AlgorithmQUBO` for a 3-SAT formula `φ`. -/
def algorithmQubo {n : ℕ} (φ : ThreeFormula n) :
    Matrix (Fin (n + φ.length)) (Fin (n + φ.length)) ℝ :=
  patternFormulaQubo algQuboSuite φ

/-- **Ground-State Degeneracy of `AlgorithmQUBO` (Section 4.1)**: Each of the four `4 × 4`
`AlgorithmQUBO` pattern matrices has exactly `9` ground states out of `16` configurations
(2 of the 7 satisfying assignments admit both ancilla values `K = 0` and `K = 1`). -/
theorem algQubo_groundState_card (t : ClauseType) :
    Nat.card {x : Fin 4 → Bool // quboEnergy (algQuboMatrix t) x = algQuboGroundEnergy t} = 9 := by
  let p : ClauseType → Bool → Bool → Bool → Bool → Bool
    | .type0, a, b, c, k =>
      decide ((a.toNat * b.toNat : ℤ) - c.toNat +
        k.toNat * (-a.toNat - b.toNat + c.toNat) = -1)
    | .type1, a, b, c, k =>
      decide (-(b.toNat * c.toNat : ℤ) + c.toNat +
        k.toNat * (-a.toNat + b.toNat - c.toNat + 1) = 0)
    | .type2, a, b, c, k =>
      decide (-(a.toNat * b.toNat : ℤ) + b.toNat +
        k.toNat * (a.toNat - b.toNat + c.toNat) = 0)
    | .type3, a, b, c, k =>
      decide ((b.toNat * c.toNat : ℤ) +
        k.toNat * (a.toNat - b.toNat - c.toNat + 1) = 0)
  have hiff : ∀ x : Fin 4 → Bool,
      quboEnergy (algQuboMatrix t) x = algQuboGroundEnergy t ↔
        p t (x 0) (x 1) (x 2) (x 3) = true := by
    intro x
    have hx : x = ![x 0, x 1, x 2, x 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    cases t
    · rw [algQuboMatrix, algQuboGroundEnergy, quboEnergy_algQuboType0]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
        (simp only [bitVal_false, bitVal_true, p]; norm_num)
    · rw [algQuboMatrix, algQuboGroundEnergy, quboEnergy_algQuboType1]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
        (simp only [bitVal_false, bitVal_true, p]; norm_num)
    · rw [algQuboMatrix, algQuboGroundEnergy, quboEnergy_algQuboType2]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
        (simp only [bitVal_false, bitVal_true, p]; norm_num)
    · rw [algQuboMatrix, algQuboGroundEnergy, quboEnergy_algQuboType3]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
        (simp only [bitVal_false, bitVal_true, p]; norm_num)
  have heq :
      {x : Fin 4 → Bool // quboEnergy (algQuboMatrix t) x = algQuboGroundEnergy t} ≃
        {x : Fin 4 → Bool // p t (x 0) (x 1) (x 2) (x 3) = true} :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases t <;> decide

/-! ### Chancellor Transformation as a Pattern QUBO Suite (`main.tex:174`) -/

/-- For every `J ≥ 1`, Chancellor's `4 × 4` clause matrices form a valid `PatternQuboSuite`
("Note that the Chancellor transformation can also be created automatically using this approach",
`main.tex:174`). -/
def chanPatternSuite (J : ℝ) (hJ : 1 ≤ J) : PatternQuboSuite where
  matrix t := chanClauseQubo J t.polarities.1 t.polarities.2.1 t.polarities.2.2
  groundEnergy t :=
    -3 * J - 8 - chanClauseOffset J t.polarities.1 t.polarities.2.1 t.polarities.2.2
  valid t := by
    refine ⟨isUpperTriangular_chanClauseQubo _ _ _ _, ?_, ?_⟩
    · intro x hx
      let b₁ := t.polarities.1
      let b₂ := t.polarities.2.1
      let b₃ := t.polarities.2.2
      let cl : ThreeClause 3 := ⟨(0, b₁), (1, b₂), (2, b₃)⟩
      have hcl : cl.toClause.eval x = true := by
        cases t <;> simpa [cl, b₁, b₂, b₃, ClauseType.polarities, ThreeClause.eval_toClause,
          ClauseType.eval] using hx
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hge := chanClauseIsing_ge hJ cl x k
        simp only [cl, hcl, ↓reduceIte, add_zero] at hge
        have hrel := chanClauseIsing_eq_quboEnergy_add_offset J b₁ b₂ b₃ (appendBit x k)
        simp only [appendBit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrel
        dsimp only [b₁, b₂, b₃, appendBit] at hge hrel ⊢
        linarith
      · obtain ⟨k, hk⟩ := exists_ancilla_chanClauseIsing_eq hJ cl x
        simp only [cl, hcl, ↓reduceIte, add_zero] at hk
        refine ⟨k, ?_⟩
        have hrel := chanClauseIsing_eq_quboEnergy_add_offset J b₁ b₂ b₃ (appendBit x k)
        simp only [appendBit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrel
        dsimp only [b₁, b₂, b₃, appendBit] at hk hrel ⊢
        linarith
    · intro x hx k
      let b₁ := t.polarities.1
      let b₂ := t.polarities.2.1
      let b₃ := t.polarities.2.2
      let cl : ThreeClause 3 := ⟨(0, b₁), (1, b₂), (2, b₃)⟩
      have hcl : cl.toClause.eval x = false := by
        cases t <;> simpa [cl, b₁, b₂, b₃, ClauseType.polarities, ThreeClause.eval_toClause,
          ClauseType.eval] using hx
      have hge := chanClauseIsing_ge hJ cl x k
      simp only [cl, hcl, Bool.false_eq_true, ↓reduceIte] at hge
      have hrel := chanClauseIsing_eq_quboEnergy_add_offset J b₁ b₂ b₃ (appendBit x k)
      simp only [appendBit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrel
      dsimp only [b₁, b₂, b₃, appendBit] at hge hrel ⊢
      linarith

/-- Joint non-vacuity witness for `AlgorithmQUBO` on the paper's 5-variable, 4-clause example
formula `Φ₀` (Eq. (1)). -/
theorem algQubo_examplePhi0_nonvacuity :
    ∃ z : Fin (5 + examplePhi0.length) → Bool,
      IsQuboGroundState (algorithmQubo examplePhi0) z ∧
      examplePhi0.toCNF.eval (restrictVar z) = true := by
  obtain ⟨z, hz⟩ :=
    (patternFormulaQubo_satisfiable_iff algQuboSuite examplePhi0).mp examplePhi0_satisfiable
  have hgs : IsQuboGroundState (algorithmQubo examplePhi0) z := by
    rw [isQuboGroundState_iff]
    intro y
    rw [algorithmQubo, hz]
    exact patternFormulaQubo_ge_groundEnergy algQuboSuite examplePhi0 y
  exact ⟨z, hgs,
    patternFormulaQubo_groundState_satisfies algQuboSuite examplePhi0 examplePhi0_satisfiable hgs⟩

end Papers.arxiv_2312_11645
