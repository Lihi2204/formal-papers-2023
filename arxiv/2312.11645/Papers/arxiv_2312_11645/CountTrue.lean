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

public import Papers.arxiv_2312_11645.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CountTrue: Novel 3-SAT HOBO Transformation and Shared-Ancilla Quadratization

This module formalizes Section 2.4 ("CountTrue: A 3-SAT Transformation with HOBO to QUBO
Reduction", Eq. (7) `eqn:hobo1`, `main.tex:259–280`) of `arXiv:2312.11645`, together with the
auxiliary-variable reuse bounds and exact ground-state degeneracy preservation explaining the
performance of `CountTrue` in Sections 3.1 and 4.1.

## Main definitions

* `Papers.arxiv_2312_11645.countTrueLitTerm`, `Papers.arxiv_2312_11645.countTrueClauseEnergy`,
  `Papers.arxiv_2312_11645.countTrueHobo`: the cubic HOBO polynomial `H_CT(x)` from Eq. (7).
* `Papers.arxiv_2312_11645.rosenbergPenalty`, `Papers.arxiv_2312_11645.rosenbergQuboMatrix`:
  the Rosenberg quadratization penalty `u v - 2 u y - 2 v y + 3 y` (`main.tex:278`).
* `Papers.arxiv_2312_11645.countTrueAuxPairs`, `Papers.arxiv_2312_11645.countTrueQubo`,
  `Papers.arxiv_2312_11645.countTrueOffset`: constructive HOBO-to-QUBO reduction of `H_CT`
  reusing one shared auxiliary variable per distinct cubic variable pair across all clauses.

## Main results

* `Papers.arxiv_2312_11645.countTrueHobo_eq_six_mul_countUnsat`,
  `Papers.arxiv_2312_11645.countTrueHobo_nonneg`,
  `Papers.arxiv_2312_11645.countTrueHobo_eq_zero_iff`: `H_CT(x) = 6 · countUnsat(φ, x) ≥ 0`
  and `H_CT(x) = 0 ↔ φ.toCNF.eval x = true`.
* `Papers.arxiv_2312_11645.rosenbergPenalty_nonneg`,
  `Papers.arxiv_2312_11645.rosenbergPenalty_eq_zero_iff`,
  `Papers.arxiv_2312_11645.rosenberg_cubic_reduction_le`: exact properties of the Rosenberg
  quadratization penalty.
* `Papers.arxiv_2312_11645.countTrueAuxPairs_length_le_clauses`,
  `Papers.arxiv_2312_11645.countTrueAuxPairs_length_le_choose_two`,
  `Papers.arxiv_2312_11645.countTrue_examplePhi0_auxCount_and_nonvacuity`: `CountTrue` uses at
  most `min(m, n.choose 2)` auxiliary variables (strictly fewer than `m` whenever `m > n.choose 2`,
  such as the paper's `n = 5, m = 20` exact diagonalization instances, and only `2 < 4` on `Φ₀`).
* `Papers.arxiv_2312_11645.countTrueQubo_ge_hobo`,
  `Papers.arxiv_2312_11645.countTrueQubo_satisfiable_iff`,
  `Papers.arxiv_2312_11645.countTrueQubo_groundState_card`: exact QUBO reduction correctness
  and exact ground-state degeneracy preservation (equal to the 3-SAT model count).
-/

public section

namespace Papers.arxiv_2312_11645

open Cslib.Logic.PL

/-! ### CountTrue HOBO Polynomial `H_CT` (Eq. (7), `main.tex:267–274`) -/

/-- Literal truth contribution `(1 - χₓ) / 2 + χₓ x` inside Eq. (7) (`main.tex:268–274`),
where `χₓ = 1` for a positive literal and `χₓ = -1` for a negated literal. -/
noncomputable def countTrueLitTerm {n : ℕ} (l : Literal (Fin n)) (σ : Fin n → Bool) : ℝ :=
  (1 - spinVal l.2) / 2 + spinVal l.2 * bitVal (σ l.1)

/-- `countTrueLitTerm l σ` equals `1` when literal `l` is satisfied and `0` otherwise. -/
theorem countTrueLitTerm_eq_bitVal_eval {n : ℕ} (l : Literal (Fin n)) (σ : Fin n → Bool) :
    countTrueLitTerm l σ = bitVal (Literal.eval σ l) := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [countTrueLitTerm, h]

/-- Sum of the three literal truth indicators in clause `cl`. -/
noncomputable def countTrueClauseSum {n : ℕ} (cl : ThreeClause n) (σ : Fin n → Bool) : ℝ :=
  countTrueLitTerm cl.l₁ σ + countTrueLitTerm cl.l₂ σ + countTrueLitTerm cl.l₃ σ

/-- Single-clause CountTrue HOBO term
`-(S_c - 1)(S_c - 2)(S_c - 3)` from Eq. (7) (`eqn:hobo1`, `main.tex:268–270`). -/
noncomputable def countTrueClauseEnergy {n : ℕ} (cl : ThreeClause n) (σ : Fin n → Bool) : ℝ :=
  -((countTrueClauseSum cl σ - 1) * (countTrueClauseSum cl σ - 2) *
    (countTrueClauseSum cl σ - 3))

/-- Full CountTrue HOBO polynomial `H_CT(x)` from Eq. (7) (`eqn:hobo1`, `main.tex:267–271`). -/
noncomputable def countTrueHobo {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) : ℝ :=
  ∑ k : Fin φ.length, countTrueClauseEnergy φ[k] σ

/-- Exact multilinear factorization of the CountTrue clause polynomial:
`-(u₁ + u₂ + u₃ - 1)(u₁ + u₂ + u₃ - 2)(u₁ + u₂ + u₃ - 3) = 6 (1 - u₁)(1 - u₂)(1 - u₃)`
for binary literal values `u₁, u₂, u₃ ∈ {0, 1}`. -/
theorem countTrueClauseEnergy_eq_factor {n : ℕ} (cl : ThreeClause n) (σ : Fin n → Bool) :
    countTrueClauseEnergy cl σ =
      6 * (1 - countTrueLitTerm cl.l₁ σ) * (1 - countTrueLitTerm cl.l₂ σ) *
        (1 - countTrueLitTerm cl.l₃ σ) := by
  simp only [countTrueClauseEnergy, countTrueClauseSum, countTrueLitTerm_eq_bitVal_eval]
  cases Literal.eval σ cl.l₁ <;> cases Literal.eval σ cl.l₂ <;> cases Literal.eval σ cl.l₃ <;>
    norm_num

/-- Each clause contributes `0` to `H_CT` when satisfied and `6` when unsatisfied
(`main.tex:262–264`). -/
theorem countTrueClauseEnergy_eq_ite {n : ℕ} (cl : ThreeClause n) (σ : Fin n → Bool) :
    countTrueClauseEnergy cl σ = if cl.toClause.eval σ then 0 else 6 := by
  rw [countTrueClauseEnergy_eq_factor, countTrueLitTerm_eq_bitVal_eval,
    countTrueLitTerm_eq_bitVal_eval, countTrueLitTerm_eq_bitVal_eval, ThreeClause.eval_toClause]
  cases Literal.eval σ cl.l₁ <;> cases Literal.eval σ cl.l₂ <;> cases Literal.eval σ cl.l₃ <;>
    norm_num

/-- **CountTrue HOBO Exactness Theorem (Eq. (7))**: `H_CT(x) = 6 · countUnsat(φ, x)`. -/
theorem countTrueHobo_eq_six_mul_countUnsat {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    countTrueHobo φ σ = 6 * (φ.toCNF.countUnsat σ : ℝ) := by
  rw [countTrueHobo, ThreeFormula.countUnsat_toCNF_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [countTrueClauseEnergy_eq_ite]
  split_ifs <;> ring

/-- `H_CT(x) ≥ 0` for every binary assignment `x` (`main.tex:263`). -/
theorem countTrueHobo_nonneg {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    0 ≤ countTrueHobo φ σ := by
  rw [countTrueHobo_eq_six_mul_countUnsat]
  positivity

/-- A binary assignment has `H_CT(x) = 0` if and only if it satisfies `φ` (`main.tex:263–264`). -/
theorem countTrueHobo_eq_zero_iff {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    countTrueHobo φ σ = 0 ↔ φ.toCNF.eval σ = true := by
  rw [countTrueHobo_eq_six_mul_countUnsat, ← CNF.countUnsat_eq_zero_iff]
  constructor
  · intro h
    have h0 : (φ.toCNF.countUnsat σ : ℝ) = 0 := by linarith
    exact_mod_cast h0
  · intro h
    simp [h]

/-- A binary assignment has `H_CT(x) > 0` if and only if it fails to satisfy `φ`
(`main.tex:263–264`). -/
theorem countTrueHobo_pos_iff {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    0 < countTrueHobo φ σ ↔ φ.toCNF.eval σ = false := by
  constructor
  · intro hpos
    cases h : φ.toCNF.eval σ
    · rfl
    · exfalso
      linarith [(countTrueHobo_eq_zero_iff φ σ).mpr h]
  · intro hfalse
    have hne : countTrueHobo φ σ ≠ 0 := by
      intro h0
      have htrue := (countTrueHobo_eq_zero_iff φ σ).mp h0
      simp [hfalse] at htrue
    exact lt_of_le_of_ne (countTrueHobo_nonneg φ σ) (Ne.symm hne)

/-! ### Rosenberg Quadratization Penalty (`main.tex:275–278`) -/

/-- Rosenberg penalty polynomial `P(u, v, y) = u v - 2 u y - 2 v y + 3 y` enforcing
`y = u ∧ v` on binary variables (`main.tex:278`). -/
def rosenbergPenalty (u v y : Bool) : ℝ :=
  bitVal u * bitVal v - 2 * bitVal u * bitVal y - 2 * bitVal v * bitVal y + 3 * bitVal y

/-- `rosenbergPenalty u v y ≥ 0` for all `u, v, y ∈ {0, 1}`. -/
theorem rosenbergPenalty_nonneg (u v y : Bool) : 0 ≤ rosenbergPenalty u v y := by
  cases u <;> cases v <;> cases y <;> simp [rosenbergPenalty] <;> norm_num

/-- `rosenbergPenalty u v y = 0` iff `y = (u && v)` (`main.tex:276–278`). -/
theorem rosenbergPenalty_eq_zero_iff (u v y : Bool) :
    rosenbergPenalty u v y = 0 ↔ y = (u && v) := by
  cases u <;> cases v <;> cases y <;> simp [rosenbergPenalty] <;> norm_num

/-- Any inconsistent auxiliary bit `y ≠ (u && v)` incurs penalty at least `1`. -/
theorem rosenbergPenalty_ge_one_of_ne {u v y : Bool} (hne : y ≠ (u && v)) :
    1 ≤ rosenbergPenalty u v y := by
  cases u <;> cases v <;> cases y <;> simp_all [rosenbergPenalty] <;> norm_num

/-- Exact single-term cubic-to-quadratic reduction: replacing `x₂ x₃` by `y` in `c x₁ x₂ x₃`
and adding `M · P(x₂, x₃, y)` with `|c| ≤ M` lower-bounds the quadratic energy by `c x₁ x₂ x₃`. -/
theorem rosenberg_cubic_reduction_le {c M : ℝ} (hM : |c| ≤ M) (x₁ x₂ x₃ y : Bool) :
    c * bitVal x₁ * bitVal x₂ * bitVal x₃ ≤
      c * bitVal x₁ * bitVal y + M * rosenbergPenalty x₂ x₃ y := by
  have hc1 : -M ≤ c := (abs_le.mp hM).1
  have hc2 : c ≤ M := (abs_le.mp hM).2
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
    simp only [rosenbergPenalty, bitVal_false, bitVal_true] <;> linarith

/-- When `|c| < M`, equality in the Rosenberg reduction holds iff `y = (x₂ && x₃)`. -/
theorem rosenberg_cubic_reduction_eq_iff {c M : ℝ} (hM : |c| < M) (x₁ x₂ x₃ y : Bool) :
    c * bitVal x₁ * bitVal y + M * rosenbergPenalty x₂ x₃ y =
        c * bitVal x₁ * bitVal x₂ * bitVal x₃ ↔
      y = (x₂ && x₃) := by
  have hc1 : -M < c := (abs_lt.mp hM).1
  have hc2 : c < M := (abs_lt.mp hM).2
  constructor
  · intro h
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
      simp only [rosenbergPenalty, bitVal_false, bitVal_true,
        Bool.and_false, Bool.and_true] at h ⊢ <;>
      linarith
  · rintro rfl
    cases x₁ <;> cases x₂ <;> cases x₃ <;>
      simp only [rosenbergPenalty, bitVal_false, bitVal_true, Bool.and_false, Bool.and_true] <;>
      ring

/-- Upper-triangular QUBO matrix implementing `rosenbergPenalty (z i) (z j) (z a)`. -/
def rosenbergQuboMatrix {N : ℕ} (i j a : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  quboQuadTerm N i j 1 + quboQuadTerm N i a (-2) + quboQuadTerm N j a (-2) +
    quboLinearTerm N a 3

/-- `rosenbergQuboMatrix` is upper triangular. -/
theorem isUpperTriangular_rosenbergQuboMatrix {N : ℕ} (i j a : Fin N) :
    IsUpperTriangular (rosenbergQuboMatrix i j a) := by
  refine isUpperTriangular_add (isUpperTriangular_add (isUpperTriangular_add ?_ ?_) ?_) ?_
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_quboLinearTerm _ _ _

/-- QUBO evaluation of `rosenbergQuboMatrix i j a` equals `rosenbergPenalty (z i) (z j) (z a)`. -/
theorem quboEnergy_rosenbergQuboMatrix {N : ℕ} (i j a : Fin N) (z : Fin N → Bool) :
    quboEnergy (rosenbergQuboMatrix i j a) z = rosenbergPenalty (z i) (z j) (z a) := by
  rw [rosenbergQuboMatrix, quboEnergy_add, quboEnergy_add, quboEnergy_add,
    quboEnergy_quboQuadTerm, quboEnergy_quboQuadTerm, quboEnergy_quboQuadTerm,
    quboEnergy_quboLinearTerm, rosenbergPenalty]
  ring

/-! ### Shared-Ancilla HOBO-to-QUBO Reduction for `CountTrue` (`main.tex:275–280`) -/

/-- Constant part `a = (1 + χ)/2 ∈ {0, 1}` of `1 - ((1 - χ)/2 + χ x) = a + b x`. -/
def negLitConst (b : Bool) : ℝ := if b then 1 else 0

/-- Linear coefficient `b = -χ ∈ {-1, 1}` of `1 - ((1 - χ)/2 + χ x) = a + b x`. -/
def negLitCoeff (b : Bool) : ℝ := if b then -1 else 1

private theorem one_sub_countTrueLitTerm {n : ℕ} (l : Literal (Fin n)) (σ : Fin n → Bool) :
    1 - countTrueLitTerm l σ = negLitConst l.2 + negLitCoeff l.2 * bitVal (σ l.1) := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [countTrueLitTerm, negLitConst, negLitCoeff, h]

/-- Order two indices `a, b : Fin n` as `(min, max)`. -/
def sort2 {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a ≤ b then (a, b) else (b, a)

/-- Sort three indices `a, b, c : Fin n` into nondecreasing order `(u₁, u₂, u₃)`. -/
def sort3 {n : ℕ} (a b c : Fin n) : Fin n × Fin n × Fin n :=
  let p₁ := sort2 a b
  let p₂ := sort2 p₁.2 c
  let p₃ := sort2 p₁.1 p₂.1
  (p₃.1, p₃.2, p₂.2)

private theorem sort2_le {n : ℕ} (a b : Fin n) : (sort2 a b).1 ≤ (sort2 a b).2 := by
  unfold sort2
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

private theorem sort2_mul {n : ℕ} (σ : Fin n → Bool) (a b : Fin n) :
    bitVal (σ (sort2 a b).1) * bitVal (σ (sort2 a b).2) = bitVal (σ a) * bitVal (σ b) := by
  unfold sort2
  split_ifs <;> ring

private theorem sort2_left_le_right {n : ℕ} (a b : Fin n) :
    (sort2 a b).1 ≤ (sort2 a b).2 := sort2_le a b

private theorem sort2_fst_le_fst {n : ℕ} (a b : Fin n) : (sort2 a b).1 ≤ a := by
  unfold sort2; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]

private theorem sort2_fst_le_snd {n : ℕ} (a b : Fin n) : (sort2 a b).1 ≤ b := by
  unfold sort2; split_ifs with h <;> [exact h; exact le_rfl]

private theorem sort2_fst_le_of_le {n : ℕ} {a b c : Fin n} (ha : a ≤ c) (hb : b ≤ c) :
    (sort2 a b).2 ≤ c := by
  unfold sort2; split_ifs <;> assumption

private theorem sort2_le_snd_left {n : ℕ} (a b : Fin n) : a ≤ (sort2 a b).2 := by
  unfold sort2; split_ifs with h <;> [exact h; exact le_rfl]

private theorem sort3_le {n : ℕ} (a b c : Fin n) :
    (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧ (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 := by
  unfold sort3
  refine ⟨sort2_le _ _, ?_⟩
  refine sort2_fst_le_of_le ?_ (sort2_le _ _)
  exact le_trans (sort2_le a b) (sort2_le_snd_left (sort2 a b).2 c)

private theorem sort3_mul {n : ℕ} (σ : Fin n → Bool) (a b c : Fin n) :
    bitVal (σ (sort3 a b c).1) * bitVal (σ (sort3 a b c).2.1) * bitVal (σ (sort3 a b c).2.2) =
      bitVal (σ a) * bitVal (σ b) * bitVal (σ c) := by
  unfold sort3
  calc
    bitVal (σ (sort2 (sort2 a b).1 (sort2 (sort2 a b).2 c).1).1) *
        bitVal (σ (sort2 (sort2 a b).1 (sort2 (sort2 a b).2 c).1).2) *
        bitVal (σ (sort2 (sort2 a b).2 c).2)
      = bitVal (σ (sort2 a b).1) *
          (bitVal (σ (sort2 (sort2 a b).2 c).1) * bitVal (σ (sort2 (sort2 a b).2 c).2)) := by
        rw [sort2_mul]; ring
    _ = bitVal (σ (sort2 a b).1) * (bitVal (σ (sort2 a b).2) * bitVal (σ c)) := by
        rw [sort2_mul]
    _ = bitVal (σ (sort2 a b).1) * bitVal (σ (sort2 a b).2) * bitVal (σ c) := by ring
    _ = bitVal (σ a) * bitVal (σ b) * bitVal (σ c) := by rw [sort2_mul]

/-- The canonical ordered variable pair `(u₁, u₂)` with `u₁ < u₂` requiring an auxiliary bit for
clause `cl`, or `none` if two variables in `cl` coincide (making its cubic term already
quadratic). -/
def clauseAuxPair? {n : ℕ} (cl : ThreeClause n) : Option (Fin n × Fin n) :=
  let t := sort3 cl.l₁.1 cl.l₂.1 cl.l₃.1
  if t.1 < t.2.1 ∧ t.2.1 < t.2.2 then some (t.1, t.2.1) else none

/-- Deduplicated list of all shared auxiliary variable pairs needed to quadratize `H_CT(φ)`
(`main.tex:279–280`). -/
def countTrueAuxPairs {n : ℕ} (φ : ThreeFormula n) : List (Fin n × Fin n) :=
  (φ.filterMap clauseAuxPair?).dedup

/-- Every pair in `countTrueAuxPairs φ` is strictly ordered (`p.1 < p.2`). -/
theorem countTrueAuxPairs_lt {n : ℕ} (φ : ThreeFormula n) {p : Fin n × Fin n}
    (hp : p ∈ countTrueAuxPairs φ) : p.1 < p.2 := by
  rw [countTrueAuxPairs, List.mem_dedup, List.mem_filterMap] at hp
  obtain ⟨cl, -, hcl⟩ := hp
  dsimp only [clauseAuxPair?] at hcl
  split_ifs at hcl with hlt
  simp only [Option.some.injEq] at hcl
  rw [← hcl]
  exact hlt.1

/-- `countTrueAuxPairs φ` has no duplicate pairs. -/
theorem countTrueAuxPairs_nodup {n : ℕ} (φ : ThreeFormula n) : (countTrueAuxPairs φ).Nodup :=
  List.nodup_dedup _

/-- **Auxiliary Bit Upper Bound by Clause Count (`main.tex:279`)**: `CountTrue` never uses more
auxiliary variables than `m = φ.length` (the exact count required by Chancellor and
AlgorithmQUBO). -/
theorem countTrueAuxPairs_length_le_clauses {n : ℕ} (φ : ThreeFormula n) :
    (countTrueAuxPairs φ).length ≤ φ.length := by
  have h1 : (countTrueAuxPairs φ).length ≤ (φ.filterMap clauseAuxPair?).length :=
    (List.dedup_sublist _).length_le
  have h2 : (φ.filterMap clauseAuxPair?).length ≤ φ.length := List.length_filterMap_le _ _
  exact le_trans h1 h2

private theorem card_strict_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let T : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hpS hpT
    exact lt_asymm hpS hpT
  have hunion : S ∪ T = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hT_eq : T = S.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨j, i, h, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact hab
  have hcard_T : T.card = S.card := by
    rw [hT_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hsum : S.card + T.card = n * n - n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin]
  have htwo : 2 * S.card = n * (n - 1) := by
    have hmul : n * (n - 1) = n * n - n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  rw [Nat.choose_two_right, ← htwo, Nat.mul_div_cancel_left _ (by omega)]

/-- **Auxiliary Bit Upper Bound by Variable Pairs (`main.tex:279–280`)**: Because auxiliary
variables are reused across all clauses sharing a pair, `CountTrue` uses at most `n.choose 2`
auxiliary variables regardless of the clause count `m`. In particular, on every `n = 5, m = 20`
instance (`main.tex:416`), `CountTrue` uses at most `10 < 20` auxiliary variables. -/
theorem countTrueAuxPairs_length_le_choose_two {n : ℕ} (φ : ThreeFormula n) :
    (countTrueAuxPairs φ).length ≤ n.choose 2 := by
  rw [← card_strict_pairs n, ← List.toFinset_card_of_nodup (countTrueAuxPairs_nodup φ)]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [List.mem_toFinset] at hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, countTrueAuxPairs_lt φ hp⟩

/-- Strict auxiliary-bit reduction over Chancellor / AlgorithmQUBO whenever `n.choose 2 < m`
(e.g. `n = 5, m = 20` in Section 4.1). -/
theorem countTrueAuxPairs_length_lt_clauses_of_choose_lt {n : ℕ} (φ : ThreeFormula n)
    (h : n.choose 2 < φ.length) : (countTrueAuxPairs φ).length < φ.length :=
  lt_of_le_of_lt (countTrueAuxPairs_length_le_choose_two φ) h

/-- Degree-`≤ 2` QUBO matrix contribution of a single clause `cl` in the expansion of
`6 (1 - u₁)(1 - u₂)(1 - u₃)`. -/
def countTrueClauseQuad {n k : ℕ} (cl : ThreeClause n) :
    Matrix (Fin (n + k)) (Fin (n + k)) ℝ :=
  let a₁ := negLitConst cl.l₁.2
  let a₂ := negLitConst cl.l₂.2
  let a₃ := negLitConst cl.l₃.2
  let b₁ := negLitCoeff cl.l₁.2
  let b₂ := negLitCoeff cl.l₂.2
  let b₃ := negLitCoeff cl.l₃.2
  let v₁ := Fin.castAdd k cl.l₁.1
  let v₂ := Fin.castAdd k cl.l₂.1
  let v₃ := Fin.castAdd k cl.l₃.1
  quboLinearTerm (n + k) v₁ (6 * b₁ * a₂ * a₃) +
    quboLinearTerm (n + k) v₂ (6 * a₁ * b₂ * a₃) +
    quboLinearTerm (n + k) v₃ (6 * a₁ * a₂ * b₃) +
    quboQuadTerm (n + k) v₁ v₂ (6 * b₁ * b₂ * a₃) +
    quboQuadTerm (n + k) v₁ v₃ (6 * b₁ * a₂ * b₃) +
    quboQuadTerm (n + k) v₂ v₃ (6 * a₁ * b₂ * b₃)

/-- Constant offset `6 a₁ a₂ a₃` from a single clause `cl`. -/
def countTrueClauseConst {n : ℕ} (cl : ThreeClause n) : ℝ :=
  6 * negLitConst cl.l₁.2 * negLitConst cl.l₂.2 * negLitConst cl.l₃.2

/-- Cubic coefficient `6 b₁ b₂ b₃ ∈ {-6, 6}` of a single clause `cl`. -/
def countTrueClauseCubicCoeff {n : ℕ} (cl : ThreeClause n) : ℝ :=
  6 * negLitCoeff cl.l₁.2 * negLitCoeff cl.l₂.2 * negLitCoeff cl.l₃.2

private theorem abs_countTrueClauseCubicCoeff {n : ℕ} (cl : ThreeClause n) :
    |countTrueClauseCubicCoeff cl| = 6 := by
  unfold countTrueClauseCubicCoeff negLitCoeff
  cases cl.l₁.2 <;> cases cl.l₂.2 <;> cases cl.l₃.2 <;> norm_num

private theorem isUpperTriangular_countTrueClauseQuad {n k : ℕ} (cl : ThreeClause n) :
    IsUpperTriangular (countTrueClauseQuad (k := k) cl) := by
  unfold countTrueClauseQuad
  refine isUpperTriangular_add (isUpperTriangular_add (isUpperTriangular_add
    (isUpperTriangular_add (isUpperTriangular_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact isUpperTriangular_quboLinearTerm _ _ _
  · exact isUpperTriangular_quboLinearTerm _ _ _
  · exact isUpperTriangular_quboLinearTerm _ _ _
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_quboQuadTerm _ _ _ _

private theorem countTrueClauseEnergy_decomp {n k : ℕ} (cl : ThreeClause n)
    (z : Fin (n + k) → Bool) :
    countTrueClauseEnergy cl (restrictVar z) =
      countTrueClauseConst cl + quboEnergy (countTrueClauseQuad cl) z +
        countTrueClauseCubicCoeff cl *
          bitVal (restrictVar z cl.l₁.1) *
          bitVal (restrictVar z cl.l₂.1) *
          bitVal (restrictVar z cl.l₃.1) := by
  rw [countTrueClauseEnergy_eq_factor, one_sub_countTrueLitTerm, one_sub_countTrueLitTerm,
    one_sub_countTrueLitTerm]
  simp only [countTrueClauseQuad, countTrueClauseConst, countTrueClauseCubicCoeff,
    quboEnergy_add, quboEnergy_quboLinearTerm, quboEnergy_quboQuadTerm, restrictVar_apply]
  ring

/-- Quadratic matrix implementing the reduced cubic term of clause `cl` using the shared
auxiliary list `pairs = countTrueAuxPairs φ`. -/
def countTrueClauseCubicQubo {n : ℕ} (φ : ThreeFormula n) (cl : ThreeClause n) :
    Matrix (Fin (n + (countTrueAuxPairs φ).length))
      (Fin (n + (countTrueAuxPairs φ).length)) ℝ :=
  let k := (countTrueAuxPairs φ).length
  let t := sort3 cl.l₁.1 cl.l₂.1 cl.l₃.1
  let c := countTrueClauseCubicCoeff cl
  if t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
    if hr : (t.1, t.2.1) ∈ countTrueAuxPairs φ then
      let r : Fin k := ⟨(countTrueAuxPairs φ).idxOf (t.1, t.2.1),
        List.idxOf_lt_length_of_mem hr⟩
      quboQuadTerm (n + k) (Fin.natAdd n r) (Fin.castAdd k t.2.2) c
    else 0
  else if t.1 = t.2.1 then
    quboQuadTerm (n + k) (Fin.castAdd k t.1) (Fin.castAdd k t.2.2) c
  else
    quboQuadTerm (n + k) (Fin.castAdd k t.1) (Fin.castAdd k t.2.1) c

private theorem isUpperTriangular_countTrueClauseCubicQubo {n : ℕ} (φ : ThreeFormula n)
    (cl : ThreeClause n) : IsUpperTriangular (countTrueClauseCubicQubo φ cl) := by
  dsimp only [countTrueClauseCubicQubo]
  split_ifs
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_zero
  · exact isUpperTriangular_quboQuadTerm _ _ _ _
  · exact isUpperTriangular_quboQuadTerm _ _ _ _

/-- Number of clauses in `φ` whose cubic reduction shares auxiliary pair `p`. -/
def countTruePairUses {n : ℕ} (φ : ThreeFormula n) (p : Fin n × Fin n) : ℕ :=
  (Finset.univ.filter fun c : Fin φ.length ↦ clauseAuxPair? φ[c] = some p).card

/-- Penalty weight `6 · uses(p) + 1` on the shared Rosenberg gadget for pair `p`, strictly
dominating the sum of absolute cubic coefficients of all clauses sharing `p`. -/
def countTruePenaltyWeight {n : ℕ} (φ : ThreeFormula n) (p : Fin n × Fin n) : ℝ :=
  6 * (countTruePairUses φ p : ℝ) + 1

/-- Full `(n + k) × (n + k)` upper-triangular `CountTrue` QUBO matrix for `φ`
(`k = (countTrueAuxPairs φ).length ≤ min(m, n.choose 2)`). -/
def countTrueQubo {n : ℕ} (φ : ThreeFormula n) :
    Matrix (Fin (n + (countTrueAuxPairs φ).length))
      (Fin (n + (countTrueAuxPairs φ).length)) ℝ :=
  let k := (countTrueAuxPairs φ).length
  (∑ c : Fin φ.length,
      (countTrueClauseQuad (k := k) φ[c] + countTrueClauseCubicQubo φ φ[c])) +
    ∑ r : Fin k,
      countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] •
        rosenbergQuboMatrix
          (Fin.castAdd k (countTrueAuxPairs φ)[r].1)
          (Fin.castAdd k (countTrueAuxPairs φ)[r].2)
          (Fin.natAdd n r)

/-- Constant offset summing `countTrueClauseConst` across all clauses of `φ`. -/
def countTrueOffset {n : ℕ} (φ : ThreeFormula n) : ℝ :=
  ∑ c : Fin φ.length, countTrueClauseConst φ[c]

/-- `countTrueQubo φ` is upper triangular. -/
theorem isUpperTriangular_countTrueQubo {n : ℕ} (φ : ThreeFormula n) :
    IsUpperTriangular (countTrueQubo φ) := by
  unfold countTrueQubo
  refine isUpperTriangular_add ?_ ?_
  · exact isUpperTriangular_finset_sum _ _ fun c _ ↦
      isUpperTriangular_add (isUpperTriangular_countTrueClauseQuad _)
        (isUpperTriangular_countTrueClauseCubicQubo _ _)
  · exact isUpperTriangular_finset_sum _ _ fun r _ ↦
      isUpperTriangular_smul _ (isUpperTriangular_rosenbergQuboMatrix _ _ _)

/-- Predicate asserting that every shared auxiliary variable `y_r` equals `x_{i_r} ∧ x_{j_r}`. -/
def IsCountTrueAuxConsistent {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) : Prop :=
  ∀ r : Fin (countTrueAuxPairs φ).length,
    restrictAux z r =
      (restrictVar z (countTrueAuxPairs φ)[r].1 && restrictVar z (countTrueAuxPairs φ)[r].2)

/-- Canonical auxiliary extension setting each shared auxiliary bit `y_r := x_{i_r} ∧ x_{j_r}`. -/
def countTrueAuxAssign {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    Fin (countTrueAuxPairs φ).length → Bool :=
  fun r ↦ σ (countTrueAuxPairs φ)[r].1 && σ (countTrueAuxPairs φ)[r].2

private theorem clause_cubic_diff_eq {n : ℕ} (φ : ThreeFormula n) (c : Fin φ.length)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) :
    quboEnergy (countTrueClauseCubicQubo φ φ[c]) z -
        countTrueClauseCubicCoeff φ[c] *
          bitVal (restrictVar z φ[c].l₁.1) *
          bitVal (restrictVar z φ[c].l₂.1) *
          bitVal (restrictVar z φ[c].l₃.1) =
      match clauseAuxPair? φ[c] with
      | none => 0
      | some p =>
        if hp : p ∈ countTrueAuxPairs φ then
          countTrueClauseCubicCoeff φ[c] *
            bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
            (bitVal (restrictAux z ⟨(countTrueAuxPairs φ).idxOf p,
                List.idxOf_lt_length_of_mem hp⟩) -
              bitVal (restrictVar z p.1) * bitVal (restrictVar z p.2))
        else 0 := by
  have hmul :
      bitVal (restrictVar z φ[c].l₁.1) * bitVal (restrictVar z φ[c].l₂.1) *
          bitVal (restrictVar z φ[c].l₃.1) =
        bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1) *
          bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) *
          bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) :=
    (sort3_mul (restrictVar z) _ _ _).symm
  have hle := sort3_le φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1
  by_cases hlt :
      (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1 < (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1 ∧
        (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1 < (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2
  · have hopt : clauseAuxPair? φ[c] =
        some ((sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1,
          (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) := by
      dsimp only [clauseAuxPair?]
      simp only [hlt, and_self, ↓reduceIte]
    have hmem :
        ((sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1,
          (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) ∈ countTrueAuxPairs φ := by
      rw [countTrueAuxPairs, List.mem_dedup, List.mem_filterMap]
      exact ⟨φ[c], List.getElem_mem c.isLt, hopt⟩
    rw [hopt]
    dsimp only [countTrueClauseCubicQubo]
    simp only [hlt, and_self, hmem, ↓reduceIte, ↓reduceDIte, quboEnergy_quboQuadTerm]
    rw [← restrictAux_apply z, ← restrictVar_apply z]
    have hmul' :
        countTrueClauseCubicCoeff φ[c] *
            bitVal (restrictVar z φ[c].l₁.1) *
            bitVal (restrictVar z φ[c].l₂.1) *
            bitVal (restrictVar z φ[c].l₃.1) =
          countTrueClauseCubicCoeff φ[c] *
            (bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1) *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2)) := by
      calc
        _ = countTrueClauseCubicCoeff φ[c] *
              (bitVal (restrictVar z φ[c].l₁.1) * bitVal (restrictVar z φ[c].l₂.1) *
                bitVal (restrictVar z φ[c].l₃.1)) := by ring
        _ = _ := by rw [hmul]
    rw [hmul']
    ring
  · have hopt : clauseAuxPair? φ[c] = none := by
      dsimp only [clauseAuxPair?]
      simp only [hlt, ↓reduceIte]
    rw [hopt]
    dsimp only [countTrueClauseCubicQubo]
    simp only [hlt, ↓reduceIte]
    by_cases heq12 :
        (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1 = (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1
    · simp only [heq12, ↓reduceIte, quboEnergy_quboQuadTerm]
      rw [← restrictVar_apply z, ← restrictVar_apply z]
      have hmul' :
          bitVal (restrictVar z φ[c].l₁.1) * bitVal (restrictVar z φ[c].l₂.1) *
              bitVal (restrictVar z φ[c].l₃.1) =
            bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) := by
        rw [hmul, heq12, bitVal_mul_self]
      calc
        countTrueClauseCubicCoeff φ[c] *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) -
            countTrueClauseCubicCoeff φ[c] * bitVal (restrictVar z φ[c].l₁.1) *
              bitVal (restrictVar z φ[c].l₂.1) * bitVal (restrictVar z φ[c].l₃.1)
          = countTrueClauseCubicCoeff φ[c] *
              (bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) *
                  bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) -
                bitVal (restrictVar z φ[c].l₁.1) * bitVal (restrictVar z φ[c].l₂.1) *
                  bitVal (restrictVar z φ[c].l₃.1)) := by ring
        _ = 0 := by rw [hmul', sub_self, mul_zero]
    · have heq23 :
          (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1 =
            (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2 := by
        have h1lt := lt_of_le_of_ne hle.1 heq12
        have hnot23 : ¬(sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1 <
            (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2 := fun h23 ↦ hlt ⟨h1lt, h23⟩
        exact le_antisymm hle.2 (le_of_not_gt hnot23)
      simp only [heq12, ↓reduceIte, quboEnergy_quboQuadTerm]
      rw [← restrictVar_apply z, ← restrictVar_apply z]
      have hmul' :
          bitVal (restrictVar z φ[c].l₁.1) * bitVal (restrictVar z φ[c].l₂.1) *
              bitVal (restrictVar z φ[c].l₃.1) =
            bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1) *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) := by
        rw [hmul, ← heq23, mul_assoc, bitVal_mul_self]
      calc
        countTrueClauseCubicCoeff φ[c] *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1) *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) -
            countTrueClauseCubicCoeff φ[c] * bitVal (restrictVar z φ[c].l₁.1) *
              bitVal (restrictVar z φ[c].l₂.1) * bitVal (restrictVar z φ[c].l₃.1)
          = countTrueClauseCubicCoeff φ[c] *
              (bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).1) *
                  bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.1) -
                bitVal (restrictVar z φ[c].l₁.1) * bitVal (restrictVar z φ[c].l₂.1) *
                  bitVal (restrictVar z φ[c].l₃.1)) := by ring
        _ = 0 := by rw [hmul', sub_self, mul_zero]

private theorem countTrueQubo_sub_hobo_decomp {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) :
    quboEnergy (countTrueQubo φ) z + countTrueOffset φ - countTrueHobo φ (restrictVar z) =
      ∑ r : Fin (countTrueAuxPairs φ).length,
        ((∑ c ∈ Finset.univ.filter (fun c : Fin φ.length ↦
            clauseAuxPair? φ[c] = some (countTrueAuxPairs φ)[r]),
            countTrueClauseCubicCoeff φ[c] *
              bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
              (bitVal (restrictAux z r) -
                bitVal (restrictVar z (countTrueAuxPairs φ)[r].1) *
                bitVal (restrictVar z (countTrueAuxPairs φ)[r].2))) +
          countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] *
            rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r].1)
              (restrictVar z (countTrueAuxPairs φ)[r].2) (restrictAux z r)) := by
  have h1 :
      quboEnergy (countTrueQubo φ) z + countTrueOffset φ - countTrueHobo φ (restrictVar z) =
        (∑ c : Fin φ.length,
          (quboEnergy (countTrueClauseCubicQubo φ φ[c]) z -
            countTrueClauseCubicCoeff φ[c] *
              bitVal (restrictVar z φ[c].l₁.1) *
              bitVal (restrictVar z φ[c].l₂.1) *
              bitVal (restrictVar z φ[c].l₃.1))) +
          ∑ r : Fin (countTrueAuxPairs φ).length,
            countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] *
              rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r].1)
                (restrictVar z (countTrueAuxPairs φ)[r].2) (restrictAux z r) := by
    rw [countTrueQubo, countTrueOffset, countTrueHobo, quboEnergy_add, quboEnergy_finset_sum,
      quboEnergy_finset_sum]
    have hclauses :
        (∑ c : Fin φ.length,
            quboEnergy (countTrueClauseQuad (k := (countTrueAuxPairs φ).length) φ[c] +
              countTrueClauseCubicQubo φ φ[c]) z) +
          (∑ c : Fin φ.length, countTrueClauseConst φ[c]) -
          (∑ c : Fin φ.length, countTrueClauseEnergy φ[c] (restrictVar z)) =
        ∑ c : Fin φ.length,
          (quboEnergy (countTrueClauseCubicQubo φ φ[c]) z -
            countTrueClauseCubicCoeff φ[c] *
              bitVal (restrictVar z φ[c].l₁.1) *
              bitVal (restrictVar z φ[c].l₂.1) *
              bitVal (restrictVar z φ[c].l₃.1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [quboEnergy_add, countTrueClauseEnergy_decomp]
      ring
    have hpen :
        (∑ r : Fin (countTrueAuxPairs φ).length,
            quboEnergy (countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] •
              rosenbergQuboMatrix
                (Fin.castAdd (countTrueAuxPairs φ).length (countTrueAuxPairs φ)[r].1)
                (Fin.castAdd (countTrueAuxPairs φ).length (countTrueAuxPairs φ)[r].2)
                (Fin.natAdd n r)) z) =
        ∑ r : Fin (countTrueAuxPairs φ).length,
          countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] *
            rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r].1)
              (restrictVar z (countTrueAuxPairs φ)[r].2) (restrictAux z r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [quboEnergy_smul, quboEnergy_rosenbergQuboMatrix, ← restrictVar_apply z,
        ← restrictVar_apply z, ← restrictAux_apply z]
    rw [hpen]
    linarith
  rw [h1, Finset.sum_add_distrib]
  congr 1
  -- Partition the sum over clauses `c` by which auxiliary pair `r` each clause uses.
  have hpart :
      (∑ c : Fin φ.length,
        (quboEnergy (countTrueClauseCubicQubo φ φ[c]) z -
          countTrueClauseCubicCoeff φ[c] *
            bitVal (restrictVar z φ[c].l₁.1) *
            bitVal (restrictVar z φ[c].l₂.1) *
            bitVal (restrictVar z φ[c].l₃.1))) =
      ∑ r : Fin (countTrueAuxPairs φ).length,
        ∑ c ∈ Finset.univ.filter (fun c : Fin φ.length ↦
          clauseAuxPair? φ[c] = some (countTrueAuxPairs φ)[r]),
          countTrueClauseCubicCoeff φ[c] *
            bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
            (bitVal (restrictAux z r) -
              bitVal (restrictVar z (countTrueAuxPairs φ)[r].1) *
              bitVal (restrictVar z (countTrueAuxPairs φ)[r].2)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [clause_cubic_diff_eq]
    cases hopt : clauseAuxPair? φ[c] with
    | none =>
      symm
      refine Finset.sum_eq_zero fun r _ ↦ by simp
    | some p =>
      have hp : p ∈ countTrueAuxPairs φ := by
        rw [countTrueAuxPairs, List.mem_dedup, List.mem_filterMap]
        exact ⟨φ[c], List.getElem_mem c.isLt, hopt⟩
      let r₀ : Fin (countTrueAuxPairs φ).length :=
        ⟨(countTrueAuxPairs φ).idxOf p, List.idxOf_lt_length_of_mem hp⟩
      have hr₀_eq : (countTrueAuxPairs φ)[r₀] = p := List.getElem_idxOf _
      simp only [hp, ↓reduceDIte]
      symm
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀_eq, r₀]
      · intro r _ hne
        have hneq : p ≠ (countTrueAuxPairs φ)[r.val] := by
          intro heq
          apply hne
          apply Fin.ext
          have hnodup := countTrueAuxPairs_nodup φ
          have hget : (countTrueAuxPairs φ)[r.val] = (countTrueAuxPairs φ)[r₀.val] := by
            rw [← heq]
            exact hr₀_eq.symm
          exact (List.Nodup.getElem_inj_iff hnodup).mp hget
        simp only [Fin.getElem_fin, Option.some.injEq, hneq, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ r₀) hmem
  exact hpart

private theorem countTrue_pair_term_eq_zero {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool)
    (r : Fin (countTrueAuxPairs φ).length)
    (hcons : restrictAux z r =
      (restrictVar z (countTrueAuxPairs φ)[r].1 && restrictVar z (countTrueAuxPairs φ)[r].2)) :
    (∑ c ∈ Finset.univ.filter (fun c : Fin φ.length ↦
        clauseAuxPair? φ[c] = some (countTrueAuxPairs φ)[r]),
        countTrueClauseCubicCoeff φ[c] *
          bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
          (bitVal (restrictAux z r) -
            bitVal (restrictVar z (countTrueAuxPairs φ)[r].1) *
            bitVal (restrictVar z (countTrueAuxPairs φ)[r].2))) +
      countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] *
        rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r].1)
          (restrictVar z (countTrueAuxPairs φ)[r].2) (restrictAux z r) = 0 := by
  have hpen0 : rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r].1)
      (restrictVar z (countTrueAuxPairs φ)[r].2) (restrictAux z r) = 0 :=
    (rosenbergPenalty_eq_zero_iff _ _ _).mpr hcons
  have hdiff0 : bitVal (restrictAux z r) -
      bitVal (restrictVar z (countTrueAuxPairs φ)[r].1) *
      bitVal (restrictVar z (countTrueAuxPairs φ)[r].2) = 0 := by
    rw [hcons, bitVal_and, sub_self]
  rw [hpen0, mul_zero, add_zero]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [hdiff0, mul_zero]

private theorem countTrue_pair_term_ge_one {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool)
    (r : Fin (countTrueAuxPairs φ).length)
    (hne : restrictAux z r ≠
      (restrictVar z (countTrueAuxPairs φ)[r].1 && restrictVar z (countTrueAuxPairs φ)[r].2)) :
    1 ≤ (∑ c ∈ Finset.univ.filter (fun c : Fin φ.length ↦
          clauseAuxPair? φ[c] = some (countTrueAuxPairs φ)[r]),
          countTrueClauseCubicCoeff φ[c] *
            bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
            (bitVal (restrictAux z r) -
              bitVal (restrictVar z (countTrueAuxPairs φ)[r].1) *
              bitVal (restrictVar z (countTrueAuxPairs φ)[r].2))) +
        countTruePenaltyWeight φ (countTrueAuxPairs φ)[r] *
          rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r].1)
            (restrictVar z (countTrueAuxPairs φ)[r].2) (restrictAux z r) := by
  set p := (countTrueAuxPairs φ)[r]
  have hpen1 : 1 ≤ rosenbergPenalty (restrictVar z p.1) (restrictVar z p.2) (restrictAux z r) :=
    rosenbergPenalty_ge_one_of_ne hne
  have hterm_ge : ∀ c : Fin φ.length,
      -6 ≤ countTrueClauseCubicCoeff φ[c] *
        bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
        (bitVal (restrictAux z r) - bitVal (restrictVar z p.1) * bitVal (restrictVar z p.2)) := by
    intro c
    have hc := abs_countTrueClauseCubicCoeff φ[c]
    have hc1 : -6 ≤ countTrueClauseCubicCoeff φ[c] := by linarith [(abs_le.mp hc.le).1]
    have hc2 : countTrueClauseCubicCoeff φ[c] ≤ 6 := by linarith [(abs_le.mp hc.le).2]
    cases restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2 <;>
      cases restrictAux z r <;> cases restrictVar z p.1 <;> cases restrictVar z p.2 <;>
      simp only [bitVal_false, bitVal_true] <;> linarith
  have hsum_ge :
      -(6 * (countTruePairUses φ p : ℝ)) ≤
        ∑ c ∈ Finset.univ.filter (fun c : Fin φ.length ↦ clauseAuxPair? φ[c] = some p),
          countTrueClauseCubicCoeff φ[c] *
            bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
            (bitVal (restrictAux z r) -
              bitVal (restrictVar z p.1) * bitVal (restrictVar z p.2)) := by
    have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ.filter
        (fun c : Fin φ.length ↦ clauseAuxPair? φ[c] = some p)) ↦ hterm_ge c
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    change -(6 * ((Finset.univ.filter _).card : ℝ)) ≤ _
    linarith
  have hw_nn : 0 ≤ countTruePenaltyWeight φ p := by
    unfold countTruePenaltyWeight
    positivity
  have hpen_mul : countTruePenaltyWeight φ p ≤
      countTruePenaltyWeight φ p *
        rosenbergPenalty (restrictVar z p.1) (restrictVar z p.2) (restrictAux z r) := by
    nlinarith
  have hw_eq : countTruePenaltyWeight φ p = 6 * (countTruePairUses φ p : ℝ) + 1 := rfl
  linarith

/-- **CountTrue QUBO Lower Bound**: For every configuration `z`, the `CountTrue` QUBO energy
plus offset is at least the cubic HOBO energy `H_CT(restrictVar z)`, with strict inequality
whenever any auxiliary variable disagrees with the product of its paired bits. -/
theorem countTrueQubo_ge_hobo {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) :
    countTrueHobo φ (restrictVar z) ≤ quboEnergy (countTrueQubo φ) z + countTrueOffset φ := by
  suffices h : 0 ≤ quboEnergy (countTrueQubo φ) z + countTrueOffset φ -
      countTrueHobo φ (restrictVar z) by linarith
  rw [countTrueQubo_sub_hobo_decomp]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  by_cases hcons : restrictAux z r =
      (restrictVar z (countTrueAuxPairs φ)[r].1 && restrictVar z (countTrueAuxPairs φ)[r].2)
  · rw [countTrue_pair_term_eq_zero φ z r hcons]
  · linarith [countTrue_pair_term_ge_one φ z r hcons]

/-- Equality `quboEnergy (countTrueQubo φ) z + countTrueOffset φ = countTrueHobo φ (restrictVar z)`
holds **if and only if** every shared auxiliary bit satisfies `y_r = x_{i_r} ∧ x_{j_r}`. -/
theorem countTrueQubo_eq_hobo_iff {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) :
    quboEnergy (countTrueQubo φ) z + countTrueOffset φ = countTrueHobo φ (restrictVar z) ↔
      IsCountTrueAuxConsistent φ z := by
  constructor
  · intro heq r
    by_contra hcons
    have hsub : quboEnergy (countTrueQubo φ) z + countTrueOffset φ -
        countTrueHobo φ (restrictVar z) = 0 := by linarith
    rw [countTrueQubo_sub_hobo_decomp] at hsub
    have hterm_nn : ∀ r' : Fin (countTrueAuxPairs φ).length,
        0 ≤ (∑ c ∈ Finset.univ.filter (fun c : Fin φ.length ↦
              clauseAuxPair? φ[c] = some (countTrueAuxPairs φ)[r']),
              countTrueClauseCubicCoeff φ[c] *
                bitVal (restrictVar z (sort3 φ[c].l₁.1 φ[c].l₂.1 φ[c].l₃.1).2.2) *
                (bitVal (restrictAux z r') -
                  bitVal (restrictVar z (countTrueAuxPairs φ)[r'].1) *
                  bitVal (restrictVar z (countTrueAuxPairs φ)[r'].2))) +
            countTruePenaltyWeight φ (countTrueAuxPairs φ)[r'] *
              rosenbergPenalty (restrictVar z (countTrueAuxPairs φ)[r'].1)
                (restrictVar z (countTrueAuxPairs φ)[r'].2) (restrictAux z r') := by
      intro r'
      by_cases hc : restrictAux z r' =
          (restrictVar z (countTrueAuxPairs φ)[r'].1 &&
            restrictVar z (countTrueAuxPairs φ)[r'].2)
      · rw [countTrue_pair_term_eq_zero φ z r' hc]
      · linarith [countTrue_pair_term_ge_one φ z r' hc]
    have hr_pos := lt_of_lt_of_le zero_lt_one (countTrue_pair_term_ge_one φ z r hcons)
    have hsum_pos := Finset.sum_pos' (fun r' _ ↦ hterm_nn r') ⟨r, Finset.mem_univ r, hr_pos⟩
    linarith
  · intro hcons
    suffices h : quboEnergy (countTrueQubo φ) z + countTrueOffset φ -
        countTrueHobo φ (restrictVar z) = 0 by linarith
    rw [countTrueQubo_sub_hobo_decomp]
    exact Finset.sum_eq_zero fun r _ ↦ countTrue_pair_term_eq_zero φ z r (hcons r)

/-- Nonnegativity of the reduced `CountTrue` QUBO energy plus constant offset. -/
theorem countTrueQubo_add_offset_nonneg {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) :
    0 ≤ quboEnergy (countTrueQubo φ) z + countTrueOffset φ :=
  le_trans (countTrueHobo_nonneg φ (restrictVar z)) (countTrueQubo_ge_hobo φ z)

/-- A configuration achieves zero `CountTrue` QUBO energy (plus offset) iff its original variables
satisfy `φ` and every shared auxiliary variable equals the product of its paired variables. -/
theorem countTrueQubo_eq_zero_iff {n : ℕ} (φ : ThreeFormula n)
    (z : Fin (n + (countTrueAuxPairs φ).length) → Bool) :
    quboEnergy (countTrueQubo φ) z + countTrueOffset φ = 0 ↔
      φ.toCNF.eval (restrictVar z) = true ∧ IsCountTrueAuxConsistent φ z := by
  constructor
  · intro hz
    have hge := countTrueQubo_ge_hobo φ z
    have hnn := countTrueHobo_nonneg φ (restrictVar z)
    have hhobo : countTrueHobo φ (restrictVar z) = 0 := by linarith
    exact ⟨(countTrueHobo_eq_zero_iff φ _).mp hhobo,
      (countTrueQubo_eq_hobo_iff φ z).mp (by linarith)⟩
  · rintro ⟨hsat, hcons⟩
    rw [(countTrueQubo_eq_hobo_iff φ z).mpr hcons, (countTrueHobo_eq_zero_iff φ _).mpr hsat]

/-- **CountTrue 3-SAT-to-QUBO Correctness (`main.tex:259–280`)**: A 3-SAT formula `φ` is
satisfiable iff `countTrueQubo φ` attains energy `-countTrueOffset φ`. -/
theorem countTrueQubo_satisfiable_iff {n : ℕ} (φ : ThreeFormula n) :
    φ.toCNF.Satisfiable ↔
      ∃ z : Fin (n + (countTrueAuxPairs φ).length) → Bool,
        quboEnergy (countTrueQubo φ) z + countTrueOffset φ = 0 := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨combineVar σ (countTrueAuxAssign φ σ), (countTrueQubo_eq_zero_iff φ _).mpr ⟨?_, ?_⟩⟩
    · simpa using hσ
    · intro r
      simp [countTrueAuxAssign]
  · rintro ⟨z, hz⟩
    exact ⟨restrictVar z, ((countTrueQubo_eq_zero_iff φ z).mp hz).1⟩

/-- Every ground state of `countTrueQubo φ` restricts to a satisfying assignment of `φ` whenever
`φ` is satisfiable. -/
theorem countTrueQubo_groundState_satisfies {n : ℕ} (φ : ThreeFormula n)
    (hsat : φ.toCNF.Satisfiable) {z : Fin (n + (countTrueAuxPairs φ).length) → Bool}
    (hgs : IsQuboGroundState (countTrueQubo φ) z) :
    φ.toCNF.eval (restrictVar z) = true := by
  obtain ⟨z₀, hz₀⟩ := (countTrueQubo_satisfiable_iff φ).mp hsat
  have hle := isQuboGroundState_iff.mp hgs z₀
  have hnn := countTrueQubo_add_offset_nonneg φ z
  have hz : quboEnergy (countTrueQubo φ) z + countTrueOffset φ = 0 := by linarith
  exact ((countTrueQubo_eq_zero_iff φ z).mp hz).1

/-- **Ground-State Bijection for `CountTrue` (Section 4.1)**: For any satisfiable 3-SAT formula
`φ`, restriction to the original `n` variables is a bijection between ground states of
`countTrueQubo φ` and satisfying assignments of `φ`. -/
theorem countTrueQubo_groundState_bijective {n : ℕ} (φ : ThreeFormula n)
    (hsat : φ.toCNF.Satisfiable) :
    Function.Bijective
      (fun z : {z : Fin (n + (countTrueAuxPairs φ).length) → Bool //
          IsQuboGroundState (countTrueQubo φ) z} ↦
        (⟨restrictVar z.1, countTrueQubo_groundState_satisfies φ hsat z.2⟩ :
          {σ : Fin n → Bool // φ.toCNF.eval σ = true})) := by
  obtain ⟨z₀, hz₀⟩ := (countTrueQubo_satisfiable_iff φ).mp hsat
  have hgs_iff : ∀ z, IsQuboGroundState (countTrueQubo φ) z ↔
      quboEnergy (countTrueQubo φ) z + countTrueOffset φ = 0 := by
    intro z
    constructor
    · intro hgs
      linarith [isQuboGroundState_iff.mp hgs z₀, countTrueQubo_add_offset_nonneg φ z]
    · intro hz
      rw [isQuboGroundState_iff]
      intro y
      linarith [countTrueQubo_add_offset_nonneg φ y]
  constructor
  · intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hsub
    have hvar : restrictVar z₁ = restrictVar z₂ := congrArg Subtype.val hsub
    have hc₁ := ((countTrueQubo_eq_zero_iff φ z₁).mp ((hgs_iff z₁).mp hz₁)).2
    have hc₂ := ((countTrueQubo_eq_zero_iff φ z₂).mp ((hgs_iff z₂).mp hz₂)).2
    have haux : restrictAux z₁ = restrictAux z₂ := by
      funext r
      rw [hc₁ r, hc₂ r, hvar]
    refine Subtype.ext ?_
    change z₁ = z₂
    rw [← combineVar_restrictVar_restrictAux z₁, ← combineVar_restrictVar_restrictAux z₂,
      hvar, haux]
  · intro ⟨σ, hσ⟩
    let z := combineVar σ (countTrueAuxAssign φ σ)
    have hz : quboEnergy (countTrueQubo φ) z + countTrueOffset φ = 0 := by
      refine (countTrueQubo_eq_zero_iff φ z).mpr ⟨by simpa [z] using hσ, fun r ↦ ?_⟩
      simp [z, countTrueAuxAssign]
    refine ⟨⟨z, (hgs_iff z).mpr hz⟩, ?_⟩
    apply Subtype.ext
    simp [z]

/-- **Exact Ground-State Degeneracy of `CountTrue` (Section 4.1)**: For any satisfiable 3-SAT
formula `φ`, the ground-state degeneracy of `countTrueQubo φ` equals the exact number of
satisfying assignments of `φ` (matching `ChancellorJ5`, while using at most `min(m, n.choose 2)`
auxiliary bits). -/
theorem countTrueQubo_groundState_card {n : ℕ} (φ : ThreeFormula n) (hsat : φ.toCNF.Satisfiable) :
    Nat.card {z : Fin (n + (countTrueAuxPairs φ).length) → Bool //
        IsQuboGroundState (countTrueQubo φ) z} =
      Nat.card {σ : Fin n → Bool // φ.toCNF.eval σ = true} :=
  Nat.card_congr (Equiv.ofBijective _ (countTrueQubo_groundState_bijective φ hsat))

/-- Concrete auxiliary-bit savings and non-vacuity on the paper's 5-variable, 4-clause example
formula `Φ₀` (Eq. (1)): `CountTrue` needs only `2` auxiliary bits (strictly fewer than the `4`
required by Chancellor and AlgorithmQUBO), and admits a ground state recovering a satisfying
assignment. -/
theorem countTrue_examplePhi0_auxCount_and_nonvacuity :
    (countTrueAuxPairs examplePhi0).length = 2 ∧
      (countTrueAuxPairs examplePhi0).length < examplePhi0.length ∧
      ∃ z : Fin (5 + (countTrueAuxPairs examplePhi0).length) → Bool,
        IsQuboGroundState (countTrueQubo examplePhi0) z ∧
        examplePhi0.toCNF.eval (restrictVar z) = true := by
  have hlen : (countTrueAuxPairs examplePhi0).length = 2 := by
    decide
  refine ⟨hlen, by rw [hlen, examplePhi0_length]; omega, ?_⟩
  obtain ⟨z, hz⟩ := (countTrueQubo_satisfiable_iff examplePhi0).mp examplePhi0_satisfiable
  have hgs : IsQuboGroundState (countTrueQubo examplePhi0) z := by
    rw [isQuboGroundState_iff]
    intro y
    linarith [countTrueQubo_add_offset_nonneg examplePhi0 y]
  exact ⟨z, hgs, countTrueQubo_groundState_satisfies examplePhi0 examplePhi0_satisfiable hgs⟩

end Papers.arxiv_2312_11645
