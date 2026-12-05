module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaan Übi, Evald Übi, "A version of the
   simplex method for solving linear systems of inequalities and linear programming problems",
   arXiv:2305.03730 (v1), https://arxiv.org/abs/2305.03730. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Auxiliary Dual Problem and Simplex Tableau Method for Linear Inequality Systems

Formalization of Section 2 (equations `(1)`–`(3)`) and the simplex tableau framework of
Jaan Übi and Evald Übi, *A version of the simplex method for solving linear systems of
inequalities and linear programming problems* (`arXiv:2305.03730v1`).

## Main declarations

- `IsZeroObjPrimalOptimal`: auxiliary zero-objective primal LP `(2)` (`min 0 · x` subject to
  `A *ᵥ x ≥ b`, `0 ≤ x`).
- `IsAuxDualFeasible`, `IsAuxDualOptimal`: auxiliary dual LP `(3)` (`max b ⬝ᵥ y` subject to
  `Aᵀ *ᵥ y + s = 0`, `0 ≤ y`, `0 ≤ s`).
- `auxDual_zero_optimal_of_primalFeasible`, `auxDual_unbounded_of_infeasible`,
  `auxDual_unbounded_iff_infeasible`: equivalence between infeasibility of `(1)` and
  unboundedness of `(3)`, and zero optimal objective value when `(1)` is feasible.
- `SimplexTableau`, `initialTableau`, `SimplexTableau.extractedPrimal`,
  `SimplexTableau.pivotStep`, `IsBasicTableau`: simplex tableau representation for `(3)`.
- `IsBasicTableau.isIneqPrimalFeasible_extractedPrimal_iff`: non-positivity of the `w`-row
  characterizes primal feasibility of the extracted vector `x`.
- `IsBasicTableau.auxDual_unbounded_of_unboundedColumn`: a positive `w`-row entry with a
  non-positive column certifies dual unboundedness and primal infeasibility.

## Source correspondence

- `main.tex`, Section 2 (`main.tex:70-98`), equations `(1)`–`(3)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_03730

open scoped Matrix

/-! ### Auxiliary primal and dual formulations (equations (1)–(3)) -/

section AuxLP
variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Optimality for the auxiliary zero-objective linear program `(2)`:
`min { 0 ⬝ᵥ x | A *ᵥ x ≥ b, 0 ≤ x }`. -/
def IsZeroObjPrimalOptimal (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  LinearProgramming.IsIneqPrimalOptimal A b 0 x

lemma isZeroObjPrimalOptimal_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsZeroObjPrimalOptimal A b x = LinearProgramming.IsIneqPrimalOptimal A b 0 x := by
  rw [IsZeroObjPrimalOptimal]

@[simp] lemma isZeroObjPrimalOptimal_iff {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsZeroObjPrimalOptimal A b x ↔ LinearProgramming.IsIneqPrimalFeasible A b x := by
  simp [IsZeroObjPrimalOptimal, LinearProgramming.isIneqPrimalOptimal_iff]

end AuxLP

section AuxDualDefs
variable {m n R : Type*} [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Feasibility for the auxiliary dual linear program `(3)` with explicit slack variables `s`:
`Aᵀ *ᵥ y + s = 0`, `0 ≤ y`, and `0 ≤ s`. -/
def IsAuxDualFeasible (A : Matrix m n R) (y : m → R) (s : n → R) : Prop :=
  (∀ j, (Aᵀ *ᵥ y) j + s j = 0) ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ s j)

lemma isAuxDualFeasible_def (A : Matrix m n R) (y : m → R) (s : n → R) :
    IsAuxDualFeasible A y s =
      ((∀ j, (Aᵀ *ᵥ y) j + s j = 0) ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ s j)) := by
  rw [IsAuxDualFeasible]

@[simp] lemma isAuxDualFeasible_iff {A : Matrix m n R} {y : m → R} {s : n → R} :
    IsAuxDualFeasible A y s ↔
      (∀ j, (Aᵀ *ᵥ y) j + s j = 0) ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ s j) := .rfl

/-- Optimality for the auxiliary dual linear program `(3)`: `(y, s)` is feasible and maximizes
`b ⬝ᵥ y` over all feasible `(y', s')`. -/
def IsAuxDualOptimal (A : Matrix m n R) (b : m → R) (y : m → R) (s : n → R) : Prop :=
  IsAuxDualFeasible A y s ∧ ∀ y' s', IsAuxDualFeasible A y' s' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isAuxDualOptimal_def (A : Matrix m n R) (b : m → R) (y : m → R) (s : n → R) :
    IsAuxDualOptimal A b y s =
      (IsAuxDualFeasible A y s ∧ ∀ y' s', IsAuxDualFeasible A y' s' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := by
  rw [IsAuxDualOptimal]

@[simp] lemma isAuxDualOptimal_iff {A : Matrix m n R} {b : m → R} {y : m → R} {s : n → R} :
    IsAuxDualOptimal A b y s ↔
      IsAuxDualFeasible A y s ∧ ∀ y' s', IsAuxDualFeasible A y' s' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := .rfl

/-- The trivial solution `(y, s) = (0, 0)` is always feasible for the auxiliary dual problem `(3)`.
-/
theorem zero_isAuxDualFeasible (A : Matrix m n R) : IsAuxDualFeasible A 0 0 := by
  simp [IsAuxDualFeasible]

end AuxDualDefs

section AuxDualityRing
variable {m n R : Type*} [Fintype m] [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- Elimination of slack variables `s`: `y` admits `s` with `IsAuxDualFeasible A y s` iff `y` is
inequality-form dual feasible for zero cost (`Aᵀ *ᵥ y ≤ 0`, `0 ≤ y`). -/
theorem exists_slack_isAuxDualFeasible_iff (A : Matrix m n R) (y : m → R) :
    (∃ s, IsAuxDualFeasible A y s) ↔ LinearProgramming.IsIneqDualFeasible A 0 y := by
  refine ⟨fun ⟨s, heq, hy, hs⟩ ↦ ⟨fun j ↦ ?_, hy⟩, fun ⟨hle, hy⟩ ↦ ⟨-(Aᵀ *ᵥ y), ?_, hy, ?_⟩⟩
  · have h := heq j
    have hsj := hs j
    have h1 : (Aᵀ *ᵥ y) j = -s j := eq_neg_of_add_eq_zero_left h
    rw [h1]
    exact neg_nonpos.mpr hsj
  · intro j; simp
  · intro j
    rw [Pi.neg_apply]
    exact neg_nonneg.mpr (hle j)

variable [Fintype n]

/-- Weak duality bound for `(3)`: whenever `(1)` admits a feasible solution `x`, every dual
feasible `(y, s)` has objective value `b ⬝ᵥ y ≤ 0`. -/
theorem auxDual_dotProduct_nonpos_of_primalFeasible {A : Matrix m n R} {b : m → R} {x : n → R}
    {y : m → R} {s : n → R} (hx : LinearProgramming.IsIneqPrimalFeasible A b x)
    (hy : IsAuxDualFeasible A y s) : b ⬝ᵥ y ≤ 0 := by
  have hy' : LinearProgramming.IsIneqDualFeasible A 0 y :=
    (exists_slack_isAuxDualFeasible_iff A y).mp ⟨s, hy⟩
  have hweak := LinearProgramming.ineq_weak_duality hx hy'
  simpa using hweak

/-- When system `(1)` has a feasible solution `x`, both `(2)` and `(3)` have optimal value `0`,
attained at `x` and `(0, 0)` respectively. -/
theorem auxDual_zero_optimal_of_primalFeasible {A : Matrix m n R} {b : m → R} {x : n → R}
    (hx : LinearProgramming.IsIneqPrimalFeasible A b x) :
    IsZeroObjPrimalOptimal A b x ∧ IsAuxDualOptimal A b 0 0 ∧
      (0 : n → R) ⬝ᵥ x = 0 ∧ b ⬝ᵥ (0 : m → R) = 0 := by
  refine ⟨isZeroObjPrimalOptimal_iff.mpr hx, ⟨zero_isAuxDualFeasible A, fun y' s' hy' ↦ ?_⟩,
    by simp, by simp⟩
  simpa using auxDual_dotProduct_nonpos_of_primalFeasible hx hy'

end AuxDualityRing

section AuxDualityField
variable {m n K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def homCoeffMatrix [DecidableEq n] (A : Matrix m n K) (b : m → K) :
    Matrix ((m ⊕ n) ⊕ Unit) (n ⊕ Unit) K :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl (.inl i), .inl j => -A i j
    | .inl (.inl i), .inr () => b i
    | .inl (.inr j), .inl j' => if j = j' then -1 else 0
    | .inl (.inr _), .inr () => 0
    | .inr (), .inl _ => 0
    | .inr (), .inr () => -1

private def homTargetVec : n ⊕ Unit → K := Sum.elim 0 (fun _ ↦ 1)

private lemma homCoeffMatrix_mulVec_nonpos_imp_nonpos [Fintype n] [DecidableEq n]
    {A : Matrix m n K} {b : m → K}
    (hinfeas : ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x)
    (z : n ⊕ Unit → K) (hz : homCoeffMatrix A b *ᵥ z ≤ 0) :
    homTargetVec ⬝ᵥ z ≤ 0 := by
  have ht : 0 ≤ z (.inr ()) := by
    have h0 := hz (.inr ())
    simp only [Pi.zero_apply, homCoeffMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton, zero_mul,
      Finset.sum_const_zero, zero_add, neg_one_mul, Left.neg_nonpos_iff] at h0
    exact h0
  have hdot : homTargetVec ⬝ᵥ z = z (.inr ()) := by
    simp [homTargetVec, dotProduct, Fintype.sum_sum_type]
  rw [hdot]
  by_contra hpos
  push Not at hpos
  have hxnonneg : ∀ j, 0 ≤ z (.inl j) := by
    intro j
    have hj := hz (.inl (.inr j))
    simp only [Pi.zero_apply, homCoeffMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton, zero_mul, add_zero] at hj
    rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [Ne.symm hxj])
      (fun h ↦ False.elim (h (Finset.mem_univ j)))] at hj
    simp only [↓reduceIte, neg_one_mul, Left.neg_nonpos_iff] at hj
    exact hj
  let t := z (.inr ())
  refine hinfeas
    ⟨fun j ↦ t⁻¹ * z (.inl j), fun i ↦ ?_, fun j ↦ mul_nonneg (inv_nonneg.mpr ht) (hxnonneg j)⟩
  have hi := hz (.inl (.inl i))
  simp only [homCoeffMatrix, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton] at hi
  have hbi : b i * t ≤ ∑ j, A i j * z (.inl j) := by
    have : -(∑ j, A i j * z (.inl j)) + b i * t ≤ 0 := by
      simpa [neg_mul] using hi
    linarith
  have hmul : t⁻¹ * (b i * t) ≤ t⁻¹ * ∑ j, A i j * z (.inl j) :=
    mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr ht)
  have hleft : t⁻¹ * (b i * t) = b i := by
    rw [mul_comm (b i) t, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
  have hright : t⁻¹ * ∑ j, A i j * z (.inl j) = (A *ᵥ fun j ↦ t⁻¹ * z (.inl j)) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- **Dual unboundedness under primal infeasibility (Section 2)**: if the system `A *ᵥ x ≥ b, x ≥ 0`
has no solution, then the auxiliary dual LP `(3)` is unbounded above. -/
theorem auxDual_unbounded_of_infeasible [Fintype m] [Fintype n] {A : Matrix m n K} {b : m → K}
    (hinfeas : ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x) (M : K) :
    ∃ y s, IsAuxDualFeasible A y s ∧ M < b ⬝ᵥ y := by
  classical
  obtain ⟨u, hu0, hud⟩ := (Matrix.farkas_homogeneous (homCoeffMatrix A b) homTargetVec).mpr
    (homCoeffMatrix_mulVec_nonpos_imp_nonpos hinfeas)
  let y₀ : m → K := fun i ↦ u (.inl (.inl i))
  let s₀ : n → K := fun j ↦ u (.inl (.inr j))
  let w₀ : K := u (.inr ())
  have hfeas₀ : IsAuxDualFeasible A y₀ s₀ := by
    refine ⟨fun j ↦ ?_, fun i ↦ hu0 (.inl (.inl i)), fun j ↦ hu0 (.inl (.inr j))⟩
    have hj := congrFun hud (.inl j)
    simp only [homCoeffMatrix, homTargetVec, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Fintype.univ_punit,
      Finset.sum_singleton] at hj
    have hsum : (∑ i, -(A i j * u (.inl (.inl i)))) + (-u (.inl (.inr j))) = 0 := by
      simpa [neg_mul] using hj
    have hAy : (Aᵀ *ᵥ y₀) j = ∑ i, A i j * u (.inl (.inl i)) := by
      simp [y₀, Matrix.mulVec, dotProduct]
    have hneg : ∑ i, -(A i j * u (.inl (.inl i))) = -∑ i, A i j * u (.inl (.inl i)) :=
      Finset.sum_neg_distrib (f := fun i ↦ A i j * u (.inl (.inl i)))
    linarith
  have hb1 : 1 ≤ b ⬝ᵥ y₀ := by
    have h1 := congrFun hud (.inr ())
    simp only [homCoeffMatrix, homTargetVec, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inr, Fintype.univ_punit,
      Finset.sum_singleton, zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul] at h1
    have hw₀ : 0 ≤ u (.inr ()) := hu0 (.inr ())
    have hby : b ⬝ᵥ y₀ = ∑ i, b i * u (.inl (.inl i)) := by
      simp [y₀, dotProduct]
    linarith
  let t : K := max 0 M + 1
  have ht : 0 < t := by
    have : 0 ≤ max 0 M := le_max_left 0 M
    linarith
  refine ⟨t • y₀, t • s₀, ?_, ?_⟩
  · refine ⟨fun j ↦ ?_, fun i ↦ mul_nonneg ht.le (hfeas₀.2.1 i),
      fun j ↦ mul_nonneg ht.le (hfeas₀.2.2 j)⟩
    have hmul : (Aᵀ *ᵥ (t • y₀)) j + (t • s₀) j = t * ((Aᵀ *ᵥ y₀) j + s₀ j) := by
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [hmul, hfeas₀.1 j, mul_zero]
  · have hby : b ⬝ᵥ (t • y₀) = t * (b ⬝ᵥ y₀) := dotProduct_smul t b y₀
    rw [hby]
    have hle1 : t * 1 ≤ t * (b ⬝ᵥ y₀) := mul_le_mul_of_nonneg_left hb1 ht.le
    have hM : M < t := by
      have : M ≤ max 0 M := le_max_right 0 M
      linarith
    linarith

/-- Exact dichotomy for Section 2: the auxiliary dual problem `(3)` is unbounded above iff the
primal system `(1)` (`A *ᵥ x ≥ b, x ≥ 0`) has no solution. -/
theorem auxDual_unbounded_iff_infeasible [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    (∀ M : K, ∃ y s, IsAuxDualFeasible A y s ∧ M < b ⬝ᵥ y) ↔
      ¬ ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x := by
  refine ⟨fun hunb ⟨x, hx⟩ ↦ ?_, auxDual_unbounded_of_infeasible⟩
  obtain ⟨y, s, hy, hgt⟩ := hunb 0
  linarith [auxDual_dotProduct_nonpos_of_primalFeasible hx hy]

end AuxDualityField

/-! ### Simplex tableau representation and pivot invariance -/

section TableauDefs
variable (m n K : Type*)

/-- A simplex tableau for the auxiliary dual problem `(3)`, consisting of the `w`-row (`wRow`) and
`n` constraint rows (`mat`) indexed by `m ⊕ n` (`y`-columns on `.inl`, `s`-columns on `.inr`). -/
@[ext]
structure SimplexTableau where
  /-- Objective (`w`) row of reduced costs. -/
  wRow : m ⊕ n → K
  /-- Constraint rows of the tableau. -/
  mat : Matrix n (m ⊕ n) K

end TableauDefs

section TableauOps
variable {m n K : Type*}

/-- Initial simplex tableau `T₀` for `(3)` with `w`-row `(b, 0)` and constraint matrix `[Aᵀ | Iₙ]`.
-/
@[expose] def initialTableau [Zero K] [One K] [DecidableEq n] (A : Matrix m n K) (b : m → K) :
    SimplexTableau m n K where
  wRow := Sum.elim b 0
  mat := Matrix.of fun j col ↦
    match col with
    | .inl i => A i j
    | .inr j' => if j = j' then 1 else 0

lemma initialTableau_wRow_apply [Zero K] [One K] [DecidableEq n] (A : Matrix m n K) (b : m → K)
    (col : m ⊕ n) : (initialTableau A b).wRow col = Sum.elim b 0 col := rfl
lemma initialTableau_wRow_inl [Zero K] [One K] [DecidableEq n] (A : Matrix m n K) (b : m → K)
    (i : m) : (initialTableau A b).wRow (.inl i) = b i := rfl
lemma initialTableau_wRow_inr [Zero K] [One K] [DecidableEq n] (A : Matrix m n K) (b : m → K)
    (j : n) : (initialTableau A b).wRow (.inr j) = 0 := rfl
lemma initialTableau_mat_apply [Zero K] [One K] [DecidableEq n] (A : Matrix m n K) (b : m → K)
    (j : n) (col : m ⊕ n) : (initialTableau A b).mat j col =
      match col with | .inl i => A i j | .inr j' => if j = j' then 1 else 0 := rfl
@[simp] lemma initialTableau_mat_inl [Zero K] [One K] [DecidableEq n] (A : Matrix m n K)
    (b : m → K) (j : n) (i : m) : (initialTableau A b).mat j (.inl i) = A i j := rfl
@[simp] lemma initialTableau_mat_inr [Zero K] [One K] [DecidableEq n] (A : Matrix m n K)
    (b : m → K) (j j' : n) : (initialTableau A b).mat j (.inr j') = if j = j' then 1 else 0 := rfl

/-- Primal candidate vector `x` read from the negated `s`-columns of the `w`-row (`xⱼ = -w_{m+j}`).
-/
@[expose] def SimplexTableau.extractedPrimal [Neg K] (T : SimplexTableau m n K) : n → K :=
  fun j ↦ -T.wRow (.inr j)

lemma SimplexTableau.extractedPrimal_def [Neg K] (T : SimplexTableau m n K) (j : n) :
    T.extractedPrimal j = -T.wRow (.inr j) := rfl

/-- One Gauss–Jordan / simplex pivot step on row `r` and column `pCol`. -/
@[expose] def SimplexTableau.pivotStep [Div K] [Mul K] [Sub K] [DecidableEq n]
    (T : SimplexTableau m n K) (r : n) (pCol : m ⊕ n) : SimplexTableau m n K where
  wRow col := T.wRow col - (T.wRow pCol / T.mat r pCol) * T.mat r col
  mat := Matrix.of fun j col ↦
    if j = r then T.mat r col / T.mat r pCol
    else T.mat j col - (T.mat j pCol / T.mat r pCol) * T.mat r col

@[simp] lemma SimplexTableau.pivotStep_wRow [Div K] [Mul K] [Sub K] [DecidableEq n]
    (T : SimplexTableau m n K) (r : n) (pCol col : m ⊕ n) :
    (T.pivotStep r pCol).wRow col = T.wRow col - (T.wRow pCol / T.mat r pCol) * T.mat r col := rfl
@[simp] lemma SimplexTableau.pivotStep_mat [Div K] [Mul K] [Sub K] [DecidableEq n]
    (T : SimplexTableau m n K) (r : n) (pCol : m ⊕ n) (j : n) (col : m ⊕ n) :
    (T.pivotStep r pCol).mat j col = if j = r then T.mat r col / T.mat r pCol
      else T.mat j col - (T.mat j pCol / T.mat r pCol) * T.mat r col := rfl

/-- Single-column `w`-row update adding `δ` at column `.inl i₀` while preserving `mat`. -/
@[expose] def SimplexTableau.updateWRowInl [Add K] [DecidableEq m]
    (T : SimplexTableau m n K) (i₀ : m) (δ : K) : SimplexTableau m n K where
  wRow col := match col with
    | .inl i => if i = i₀ then T.wRow (.inl i₀) + δ else T.wRow (.inl i)
    | .inr j => T.wRow (.inr j)
  mat := T.mat

@[simp] lemma SimplexTableau.updateWRowInl_wRow_inl [Add K] [DecidableEq m]
    (T : SimplexTableau m n K) (i₀ i : m) (δ : K) : (T.updateWRowInl i₀ δ).wRow (.inl i) =
      if i = i₀ then T.wRow (.inl i₀) + δ else T.wRow (.inl i) := rfl
@[simp] lemma SimplexTableau.updateWRowInl_wRow_inr [Add K] [DecidableEq m]
    (T : SimplexTableau m n K) (i₀ : m) (δ : K) (j : n) :
    (T.updateWRowInl i₀ δ).wRow (.inr j) = T.wRow (.inr j) := rfl
@[simp] lemma SimplexTableau.updateWRowInl_mat [Add K] [DecidableEq m]
    (T : SimplexTableau m n K) (i₀ : m) (δ : K) : (T.updateWRowInl i₀ δ).mat = T.mat := rfl

/-- Pivoting an updated tableau on a unit column `.inl i₀` with pivot row `r₀` leaves `mat`
unchanged. -/
theorem SimplexTableau.updateWRowInl_pivotStep_mat [DivisionRing K] [DecidableEq m] [DecidableEq n]
    {T : SimplexTableau m n K} {i₀ : m} {r₀ : n} (δ : K)
    (hcol : ∀ j, T.mat j (.inl i₀) = if j = r₀ then 1 else 0) :
    ((T.updateWRowInl i₀ δ).pivotStep r₀ (.inl i₀)).mat = T.mat := by
  ext j col
  simp only [SimplexTableau.pivotStep_mat, SimplexTableau.updateWRowInl_mat]
  by_cases hj : j = r₀
  · subst hj; simp [hcol j]
  · simp [hj, hcol j, hcol r₀]

/-- Invariant capturing a valid basic simplex tableau reachable from `initialTableau A b` via
invertible row operations with basic column map `basis : n → m ⊕ n`. -/
def IsBasicTableau [Fintype n] [CommRing K] [DecidableEq n]
    (A : Matrix m n K) (b : m → K) (T : SimplexTableau m n K) (basis : n → m ⊕ n) : Prop :=
  ∃ (u : n → K) (P Pinv : Matrix n n K), P * Pinv = 1 ∧
    (∀ col, T.wRow col =
      (initialTableau A b).wRow col - ∑ j, u j * (initialTableau A b).mat j col) ∧
    T.mat = P * (initialTableau A b).mat ∧
    (∀ j r, T.mat j (basis r) = if j = r then 1 else 0) ∧ (∀ r, T.wRow (basis r) = 0)

lemma isBasicTableau_def [Fintype n] [CommRing K] [DecidableEq n]
    (A : Matrix m n K) (b : m → K) (T : SimplexTableau m n K) (basis : n → m ⊕ n) :
    IsBasicTableau A b T basis = (∃ (u : n → K) (P Pinv : Matrix n n K), P * Pinv = 1 ∧
      (∀ col, T.wRow col =
        (initialTableau A b).wRow col - ∑ j, u j * (initialTableau A b).mat j col) ∧
      T.mat = P * (initialTableau A b).mat ∧
      (∀ j r, T.mat j (basis r) = if j = r then 1 else 0) ∧ (∀ r, T.wRow (basis r) = 0)) := by
  rw [IsBasicTableau]

/-- Lexicographically minimal leaving-row pivot selection rule over column ordering `cols`. -/
def IsLexMinPivotRow [Div K] [LinearOrder K] [Zero K] (T : SimplexTableau m n K)
    (cols : List (m ⊕ n)) (pCol : m ⊕ n) (r : n) : Prop :=
  0 < T.mat r pCol ∧ ∀ r' : n, 0 < T.mat r' pCol → r' ≠ r →
    List.Lex (· < ·) (cols.map fun c ↦ T.mat r c / T.mat r pCol)
      (cols.map fun c ↦ T.mat r' c / T.mat r' pCol)

lemma isLexMinPivotRow_def [Div K] [LinearOrder K] [Zero K] (T : SimplexTableau m n K)
    (cols : List (m ⊕ n)) (pCol : m ⊕ n) (r : n) :
    IsLexMinPivotRow T cols pCol r = (0 < T.mat r pCol ∧ ∀ r' : n, 0 < T.mat r' pCol → r' ≠ r →
      List.Lex (· < ·) (cols.map fun c ↦ T.mat r c / T.mat r pCol)
        (cols.map fun c ↦ T.mat r' c / T.mat r' pCol)) := by
  rw [IsLexMinPivotRow]

@[simp] lemma isLexMinPivotRow_iff [Div K] [LinearOrder K] [Zero K] {T : SimplexTableau m n K}
    {cols : List (m ⊕ n)} {pCol : m ⊕ n} {r : n} :
    IsLexMinPivotRow T cols pCol r ↔ 0 < T.mat r pCol ∧ ∀ r' : n, 0 < T.mat r' pCol → r' ≠ r →
      List.Lex (· < ·) (cols.map fun c ↦ T.mat r c / T.mat r pCol)
        (cols.map fun c ↦ T.mat r' c / T.mat r' pCol) := .rfl

end TableauOps

section TableauTheorems
variable {m n K : Type*} [Fintype n] [Field K] [DecidableEq n]

/-- The initial tableau `initialTableau A b` is a valid basic tableau with slack basis `Sum.inr`.
-/
theorem isBasicTableau_initialTableau (A : Matrix m n K) (b : m → K) :
    IsBasicTableau A b (initialTableau A b) Sum.inr := by
  refine ⟨0, 1, 1, Matrix.mul_one 1, fun col ↦ by simp, (Matrix.one_mul _).symm,
    fun j r ↦ rfl, fun r ↦ rfl⟩

/-- Every valid basic tableau satisfies `T.wRow (.inl i) = b i - (A *ᵥ T.extractedPrimal) i`. -/
theorem IsBasicTableau.wRow_inl_eq {A : Matrix m n K} {b : m → K} {T : SimplexTableau m n K}
    {basis : n → m ⊕ n} (hT : IsBasicTableau A b T basis) (i : m) :
    T.wRow (.inl i) = b i - (A *ᵥ T.extractedPrimal) i := by
  obtain ⟨u, _, _, _, hw, _, _, _⟩ := hT
  have hu : ∀ j, u j = T.extractedPrimal j := by
    intro j
    have hj := hw (.inr j)
    simp only [initialTableau, Sum.elim_inr, Pi.zero_apply, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_sub] at hj
    rw [SimplexTableau.extractedPrimal, hj, neg_neg]
  have hi := hw (.inl i)
  simp only [initialTableau, Sum.elim_inl, Matrix.of_apply] at hi
  rw [hi]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [hu j, mul_comm]

/-- A simplex pivot step on a nonzero pivot entry `T.mat r pCol ≠ 0` preserves `IsBasicTableau` and
updates the basis at `r` to `pCol`. -/
theorem IsBasicTableau.pivotStep {A : Matrix m n K} {b : m → K} {T : SimplexTableau m n K}
    {basis : n → m ⊕ n} (hT : IsBasicTableau A b T basis) {r : n} {pCol : m ⊕ n}
    (hpiv : T.mat r pCol ≠ 0) :
    IsBasicTableau A b (T.pivotStep r pCol) (Function.update basis r pCol) := by
  obtain ⟨u, P, Pinv, hPP, hw, hmat, hbas, hwbas⟩ := hT
  let E : Matrix n n K := Matrix.of fun j k ↦
    if j = r then (if k = r then (T.mat r pCol)⁻¹ else 0)
    else (if k = j then 1 else 0) - (if k = r then T.mat j pCol / T.mat r pCol else 0)
  let Einv : Matrix n n K := Matrix.of fun j k ↦
    if j = r then (if k = r then T.mat r pCol else 0)
    else (if k = j then 1 else 0) + (if k = r then T.mat j pCol else 0)
  have hE_mul : E * T.mat = (T.pivotStep r pCol).mat := by
    ext j col
    simp only [E, SimplexTableau.pivotStep, Matrix.mul_apply, Matrix.of_apply]
    by_cases hj : j = r
    · subst hj
      simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      rw [div_eq_mul_inv, mul_comm]
    · simp only [hj, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
  have hEEinv : E * Einv = 1 := by
    ext j k
    simp only [E, Einv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = r
    · subst hj
      simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      by_cases hk : k = j
      · subst hk; simp only [↓reduceIte]; exact inv_mul_cancel₀ hpiv
      · simp [hk, Ne.symm hk]
    · simp only [hj, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      by_cases hk : k = r
      · subst hk; simp only [hj, Ne.symm hj, ↓reduceIte]; rw [div_mul_cancel₀ _ hpiv]; ring
      · by_cases hjk : j = k
        · subst hjk; simp [hk]
        · simp [hk, hjk, Ne.symm hjk]
  refine ⟨fun j ↦ u j + (T.wRow pCol / T.mat r pCol) * P r j, E * P, Pinv * Einv,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP, Matrix.one_mul, hEEinv]
  · intro col
    have hrow_r : T.mat r col = ∑ j, P r j * (initialTableau A b).mat j col := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hmat r) col
    simp only [SimplexTableau.pivotStep]
    rw [hw col, hrow_r]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
  · rw [Matrix.mul_assoc, ← hmat, hE_mul]
  · intro j s
    simp only [SimplexTableau.pivotStep, Matrix.of_apply, Function.update_apply]
    by_cases hs : s = r
    · subst hs; simp only [↓reduceIte]
      by_cases hj : j = s
      · subst hj; simp only [↓reduceIte]; exact div_self hpiv
      · simp only [hj, ↓reduceIte]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpiv).symm
    · simp only [hs, ↓reduceIte]
      by_cases hj : j = r
      · subst hj; rw [hbas j s]; simp [Ne.symm hs]
      · simp only [hj, ↓reduceIte]; rw [hbas j s, hbas r s]; simp [Ne.symm hs]
  · intro s
    simp only [SimplexTableau.pivotStep, Function.update_apply]
    by_cases hs : s = r
    · subst hs; simp only [↓reduceIte]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpiv).symm
    · simp only [hs, ↓reduceIte]; rw [hwbas s, hbas r s]; simp [Ne.symm hs]

/-- Updating column `.inl i₀` of `wRow` by `δ` when `basis r₀ = .inl i₀` and re-pivoting on
`(r₀, .inl i₀)` yields a valid basic tableau for `Function.update b i₀ (b i₀ + δ)` with the same
basis. -/
theorem IsBasicTableau.updateWRowInl_pivotStep [DecidableEq m] {A : Matrix m n K} {b : m → K}
    {T : SimplexTableau m n K} {basis : n → m ⊕ n} (hT : IsBasicTableau A b T basis) (r₀ : n)
    (i₀ : m) (hbas : basis r₀ = .inl i₀) (δ : K) :
    IsBasicTableau A (Function.update b i₀ (b i₀ + δ))
      ((T.updateWRowInl i₀ δ).pivotStep r₀ (.inl i₀)) basis := by
  obtain ⟨u, P, Pinv, hPP, hw, hmat, hbasMat, hwbas⟩ := hT
  have hcol : ∀ j, T.mat j (.inl i₀) = if j = r₀ then 1 else 0 := fun j ↦ by
    rw [← hbas]; exact hbasMat j r₀
  have hmat' : ((T.updateWRowInl i₀ δ).pivotStep r₀ (.inl i₀)).mat = T.mat :=
    SimplexTableau.updateWRowInl_pivotStep_mat δ hcol
  have hw0 : T.wRow (.inl i₀) = 0 := by rw [← hbas]; exact hwbas r₀
  have hm1 : T.mat r₀ (.inl i₀) = 1 := by simpa using hcol r₀
  have hmat0 : (initialTableau A (Function.update b i₀ (b i₀ + δ))).mat =
      (initialTableau A b).mat := rfl
  refine ⟨fun j ↦ u j + δ * P r₀ j, P, Pinv, hPP, ?_, ?_, ?_, ?_⟩
  · intro col
    have hrow : T.mat r₀ col = ∑ j, P r₀ j * (initialTableau A b).mat j col := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hmat r₀) col
    have hupd : (T.updateWRowInl i₀ δ).wRow col =
        (initialTableau A (Function.update b i₀ (b i₀ + δ))).wRow col -
          ∑ j, u j * (initialTableau A b).mat j col := by
      cases col with
      | inl i =>
        by_cases hi : i = i₀
        · subst hi; simp [hw (.inl i), initialTableau_wRow_inl]; ring
        · simp [hi, hw (.inl i), initialTableau_wRow_inl]
      | inr j => exact hw (.inr j)
    simp only [SimplexTableau.pivotStep_wRow, SimplexTableau.updateWRowInl_wRow_inl,
      SimplexTableau.updateWRowInl_mat, ↓reduceIte, hw0, hm1, zero_add, div_one]
    rw [hupd, hrow, hmat0]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  · rw [hmat', hmat, hmat0]
  · intro j r; rw [hmat']; exact hbasMat j r
  · intro r
    simp only [SimplexTableau.pivotStep_wRow, SimplexTableau.updateWRowInl_wRow_inl,
      SimplexTableau.updateWRowInl_mat, ↓reduceIte, hw0, hm1, zero_add, div_one]
    by_cases hr : r = r₀
    · subst hr; simp [hbas, hw0, hm1]
    · have hne : basis r ≠ .inl i₀ := fun heq ↦ by
        have h0 : T.mat r₀ (basis r) = 0 := by simp [hbasMat r₀ r, Ne.symm hr]
        rw [heq, hm1] at h0; exact one_ne_zero h0
      have hwr : (T.updateWRowInl i₀ δ).wRow (basis r) = T.wRow (basis r) := by
        cases hbr : basis r with
        | inl i => simp [show i ≠ i₀ from fun h ↦ hne (hbr.trans (congrArg Sum.inl h))]
        | inr j => rfl
      rw [hwr, hwbas r, hbasMat r₀ r]; simp [Ne.symm hr]

section OrderedTableau
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Simplex optimality extraction theorem**: in any valid basic tableau for `(3)`, the `w`-row
is entrywise `≤ 0` iff `T.extractedPrimal` is a feasible solution to `A *ᵥ x ≥ b, x ≥ 0`. -/
theorem IsBasicTableau.isIneqPrimalFeasible_extractedPrimal_iff {A : Matrix m n K} {b : m → K}
    {T : SimplexTableau m n K} {basis : n → m ⊕ n} (hT : IsBasicTableau A b T basis) :
    (∀ col, T.wRow col ≤ 0) ↔ LinearProgramming.IsIneqPrimalFeasible A b T.extractedPrimal := by
  rw [Sum.forall, LinearProgramming.isIneqPrimalFeasible_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [hT.wRow_inl_eq i, sub_nonpos]
  · simp [SimplexTableau.extractedPrimal]

/-- **Simplex unboundedness certificate theorem**: if a valid basic tableau has a column `k` with
strictly positive `w`-row entry `0 < T.wRow k` and non-positive constraint entries `T.mat j k ≤ 0`
for all `j`, then the auxiliary dual problem `(3)` is unbounded above (and hence `A *ᵥ x ≥ b, x ≥ 0`
has no solution). -/
theorem IsBasicTableau.auxDual_unbounded_of_unboundedColumn [Fintype m]
    {A : Matrix m n K} {b : m → K} {T : SimplexTableau m n K} {basis : n → m ⊕ n}
    (hT : IsBasicTableau A b T basis) {k : m ⊕ n} (hwk : 0 < T.wRow k)
    (hcol : ∀ j, T.mat j k ≤ 0) (M : K) :
    ∃ y s, IsAuxDualFeasible A y s ∧ M < b ⬝ᵥ y := by
  classical
  obtain ⟨u, P, Pinv, hPP, hw, hmat, hbas, hwbas⟩ := hT
  let d : m ⊕ n → K := fun col ↦
    (if col = k then 1 else 0) - ∑ r : n, (if col = basis r then T.mat r k else 0)
  have hd_nonneg : ∀ col, 0 ≤ d col := by
    intro col
    simp only [d]
    by_cases hck : col = k
    · subst hck
      have hne : ∀ r, col ≠ basis r := by
        rintro r rfl
        linarith [hwbas r]
      simp [hne]
    · simp only [hck, ↓reduceIte, zero_sub]
      have hsum_nonpos : ∑ r : n, (if col = basis r then T.mat r k else 0) ≤ 0 := by
        refine Finset.sum_nonpos fun r _ ↦ ?_
        split_ifs
        · exact hcol r
        · exact le_rfl
      exact neg_nonneg.mpr hsum_nonpos
  have hTmat_d : ∀ j : n, ∑ col, T.mat j col * d col = 0 := by
    intro j
    simp only [d, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : n, (∑ col, if col = basis r then T.mat j col * T.mat r k else 0) =
        (if j = r then 1 else 0) * T.mat r k := by
      intro r
      rw [Finset.sum_ite_eq' Finset.univ (basis r) (fun c ↦ T.mat j c * T.mat r k)]
      simp [hbas j r]
    simp [hinner]
  have hT₀mat_d : ∀ j : n, ∑ col, (initialTableau A b).mat j col * d col = 0 := by
    intro j
    have hPinv : Pinv * T.mat = (initialTableau A b).mat := by
      calc Pinv * T.mat = Pinv * (P * (initialTableau A b).mat) := by rw [hmat]
        _ = (Pinv * P) * (initialTableau A b).mat := by rw [Matrix.mul_assoc]
        _ = _ := by
          have : Pinv * P = 1 := mul_eq_one_comm.mp hPP
          rw [this, Matrix.one_mul]
    have hrow : ∀ col, (initialTableau A b).mat j col = ∑ r, Pinv j r * T.mat r col := by
      intro col
      have := congrFun (congrFun hPinv j) col
      simpa [Matrix.mul_apply] using this.symm
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have : (∑ col, Pinv j r * T.mat r col * d col) = Pinv j r * ∑ col, T.mat r col * d col := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ ↦ by ring
    rw [this, hTmat_d r, mul_zero]
  have hT₀w_d : ∑ col, (initialTableau A b).wRow col * d col = T.wRow k := by
    have hTw : ∑ col, T.wRow col * d col = T.wRow k := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r : n, (∑ col, if col = basis r then T.wRow col * T.mat r k else 0) = 0 := by
        intro r
        rw [Finset.sum_ite_eq' Finset.univ (basis r) (fun c ↦ T.wRow c * T.mat r k)]
        simp [hwbas r]
      simp [hinner]
    have hrel : ∑ col, T.wRow col * d col =
        ∑ col, (initialTableau A b).wRow col * d col := by
      simp_rw [hw]
      simp only [sub_mul, Finset.sum_sub_distrib]
      have hzero : (∑ col, (∑ j, u j * (initialTableau A b).mat j col) * d col) = 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : (∑ col, u j * (initialTableau A b).mat j col * d col) =
            u j * ∑ col, (initialTableau A b).mat j col * d col := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ ↦ by ring
        rw [this, hT₀mat_d j, mul_zero]
      linarith
    linarith
  let y₀ : m → K := fun i ↦ d (.inl i)
  let s₀ : n → K := fun j ↦ d (.inr j)
  have hfeas₀ : IsAuxDualFeasible A y₀ s₀ := by
    refine ⟨fun j ↦ ?_, fun i ↦ hd_nonneg (.inl i), fun j ↦ hd_nonneg (.inr j)⟩
    have hj := hT₀mat_d j
    simp only [initialTableau, Matrix.of_apply, Fintype.sum_sum_type] at hj
    have hAy : (Aᵀ *ᵥ y₀) j = ∑ i, A i j * d (.inl i) := by
      simp [y₀, Matrix.mulVec, dotProduct]
    have hsj : s₀ j = ∑ j', (if j = j' then (1 : K) else 0) * d (.inr j') := by
      simp [s₀]
    linarith
  have hby₀ : b ⬝ᵥ y₀ = T.wRow k := by
    have h := hT₀w_d
    simp only [initialTableau, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
    simpa [y₀, dotProduct] using h
  let t : K := (max 0 M + 1) / T.wRow k
  have ht : 0 < t := div_pos (by linarith [le_max_left 0 M]) hwk
  refine ⟨t • y₀, t • s₀, ?_, ?_⟩
  · refine ⟨fun j ↦ ?_, fun i ↦ mul_nonneg ht.le (hfeas₀.2.1 i),
      fun j ↦ mul_nonneg ht.le (hfeas₀.2.2 j)⟩
    have hmul : (Aᵀ *ᵥ (t • y₀)) j + (t • s₀) j = t * ((Aᵀ *ᵥ y₀) j + s₀ j) := by
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [hmul, hfeas₀.1 j, mul_zero]
  · rw [dotProduct_smul, hby₀, smul_eq_mul]
    have hcancel : t * T.wRow k = max 0 M + 1 := div_mul_cancel₀ _ (ne_of_gt hwk)
    linarith [le_max_right 0 M]

end OrderedTableau
end TableauTheorems

/-- An inequality-form LP `min { c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0 }` is unbounded below iff `-c ⬝ᵥ x`
can be made arbitrarily large over the feasible region. -/
theorem lp_unboundedBelow_iff_forall_target {m n R : Type*} [Fintype n] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix m n R) (b : m → R) (c : n → R) :
    (∀ M : R, ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x ∧ c ⬝ᵥ x < M) ↔
      (∀ target : R, ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x ∧ target ≤ -(c ⬝ᵥ x)) := by
  refine ⟨fun h target ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨x, hx, hlt⟩ := h (-target)
    exact ⟨x, hx, le_neg.mp hlt.le⟩
  · obtain ⟨x, hx, hle⟩ := h (-M + 1)
    exact ⟨x, hx, by linarith⟩

end Papers.arxiv_2305_03730
