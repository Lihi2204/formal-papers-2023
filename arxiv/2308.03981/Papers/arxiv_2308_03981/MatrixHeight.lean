/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2308_03981.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Monoid
import TauCeti.NumberTheory.Height.Arakelov.Bounds
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Operator Height, Spectral Height, Diagonal Lemma, and Talamanca's Theorem for `arxiv-2308.03981`

This module establishes the core analytic and algebraic properties of Talamanca's operator height
`operatorHeight` and spectral height `spectralHeight` over `AlgebraicClosure ℚ`, proving
boundedness of the operator height supremum, the diagonal matrix identity, Talamanca's spectral
height theorem, descent of weighted operator and spectral heights to `ProjMat` and `ConjMat`,
and the divergence counterexample for the swapped archimedean/non-archimedean `h_2` display in
Section 5 of `arXiv:2308.03981`.

## Main declarations

* `euclideanLogHeight_mulVec_le_add`, `bddAbove_operatorHeight_range`,
  `euclideanLogHeight_mulVec_sub_le_operatorHeight`, `operatorHeight_nonneg`,
  `operatorHeight_zero`, `operatorHeight_one`, `operatorHeight_smul`, `operatorHeight_mul_le`:
  boundedness, nonnegativity, scaling invariance, and subadditivity of the operator height.
* `projOperatorHeight`, `weightedOperatorHeight`: operator height and `w`-weighted operator height
  descended to `ProjMat n`.
* `operatorHeight_diagonal`, `matDeg_diagonal`, `weightedOperatorHeight_diagonal`: exact formulas
  for the operator height, projective degree, and weighted operator height of diagonal matrices
  (Lemma `\label{diagonalop}`).
* `eigenvalues`, `multiset_ofFn_eigenvalues`, `exists_conj_upperTriangular`,
  `charpoly_roots_of_conjRel`: canonical eigenvalue tuple, upper-triangularization over
  `AlgebraicClosure ℚ`, and projective-conjugacy action on characteristic roots.
* `tendsto_operatorHeight_pow_div`, `spectralHeight_eq_projLogHeight_eigenvalues`: Talamanca's
  spectral height theorem `h_s(A) = lim_{k → ∞} h_op(A^k) / k = h(λ_1, ..., λ_n)`
  (Theorem `\label{Talamanca}`).
* `conjSpectralHeight`, `weightedSpectralHeight`: spectral height and `w`-weighted spectral height
  descended to `ConjMat n`.
* `not_summable_swapped_h2_one_one`: divergence of the literal non-archimedean sum in the swapped
  `h_2` formula evaluated at `(1, 1) ∈ ℚ²`.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`):
  * Section 1 (`\label{Intro}`):
    * Theorem (`\label{Talamanca}`): `tendsto_operatorHeight_pow_div`,
      `spectralHeight_eq_projLogHeight_eigenvalues`.
  * Section 5 (`\label{s}`): `conjSpectralHeight`, `weightedSpectralHeight`,
    `not_summable_swapped_h2_one_one`.
  * Section 6 (`\label{op}`): `projOperatorHeight`, `weightedOperatorHeight`;
    * Lemma (`\label{diagonalop}`): `operatorHeight_diagonal`, `matDeg_diagonal`,
      `weightedOperatorHeight_diagonal`.

## Formalization notes

In `main.tex` (Section 5, displayed formula for `h_2`), the
archimedean and non-archimedean summations are swapped; `not_summable_swapped_h2_one_one`
documents that the literal non-archimedean sum diverges at `(1, 1) ∈ ℚ²`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_03981

open Filter Height IntermediateField Matrix Module NumberField Polynomial
open scoped Topology

/-! ### Boundedness and basic properties of `operatorHeight` -/

/-- Applying a matrix `A ∈ M_{m × n}(ℚ̄)` to a vector `x ∈ ℚ̄^n` increases the Euclidean
logarithmic height `h_2` by at most the Euclidean logarithmic height of the entry tuple of `A`. -/
theorem euclideanLogHeight_mulVec_le_add {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (AlgebraicClosure ℚ)) (x : Fin n → AlgebraicClosure ℚ) :
    euclideanLogHeight (A.mulVec x) ≤
      euclideanLogHeight (fun p : Fin m × Fin n ↦ A p.1 p.2) + euclideanLogHeight x := by
  by_cases hAx : A.mulVec x = 0
  · rw [hAx, euclideanLogHeight_zero]
    exact add_nonneg (euclideanLogHeight_nonneg _) (euclideanLogHeight_nonneg _)
  have hx : x ≠ 0 := fun h ↦ hAx (by rw [h, Matrix.mulVec_zero])
  have hA : (fun p : Fin m × Fin n ↦ A p.1 p.2) ≠ 0 := fun h ↦
    hAx (by have hA0 : A = 0 := Matrix.ext fun i j ↦ congrFun h (i, j); simp [hA0])
  obtain ⟨E, _, y, hy⟩ := TauCeti.exists_numberField_comp
    (x := Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) x)
    fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
  let AE : Fin m × Fin n → E := fun p ↦ y (Sum.inl p)
  let xE : Fin n → E := fun j ↦ y (Sum.inr j)
  let AxE : Fin m → E := fun i ↦ ∑ j, AE (i, j) * xE j
  have hAE_map : algebraMap E (AlgebraicClosure ℚ) ∘ AE = fun p ↦ A p.1 p.2 :=
    funext fun p ↦ congrFun hy (Sum.inl p)
  have hxE_map : algebraMap E (AlgebraicClosure ℚ) ∘ xE = x :=
    funext fun j ↦ congrFun hy (Sum.inr j)
  have hAE_at (p : Fin m × Fin n) : algebraMap E (AlgebraicClosure ℚ) (AE p) = A p.1 p.2 :=
    congrFun hAE_map p
  have hxE_at (j : Fin n) : algebraMap E (AlgebraicClosure ℚ) (xE j) = x j :=
    congrFun hxE_map j
  have hAxE_map : algebraMap E (AlgebraicClosure ℚ) ∘ AxE = A.mulVec x := by
    funext i
    simp only [Function.comp_apply, AxE, map_sum, map_mul, Matrix.mulVec, dotProduct,
      hAE_at, hxE_at]
  have hAE_ne : AE ≠ 0 := fun h ↦ hA (by rw [← hAE_map, h]; ext p; simp)
  have hxE_ne : xE ≠ 0 := fun h ↦ hx (by rw [← hxE_map, h]; ext j; simp)
  have hAxE_ne : AxE ≠ 0 := fun h ↦ hAx (by rw [← hAxE_map, h]; ext i; simp)
  have hrpow := Real.rpow_le_rpow (TauCeti.arakelovMulHeight_nonneg AxE)
    (TauCeti.arakelovMulHeight_linearMap_apply_le AE xE)
    (show (0 : ℝ) ≤ (1 : ℝ) / finrank ℚ E by positivity)
  rw [Real.mul_rpow (TauCeti.arakelovMulHeight_nonneg AE)
    (TauCeti.arakelovMulHeight_nonneg xE),
    TauCeti.arakelovMulHeight_eq_height2 AxE, TauCeti.arakelovMulHeight_eq_height2 AE,
    TauCeti.arakelovMulHeight_eq_height2 xE,
    ite_eq_right hAxE_ne, ite_eq_right hAE_ne, ite_eq_right hxE_ne] at hrpow
  have habs : TauCeti.absoluteHeight2 (A.mulVec x) ≤
      TauCeti.absoluteHeight2 (fun p : Fin m × Fin n ↦ A p.1 p.2) *
        TauCeti.absoluteHeight2 x := by
    rw [← hAxE_map, ← hAE_map, ← hxE_map, RingHom.absoluteHeight2_comp,
      RingHom.absoluteHeight2_comp, RingHom.absoluteHeight2_comp,
      TauCeti.absoluteHeight2_eq, TauCeti.absoluteHeight2_eq, TauCeti.absoluteHeight2_eq]
    exact hrpow
  rw [euclideanLogHeight_def, euclideanLogHeight_def, euclideanLogHeight_def,
    ← Real.log_mul (TauCeti.absoluteHeight2_pos_iff.mpr hA).ne'
      (TauCeti.absoluteHeight2_pos_iff.mpr hx).ne']
  exact Real.log_le_log (TauCeti.absoluteHeight2_pos_iff.mpr hAx) habs

/-- The set of differences `h_2(A x) - h_2(x)` defining `operatorHeight A` is bounded above. -/
theorem bddAbove_operatorHeight_range {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    BddAbove (Set.range fun x : Fin n → AlgebraicClosure ℚ ↦
      euclideanLogHeight (A.mulVec x) - euclideanLogHeight x) :=
  ⟨euclideanLogHeight (fun p : Fin n × Fin n ↦ A p.1 p.2), by
    rintro _ ⟨x, rfl⟩; linarith [euclideanLogHeight_mulVec_le_add A x]⟩

/-- The operator height of `A` is bounded above by the Euclidean logarithmic height of its
entries. -/
theorem operatorHeight_le_euclideanLogHeight {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    operatorHeight A ≤ euclideanLogHeight (fun p : Fin n × Fin n ↦ A p.1 p.2) := by
  rw [operatorHeight_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
    hx ▸ by linarith [euclideanLogHeight_mulVec_le_add A x]

/-- Pointwise defining upper bound: `h_2(A x) - h_2(x) ≤ h_op(A)` for all `x ∈ ℚ̄^n`. -/
theorem euclideanLogHeight_mulVec_sub_le_operatorHeight {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) (x : Fin n → AlgebraicClosure ℚ) :
    euclideanLogHeight (A.mulVec x) - euclideanLogHeight x ≤ operatorHeight A := by
  rw [operatorHeight_def]; exact le_csSup (bddAbove_operatorHeight_range A) ⟨x, rfl⟩

/-- Additive form of the operator-height bound: `h_2(A x) ≤ h_op(A) + h_2(x)`. -/
theorem euclideanLogHeight_mulVec_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) (x : Fin n → AlgebraicClosure ℚ) :
    euclideanLogHeight (A.mulVec x) ≤ operatorHeight A + euclideanLogHeight x := by
  linarith [euclideanLogHeight_mulVec_sub_le_operatorHeight A x]

/-- The operator height is nonnegative. -/
theorem operatorHeight_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    0 ≤ operatorHeight A := by
  simpa using euclideanLogHeight_mulVec_sub_le_operatorHeight A 0

/-- The operator height of the zero matrix is `0`. -/
@[simp]
theorem operatorHeight_zero {n : ℕ} :
    operatorHeight (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) = 0 := by
  refine le_antisymm ?_ (operatorHeight_nonneg 0)
  rw [operatorHeight_def]
  refine csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ ?_
  simp only [Matrix.zero_mulVec, euclideanLogHeight_zero, zero_sub, neg_nonpos]
  exact euclideanLogHeight_nonneg x

/-- The operator height of the identity matrix is `0`. -/
@[simp]
theorem operatorHeight_one {n : ℕ} :
    operatorHeight (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) = 0 := by
  refine le_antisymm ?_ (operatorHeight_nonneg 1)
  rw [operatorHeight_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ by simp

/-- Nonzero scalar multiplication preserves `operatorHeight`. -/
@[simp]
theorem operatorHeight_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    operatorHeight (c • A) = operatorHeight A := by
  rw [operatorHeight_def, operatorHeight_def]
  congr 1; ext r
  simp only [Set.mem_range, Matrix.smul_mulVec, euclideanLogHeight_smul _ hc]

/-- Subadditivity of the operator height: `h_op(A B) ≤ h_op(A) + h_op(B)`. -/
theorem operatorHeight_mul_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    operatorHeight (A * B) ≤ operatorHeight A + operatorHeight B := by
  rw [operatorHeight_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [← Matrix.mulVec_mulVec]
  linarith [euclideanLogHeight_mulVec_sub_le_operatorHeight A (B.mulVec x),
    euclideanLogHeight_mulVec_sub_le_operatorHeight B x]

/-- For `n ≥ 1`, the operator height of `A ∈ M_n(ℚ̄)` is bounded above by `log n` plus the
projective Weil height of its entry tuple. -/
theorem operatorHeight_le_projLogHeight_add_log {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    operatorHeight A ≤
      Real.log (n : ℝ) + projLogHeight (fun p : Fin n × Fin n ↦ A p.1 p.2) := by
  refine (operatorHeight_le_euclideanLogHeight A).trans ?_
  by_cases hA : (fun p : Fin n × Fin n ↦ A p.1 p.2) = 0
  · rw [hA, euclideanLogHeight_zero, projLogHeight_zero, add_zero]
    exact Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hcomp := TauCeti.absoluteHeight2_le_sqrt_natCard_mul_absoluteProjectiveTupleHeight
    (fun p : Fin n × Fin n ↦ A p.1 p.2)
  have hcard : √(Nat.card (Fin n × Fin n) : ℝ) = (n : ℝ) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg n)]
  rw [hcard] at hcomp
  rw [euclideanLogHeight_def, projLogHeight_def,
    ← Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
      (TauCeti.absoluteProjectiveTupleHeight_pos _).ne']
  exact Real.log_le_log (TauCeti.absoluteHeight2_pos_iff.mpr hA) hcomp

/-- Operator height descended to the projective matrix quotient `ProjMat n`. -/
noncomputable def projOperatorHeight {n : ℕ} (q : ProjMat n) : ℝ :=
  sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
    mkProj A = q ∧ operatorHeight A = r}

theorem projOperatorHeight_def {n : ℕ} (q : ProjMat n) :
    projOperatorHeight q = sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkProj A = q ∧ operatorHeight A = r} := by rfl

@[simp]
theorem projOperatorHeight_mkProj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    projOperatorHeight (mkProj A) = operatorHeight A := by
  rw [projOperatorHeight_def]
  have hset : {r : ℝ | ∃ B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkProj B = mkProj A ∧ operatorHeight B = r} = {operatorHeight A} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨A, rfl, h.symm⟩⟩
    rintro ⟨B, hBA, rfl⟩
    have hrel : ProjRel n B A := mkProj_eq.mp hBA
    rw [projRel_def] at hrel
    obtain ⟨c, rfl⟩ := hrel
    exact (operatorHeight_smul B c.ne_zero).symm
  rw [hset, csSup_singleton]

/-- The projective operator height is nonnegative. -/
theorem projOperatorHeight_nonneg {n : ℕ} (q : ProjMat n) : 0 ≤ projOperatorHeight q := by
  rw [projOperatorHeight_def]
  exact Real.sSup_nonneg fun _ ⟨A, _, h⟩ ↦ h ▸ operatorHeight_nonneg A

/-- The `w`-weighted operator height `h_op^w([A]) = w(deg(A)) · h_op(A)` on `ProjMat n`. -/
noncomputable def weightedOperatorHeight {n : ℕ} (w : ℕ → ℝ) (q : ProjMat n) : ℝ :=
  w (projMatDeg q) * projOperatorHeight q

theorem weightedOperatorHeight_def {n : ℕ} (w : ℕ → ℝ) (q : ProjMat n) :
    weightedOperatorHeight w q = w (projMatDeg q) * projOperatorHeight q := by rfl

@[simp]
theorem weightedOperatorHeight_mkProj {n : ℕ} (w : ℕ → ℝ)
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    weightedOperatorHeight w (mkProj A) = w (matDeg A) * operatorHeight A := by
  rw [weightedOperatorHeight_def, projMatDeg_mkProj, projOperatorHeight_mkProj]

/-! ### Diagonal matrices: Lemma `\label{diagonalop}` -/

private theorem arakelovMulHeight_mul_le_mulHeight_mul {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {a x : Fin n → K} (ha : a ≠ 0) (hx : x ≠ 0) (hax : (fun i ↦ a i * x i) ≠ 0) :
    TauCeti.arakelovMulHeight (fun i ↦ a i * x i) ≤
      Height.mulHeight a * TauCeti.arakelovMulHeight x := by
  have hne : Nonempty (Fin n) := let ⟨i, _⟩ := Function.ne_iff.mp ha; ⟨i⟩
  rw [TauCeti.arakelovMulHeight_eq hax, NumberField.mulHeight_eq ha,
    TauCeti.arakelovMulHeight_eq hx, mul_mul_mul_comm]
  apply mul_le_mul
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ ?_
    have hM_nn : 0 ≤ ⨆ j, w (a j) := Real.iSup_nonneg_of_nonnegHomClass w a
    have hsum : ∑ i : Fin n, ‖w.embedding (a i * x i)‖ ^ 2 ≤
        (⨆ j, w (a j)) ^ 2 * ∑ i : Fin n, ‖w.embedding (x i)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_mul, norm_mul, mul_pow, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (apply_nonneg w _) (Finite.le_ciSup_of_le i le_rfl) 2) (sq_nonneg _)
    convert
      (calc (∑ i : Fin n, ‖w.embedding (a i * x i)‖ ^ 2) ^ ((w.mult : ℝ) / 2)
          ≤ ((⨆ j, w (a j)) ^ 2 * ∑ i : Fin n, ‖w.embedding (x i)‖ ^ 2) ^ ((w.mult : ℝ) / 2) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum (by positivity)
        _ = ((⨆ j, w (a j)) ^ 2) ^ ((w.mult : ℝ) / 2) *
            (∑ i : Fin n, ‖w.embedding (x i)‖ ^ 2) ^ ((w.mult : ℝ) / 2) :=
            Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (⨆ j, w (a j)) ^ w.mult *
            (∑ i : Fin n, ‖w.embedding (x i)‖ ^ 2) ^ ((w.mult : ℝ) / 2) := by
            congr 1
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_nn, Nat.cast_ofNat,
              mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]) using 2
    · exact Finset.sum_congr
        (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
    · congr 1
      exact Finset.sum_congr
        (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
  · rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport_iSup ha)
      (NumberField.FinitePlace.hasFiniteMulSupport_iSup hx)]
    refine finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport_iSup hax)
      (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
      ((NumberField.FinitePlace.hasFiniteMulSupport_iSup ha).mul
        (NumberField.FinitePlace.hasFiniteMulSupport_iSup hx)) fun v ↦
      ciSup_le fun i ↦ by
        rw [map_mul]
        exact mul_le_mul (Finite.le_ciSup_of_le i le_rfl) (Finite.le_ciSup_of_le i le_rfl)
          (apply_nonneg v _) (Real.iSup_nonneg_of_nonnegHomClass v _)
  · exact finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
      (Real.iSup_nonneg_of_nonnegHomClass _ _) _)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)

private theorem iSup_pow_eq_iSup_pow {n : ℕ} [Nonempty (Fin n)] (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (m : ℕ) : (⨆ i, f i ^ m) = (⨆ i, f i) ^ m := by
  refine le_antisymm
    (ciSup_le fun i ↦ pow_le_pow_left₀ (hf i) (Finite.le_ciSup_of_le i le_rfl) m) ?_
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := f)
  rw [← hi₀]; exact Finite.le_ciSup_of_le i₀ le_rfl

private theorem tendsto_sum_pow_div_sum_pow {n : ℕ} [Nonempty (Fin n)] (t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hM_pos : 0 < ⨆ i, t i) :
    Filter.Tendsto
      (fun k : ℕ ↦ (∑ i : Fin n, t i ^ (2 * (k + 1))) / (∑ i : Fin n, t i ^ (2 * k)))
      Filter.atTop (nhds ((⨆ i, t i) ^ 2)) := by
  classical
  set M : ℝ := ⨆ i, t i
  have hM0 : M ≠ 0 := hM_pos.ne'
  let c : ℝ := ∑ i : Fin n, if t i = M then (1 : ℝ) else 0
  have hc_pos : 0 < c := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := t)
    have hle : (1 : ℝ) ≤ c :=
      (by simp [hi₀, M] : (1 : ℝ) = if t i₀ = M then 1 else 0).trans_le
        (Finset.single_le_sum (f := fun i ↦ if t i = M then (1 : ℝ) else 0)
          (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀))
    linarith
  have hterm (i : Fin n) (s : ℕ) :
      Filter.Tendsto (fun k : ℕ ↦ (t i / M) ^ (2 * (k + s))) Filter.atTop
        (nhds (if t i = M then (1 : ℝ) else 0)) := by
    by_cases heq : t i = M
    · simp only [heq, div_self hM0, one_pow, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [heq, ↓reduceIte]
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (ht i) hM_pos.le)
        ((div_lt_one hM_pos).mpr (lt_of_le_of_ne (Finite.le_ciSup_of_le i le_rfl) heq))
      exact hpow.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hnum : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin n, (t i / M) ^ (2 * (k + 1)))
      Filter.atTop (nhds c) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hterm i 1
  have hden : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin n, (t i / M) ^ (2 * k))
      Filter.atTop (nhds c) := by
    simpa only [add_zero] using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i 0
  have hquot : Filter.Tendsto (fun k : ℕ ↦ M ^ 2 * ((∑ i : Fin n, (t i / M) ^ (2 * (k + 1))) /
      (∑ i : Fin n, (t i / M) ^ (2 * k)))) Filter.atTop (nhds (M ^ 2)) := by
    simpa [div_self hc_pos.ne'] using (hnum.div hden hc_pos.ne').const_mul (M ^ 2)
  refine hquot.congr fun k ↦ ?_
  have hdiv (m : ℕ) : ∑ i : Fin n, (t i / M) ^ m = (∑ i : Fin n, t i ^ m) / M ^ m := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ div_pow (t i) M m
  rw [hdiv, hdiv, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
  field_simp [pow_ne_zero (2 * k) hM0, hM0]

/-- The operator height of a diagonal matrix equals the projective Weil height of its diagonal
entries. -/
theorem operatorHeight_diagonal {n : ℕ} (a : Fin n → AlgebraicClosure ℚ) :
    operatorHeight (Matrix.diagonal a) = projLogHeight a := by
  by_cases ha : a = 0
  · subst ha; simp
  have hne : Nonempty (Fin n) := let ⟨i, _⟩ := Function.ne_iff.mp ha; ⟨i⟩
  refine le_antisymm ?_ ?_
  · rw [operatorHeight_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hax : (Matrix.diagonal a).mulVec x = 0
    · rw [hax, euclideanLogHeight_zero, zero_sub]
      linarith [euclideanLogHeight_nonneg x, projLogHeight_nonneg a]
    have hx : x ≠ 0 := fun h ↦ hax (by rw [h, Matrix.mulVec_zero])
    obtain ⟨E, _, y, hy⟩ := TauCeti.exists_numberField_comp (x := Sum.elim a x) fun _ ↦
      Algebra.IsAlgebraic.isAlgebraic _
    let aE : Fin n → E := fun i ↦ y (Sum.inl i)
    let xE : Fin n → E := fun i ↦ y (Sum.inr i)
    let axE : Fin n → E := fun i ↦ aE i * xE i
    have haE_map : algebraMap E (AlgebraicClosure ℚ) ∘ aE = a :=
      funext fun i ↦ congrFun hy (Sum.inl i)
    have hxE_map : algebraMap E (AlgebraicClosure ℚ) ∘ xE = x :=
      funext fun i ↦ congrFun hy (Sum.inr i)
    have haxE_map : algebraMap E (AlgebraicClosure ℚ) ∘ axE = (Matrix.diagonal a).mulVec x := by
      funext i
      have h1 : algebraMap E (AlgebraicClosure ℚ) (aE i) = a i := congrFun haE_map i
      have h2 : algebraMap E (AlgebraicClosure ℚ) (xE i) = x i := congrFun hxE_map i
      simp only [Function.comp_apply, axE, map_mul, Matrix.mulVec_diagonal, h1, h2]
    have haE_ne : aE ≠ 0 := fun h ↦ ha (by rw [← haE_map, h]; ext i; simp)
    have hxE_ne : xE ≠ 0 := fun h ↦ hx (by rw [← hxE_map, h]; ext i; simp)
    have haxE_ne : axE ≠ 0 := fun h ↦ hax (by rw [← haxE_map, h]; ext i; simp)
    have hrpow := Real.rpow_le_rpow (TauCeti.arakelovMulHeight_nonneg axE)
      (arakelovMulHeight_mul_le_mulHeight_mul haE_ne hxE_ne haxE_ne)
      (show (0 : ℝ) ≤ (1 : ℝ) / finrank ℚ E by positivity)
    rw [Real.mul_rpow (Height.mulHeight_pos aE).le (TauCeti.arakelovMulHeight_nonneg xE),
      TauCeti.arakelovMulHeight_eq_height2 axE, TauCeti.arakelovMulHeight_eq_height2 xE,
      ite_eq_right haxE_ne, ite_eq_right hxE_ne, one_div] at hrpow
    have habs : TauCeti.absoluteHeight2 ((Matrix.diagonal a).mulVec x) ≤
        TauCeti.absoluteProjectiveTupleHeight a * TauCeti.absoluteHeight2 x := by
      rw [← haxE_map, ← haE_map, ← hxE_map, RingHom.absoluteHeight2_comp,
        TauCeti.absoluteProjectiveTupleHeight_comp, RingHom.absoluteHeight2_comp,
        TauCeti.absoluteHeight2_eq, TauCeti.absoluteProjectiveTupleHeight_eq,
        TauCeti.absoluteHeight2_eq]
      exact hrpow
    have hlog : euclideanLogHeight ((Matrix.diagonal a).mulVec x) ≤
        projLogHeight a + euclideanLogHeight x := by
      rw [euclideanLogHeight_def, projLogHeight_def, euclideanLogHeight_def,
        ← Real.log_mul (TauCeti.absoluteProjectiveTupleHeight_pos a).ne'
          (TauCeti.absoluteHeight2_pos_iff.mpr hx).ne']
      exact Real.log_le_log (TauCeti.absoluteHeight2_pos_iff.mpr hax) habs
    linarith
  · obtain ⟨E, _, aE, haE_map⟩ := TauCeti.exists_numberField_comp (x := a) fun _ ↦
      Algebra.IsAlgebraic.isAlgebraic _
    have haE_ne : aE ≠ 0 := fun h ↦ ha (by rw [← haE_map, h]; ext i; simp)
    have haE_pow_ne (m : ℕ) : aE ^ m ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp haE_ne
      exact Function.ne_iff.mpr ⟨i₀, pow_ne_zero m (by simpa using hi₀)⟩
    have hfin_pow (m : ℕ) :
        ∏ᶠ v : FinitePlace E, (⨆ i, v ((aE ^ m) i)) =
          (∏ᶠ v : FinitePlace E, ⨆ i, v (aE i)) ^ m := by
      have hpt (v : FinitePlace E) : (⨆ i, v ((aE ^ m) i)) = (⨆ i, v (aE i)) ^ m := by
        simp only [Pi.pow_apply, map_pow]
        exact iSup_pow_eq_iSup_pow (fun i ↦ v (aE i)) (fun i ↦ apply_nonneg v _) m
      simp_rw [hpt]
      exact (finprod_pow (NumberField.FinitePlace.hasFiniteMulSupport_iSup haE_ne) m).symm
    have hfin_ne : ∏ᶠ v : FinitePlace E, (⨆ i, v (aE i)) ≠ 0 :=
      right_ne_zero_of_mul (by
        rw [← NumberField.mulHeight_eq haE_ne]; exact (Height.mulHeight_pos aE).ne')
    have hinf_lim (w : InfinitePlace E) :
        Filter.Tendsto
          (fun k : ℕ ↦ ((∑ i : Fin n, ‖w.embedding ((aE ^ (k + 1)) i)‖ ^ 2) /
            (∑ i : Fin n, ‖w.embedding ((aE ^ k) i)‖ ^ 2)) ^ ((w.mult : ℝ) / 2))
          Filter.atTop (nhds ((⨆ i, w (aE i)) ^ w.mult)) := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp haE_ne
      have hi₀' : aE i₀ ≠ 0 := by simpa using hi₀
      have hM_pos : 0 < ⨆ i, w (aE i) :=
        lt_of_lt_of_le ((apply_nonneg w _).lt_of_ne' (by simpa [map_eq_zero] using hi₀'))
          (Finite.le_ciSup_of_le i₀ le_rfl)
      have hrpow := (tendsto_sum_pow_div_sum_pow (fun i ↦ w (aE i)) (fun i ↦ apply_nonneg w _)
        hM_pos).rpow_const (p := (w.mult : ℝ) / 2) (Or.inl (pow_pos hM_pos 2).ne')
      have hval : ((⨆ i, w (aE i)) ^ 2) ^ ((w.mult : ℝ) / 2) = (⨆ i, w (aE i)) ^ w.mult := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_pos.le, Nat.cast_ofNat,
          mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [hval] at hrpow
      refine hrpow.congr fun k ↦ ?_
      congr 1; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
        rw [Pi.pow_apply, map_pow, norm_pow, InfinitePlace.norm_embedding_eq, ← pow_mul, mul_comm]
    have hprod_lim : Filter.Tendsto (fun k : ℕ ↦ (∏ w : InfinitePlace E,
          ((∑ i : Fin n, ‖w.embedding ((aE ^ (k + 1)) i)‖ ^ 2) /
            (∑ i : Fin n, ‖w.embedding ((aE ^ k) i)‖ ^ 2)) ^ ((w.mult : ℝ) / 2)) *
        ∏ᶠ v : FinitePlace E, ⨆ i, v (aE i)) Filter.atTop (nhds (Height.mulHeight aE)) := by
      rw [NumberField.mulHeight_eq haE_ne]
      exact (tendsto_finsetProd Finset.univ fun w _ ↦ hinf_lim w).mul_const _
    have hlog_lim : Filter.Tendsto (fun k : ℕ ↦ Real.log (((∏ w : InfinitePlace E,
          ((∑ i : Fin n, ‖w.embedding ((aE ^ (k + 1)) i)‖ ^ 2) /
            (∑ i : Fin n, ‖w.embedding ((aE ^ k) i)‖ ^ 2)) ^ ((w.mult : ℝ) / 2)) *
        ∏ᶠ v : FinitePlace E, ⨆ i, v (aE i)) ^ (finrank ℚ E : ℝ)⁻¹))
        Filter.atTop (nhds (projLogHeight a)) := by
      have hlog := (hprod_lim.rpow_const (p := (finrank ℚ E : ℝ)⁻¹)
        (Or.inl (Height.mulHeight_pos aE).ne')).log
        (Real.rpow_pos_of_pos (Height.mulHeight_pos aE) _).ne'
      rwa [← TauCeti.absoluteProjectiveTupleHeight_eq, ← TauCeti.absoluteProjectiveTupleHeight_comp
        (algebraMap E (AlgebraicClosure ℚ)), haE_map, ← projLogHeight_def] at hlog
    refine le_of_tendsto hlog_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    have hratio : TauCeti.arakelovMulHeight (aE ^ (k + 1)) / TauCeti.arakelovMulHeight (aE ^ k) =
        (∏ w : InfinitePlace E,
            ((∑ i : Fin n, ‖w.embedding ((aE ^ (k + 1)) i)‖ ^ 2) /
              (∑ i : Fin n, ‖w.embedding ((aE ^ k) i)‖ ^ 2)) ^ ((w.mult : ℝ) / 2)) *
          ∏ᶠ v : FinitePlace E, ⨆ i, v (aE i) := by
      rw [TauCeti.arakelovMulHeight_eq (haE_pow_ne (k + 1)),
        TauCeti.arakelovMulHeight_eq (haE_pow_ne k),
        hfin_pow (k + 1), hfin_pow k, pow_succ, mul_div_mul_comm]
      congr 1
      · rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [← Real.div_rpow]
        · congr 1; congr 1 <;> exact Finset.sum_congr
            (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
        · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact mul_div_cancel_left₀ _ (pow_ne_zero k hfin_ne)
    rw [← hratio, Real.div_rpow (TauCeti.arakelovMulHeight_nonneg _)
      (TauCeti.arakelovMulHeight_nonneg _), ← one_div,
      TauCeti.arakelovMulHeight_eq_height2 (aE ^ (k + 1)),
      TauCeti.arakelovMulHeight_eq_height2 (aE ^ k),
      ite_eq_right (haE_pow_ne (k + 1)), ite_eq_right (haE_pow_ne k),
      Real.log_div (TauCeti.height2_pos (haE_pow_ne (k + 1))).ne'
        (TauCeti.height2_pos (haE_pow_ne k)).ne']
    have hmap_k : algebraMap E (AlgebraicClosure ℚ) ∘ (aE ^ k) = a ^ k :=
      funext fun i ↦ by simp [Pi.pow_apply, ← congrFun haE_map i]
    have hmap_k1 : algebraMap E (AlgebraicClosure ℚ) ∘ (aE ^ (k + 1)) =
        (Matrix.diagonal a).mulVec (a ^ k) :=
      funext fun i ↦ by simp [Pi.pow_apply, Matrix.mulVec_diagonal, pow_succ', ← congrFun haE_map i]
    rw [← TauCeti.absoluteHeight2_eq (aE ^ (k + 1)), ← TauCeti.absoluteHeight2_eq (aE ^ k),
      ← RingHom.absoluteHeight2_comp (algebraMap E (AlgebraicClosure ℚ)) (aE ^ (k + 1)),
      ← RingHom.absoluteHeight2_comp (algebraMap E (AlgebraicClosure ℚ)) (aE ^ k),
      hmap_k1, hmap_k, ← euclideanLogHeight_def, ← euclideanLogHeight_def]
    exact euclideanLogHeight_mulVec_sub_le_operatorHeight (Matrix.diagonal a) (a ^ k)

/-- The projective matrix degree of a diagonal matrix equals the projective degree of its diagonal
entries. -/
theorem matDeg_diagonal {n : ℕ} (a : Fin n → AlgebraicClosure ℚ) :
    matDeg (Matrix.diagonal a) =
      Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) a := by
  by_cases ha : a = 0
  · subst ha; simp
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have hi₀' : a i₀ ≠ 0 := by simpa using hi₀
  have hdiag_ne : Matrix.diagonal a i₀ i₀ ≠ 0 := by simpa using hi₀'
  rw [matDeg_def,
    Height.projDeg_of_ne_zero (i := (i₀, i₀)) (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      hdiag_ne,
    Height.projDeg_of_ne_zero (i := i₀) (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) hi₀']
  refine congrArg (fun F : IntermediateField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (AlgebraicClosure ℚ) ↦ Module.finrank _ F) (le_antisymm ?_ ?_)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    by_cases hij : i = j
    · subst hij
      simpa using IntermediateField.subset_adjoin
        (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) _ (Set.mem_range_self i)
    · simp [Matrix.diagonal_apply_ne a hij, zero_mem]
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) _
      (Set.mem_range.mpr ⟨(i, i), by simp⟩)

/-- The `w`-weighted operator height of a diagonal matrix equals the `w`-weighted projective Weil
height of its diagonal entries. -/
theorem weightedOperatorHeight_diagonal {n : ℕ} (w : ℕ → ℝ)
    (a : Fin n → AlgebraicClosure ℚ) :
    weightedOperatorHeight w (mkProj (Matrix.diagonal a)) = weightedProjHeight w a := by
  rw [weightedOperatorHeight_mkProj, weightedProjHeight_def, matDeg_diagonal,
    operatorHeight_diagonal]

/-! ### Eigenvalue tuples, range invariance, and upper-triangularization -/

private theorem card_roots_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    A.charpoly.roots.card = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Canonical `n`-tuple of eigenvalues of `A ∈ M_n(ℚ̄)`, enumerating `A.charpoly.roots` with
algebraic multiplicity. -/
noncomputable def eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : Fin n → AlgebraicClosure ℚ :=
  fun i ↦ A.charpoly.roots.toList.get (i.cast (by
    rw [Multiset.length_toList, card_roots_charpoly]))

/-- The multiset formed by `eigenvalues A` is `A.charpoly.roots`. -/
theorem multiset_ofFn_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    Multiset.ofList (List.ofFn (eigenvalues A)) = A.charpoly.roots := by
  have hlen : A.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, card_roots_charpoly]
  have hlist : List.ofFn (eigenvalues A) = A.charpoly.roots.toList :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [eigenvalues]
  rw [hlist, Multiset.coe_toList]

/-- Every entry of `eigenvalues A` is a root of `A.charpoly`. -/
theorem eigenvalues_mem_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    (i : Fin n) : eigenvalues A i ∈ A.charpoly.roots := by
  rw [← multiset_ofFn_eigenvalues A, Multiset.mem_coe, List.mem_ofFn]; exact ⟨i, rfl⟩

/-- The range of `eigenvalues A` is the set of roots of `A.charpoly`. -/
theorem mem_range_eigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    {μ : AlgebraicClosure ℚ} :
    μ ∈ Set.range (eigenvalues A) ↔ μ ∈ A.charpoly.roots := by
  rw [← multiset_ofFn_eigenvalues A, Multiset.mem_coe, List.mem_ofFn, Set.mem_range]

/-- Two finite tuples over `AlgebraicClosure ℚ` with the same range have the same projective Weil
height. -/
theorem projLogHeight_eq_of_range_eq {ι κ : Type*} [Finite ι] [Finite κ]
    {u : ι → AlgebraicClosure ℚ} {v : κ → AlgebraicClosure ℚ}
    (h : Set.range u = Set.range v) :
    projLogHeight u = projLogHeight v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hκ : IsEmpty κ := by
      by_contra hne; rw [not_isEmpty_iff] at hne; obtain ⟨k⟩ := hne
      obtain ⟨i, _⟩ := Set.mem_range.mp (h.symm ▸ Set.mem_range_self k)
      exact hι.false i
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, projLogHeight_zero, projLogHeight_zero]
  have hex₁ (i : ι) : ∃ k : κ, v k = u i := Set.mem_range.mp (h ▸ Set.mem_range_self i)
  have hex₂ (k : κ) : ∃ i : ι, u i = v k := Set.mem_range.mp (h.symm ▸ Set.mem_range_self k)
  let f : ι → κ := fun i ↦ (hex₁ i).choose
  let g : κ → ι := fun k ↦ (hex₂ k).choose
  rw [projLogHeight_def, projLogHeight_def]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [← funext fun i ↦ (hex₁ i).choose_spec]
    exact TauCeti.absoluteProjectiveTupleHeight_comp_le
      (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) f
  · rw [← funext fun k ↦ (hex₂ k).choose_spec]
    exact TauCeti.absoluteProjectiveTupleHeight_comp_le
      (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) g

/-- Two `n`-tuples representing the same multiset have the same projective Weil height. -/
theorem projLogHeight_eq_of_multiset_eq {n : ℕ} {u v : Fin n → AlgebraicClosure ℚ}
    (h : Multiset.ofList (List.ofFn u) = Multiset.ofList (List.ofFn v)) :
    projLogHeight u = projLogHeight v := by
  refine projLogHeight_eq_of_range_eq (Set.ext fun z ↦ ?_)
  have hmem : z ∈ Multiset.ofList (List.ofFn u) ↔ z ∈ Multiset.ofList (List.ofFn v) := by rw [h]
  simpa [Multiset.mem_coe, List.mem_ofFn] using hmem

/-- Two tuples over `AlgebraicClosure ℚ` with the same range have the same projective degree over
any intermediate field `L`. -/
theorem projDeg_eq_of_range_eq (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    {ι κ : Type*} {u : ι → AlgebraicClosure ℚ} {v : κ → AlgebraicClosure ℚ}
    (h : Set.range u = Set.range v) :
    Height.projDeg L u = Height.projDeg L v := by
  rw [Height.projDeg_def, Height.projDeg_def]
  suffices Height.projRatioField L u = Height.projRatioField L v by rw [this]
  rw [Height.projRatioField_def, Height.projRatioField_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hi, rfl⟩
    obtain ⟨i', hi'⟩ := Set.mem_range.mp (h ▸ Set.mem_range_self i)
    obtain ⟨j', hj'⟩ := Set.mem_range.mp (h ▸ Set.mem_range_self j)
    exact ⟨i', j', hi'.symm ▸ hi, by rw [hi', hj']⟩
  · rintro ⟨i, j, hi, rfl⟩
    obtain ⟨i', hi'⟩ := Set.mem_range.mp (h.symm ▸ Set.mem_range_self i)
    obtain ⟨j', hj'⟩ := Set.mem_range.mp (h.symm ▸ Set.mem_range_self j)
    exact ⟨i', j', hi'.symm ▸ hi, by rw [hi', hj']⟩

/-- Two `n`-tuples representing the same multiset have the same projective degree over any
intermediate field `L`. -/
theorem projDeg_eq_of_multiset_eq (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    {n : ℕ} {u v : Fin n → AlgebraicClosure ℚ}
    (h : Multiset.ofList (List.ofFn u) = Multiset.ofList (List.ofFn v)) :
    Height.projDeg L u = Height.projDeg L v := by
  refine projDeg_eq_of_range_eq L (Set.ext fun z ↦ ?_)
  have hmem : z ∈ Multiset.ofList (List.ofFn u) ↔ z ∈ Multiset.ofList (List.ofFn v) := by rw [h]
  simpa [Multiset.mem_coe, List.mem_ofFn] using hmem

private theorem exists_eigenvector_of_isRoot {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) {μ : AlgebraicClosure ℚ}
    (hμ : A.charpoly.IsRoot μ) :
    ∃ v : Fin n → AlgebraicClosure ℚ, v ≠ 0 ∧ A.mulVec v = μ • v := by
  have hdet : (Matrix.scalar (Fin n) μ - A).det = 0 := by rw [← Matrix.eval_charpoly]; exact hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : (Matrix.scalar (Fin n) μ).mulVec v = A.mulVec v :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hv_eq)
  exact ⟨v, hv_ne, by simpa [Matrix.scalar_apply] using h1.symm⟩

private def liftBlock {n : ℕ} {K : Type*} [Zero K] [One K] (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : K) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private theorem liftBlock_one {n : ℕ} {K : Type*} [Zero K] [One K] :
    liftBlock (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftBlock, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private theorem liftBlock_mul {n : ℕ} {K : Type*} [Semiring K]
    (M₁ M₂ : Matrix (Fin n) (Fin n) K) :
    liftBlock M₁ * liftBlock M₂ = liftBlock (M₁ * M₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftBlock, Matrix.mul_apply, Fin.sum_univ_succ]

private noncomputable def glOfBasis {n : ℕ} {K : Type*} [Field K]
    (b : Module.Basis (Fin n) K (Fin n → K)) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  inv := LinearMap.toMatrix' b.equivFun.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp,
      show b.equivFun.symm.toLinearMap.comp b.equivFun.toLinearMap = LinearMap.id by ext v i; simp,
      LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp,
      show b.equivFun.toLinearMap.comp b.equivFun.symm.toLinearMap = LinearMap.id by ext v i; simp,
      LinearMap.toMatrix'_id]

private theorem charpoly_units_conj {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    (P.inv * A * P.val).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]

/-- Every matrix over `AlgebraicClosure ℚ` is similar via `GL_n(ℚ̄)` to an upper-triangular matrix
whose diagonal entries enumerate the roots of `A.charpoly` with multiplicity. -/
theorem exists_conj_upperTriangular :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)),
      ∃ (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
        (T : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)),
        P.inv * A * P.val = T ∧ T.IsUpperTriangular ∧
        Multiset.ofList (List.ofFn fun i ↦ T i i) = A.charpoly.roots := by
  intro n
  induction n with
  | zero =>
    intro A
    exact ⟨1, A, by simp, fun i _ _ ↦ False.elim (Fin.elim0 i), by simp [Matrix.charpoly_isEmpty]⟩
  | succ m ih =>
    intro A
    have hdeg : A.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly hdeg
    obtain ⟨v, hv_ne, hAv⟩ := exists_eigenvector_of_isRoot A hμ
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl
      (Submodule.span (AlgebraicClosure ℚ) ({v} : Set (Fin (m + 1) → AlgebraicClosure ℚ)))
    have hfinW : Module.finrank (AlgebraicClosure ℚ) W = m := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [finrank_span_singleton hv_ne, Module.finrank_fin_fun] at hadd; omega
    let bW : Module.Basis (Fin m) (AlgebraicClosure ℚ) W :=
      Module.finBasisOfFinrankEq (AlgebraicClosure ℚ) W hfinW
    let u : Fin (m + 1) → (Fin (m + 1) → AlgebraicClosure ℚ) :=
      Fin.cons v (fun i ↦ (bW i : Fin (m + 1) → AlgebraicClosure ℚ))
    have hu_li : LinearIndependent (AlgebraicClosure ℚ) u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hcv : c 0 • v = -(∑ i : Fin m, c i.succ • (bW i : Fin (m + 1) → AlgebraicClosure ℚ)) :=
        eq_neg_of_add_eq_zero_left (by simpa [u] using hc)
      have hmem1 : c 0 • v ∈ Submodule.span (AlgebraicClosure ℚ)
          ({v} : Set (Fin (m + 1) → AlgebraicClosure ℚ)) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
      have hmem2 : c 0 • v ∈ W := hcv ▸
        neg_mem (Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (bW i).2)
      have hbot : c 0 • v = 0 := by
        have hinf : c 0 • v ∈ Submodule.span (AlgebraicClosure ℚ)
            ({v} : Set (Fin (m + 1) → AlgebraicClosure ℚ)) ⊓ W := ⟨hmem1, hmem2⟩
        rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hbot).resolve_right hv_ne
      have hsumW : (∑ i : Fin m, c i.succ • bW i : W) = 0 :=
        Subtype.ext (by simpa [hc0, u] using hc)
      exact Fin.cases hc0
        ((Fintype.linearIndependent_iff.mp bW.linearIndependent) (fun i ↦ c i.succ) hsumW)
    let b : Module.Basis (Fin (m + 1)) (AlgebraicClosure ℚ) (Fin (m + 1) → AlgebraicClosure ℚ) :=
      basisOfLinearIndependentOfCardEqFinrank hu_li (by simp)
    let Q₁ : Matrix.GeneralLinearGroup (Fin (m + 1)) (AlgebraicClosure ℚ) := glOfBasis b
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) := Q₁.inv * A * Q₁.val
    have hB_col0 : B.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
      have hb0_eq : b 0 = v := by simp [b, u]
      have hQ1inv : Q₁.inv.mulVec v = Pi.single 0 1 := by
        change (LinearMap.toMatrix' b.equivFun.toLinearMap).mulVec v = Pi.single 0 1
        rw [LinearMap.toMatrix'_mulVec, ← hb0_eq]
        ext j; simp [b.equivFun_self, Pi.single_apply, eq_comm]
      have hQ1v : Q₁.val.mulVec (Pi.single 0 1) = v := by
        change (LinearMap.toMatrix' b.equivFun.symm.toLinearMap).mulVec (Pi.single 0 1) = v
        rw [LinearMap.toMatrix'_mulVec]
        apply b.equivFun.injective
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        simpa [Q₁, glOfBasis, LinearMap.toMatrix'_mulVec] using hQ1inv.symm
      change (Q₁.inv * A * Q₁.val).mulVec (Pi.single 0 1) = μ • Pi.single 0 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ1v, hAv,
        Matrix.mulVec_smul, hQ1inv]
    have hB_succ_zero (i : Fin m) : B i.succ 0 = 0 := by
      simpa [Matrix.mulVec_single, Pi.single_apply] using congrFun hB_col0 i.succ
    let A' : Matrix (Fin m) (Fin m) (AlgebraicClosure ℚ) := Matrix.of fun i j ↦ B i.succ j.succ
    obtain ⟨P', T', hT'_eq, hT'_tri, _⟩ := ih A'
    let Q₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) (AlgebraicClosure ℚ) :=
      { val := liftBlock P'.val, inv := liftBlock P'.inv,
        val_inv := by rw [liftBlock_mul, P'.val_inv, liftBlock_one],
        inv_val := by rw [liftBlock_mul, P'.inv_val, liftBlock_one] }
    let P : Matrix.GeneralLinearGroup (Fin (m + 1)) (AlgebraicClosure ℚ) := Q₁ * Q₂
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) := Q₂.inv * B * Q₂.val
    have hPT : P.inv * A * P.val = T := by
      change (Q₂.inv * Q₁.inv) * A * (Q₁.val * Q₂.val) = Q₂.inv * (Q₁.inv * A * Q₁.val) * Q₂.val
      simp only [Matrix.mul_assoc]
    have hT_succ_zero (i : Fin m) : T i.succ 0 = 0 := by
      change (liftBlock P'.inv * B * liftBlock P'.val) i.succ 0 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, hB_succ_zero, mul_zero, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero]
    have hT_succ_succ (i j : Fin m) : T i.succ j.succ = T' i j := by
      rw [← hT'_eq]
      change (liftBlock P'.inv * B * liftBlock P'.val) i.succ j.succ = (P'.inv * A' * P'.val) i j
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add, A']
    have hT_tri : T.IsUpperTriangular := fun i j hij ↦ by
      refine Fin.cases (fun h ↦ False.elim (Fin.not_lt_zero j h)) (fun i' h ↦ ?_) i hij
      refine Fin.cases (fun _ ↦ hT_succ_zero i') (fun j' h' ↦ ?_) j h
      rw [hT_succ_succ i' j']; exact hT'_tri (Fin.succ_lt_succ_iff.mp h')
    have hroots : Multiset.ofList (List.ofFn fun i ↦ T i i) = A.charpoly.roots := by
      have hcp : A.charpoly = ∏ i : Fin (m + 1), (X - C (T i i)) := by
        rw [← charpoly_units_conj P A, hPT, Matrix.charpoly_of_isUpperTriangular T hT_tri]
      have hprod : ∏ i : Fin (m + 1), (X - C (T i i)) =
          ((Multiset.ofList (List.ofFn fun i ↦ T i i)).map fun r ↦ X - C r).prod := by
        rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, ← Fin.prod_ofFn]; rfl
      rw [hcp, hprod, Polynomial.roots_multiset_prod_X_sub_C]
    exact ⟨P, T, hPT, hT_tri, hroots⟩

/-- Scaling a matrix by `c` scales the multiset of its characteristic roots by `c`. -/
theorem charpoly_roots_smul {n : ℕ} (c : AlgebraicClosure ℚ)
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  obtain ⟨P, T, hPT, hT_tri, hroots⟩ := exists_conj_upperTriangular A
  have hcPT : P.inv * (c • A) * P.val = c • T := by rw [Matrix.mul_smul, Matrix.smul_mul, hPT]
  have hcT_tri : (c • T).IsUpperTriangular := fun i j hij ↦ by simp [hT_tri hij]
  have hcp : (c • A).charpoly = ∏ i : Fin n, (X - C (c * T i i)) := by
    rw [← charpoly_units_conj P (c • A), hcPT, Matrix.charpoly_of_isUpperTriangular (c • T) hcT_tri]
    simp
  have hprod : ∏ i : Fin n, (X - C (c * T i i)) =
      ((Multiset.ofList (List.ofFn fun i ↦ c * T i i)).map fun r ↦ X - C r).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, ← Fin.prod_ofFn]; rfl
  rw [hcp, hprod, Polynomial.roots_multiset_prod_X_sub_C, ← hroots, Multiset.map_coe, List.map_ofFn]
  rfl

/-- Projective conjugacy `B = c • (P⁻¹ A P)` scales the multiset of characteristic roots by `c`. -/
theorem charpoly_roots_of_conjRel {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)}
    (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
    (c : (AlgebraicClosure ℚ)ˣ)
    (hB : B = (c : AlgebraicClosure ℚ) • (P.inv * A * P.val)) :
    B.charpoly.roots = A.charpoly.roots.map ((c : AlgebraicClosure ℚ) * ·) := by
  rw [hB, charpoly_roots_smul, charpoly_units_conj]

private theorem multiset_eigenvalues_smul_conj {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
    (c : (AlgebraicClosure ℚ)ˣ) (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    Multiset.ofList (List.ofFn (eigenvalues ((c : AlgebraicClosure ℚ) • (P.inv * A * P.val)))) =
      Multiset.ofList (List.ofFn ((c : AlgebraicClosure ℚ) • eigenvalues A)) := by
  rw [multiset_ofFn_eigenvalues, charpoly_roots_of_conjRel P c rfl,
    ← multiset_ofFn_eigenvalues A, Multiset.map_coe, List.map_ofFn]
  rfl

/-- Nonzero scalar multiplication preserves `projLogHeight (eigenvalues A)`. -/
@[simp]
theorem projLogHeight_eigenvalues_smul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    projLogHeight (eigenvalues (c • A)) = projLogHeight (eigenvalues A) := by
  have hms : Multiset.ofList (List.ofFn (eigenvalues (c • A))) =
      Multiset.ofList (List.ofFn (c • eigenvalues A)) := by
    rw [multiset_ofFn_eigenvalues, charpoly_roots_smul, ← multiset_ofFn_eigenvalues A,
      Multiset.map_coe, List.map_ofFn]; rfl
  rw [projLogHeight_eq_of_multiset_eq hms, projLogHeight_smul _ hc]

/-- Projectively conjugate matrices have the same eigenvalue projective Weil height. -/
theorem projLogHeight_eigenvalues_of_conjRel {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (h : ConjRel n A B) :
    projLogHeight (eigenvalues A) = projLogHeight (eigenvalues B) := by
  rw [conjRel_def] at h; obtain ⟨P, c, rfl⟩ := h
  rw [projLogHeight_eq_of_multiset_eq (multiset_eigenvalues_smul_conj P c A),
    projLogHeight_smul _ c.ne_zero]

/-- Projectively conjugate matrices have the same eigenvalue projective degree over any intermediate
field `L`. -/
theorem projDeg_eigenvalues_of_conjRel (L : IntermediateField ℚ (AlgebraicClosure ℚ)) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (h : ConjRel n A B) :
    Height.projDeg L (eigenvalues A) = Height.projDeg L (eigenvalues B) := by
  rw [conjRel_def] at h; obtain ⟨P, c, rfl⟩ := h
  rw [projDeg_eq_of_multiset_eq L (multiset_eigenvalues_smul_conj P c A),
    Height.projDeg_smul L c.ne_zero]

/-! ### Talamanca's theorem: Theorem `\label{Talamanca}` -/

private theorem pow_units_conj {n : ℕ} {K : Type*} [CommRing K]
    (P : Matrix.GeneralLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (P.inv * A * P.val) ^ k = P.inv * A ^ k * P.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P.inv * A ^ k * P.val * (P.inv * A * P.val)
        = P.inv * A ^ k * (P.val * P.inv) * A * P.val := by simp only [Matrix.mul_assoc]
      _ = P.inv * (A ^ k * A) * P.val := by
          rw [P.val_inv]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private theorem upperTriangular_pow_isUpperTriangular {n : ℕ} {K : Type*} [CommRing K]
    {T : Matrix (Fin n) (Fin n) K} (hT : T.IsUpperTriangular) (k : ℕ) :
    (T ^ k).IsUpperTriangular := by
  induction k with
  | zero => intro i j hij; exact Matrix.one_apply_ne (ne_of_gt hij)
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases lt_or_ge r i with hri | hir
    · rw [ih hri, zero_mul]
    · rw [hT (lt_of_lt_of_le hij hir), mul_zero]

private theorem upperTriangular_pow_diag {n : ℕ} {K : Type*} [CommRing K]
    {T : Matrix (Fin n) (Fin n) K} (hT : T.IsUpperTriangular) (k : ℕ) (i : Fin n) :
    (T ^ k) i i = T i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pow_succ]
    · intro r _ hri
      rcases lt_or_gt_of_ne hri with hlt | hgt
      · rw [upperTriangular_pow_isUpperTriangular hT k hlt, zero_mul]
      · rw [hT hgt, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem strictlyUpperTriangular_pow_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    {T : Matrix (Fin n) (Fin n) K} (hT : T.IsUpperTriangular) (hdiag : ∀ i, T i i = 0) :
    T ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, j.1 < i.1 + k → (T ^ k) i j = 0 := by
    intro k
    induction k with
    | zero => intro i j hij; exact upperTriangular_pow_isUpperTriangular hT 0 (by simpa using hij)
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r.1 < i.1 + k
      · rw [ih i r hr, zero_mul]
      · rcases eq_or_lt_of_le (show j ≤ r by change j.1 ≤ r.1; omega) with rfl | hlt
        · rw [hdiag j, mul_zero]
        · rw [hT hlt, mul_zero]
  ext i j; exact hstep n i j (by omega)

private theorem finitePlace_upperTriangular_pow_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} [Nonempty (Fin n)] {T : Matrix (Fin n) (Fin n) K} (hT : T.IsUpperTriangular)
    (v : FinitePlace K) (hΛ : 0 < ⨆ r : Fin n, v (T r r)) :
    let Λ := ⨆ r : Fin n, v (T r r)
    let C := max 1 ((⨆ p : Fin n × Fin n, v (T p.1 p.2)) / Λ)
    ∀ (k : ℕ) (i j : Fin n), v ((T ^ k) i j) ≤ C ^ (j.1 - i.1) * Λ ^ k := by
  intro Λ C k
  have hC1 : 1 ≤ C := le_max_left _ _
  have hM_le : (⨆ p : Fin n × Fin n, v (T p.1 p.2)) ≤ C * Λ := by
    calc (⨆ p : Fin n × Fin n, v (T p.1 p.2))
        = ((⨆ p : Fin n × Fin n, v (T p.1 p.2)) / Λ) * Λ := (div_mul_cancel₀ _ hΛ.ne').symm
      _ ≤ C * Λ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΛ.le
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [pow_zero, Matrix.one_apply_ne hij, map_zero, mul_one]; positivity
  | succ k ih =>
    intro i j
    by_cases hji : j < i
    · rw [upperTriangular_pow_isUpperTriangular hT (k + 1) hji, map_zero]; positivity
    rw [not_lt] at hji
    rw [pow_succ, Matrix.mul_apply]
    refine (IsNonarchimedean.apply_sum_le_sup (FinitePlace.add_le v)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)).trans
      (Finset.sup'_le _ _ fun r _ ↦ ?_)
    rw [map_mul]
    by_cases hri : r < i
    · rw [upperTriangular_pow_isUpperTriangular hT k hri, map_zero, zero_mul]; positivity
    by_cases hjr : j < r
    · rw [hT hjr, map_zero, mul_zero]; positivity
    rw [not_lt] at hri hjr
    rcases eq_or_lt_of_le hjr with rfl | hrj
    · calc v ((T ^ k) i r) * v (T r r)
          ≤ (C ^ (r.1 - i.1) * Λ ^ k) * Λ :=
            mul_le_mul (ih i r) (Finite.le_ciSup_of_le r le_rfl) (apply_nonneg v (T r r))
              (by positivity)
        _ = C ^ (r.1 - i.1) * Λ ^ (k + 1) := by rw [pow_succ, mul_assoc]
    · have hexp : (r.1 - i.1) + 1 ≤ j.1 - i.1 := by
        have h1 : i.1 ≤ r.1 := hri; have h2 : r.1 < j.1 := hrj; omega
      calc v ((T ^ k) i r) * v (T r j)
          ≤ (C ^ (r.1 - i.1) * Λ ^ k) * (C * Λ) :=
            mul_le_mul (ih i r) ((Finite.le_ciSup_of_le (r, j) le_rfl).trans hM_le)
              (apply_nonneg v (T r j)) (by positivity)
        _ = C ^ ((r.1 - i.1) + 1) * Λ ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
        _ ≤ C ^ (j.1 - i.1) * Λ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hexp) (pow_nonneg hΛ.le _)

private theorem infinitePlace_upperTriangular_pow_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} [Nonempty (Fin n)] {T : Matrix (Fin n) (Fin n) K} (hT : T.IsUpperTriangular)
    (w : InfinitePlace K) (hΛ : 0 < ⨆ r : Fin n, w (T r r)) :
    let Λ := ⨆ r : Fin n, w (T r r)
    let C := max 1 ((⨆ p : Fin n × Fin n, w (T p.1 p.2)) / Λ)
    ∀ (k : ℕ) (i j : Fin n),
      w ((T ^ k) i j) ≤ ((k + 1 : ℝ) * (n : ℝ) * C) ^ (j.1 - i.1) * Λ ^ k := by
  intro Λ C k
  have hC1 : 1 ≤ C := le_max_left _ _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hpos : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
    exact_mod_cast hpos
  have hM_le : (⨆ p : Fin n × Fin n, w (T p.1 p.2)) ≤ C * Λ := by
    calc (⨆ p : Fin n × Fin n, w (T p.1 p.2))
        = ((⨆ p : Fin n × Fin n, w (T p.1 p.2)) / Λ) * Λ := (div_mul_cancel₀ _ hΛ.ne').symm
      _ ≤ C * Λ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΛ.le
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [pow_zero, Matrix.one_apply_ne hij, map_zero, mul_one]; positivity
  | succ k ih =>
    intro i j
    by_cases hji : j < i
    · rw [upperTriangular_pow_isUpperTriangular hT (k + 1) hji, map_zero]; positivity
    rw [not_lt] at hji
    set d : ℕ := j.1 - i.1
    have hsum_le : w ((T ^ (k + 1)) i j) ≤
        w ((T ^ k) i j) * w (T j j) +
          ∑ r ∈ Finset.univ.erase j, w ((T ^ k) i r) * w (T r j) := by
      rw [Finset.add_sum_erase Finset.univ (fun r ↦ w ((T ^ k) i r) * w (T r j))
        (Finset.mem_univ j), pow_succ, Matrix.mul_apply, ← InfinitePlace.norm_embedding_eq, map_sum]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hij : i = j := Fin.ext (by have : i.1 ≤ j.1 := hji; omega)
      subst hij
      have hrest : ∑ r ∈ Finset.univ.erase i, w ((T ^ k) i r) * w (T r i) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rcases lt_or_gt_of_ne (Finset.mem_erase.mp hr).1 with hlt | hgt
          · rw [upperTriangular_pow_isUpperTriangular hT k hlt, map_zero, zero_mul]
          · rw [hT hgt, map_zero, mul_zero]
      have h1 := mul_le_mul (by simpa using ih i i)
        (Finite.le_ciSup_of_le (f := fun r ↦ w (T r r)) i le_rfl)
        (apply_nonneg w (T i i)) (by positivity)
      rw [hd0, pow_zero, one_mul, pow_succ Λ k]
      change w ((T ^ k) i i) * w (T i i) ≤ Λ ^ k * Λ at h1
      linarith [hsum_le, hrest, h1]
    · have hdiag_le : w ((T ^ k) i j) * w (T j j) ≤
          (k + 1 : ℝ) ^ d * ((n : ℝ) * C) ^ d * Λ ^ (k + 1) := by
        have h1 := mul_le_mul (ih i j) (Finite.le_ciSup_of_le (f := fun r ↦ w (T r r)) j le_rfl)
          (apply_nonneg w (T j j)) (by positivity)
        have hrew : ((k + 1 : ℝ) * (n : ℝ) * C) ^ d * Λ ^ k * Λ =
            (k + 1 : ℝ) ^ d * ((n : ℝ) * C) ^ d * Λ ^ (k + 1) := by
          rw [mul_assoc (k + 1 : ℝ), mul_pow, pow_succ]; ring
        linarith
      have hbase1 : 1 ≤ (k + 1 : ℝ) * (n : ℝ) * C :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hn1) hC1
      have hoff_le : ∑ r ∈ Finset.univ.erase j, w ((T ^ k) i r) * w (T r j) ≤
          (k + 1 : ℝ) ^ (d - 1) * ((n : ℝ) * C) ^ d * Λ ^ (k + 1) := by
        have hterm (r : Fin n) (hr : r ∈ Finset.univ.erase j) :
            w ((T ^ k) i r) * w (T r j) ≤
              (k + 1 : ℝ) ^ (d - 1) * ((n : ℝ) ^ (d - 1) * C ^ d) * Λ ^ (k + 1) := by
          by_cases hri : r < i
          · rw [upperTriangular_pow_isUpperTriangular hT k hri, map_zero, zero_mul]; positivity
          by_cases hjr : j < r
          · rw [hT hjr, map_zero, mul_zero]; positivity
          rw [not_lt] at hri hjr
          have hrj : r < j := lt_of_le_of_ne hjr (Finset.mem_erase.mp hr).1
          have hsub : r.1 - i.1 ≤ d - 1 := by
            have h1 : i.1 ≤ r.1 := hri; have h2 : r.1 < j.1 := hrj; omega
          have h1 := (ih i r).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hbase1 hsub) (pow_nonneg hΛ.le _))
          have h2 := mul_le_mul h1 ((Finite.le_ciSup_of_le (r, j) le_rfl).trans hM_le)
            (apply_nonneg w (T r j)) (by positivity)
          have hCd : C ^ (d - 1) * C = C ^ d := by rw [← pow_succ, Nat.sub_add_cancel hdpos]
          have hrew : ((k + 1 : ℝ) * (n : ℝ) * C) ^ (d - 1) * Λ ^ k * (C * Λ) =
              (k + 1 : ℝ) ^ (d - 1) * ((n : ℝ) ^ (d - 1) * C ^ d) * Λ ^ (k + 1) := by
            rw [mul_pow, mul_pow, pow_succ Λ, ← hCd]; ring
          linarith
        have hcard : ((Finset.univ.erase j).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans (by simp)
        have hsum := ((Finset.sum_le_sum hterm).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hcard (by positivity))
        have hnd : (n : ℝ) * (n : ℝ) ^ (d - 1) = (n : ℝ) ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hdpos]
        have hrew : (n : ℝ) * ((k + 1 : ℝ) ^ (d - 1) * ((n : ℝ) ^ (d - 1) * C ^ d) * Λ ^ (k + 1)) =
            (k + 1 : ℝ) ^ (d - 1) * ((n : ℝ) * C) ^ d * Λ ^ (k + 1) := by
          rw [mul_pow, ← hnd]; ring
        linarith
      have hbinom : (k + 1 : ℝ) ^ d + (k + 1 : ℝ) ^ (d - 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ d := by
        set x : ℝ := (k : ℝ) + 1
        have h1 : (x + 1) * x ^ (d - 1) ≤ (x + 1) ^ d := by
          have h := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity : 0 ≤ x) (by linarith : x ≤ x + 1) (d - 1))
            (by positivity : 0 ≤ x + 1)
          rwa [← pow_succ', Nat.sub_add_cancel hdpos] at h
        have h2 : (x + 1) * x ^ (d - 1) = x ^ d + x ^ (d - 1) := by
          rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hdpos]
        rw [show (((k + 1 : ℕ) : ℝ) + 1) = x + 1 by push_cast; ring]; linarith
      have hfin := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbinom (by positivity : 0 ≤ ((n : ℝ) * C) ^ d))
        (pow_nonneg hΛ.le (k + 1))
      have hrew : (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((n : ℝ) * C) ^ d * Λ ^ (k + 1) =
          ((((k + 1 : ℕ) : ℝ) + 1) * (n : ℝ) * C) ^ d * Λ ^ (k + 1) := by
        rw [mul_pow, mul_pow, mul_pow]; ring
      linarith

private theorem exists_upper_bound_operatorHeight_upperTriangular_pow {n : ℕ}
    {T : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (hT : T.IsUpperTriangular)
    (hdiag : (fun i ↦ T i i) ≠ 0) :
    ∃ K₀ : ℝ, ∀ k : ℕ,
      operatorHeight (T ^ k) ≤
        K₀ + (n : ℝ) * Real.log ((k : ℝ) + 1) + (k : ℝ) * projLogHeight (fun i ↦ T i i) := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hdiag
  have hr₀' : T r₀ r₀ ≠ 0 := by simpa using hr₀
  have hne : Nonempty (Fin n) := ⟨r₀⟩
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by simpa using Fintype.card_pos (α := Fin n))
  obtain ⟨E, _, yE, hyE_map⟩ := TauCeti.exists_numberField_comp
    (x := fun p : Fin n × Fin n ↦ T p.1 p.2) fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
  let TE : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ yE (i, j)
  have hTE_map : TE.map (algebraMap E (AlgebraicClosure ℚ)) = T := by
    ext i j; simpa [TE] using congrFun hyE_map (i, j)
  have hTE_tri : TE.IsUpperTriangular := fun i j hij ↦
    (algebraMap E (AlgebraicClosure ℚ)).injective (by
      have h1 := congrFun (congrFun hTE_map i) j; simpa [hT hij] using h1)
  have hTE_r0 : TE r₀ r₀ ≠ 0 := fun h0 ↦
    hr₀' (by have h1 := congrFun (congrFun hTE_map r₀) r₀; simpa [h0] using h1.symm)
  have hTE_diag_ne : (fun i ↦ TE i i) ≠ 0 := Function.ne_iff.mpr ⟨r₀, by simpa using hTE_r0⟩
  have hTE_ne : (fun p : Fin n × Fin n ↦ TE p.1 p.2) ≠ 0 :=
    Function.ne_iff.mpr ⟨(r₀, r₀), by simpa using hTE_r0⟩
  have hTE_pow_map (k : ℕ) : (TE ^ k).map (algebraMap E (AlgebraicClosure ℚ)) = T ^ k := by
    rw [← hTE_map]; exact map_pow (algebraMap E (AlgebraicClosure ℚ)).mapMatrix TE k
  have hTE_pow_ne (k : ℕ) : (fun p : Fin n × Fin n ↦ (TE ^ k) p.1 p.2) ≠ 0 :=
    Function.ne_iff.mpr ⟨(r₀, r₀), by
      simp only [Pi.zero_apply, upperTriangular_pow_diag hTE_tri k r₀]
      exact pow_ne_zero k hTE_r0⟩
  let C_inf (w : InfinitePlace E) : ℝ :=
    max 1 ((⨆ p : Fin n × Fin n, w (TE p.1 p.2)) / (⨆ r : Fin n, w (TE r r)))
  let C_fin (v : FinitePlace E) : ℝ :=
    max 1 ((⨆ p : Fin n × Fin n, v (TE p.1 p.2)) / (⨆ r : Fin n, v (TE r r)))
  have hC_fin_supp : (fun v : FinitePlace E ↦ C_fin v ^ n).HasFiniteMulSupport := by
    refine ((NumberField.FinitePlace.hasFiniteMulSupport_iSup hTE_diag_ne).union
      (NumberField.FinitePlace.hasFiniteMulSupport_iSup hTE_ne)).subset fun v hv ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot hv
    exact hv (by simp [C_fin, hnot.1, hnot.2])
  let C_tot : ℝ :=
    (∏ w : InfinitePlace E, (C_inf w ^ n) ^ w.mult) * (∏ᶠ v : FinitePlace E, C_fin v ^ n)
  have hC_inf_pos : 0 < ∏ w : InfinitePlace E, (C_inf w ^ n) ^ w.mult :=
    Finset.prod_pos fun w _ ↦ pow_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _) _
  have hC_tot_pos : 0 < C_tot := mul_pos hC_inf_pos
    (zero_lt_one.trans_le (one_le_finprod fun v ↦ one_le_pow₀ (le_max_left _ _)))
  refine ⟨Real.log (n : ℝ) + (n : ℝ) * Real.log (n : ℝ) +
    Real.log (C_tot ^ (finrank ℚ E : ℝ)⁻¹), fun k ↦ ?_⟩
  have hmul_le : Height.mulHeight (fun p : Fin n × Fin n ↦ (TE ^ k) p.1 p.2) ≤
      (((k + 1 : ℝ) * (n : ℝ)) ^ n) ^ finrank ℚ E * C_tot *
        Height.mulHeight (fun r ↦ TE r r) ^ k := by
    rw [NumberField.mulHeight_eq (hTE_pow_ne k), NumberField.mulHeight_eq hTE_diag_ne,
      ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hinf_prod :
        ∏ w : InfinitePlace E, (⨆ p : Fin n × Fin n, w ((TE ^ k) p.1 p.2)) ^ w.mult ≤
          (∏ w : InfinitePlace E, (((k + 1 : ℝ) * (n : ℝ)) ^ n) ^ w.mult) *
            (∏ w : InfinitePlace E, (C_inf w ^ n) ^ w.mult) *
            (∏ w : InfinitePlace E, (⨆ r : Fin n, w (TE r r)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass w _) _) fun w _ ↦ ?_
      have hΛw_pos : 0 < ⨆ r : Fin n, w (TE r r) :=
        lt_of_lt_of_le ((apply_nonneg w _).lt_of_ne' (by simpa [map_eq_zero] using hTE_r0))
          (Finite.le_ciSup_of_le r₀ le_rfl)
      have hbase1 : 1 ≤ (k + 1 : ℝ) * (n : ℝ) * C_inf w :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
            (Nat.one_le_cast.mpr hn1)) (le_max_left _ _)
      have hiSup_le : (⨆ p : Fin n × Fin n, w ((TE ^ k) p.1 p.2)) ≤
          ((k + 1 : ℝ) * (n : ℝ)) ^ n * C_inf w ^ n * (⨆ r : Fin n, w (TE r r)) ^ k :=
        ciSup_le fun p ↦ by
          have h1 := (infinitePlace_upperTriangular_pow_le hTE_tri w hΛw_pos k p.1 p.2).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase1 (show p.2.1 - p.1.1 ≤ n by omega))
              (pow_nonneg hΛw_pos.le _))
          simpa only [mul_pow] using h1
      calc (⨆ p : Fin n × Fin n, w ((TE ^ k) p.1 p.2)) ^ w.mult
          ≤ (((k + 1 : ℝ) * (n : ℝ)) ^ n * C_inf w ^ n * (⨆ r : Fin n, w (TE r r)) ^ k) ^
              w.mult :=
            pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w _) hiSup_le _
        _ = (((k + 1 : ℝ) * (n : ℝ)) ^ n) ^ w.mult * (C_inf w ^ n) ^ w.mult *
              ((⨆ r : Fin n, w (TE r r)) ^ w.mult) ^ k := by
            rw [mul_pow, mul_pow, pow_right_comm (⨆ r : Fin n, w (TE r r))]
    have hfin_prod :
        (∏ᶠ v : FinitePlace E, ⨆ p : Fin n × Fin n, v ((TE ^ k) p.1 p.2)) ≤
          (∏ᶠ v : FinitePlace E, C_fin v ^ n) *
            (∏ᶠ v : FinitePlace E, ⨆ r : Fin n, v (TE r r)) ^ k := by
      have hsupp_pow :
          (fun v : FinitePlace E ↦ (⨆ r : Fin n, v (TE r r)) ^ k).HasFiniteMulSupport :=
        (NumberField.FinitePlace.hasFiniteMulSupport_iSup hTE_diag_ne).comp
          (g := fun z : ℝ ↦ z ^ k) (one_pow k)
      rw [finprod_pow (NumberField.FinitePlace.hasFiniteMulSupport_iSup hTE_diag_ne) k,
        ← finprod_mul_distrib hC_fin_supp hsupp_pow]
      refine finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport_iSup (hTE_pow_ne k))
        (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _) (hC_fin_supp.mul hsupp_pow) fun v ↦ ?_
      have hΛv_pos : 0 < ⨆ r : Fin n, v (TE r r) :=
        lt_of_lt_of_le ((apply_nonneg v _).lt_of_ne' (by simpa [map_eq_zero] using hTE_r0))
          (Finite.le_ciSup_of_le r₀ le_rfl)
      exact ciSup_le fun p ↦ (finitePlace_upperTriangular_pow_le hTE_tri v hΛv_pos k p.1 p.2).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (le_max_left _ _) (show p.2.1 - p.1.1 ≤ n by omega))
          (pow_nonneg hΛv_pos.le _))
    have hinf_nn : 0 ≤ (∏ w : InfinitePlace E, (((k + 1 : ℝ) * (n : ℝ)) ^ n) ^ w.mult) *
        (∏ w : InfinitePlace E, (C_inf w ^ n) ^ w.mult) *
        (∏ w : InfinitePlace E, (⨆ r : Fin n, w (TE r r)) ^ w.mult) ^ k :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) hC_inf_pos.le)
        (pow_nonneg (Finset.prod_nonneg fun w _ ↦
          pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w _) _) _)
    refine (mul_le_mul hinf_prod hfin_prod
      (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _) hinf_nn).trans_eq ?_
    dsimp only [C_tot]; rw [mul_pow]; ring
  have hrpow := Real.rpow_le_rpow (Height.mulHeight_pos _).le hmul_le
    (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℚ E)))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hC_tot_pos.le,
    Real.pow_rpow_inv_natCast (by positivity) finrank_pos.ne',
    ← Real.rpow_pow_comm (Height.mulHeight_pos _).le] at hrpow
  have hmap_pow : algebraMap E (AlgebraicClosure ℚ) ∘
      (fun p : Fin n × Fin n ↦ (TE ^ k) p.1 p.2) = fun p ↦ (T ^ k) p.1 p.2 :=
    funext fun p ↦ by simpa using congrFun (congrFun (hTE_pow_map k) p.1) p.2
  have hmap_diag : algebraMap E (AlgebraicClosure ℚ) ∘ (fun r : Fin n ↦ TE r r) =
      fun r ↦ T r r :=
    funext fun r ↦ by simpa using congrFun (congrFun hTE_map r) r
  have habs : TauCeti.absoluteProjectiveTupleHeight (fun p : Fin n × Fin n ↦ (T ^ k) p.1 p.2) ≤
      ((k + 1 : ℝ) * (n : ℝ)) ^ n * C_tot ^ (finrank ℚ E : ℝ)⁻¹ *
        TauCeti.absoluteProjectiveTupleHeight (fun r ↦ T r r) ^ k := by
    rw [← hmap_pow, ← hmap_diag, TauCeti.absoluteProjectiveTupleHeight_comp,
      TauCeti.absoluteProjectiveTupleHeight_comp, TauCeti.absoluteProjectiveTupleHeight_eq,
      TauCeti.absoluteProjectiveTupleHeight_eq]
    exact hrpow
  have hlog := Real.log_le_log (TauCeti.absoluteProjectiveTupleHeight_pos _) habs
  have hpos1 : ((k + 1 : ℝ) * (n : ℝ)) ^ n ≠ 0 := by positivity
  have hpos2 : C_tot ^ (finrank ℚ E : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hC_tot_pos _).ne'
  have hpos3 : TauCeti.absoluteProjectiveTupleHeight (fun r ↦ T r r) ^ k ≠ 0 :=
    (pow_pos (TauCeti.absoluteProjectiveTupleHeight_pos _) k).ne'
  rw [Real.log_mul (mul_ne_zero hpos1 hpos2) hpos3, Real.log_mul hpos1 hpos2, Real.log_pow,
    Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow,
    ← projLogHeight_def, ← projLogHeight_def] at hlog
  linarith [operatorHeight_le_projLogHeight_add_log hn1 (T ^ k)]

private theorem exists_upper_bound_operatorHeight_pow {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    ∃ K₁ : ℝ, ∀ k : ℕ,
      operatorHeight (A ^ k) ≤
        K₁ + (n : ℝ) * Real.log ((k : ℝ) + 1) + (k : ℝ) * projLogHeight (eigenvalues A) := by
  obtain ⟨P, T, hPT, hT_tri, hroots⟩ := exists_conj_upperTriangular A
  have hdiag_height : projLogHeight (fun i ↦ T i i) = projLogHeight (eigenvalues A) :=
    projLogHeight_eq_of_multiset_eq (hroots.trans (multiset_ofFn_eigenvalues A).symm)
  by_cases hdiag : (fun i ↦ T i i) = 0
  · have hTpow : T ^ n = 0 := strictlyUpperTriangular_pow_eq_zero hT_tri (congrFun hdiag)
    have hApow : ∀ k ≥ n, A ^ k = 0 := fun k hk ↦ by
      have hTk : T ^ k = 0 := by rw [← Nat.add_sub_of_le hk, pow_add, hTpow, Matrix.zero_mul]
      have h1 : P.inv * A ^ k * P.val = 0 := by rw [← pow_units_conj P A k, hPT, hTk]
      calc A ^ k = (P.val * P.inv) * A ^ k * (P.val * P.inv) := by rw [P.val_inv]; simp
        _ = P.val * (P.inv * A ^ k * P.val) * P.inv := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1]; simp
    refine ⟨∑ j ∈ Finset.range n, operatorHeight (A ^ j), fun k ↦ ?_⟩
    have hlog_nn : 0 ≤ (n : ℝ) * Real.log ((k : ℝ) + 1) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have heig_nn : 0 ≤ (k : ℝ) * projLogHeight (eigenvalues A) :=
      mul_nonneg (Nat.cast_nonneg k) (projLogHeight_nonneg _)
    by_cases hk : k < n
    · linarith [Finset.single_le_sum (f := fun j ↦ operatorHeight (A ^ j))
        (fun j _ ↦ operatorHeight_nonneg (A ^ j)) (Finset.mem_range.mpr hk)]
    · rw [hApow k (not_lt.mp hk), operatorHeight_zero]
      linarith [Finset.sum_nonneg (s := Finset.range n) fun j _ ↦ operatorHeight_nonneg (A ^ j)]
  · obtain ⟨K₀, hK₀⟩ := exists_upper_bound_operatorHeight_upperTriangular_pow hT_tri hdiag
    refine ⟨K₀ + operatorHeight P.val + operatorHeight P.inv, fun k ↦ ?_⟩
    have hAk_eq : A ^ k = P.val * T ^ k * P.inv := by
      rw [← hPT, pow_units_conj]
      calc A ^ k = (P.val * P.inv) * A ^ k * (P.val * P.inv) := by rw [P.val_inv]; simp
        _ = P.val * (P.inv * A ^ k * P.val) * P.inv := by simp only [Matrix.mul_assoc]
    have h1 := operatorHeight_mul_le (P.val * T ^ k) P.inv
    have h2 := operatorHeight_mul_le P.val (T ^ k)
    rw [← hAk_eq] at h1; rw [← hdiag_height]
    linarith [hK₀ k]

private theorem exists_lower_bound_operatorHeight_pow {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    ∃ K₂ : ℝ, ∀ k : ℕ,
      (k : ℝ) * projLogHeight (eigenvalues A) - K₂ ≤ operatorHeight (A ^ k) := by
  classical
  let S : Finset (AlgebraicClosure ℚ) := Finset.univ.image (eigenvalues A)
  let r : ℕ := S.card
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let μ : Fin r → AlgebraicClosure ℚ := fun j ↦ (eS j).1
  have hμ_inj : Function.Injective μ := Subtype.val_injective.comp eS.injective
  have hμ_range : Set.range μ = Set.range (eigenvalues A) := by
    ext z; simp only [Set.mem_range, μ]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (Finset.mem_image.mp (eS j).2).imp fun _ hi ↦ hi.2,
      fun ⟨i, hi⟩ ↦ ⟨eS.symm ⟨eigenvalues A i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
        by simp [hi]⟩⟩
  have hμ_height : projLogHeight μ = projLogHeight (eigenvalues A) :=
    projLogHeight_eq_of_range_eq hμ_range
  have hex_vec (j : Fin r) : ∃ v : Fin n → AlgebraicClosure ℚ, v ≠ 0 ∧ A.mulVec v = μ j • v :=
    exists_eigenvector_of_isRoot A (Polynomial.isRoot_of_mem_roots (by
      rw [← mem_range_eigenvalues_iff, ← hμ_range]; exact Set.mem_range_self j))
  let v : Fin r → (Fin n → AlgebraicClosure ℚ) := fun j ↦ (hex_vec j).choose
  have hv_ne (j : Fin r) : v j ≠ 0 := (hex_vec j).choose_spec.1
  have hv_eig (j : Fin r) : A.mulVec (v j) = μ j • v j := (hex_vec j).choose_spec.2
  have hv_hasEig (j : Fin r) : Module.End.HasEigenvector (Matrix.toLin' A) (μ j) (v j) := by
    rw [Module.End.hasEigenvector_iff]
    exact ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hv_eig j),
      hv_ne j⟩
  have hv_li : LinearIndependent (AlgebraicClosure ℚ) v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) μ hμ_inj v hv_hasEig
  let f : (Fin r → AlgebraicClosure ℚ) →ₗ[AlgebraicClosure ℚ] (Fin n → AlgebraicClosure ℚ) :=
    Fintype.linearCombination (AlgebraicClosure ℚ) v
  have hf_ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr fun c₁ c₂ hEq ↦ by
    have hsub : ∑ j : Fin r, (c₁ - c₂) j • v j = 0 := by
      simpa [f, Fintype.linearCombination_apply] using show f (c₁ - c₂) = 0 by
        rw [map_sub, hEq, sub_self]
    exact funext fun j ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li (c₁ - c₂) hsub j)
  obtain ⟨g, hgf⟩ := LinearMap.exists_leftInverse_of_injective f hf_ker
  let R : Matrix (Fin r) (Fin n) (AlgebraicClosure ℚ) := LinearMap.toMatrix' g
  let x : Fin n → AlgebraicClosure ℚ := ∑ j : Fin r, v j
  have hpow_v (k : ℕ) (j : Fin r) : (A ^ k).mulVec (v j) = (μ j ^ k) • v j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig j, smul_smul,
        mul_comm, pow_succ']
  refine ⟨euclideanLogHeight (fun p : Fin r × Fin n ↦ R p.1 p.2) + euclideanLogHeight x,
    fun k ↦ ?_⟩
  have hR_Akx : R.mulVec ((A ^ k).mulVec x) = μ ^ k := by
    have hAkx : (A ^ k).mulVec x = f (μ ^ k) := by
      simp only [x, Matrix.mulVec_sum, hpow_v, f, Fintype.linearCombination_apply, Pi.pow_apply]
    rw [hAkx, LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hgf (μ ^ k)
  have h1 : (k : ℝ) * projLogHeight (eigenvalues A) ≤ euclideanLogHeight (μ ^ k) := by
    rw [← hμ_height, projLogHeight_def, ← Real.log_pow,
      ← TauCeti.absoluteProjectiveTupleHeight_pow, ← projLogHeight_def]
    exact projLogHeight_le_euclideanLogHeight (μ ^ k)
  have h2 : euclideanLogHeight (μ ^ k) ≤
      euclideanLogHeight (fun p : Fin r × Fin n ↦ R p.1 p.2) +
        euclideanLogHeight ((A ^ k).mulVec x) := by
    rw [← hR_Akx]; exact euclideanLogHeight_mulVec_le_add R ((A ^ k).mulVec x)
  linarith [euclideanLogHeight_mulVec_le (A ^ k) x]

/-- Talamanca's theorem (limit form): `h_op(A ^ k) / k` converges to the projective Weil height
of the eigenvalues of `A` as `k → ∞`. -/
theorem tendsto_operatorHeight_pow_div {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    Filter.Tendsto (fun k : ℕ ↦ operatorHeight (A ^ k) / (k : ℝ))
      Filter.atTop (nhds (projLogHeight (eigenvalues A))) := by
  obtain ⟨K₁, hK₁⟩ := exists_upper_bound_operatorHeight_pow A
  obtain ⟨K₂, hK₂⟩ := exists_lower_bound_operatorHeight_pow A
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog_div : Filter.Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (h1.comp h2).congr fun k ↦ by simp [Function.comp_apply]
  have hlo : Filter.Tendsto (fun k : ℕ ↦ projLogHeight (eigenvalues A) - K₂ / (k : ℝ))
      Filter.atTop (nhds (projLogHeight (eigenvalues A))) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hinv.const_mul K₂)
  have hhi : Filter.Tendsto
      (fun k : ℕ ↦ K₁ / (k : ℝ) + (n : ℝ) * (Real.log ((k : ℝ) + 1) / (k : ℝ)) +
        projLogHeight (eigenvalues A))
      Filter.atTop (nhds (projLogHeight (eigenvalues A))) := by
    simpa [div_eq_mul_inv] using
      ((hinv.const_mul K₁).add (hlog_div.const_mul (n : ℝ))).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [sub_div' hk_pos.ne']
    exact (div_le_div_iff_of_pos_right hk_pos).mpr (by linarith [hK₂ k])
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    calc operatorHeight (A ^ k) / (k : ℝ)
        ≤ (K₁ + (n : ℝ) * Real.log ((k : ℝ) + 1) +
            (k : ℝ) * projLogHeight (eigenvalues A)) / (k : ℝ) :=
          (div_le_div_iff_of_pos_right hk_pos).mpr (hK₁ k)
      _ = K₁ / (k : ℝ) + (n : ℝ) * (Real.log ((k : ℝ) + 1) / (k : ℝ)) +
            projLogHeight (eigenvalues A) := by field_simp [hk_pos.ne']

/-- Talamanca's theorem: the spectral height of `A ∈ M_n(ℚ̄)` equals the projective Weil height
of its `n`-tuple of eigenvalues. -/
theorem spectralHeight_eq_projLogHeight_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    spectralHeight A = projLogHeight (eigenvalues A) := by
  rw [spectralHeight_def]; exact (tendsto_operatorHeight_pow_div A).limUnder_eq

/-! ### Conjugacy invariance and weighted spectral height on `ConjMat` -/

/-- The spectral height is nonnegative. -/
theorem spectralHeight_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    0 ≤ spectralHeight A := by
  rw [spectralHeight_eq_projLogHeight_eigenvalues]; exact projLogHeight_nonneg _

/-- The spectral height of the zero matrix is `0`. -/
@[simp]
theorem spectralHeight_zero {n : ℕ} :
    spectralHeight (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) = 0 := by
  rw [spectralHeight_eq_projLogHeight_eigenvalues]
  have h0 : eigenvalues (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) = 0 := funext fun i ↦ by
    have hmem : n ≠ 0 ∧ eigenvalues (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) i = 0 := by
      simpa [Matrix.charpoly_zero] using
        eigenvalues_mem_roots (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) i
    exact hmem.2
  rw [h0, projLogHeight_zero]

/-- Nonzero scalar multiplication preserves `spectralHeight`. -/
@[simp]
theorem spectralHeight_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    spectralHeight (c • A) = spectralHeight A := by
  rw [spectralHeight_eq_projLogHeight_eigenvalues, spectralHeight_eq_projLogHeight_eigenvalues,
    projLogHeight_eigenvalues_smul A hc]

/-- Similarity preserves `spectralHeight`. -/
theorem spectralHeight_conj {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    spectralHeight (P.inv * A * P.val) = spectralHeight A := by
  rw [spectralHeight_eq_projLogHeight_eigenvalues, spectralHeight_eq_projLogHeight_eigenvalues]
  exact projLogHeight_eq_of_multiset_eq (by
    rw [multiset_ofFn_eigenvalues, multiset_ofFn_eigenvalues, charpoly_units_conj])

/-- Projectively conjugate matrices have the same spectral height. -/
theorem spectralHeight_eq_of_conjRel {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (h : ConjRel n A B) :
    spectralHeight A = spectralHeight B := by
  rw [spectralHeight_eq_projLogHeight_eigenvalues, spectralHeight_eq_projLogHeight_eigenvalues]
  exact projLogHeight_eigenvalues_of_conjRel h

/-- Spectral height descended to the projective conjugacy quotient `ConjMat n`. -/
noncomputable def conjSpectralHeight {n : ℕ} (q : ConjMat n) : ℝ :=
  sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
    mkConj A = q ∧ spectralHeight A = r}

theorem conjSpectralHeight_def {n : ℕ} (q : ConjMat n) :
    conjSpectralHeight q = sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkConj A = q ∧ spectralHeight A = r} := by rfl

@[simp]
theorem conjSpectralHeight_mkConj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    conjSpectralHeight (mkConj A) = spectralHeight A := by
  rw [conjSpectralHeight_def]
  have hset : {r : ℝ | ∃ B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkConj B = mkConj A ∧ spectralHeight B = r} = {spectralHeight A} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨B, hBA, h⟩ ↦ h ▸ spectralHeight_eq_of_conjRel (mkConj_eq.mp hBA),
      fun h ↦ ⟨A, rfl, h.symm⟩⟩
  rw [hset, csSup_singleton]

/-- The spectral height on `ConjMat n` is nonnegative. -/
theorem conjSpectralHeight_nonneg {n : ℕ} (q : ConjMat n) : 0 ≤ conjSpectralHeight q := by
  rw [conjSpectralHeight_def]
  exact Real.sSup_nonneg fun _ ⟨A, _, h⟩ ↦ h ▸ spectralHeight_nonneg A

/-- The `w`-weighted spectral height `h_s^w([A]_conj) = w(deg([A]_conj)) · h_s(A)` on
`ConjMat n`. -/
noncomputable def weightedSpectralHeight {n : ℕ} (w : ℕ → ℝ) (q : ConjMat n) : ℝ :=
  w (conjDeg q) * conjSpectralHeight q

theorem weightedSpectralHeight_def {n : ℕ} (w : ℕ → ℝ) (q : ConjMat n) :
    weightedSpectralHeight w q = w (conjDeg q) * conjSpectralHeight q := by rfl

@[simp]
theorem weightedSpectralHeight_mkConj {n : ℕ} (w : ℕ → ℝ)
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    weightedSpectralHeight w (mkConj A) = w (conjDeg (mkConj A)) * spectralHeight A := by
  rw [weightedSpectralHeight_def, conjSpectralHeight_mkConj]

/-! ### Counterexample: divergence of the swapped `h_2` formula -/

/-- Counterexample showing that the literal non-archimedean sum in the swapped `h_2` formula of
Section 5 (`arXiv:2308.03981`), evaluated at `(1, 1) ∈ ℚ²` over `v : NumberField.FinitePlace ℚ`,
assigns `log √2 > 0` to every finite place and therefore fails to be summable. -/
theorem not_summable_swapped_h2_one_one :
    ¬ Summable (fun v : NumberField.FinitePlace ℚ ↦
      Real.log (Real.sqrt (∑ i : Fin 2, (v ((![1, 1] : Fin 2 → ℚ) i)) ^ 2))) := by
  let e : ℤ ≃+* NumberField.RingOfIntegers ℚ := Rat.ringOfIntegersEquiv.symm
  let toPlace : {p : ℕ // p.Prime} → NumberField.FinitePlace ℚ := fun p ↦
    have hp : Prime (e (p.1 : ℤ)) :=
      (MulEquiv.prime_iff e.toMulEquiv).mpr (Nat.prime_iff_prime_int.mp p.2)
    NumberField.FinitePlace.equivHeightOneSpectrum.symm ⟨Ideal.span {e (p.1 : ℤ)},
      (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
      Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩
  have hinj : Function.Injective toPlace := fun p q hpq ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (NumberField.FinitePlace.equivHeightOneSpectrum.symm.injective hpq))
    have hassoc : Associated (p.1 : ℤ) (q.1 : ℤ) :=
      ⟨Units.map e.symm.toMonoidHom u, by simpa [map_mul, e] using congrArg e.symm hu⟩
    simpa using Int.associated_iff_natAbs.mp hassoc
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  have : Infinite (NumberField.FinitePlace ℚ) := Infinite.of_injective toPlace hinj
  have hconst : (fun v : NumberField.FinitePlace ℚ ↦
      Real.log (Real.sqrt (∑ i : Fin 2, (v ((![1, 1] : Fin 2 → ℚ) i)) ^ 2))) =
      fun _ ↦ Real.log (Real.sqrt 2) := funext fun _ ↦ by
    simp [Fin.sum_univ_two, map_one, one_add_one_eq_two]
  rw [hconst, summable_const_iff]
  exact (Real.log_pos (by rw [Real.lt_sqrt zero_le_one]; norm_num)).ne'

end Papers.arxiv_2308_03981
