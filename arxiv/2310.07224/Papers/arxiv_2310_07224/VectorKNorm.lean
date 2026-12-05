module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v1),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2310_07224.ESGS
public import Papers.arxiv_2310_07224.Formulations

/-!
# Ky-Fan Vector-$k$-Norm Ball Projection, Augmented Stieltjes PLCP, and ESGS Reduction

Formalization of Section 3.3 (*Relation to the vector-$k$-norm ball*) of Jake Roth and Ying Cui,
*On $O(n)$ Algorithms for Projection onto the Top-$k$-sum Constraint* (`arXiv:2310.07224v1`):

1. **Ky-Fan vector-$k$-norm, sublevel ball, and metric projection**: coordinatewise absolute-value
   operator `absVec`, coordinate sign-flip action `signFlipVec` and canonical unit-sign vector
   `unitSignOf`, Ky-Fan vector-$k$-norm `vecKNorm`, vector-$k$-norm ball `vecKNormBall`, norm and
   convexity properties, Euclidean projection `projVecKNormBall` via
   `GameTheory.hilbertProjection`, permutation and sign-flip equivariance, nonnegativity and
   nonincreasing-order preservation, and exact unsorting/sign recovery from
   `sortedVec (absVec z₀)`.
2. **Sorted polyhedral formulation and augmented Stieltjes PLCP**: augmented difference operator
   `augDiffMatrix` ($E$) with explicit upper-triangular all-ones inverse `augDiffMatrixInv`,
   constraint matrix `vecKNormConstraintMatrix` ($V$), right-hand side `vecKNormRhs` ($v$), sorted
   feasible region `sortedVecKNormFeasibleSet`, Stieltjes ($K$-matrix) and tridiagonal structure of
   $E E^\top$, direction identity $-E \mathbf{1}_k = -e^k$, and penalized subproblem / PLCP
   optimality characterizations.
3. **Two-step threshold dichotomy and ESGS reduction**: nonnegativity dichotomy
   `kthSortedVal = 0 ∨ 0 < kthSortedVal` for the sorted nonnegative projection, Case (i) support
   truncation and $(k - 1)$-dimensional nonnegative $\ell_1$-ball characterization when
   $\bar{z}_{[k]} = 0$, and Case (ii) exact equivalence between $\bar{z}_{[k]} > 0$ (or
   nonnegative $k$-th entry of `esgsProj`) and `projVecKNormBall = projTopKSumBall = esgsProj`.

## Main declarations

- `absVec`, `signFlipVec`, `unitSignOf`, `vecKNorm`, `vecKNorm_eq_zero_iff`, `vecKNorm_smul`,
  `vecKNorm_add_le`, `convexOn_vecKNorm`, `continuous_vecKNorm`, `vecKNormBall`,
  `projVecKNormBall`, `eq_projVecKNormBall_iff`, `projVecKNormBall_permVec`,
  `projVecKNormBall_signFlipVec`, `projVecKNormBall_nonneg_of_nonneg`,
  `antitone_projVecKNormBall_of_antitone`,
  `projVecKNormBall_eq_signFlipVec_permVec_sortedVec_absVec`.
- `augDiffMatrix`, `augDiffMatrix_mulVec_nonneg_iff`, `augDiffMatrixInv`,
  `augDiffMatrix_mul_augDiffMatrixInv`, `isUnit_augDiffMatrix`,
  `isStieltjes_augDiffMatrix_mul_transpose`, `neg_augDiffMatrix_mulVec_topOnesVec`,
  `vecKNormConstraintMatrix`, `vecKNormRhs`, `sortedVecKNormFeasibleSet`,
  `mem_sortedVecKNormFeasibleSet_iff_mulVec_le`, `isMinOn_sortedVecKNormFeasibleSet_iff`,
  `isLCPSolution_augDiffMatrix_penalized_iff`, `eq_projVecKNormBall_of_augDiffMatrix_plcp`.
- `kthSortedVal_projVecKNormBall_eq_zero_or_pos`,
  `projVecKNormBall_eq_zero_of_ge_of_kthSortedVal_eq_zero`,
  `isMinOn_prefix_of_kthSortedVal_projVecKNormBall_eq_zero`,
  `projVecKNormBall_eq_projTopKSumBall_of_last_nonneg`,
  `projVecKNormBall_eq_esgsProj_of_kthSortedVal_nonneg`,
  `projVecKNormBall_eq_projTopKSumBall_of_kthSortedVal_pos`,
  `projVecKNormBall_eq_esgsProj_of_kthSortedVal_pos`, `kthSortedVal_projVecKNormBall_pos_iff`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v1`):

- Section 3.3, Ky-Fan vector-$k$-norm ball and sorted polyhedral / PLCP formulation
  (`\label{eq:vecknorm_projection_sort}`, lines 1694–1709): `absVec`, `vecKNorm`, `vecKNormBall`,
  `projVecKNormBall`, `projVecKNormBall_eq_signFlipVec_permVec_sortedVec_absVec`, `augDiffMatrix`,
  `augDiffMatrixInv`, `vecKNormConstraintMatrix`, `vecKNormRhs`, `sortedVecKNormFeasibleSet`,
  `mem_sortedVecKNormFeasibleSet_iff_mulVec_le`, `isMinOn_sortedVecKNormFeasibleSet_iff`,
  `isStieltjes_augDiffMatrix_mul_transpose`, `neg_augDiffMatrix_mulVec_topOnesVec`,
  `isLCPSolution_augDiffMatrix_penalized_iff`, `eq_projVecKNormBall_of_augDiffMatrix_plcp`.
- Section 3.3, two-step threshold dichotomy and ESGS substitution (lines 1710–1716):
  `kthSortedVal_projVecKNormBall_eq_zero_or_pos`,
  `projVecKNormBall_eq_zero_of_ge_of_kthSortedVal_eq_zero`,
  `isMinOn_prefix_of_kthSortedVal_projVecKNormBall_eq_zero`,
  `projVecKNormBall_eq_projTopKSumBall_of_last_nonneg`,
  `projVecKNormBall_eq_esgsProj_of_kthSortedVal_nonneg`,
  `projVecKNormBall_eq_projTopKSumBall_of_kthSortedVal_pos`,
  `projVecKNormBall_eq_esgsProj_of_kthSortedVal_pos`, `kthSortedVal_projVecKNormBall_pos_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07224

open Finset Matrix

/-! ### 1. Ky-Fan vector-$k$-norm, vector-$k$-norm ball, and Euclidean projection -/

section AbsAndSignFlip
variable {n : ℕ}

/-- Coordinatewise absolute-value map on `EuclideanSpace ℝ (Fin n)`. -/
def absVec (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |z.ofLp i|)
theorem absVec_def (z : EuclideanSpace ℝ (Fin n)) :
    absVec z = WithLp.toLp 2 (fun i ↦ |z.ofLp i|) := by rfl
@[simp, grind =] theorem absVec_ofLp_apply (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (absVec z).ofLp i = |z.ofLp i| := by rfl
@[simp, grind =] theorem absVec_zero : absVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp
@[simp, grind =] theorem absVec_neg (z : EuclideanSpace ℝ (Fin n)) :
    absVec (-z) = absVec z := by ext i; simp
@[simp, grind =] theorem absVec_absVec (z : EuclideanSpace ℝ (Fin n)) :
    absVec (absVec z) = absVec z := by ext i; simp

/-- Every coordinate of `absVec z` is nonnegative. -/
theorem absVec_nonneg (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ (absVec z).ofLp i := abs_nonneg (z.ofLp i)

/-- `absVec` fixes vectors with nonnegative coordinates. -/
theorem absVec_eq_self_of_nonneg {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ i, 0 ≤ z.ofLp i) :
    absVec z = z := by ext i; simp [abs_of_nonneg (hz i)]

/-- `absVec` pulls scalar multiplication out as `|c|`. -/
theorem absVec_smul (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    absVec (c • z) = |c| • absVec z := by ext i; simp [abs_mul]

/-- `absVec` commutes with coordinate permutations. -/
theorem absVec_permVec (π : Equiv.Perm (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    absVec (permVec π z) = permVec π (absVec z) := by ext i; simp

/-- `absVec` preserves the Euclidean norm. -/
@[simp] theorem norm_absVec (z : EuclideanSpace ℝ (Fin n)) : ‖absVec z‖ = ‖z‖ := by
  have hsq : ‖absVec z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun i _ ↦ ?_; simp
  nlinarith [norm_nonneg (absVec z), norm_nonneg z]

/-- Global continuity of `absVec` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_absVec (n : ℕ) : Continuous (absVec (n := n)) := by
  refine (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_).continuous (K := 1)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖absVec x - absVec y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply]
    refine sum_le_sum fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, absVec_ofLp_apply, RCLike.inner_apply, conj_trivial]
    have habs := abs_abs_sub_abs_le_abs_sub (x.ofLp i) (y.ofLp i)
    have hmul := mul_self_le_mul_self (abs_nonneg _) habs
    rwa [abs_mul_abs_self, abs_mul_abs_self] at hmul
  nlinarith [norm_nonneg (absVec x - absVec y), norm_nonneg (x - y)]

/-- Coordinatewise multiplication of `z : EuclideanSpace ℝ (Fin n)` by a sign tuple
`s : Fin n → ℝ`. -/
def signFlipVec (s : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ s i * z.ofLp i)
theorem signFlipVec_def (s : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    signFlipVec s z = WithLp.toLp 2 (fun i ↦ s i * z.ofLp i) := by rfl
@[simp, grind =] theorem signFlipVec_ofLp_apply (s : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (signFlipVec s z).ofLp i = s i * z.ofLp i := by rfl

/-- `signFlipVec s` distributes over vector addition. -/
theorem signFlipVec_add (s : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    signFlipVec s (x + y) = signFlipVec s x + signFlipVec s y := by ext i; simp [mul_add]

/-- `signFlipVec s` distributes over vector subtraction. -/
theorem signFlipVec_sub (s : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    signFlipVec s (x - y) = signFlipVec s x - signFlipVec s y := by ext i; simp [mul_sub]

/-- When every entry of `s` has unit magnitude (`|s i| = 1`), `signFlipVec s` is an involution. -/
theorem signFlipVec_signFlipVec {s : Fin n → ℝ} (hs : ∀ i, |s i| = 1)
    (z : EuclideanSpace ℝ (Fin n)) : signFlipVec s (signFlipVec s z) = z := by
  ext i
  have hsq : s i * s i = 1 := by
    have h1 : |s i| * |s i| = 1 := by rw [hs i, mul_one]
    rwa [abs_mul_abs_self] at h1
  simp [← mul_assoc, hsq]

/-- When `∀ i, |s i| = 1`, `signFlipVec s` preserves the Euclidean inner product. -/
theorem inner_signFlipVec {s : Fin n → ℝ} (hs : ∀ i, |s i| = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (signFlipVec s x) (signFlipVec s y) = inner ℝ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsq : s i * s i = 1 := by
    have h1 : |s i| * |s i| = 1 := by rw [hs i, mul_one]
    rwa [abs_mul_abs_self] at h1
  simp only [signFlipVec_ofLp_apply, RCLike.inner_apply, conj_trivial]
  calc s i * y.ofLp i * (s i * x.ofLp i) = (s i * s i) * (y.ofLp i * x.ofLp i) := by ring
    _ = y.ofLp i * x.ofLp i := by rw [hsq, one_mul]

/-- When `∀ i, |s i| = 1`, `absVec` is invariant under `signFlipVec s`. -/
theorem absVec_signFlipVec {s : Fin n → ℝ} (hs : ∀ i, |s i| = 1)
    (z : EuclideanSpace ℝ (Fin n)) : absVec (signFlipVec s z) = absVec z := by
  ext i; simp [abs_mul, hs i]

/-- Canonical unit-sign tuple of `z : EuclideanSpace ℝ (Fin n)`, taking value `1` where
`0 ≤ z.ofLp i` and `-1` where `z.ofLp i < 0`. -/
noncomputable def unitSignOf (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if 0 ≤ z.ofLp i then 1 else -1
theorem unitSignOf_def (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unitSignOf z i = if 0 ≤ z.ofLp i then 1 else -1 := by rfl
@[simp, grind =] theorem unitSignOf_apply (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unitSignOf z i = if 0 ≤ z.ofLp i then 1 else -1 := by rfl

/-- Every coordinate of `unitSignOf z` has unit absolute value. -/
theorem abs_unitSignOf (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |unitSignOf z i| = 1 := by rw [unitSignOf_apply]; split_ifs <;> norm_num

/-- Flipping `z` by `unitSignOf z` produces `absVec z`. -/
@[simp] theorem signFlipVec_unitSignOf_self (z : EuclideanSpace ℝ (Fin n)) :
    signFlipVec (unitSignOf z) z = absVec z := by
  ext i; rw [signFlipVec_ofLp_apply, unitSignOf_apply, absVec_ofLp_apply]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

/-- Flipping `absVec z` by `unitSignOf z` recovers `z`. -/
@[simp] theorem signFlipVec_unitSignOf_absVec (z : EuclideanSpace ℝ (Fin n)) :
    signFlipVec (unitSignOf z) (absVec z) = z := by
  rw [← signFlipVec_unitSignOf_self z, signFlipVec_signFlipVec (abs_unitSignOf z)]

end AbsAndSignFlip

section VecKNormAndBall
variable {n : ℕ}

/-- The Ky-Fan vector-$k$-norm on `EuclideanSpace ℝ (Fin n)`, defined as `topKSum k (absVec z)`. -/
noncomputable def vecKNorm (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ := topKSum k (absVec z)
theorem vecKNorm_def (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    vecKNorm k z = topKSum k (absVec z) := by rfl
@[simp, grind =] theorem vecKNorm_zero_left (z : EuclideanSpace ℝ (Fin n)) :
    vecKNorm 0 z = 0 := by rw [vecKNorm_def, topKSum_zero]
@[simp, grind =] theorem vecKNorm_zero_right (k : ℕ) :
    vecKNorm k (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [vecKNorm_def, absVec_zero, topKSum_zero_right]

/-- On vectors with nonnegative coordinates, `vecKNorm k z` coincides with `topKSum k z`. -/
theorem vecKNorm_of_nonneg (k : ℕ) {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ i, 0 ≤ z.ofLp i) :
    vecKNorm k z = topKSum k z := by rw [vecKNorm_def, absVec_eq_self_of_nonneg hz]

/-- `topKSum k z` is bounded above by `vecKNorm k z`. -/
theorem topKSum_le_vecKNorm (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    topKSum k z ≤ vecKNorm k z := topKSum_mono k fun i ↦ le_abs_self (z.ofLp i)

/-- Nonnegativity of `vecKNorm k z`. -/
theorem vecKNorm_nonneg (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ vecKNorm k z := by
  rw [vecKNorm_def, ← topKSum_zero_right (n := n) k]
  exact topKSum_mono k fun i ↦ abs_nonneg (z.ofLp i)

/-- Positive definiteness of the Ky-Fan vector-$k$-norm for `1 ≤ k`: `vecKNorm k z = 0` iff
`z = 0`. -/
theorem vecKNorm_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (z : EuclideanSpace ℝ (Fin n)) :
    vecKNorm k z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, vecKNorm_zero_right]⟩
  have hsort_nn : ∀ j : Fin n, 0 ≤ (sortedVec (absVec z)).ofLp j := fun j ↦ by
    rw [sortedVec_eq_permVec_sortDesc]; exact abs_nonneg _
  have h1_le_k : topKSum 1 (absVec z) ≤ vecKNorm k z := by
    rw [vecKNorm_def, topKSum_eq_sum_lt, topKSum_eq_sum_lt]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs with h1 hk'
    · exact le_rfl
    · omega
    · exact hsort_nn j
    · exact le_rfl
  ext i
  have hi_le : |z.ofLp i| ≤ topKSum 1 (absVec z) := by
    simpa using le_topKSum_one (absVec z) i
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg (z.ofLp i)))

/-- Absolute homogeneity of `vecKNorm k`: `vecKNorm k (c • z) = |c| * vecKNorm k z`. -/
theorem vecKNorm_smul (k : ℕ) (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    vecKNorm k (c • z) = |c| * vecKNorm k z := by
  rw [vecKNorm_def, absVec_smul, topKSum_smul_nonneg k (abs_nonneg c), ← vecKNorm_def]

@[simp, grind =] theorem vecKNorm_neg (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    vecKNorm k (-z) = vecKNorm k z := by rw [vecKNorm_def, absVec_neg, ← vecKNorm_def]
@[simp, grind =] theorem vecKNorm_absVec (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    vecKNorm k (absVec z) = vecKNorm k z := by rw [vecKNorm_def, absVec_absVec, ← vecKNorm_def]

/-- Triangle inequality (subadditivity) for `vecKNorm k`. -/
theorem vecKNorm_add_le (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    vecKNorm k (x + y) ≤ vecKNorm k x + vecKNorm k y := by
  rw [vecKNorm_def, vecKNorm_def, vecKNorm_def]
  exact (topKSum_mono k fun i ↦ by simpa using abs_add_le (x.ofLp i) (y.ofLp i)).trans
    (topKSum_add_le k _ _)

/-- Permutation invariance of `vecKNorm k`. -/
@[simp, grind =] theorem vecKNorm_permVec (k : ℕ) (π : Equiv.Perm (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : vecKNorm k (permVec π z) = vecKNorm k z := by
  rw [vecKNorm_def, absVec_permVec, topKSum_permVec, ← vecKNorm_def]

/-- Coordinate sign-flip invariance of `vecKNorm k` when `∀ i, |s i| = 1`. -/
theorem vecKNorm_signFlipVec (k : ℕ) {s : Fin n → ℝ} (hs : ∀ i, |s i| = 1)
    (z : EuclideanSpace ℝ (Fin n)) : vecKNorm k (signFlipVec s z) = vecKNorm k z := by
  rw [vecKNorm_def, absVec_signFlipVec hs, ← vecKNorm_def]

/-- Global continuity of `vecKNorm k` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_vecKNorm (n k : ℕ) : Continuous (vecKNorm (n := n) k) :=
  (continuous_topKSum n k).comp (continuous_absVec n)

/-- Convexity of `vecKNorm k` on `Set.univ : Set (EuclideanSpace ℝ (Fin n))`. -/
theorem convexOn_vecKNorm (n k : ℕ) : ConvexOn ℝ Set.univ (vecKNorm (n := n) k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc vecKNorm k (a • x + b • y)
      ≤ vecKNorm k (a • x) + vecKNorm k (b • y) := vecKNorm_add_le k _ _
    _ = a * vecKNorm k x + b * vecKNorm k y := by
        rw [vecKNorm_smul, vecKNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The Ky-Fan vector-$k$-norm ball `{z ∈ ℝ^n | vecKNorm k z ≤ r}`. -/
def vecKNormBall (n k : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {z | vecKNorm k z ≤ r}
theorem vecKNormBall_def (n k : ℕ) (r : ℝ) :
    vecKNormBall n k r = {z | vecKNorm k z ≤ r} := by rfl
@[simp, grind =] theorem mem_vecKNormBall_iff {n k : ℕ} {r : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ vecKNormBall n k r ↔ vecKNorm k z ≤ r := by rfl

/-- `vecKNormBall n k r` is contained in `topKSumBall n k r`. -/
theorem vecKNormBall_subset_topKSumBall (n k : ℕ) (r : ℝ) :
    vecKNormBall n k r ⊆ topKSumBall n k r :=
  fun z hz ↦ mem_topKSumBall_iff.mpr ((topKSum_le_vecKNorm k z).trans (mem_vecKNormBall_iff.mp hz))

/-- `vecKNormBall n k r` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_vecKNormBall (n k : ℕ) (r : ℝ) : IsClosed (vecKNormBall n k r) :=
  isClosed_le (continuous_vecKNorm n k) continuous_const

/-- `vecKNormBall n k r` is complete in `EuclideanSpace ℝ (Fin n)`. -/
theorem isComplete_vecKNormBall (n k : ℕ) (r : ℝ) : IsComplete (vecKNormBall n k r) :=
  (isClosed_vecKNormBall n k r).isComplete

/-- `vecKNormBall n k r` is convex over `ℝ`. -/
theorem convex_vecKNormBall (n k : ℕ) (r : ℝ) : Convex ℝ (vecKNormBall n k r) := by
  simpa [vecKNormBall_def] using (convexOn_vecKNorm n k).convex_le r

/-- For `0 ≤ r`, `vecKNormBall n k r` is nonempty, witnessed by `0`. -/
theorem nonempty_vecKNormBall (n k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (vecKNormBall n k r).Nonempty := ⟨0, by simp [hr]⟩

private lemma boundary_mem_vecKNormBall {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (hr : 0 ≤ r) : ((r / (k : ℝ)) • onesVec n) ∈ vecKNormBall n k r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [mem_vecKNormBall_iff, vecKNorm_smul, abs_of_nonneg (div_nonneg hr hk_pos.le),
    vecKNorm_of_nonneg k fun i ↦ by simp,
    show (onesVec n : EuclideanSpace ℝ (Fin n)) = 0 + (1 : ℝ) • onesVec n by simp,
    topKSum_add_smul_onesVec hkn, topKSum_zero_right, zero_add, mul_one,
    div_mul_cancel₀ r hk_pos.ne']

end VecKNormAndBall

section VecKNormProjection
variable {n k : ℕ}

/-- Euclidean metric projection of `z₀ : EuclideanSpace ℝ (Fin n)` onto `vecKNormBall n k r` for
`1 ≤ k`, `k ≤ n`, and `0 ≤ r`. -/
noncomputable def projVecKNormBall (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (z₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection (vecKNormBall n k r) ⟨_, boundary_mem_vecKNormBall hk hkn hr⟩
    (isComplete_vecKNormBall n k r) (convex_vecKNormBall n k r) z₀

theorem projVecKNormBall_def (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    projVecKNormBall hk hkn hr z₀ =
      GameTheory.hilbertProjection (vecKNormBall n k r) (nonempty_vecKNormBall n k hr)
        (isComplete_vecKNormBall n k r) (convex_vecKNormBall n k r) z₀ := by rfl

/-- `projVecKNormBall hk hkn hr z₀` belongs to `vecKNormBall n k r`. -/
theorem projVecKNormBall_mem (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    projVecKNormBall hk hkn hr z₀ ∈ vecKNormBall n k r := by
  rw [projVecKNormBall_def]
  exact GameTheory.hilbertProjection_mem (vecKNormBall n k r) (nonempty_vecKNormBall n k hr)
    (isComplete_vecKNormBall n k r) (convex_vecKNormBall n k r) z₀

/-- The Ky-Fan vector-$k$-norm of `projVecKNormBall hk hkn hr z₀` is at most `r`. -/
theorem vecKNorm_projVecKNormBall_le (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (z₀ : EuclideanSpace ℝ (Fin n)) : vecKNorm k (projVecKNormBall hk hkn hr z₀) ≤ r :=
  projVecKNormBall_mem hk hkn hr z₀

/-- Obtuse-angle variational inequality for `projVecKNormBall`: for every feasible
`y ∈ vecKNormBall n k r`, `inner ℝ (z₀ - projVecKNormBall hk hkn hr z₀)
(y - projVecKNormBall hk hkn hr z₀) ≤ 0`. -/
theorem inner_projVecKNormBall_le_zero (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (z₀ : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ vecKNormBall n k r) :
    inner ℝ (z₀ - projVecKNormBall hk hkn hr z₀) (y - projVecKNormBall hk hkn hr z₀) ≤ 0 := by
  rw [projVecKNormBall_def]
  exact GameTheory.inner_hilbertProjection_le_zero (K := vecKNormBall n k r)
    (nonempty_vecKNormBall n k hr) (isComplete_vecKNormBall n k r) (convex_vecKNormBall n k r) z₀ hy

/-- Variational characterization of `projVecKNormBall`: `p = projVecKNormBall hk hkn hr z₀` iff
`p ∈ vecKNormBall n k r` and `inner ℝ (z₀ - p) (y - p) ≤ 0` for all `y ∈ vecKNormBall n k r`. -/
theorem eq_projVecKNormBall_iff (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {z₀ p : EuclideanSpace ℝ (Fin n)} :
    p = projVecKNormBall hk hkn hr z₀ ↔
      p ∈ vecKNormBall n k r ∧ ∀ y ∈ vecKNormBall n k r, inner ℝ (z₀ - p) (y - p) ≤ 0 := by
  rw [projVecKNormBall_def]
  exact GameTheory.eq_hilbertProjection_iff (K := vecKNormBall n k r)
    (nonempty_vecKNormBall n k hr) (isComplete_vecKNormBall n k r) (convex_vecKNormBall n k r)

/-- `projVecKNormBall hk hkn hr z₀` minimizes the Euclidean distance to `z₀` over
`vecKNormBall n k r`. -/
theorem norm_sub_projVecKNormBall_le (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (z₀ : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ vecKNormBall n k r) :
    ‖z₀ - projVecKNormBall hk hkn hr z₀‖ ≤ ‖z₀ - y‖ := by
  set p := projVecKNormBall hk hkn hr z₀
  have hvi := inner_projVecKNormBall_le_zero hk hkn hr z₀ hy
  have hsplit : z₀ - y = (z₀ - p) - (y - p) := by abel
  have hsq : ‖z₀ - p‖ ^ 2 ≤ ‖z₀ - y‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real (z₀ - p) (y - p)]; nlinarith [sq_nonneg ‖y - p‖]
  nlinarith [norm_nonneg (z₀ - p), norm_nonneg (z₀ - y)]

/-- Any feasible input `z₀` (`vecKNorm k z₀ ≤ r`) equals its own projection onto
`vecKNormBall n k r`. -/
theorem projVecKNormBall_eq_self (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : vecKNorm k z₀ ≤ r) :
    projVecKNormBall hk hkn hr z₀ = z₀ := by
  rw [projVecKNormBall_def]
  exact GameTheory.hilbertProjection_eq_self (K := vecKNormBall n k r)
    (nonempty_vecKNormBall n k hr) (isComplete_vecKNormBall n k r) (convex_vecKNormBall n k r)
    (mem_vecKNormBall_iff.mpr hz₀)

/-- Coordinate permutation equivariance of `projVecKNormBall`. -/
theorem projVecKNormBall_permVec (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (π : Equiv.Perm (Fin n)) (z₀ : EuclideanSpace ℝ (Fin n)) :
    projVecKNormBall hk hkn hr (permVec π z₀) = permVec π (projVecKNormBall hk hkn hr z₀) := by
  symm; rw [eq_projVecKNormBall_iff hk hkn hr]
  set p := projVecKNormBall hk hkn hr z₀
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_vecKNormBall_iff, vecKNorm_permVec]; exact vecKNorm_projVecKNormBall_le hk hkn hr z₀
  · have hy' : permVec π.symm y ∈ vecKNormBall n k r := by
      rw [mem_vecKNormBall_iff, vecKNorm_permVec]; exact hy
    rw [← permVec_sub, show y - permVec π p = permVec π (permVec π.symm y - p) by
      rw [permVec_sub, permVec_permVec_symm], inner_permVec]
    exact inner_projVecKNormBall_le_zero hk hkn hr z₀ hy'

/-- Coordinate sign-flip equivariance of `projVecKNormBall` whenever `∀ i, |s i| = 1`. -/
theorem projVecKNormBall_signFlipVec (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {s : Fin n → ℝ} (hs : ∀ i, |s i| = 1) (z₀ : EuclideanSpace ℝ (Fin n)) :
    projVecKNormBall hk hkn hr (signFlipVec s z₀) =
      signFlipVec s (projVecKNormBall hk hkn hr z₀) := by
  symm; rw [eq_projVecKNormBall_iff hk hkn hr]
  set p := projVecKNormBall hk hkn hr z₀
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_vecKNormBall_iff, vecKNorm_signFlipVec k hs]
    exact vecKNorm_projVecKNormBall_le hk hkn hr z₀
  · have hy' : signFlipVec s y ∈ vecKNormBall n k r := by
      rw [mem_vecKNormBall_iff, vecKNorm_signFlipVec k hs]; exact hy
    rw [← signFlipVec_sub, show y - signFlipVec s p = signFlipVec s (signFlipVec s y - p) by
      rw [signFlipVec_sub, signFlipVec_signFlipVec hs], inner_signFlipVec hs]
    exact inner_projVecKNormBall_le_zero hk hkn hr z₀ hy'

/-- Nonnegativity preservation of `projVecKNormBall`: if `0 ≤ z₀.ofLp i` for all `i`, then
`0 ≤ (projVecKNormBall hk hkn hr z₀).ofLp i` for all `i`. -/
theorem projVecKNormBall_nonneg_of_nonneg (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : ∀ i, 0 ≤ z₀.ofLp i) (i : Fin n) :
    0 ≤ (projVecKNormBall hk hkn hr z₀).ofLp i := by
  set p := projVecKNormBall hk hkn hr z₀
  have habs_mem : absVec p ∈ vecKNormBall n k r := by
    rw [mem_vecKNormBall_iff, vecKNorm_absVec]; exact vecKNorm_projVecKNormBall_le hk hkn hr z₀
  have hvi := inner_projVecKNormBall_le_zero hk hkn hr z₀ habs_mem
  rw [PiLp.inner_apply] at hvi
  have hterm_nn : ∀ j : Fin n,
      0 ≤ inner ℝ ((z₀ - p).ofLp j) ((absVec p - p).ofLp j) := fun j ↦ by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, absVec_ofLp_apply, RCLike.inner_apply, conj_trivial]
    rcases le_or_gt 0 (p.ofLp j) with hge | hlt
    · rw [abs_of_nonneg hge, sub_self, zero_mul]
    · exact mul_nonneg (by linarith [abs_of_neg hlt]) (by linarith [hz₀ j])
  have hi0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
    (le_antisymm hvi (sum_nonneg fun j _ ↦ hterm_nn j)) i (mem_univ i)
  simp only [WithLp.ofLp_sub, Pi.sub_apply, absVec_ofLp_apply, RCLike.inner_apply,
    conj_trivial] at hi0
  by_contra hneg; push Not at hneg
  nlinarith [abs_of_neg hneg, hz₀ i]

/-- Nonincreasing order preservation of `projVecKNormBall`: if `z₀` has nonincreasing coordinates
(`Antitone z₀.ofLp`), then `projVecKNormBall hk hkn hr z₀` also has nonincreasing coordinates. -/
theorem antitone_projVecKNormBall_of_antitone (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_anti : Antitone z₀.ofLp) :
    Antitone (projVecKNormBall hk hkn hr z₀).ofLp := by
  set p := projVecKNormBall hk hkn hr z₀
  have hsort_mem : sortedVec p ∈ vecKNormBall n k r := by
    rw [mem_vecKNormBall_iff, sortedVec_eq_permVec_sortDesc, vecKNorm_permVec]
    exact vecKNorm_projVecKNormBall_le hk hkn hr z₀
  have hvi := inner_projVecKNormBall_le_zero hk hkn hr z₀ hsort_mem
  have hrearr : inner ℝ z₀ p ≤ inner ℝ z₀ (sortedVec p) := by
    simpa [sortedVec_eq_self_of_antitone hz₀_anti] using inner_le_inner_sortedVec z₀ p
  have hnorm_le : ‖z₀ - sortedVec p‖ ^ 2 ≤ ‖z₀ - p‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sortedVec]; linarith
  have hdiff_sq : ‖sortedVec p - p‖ ^ 2 ≤ 0 := by
    rw [show z₀ - sortedVec p = (z₀ - p) - (sortedVec p - p) by abel,
      norm_sub_sq_real (z₀ - p) (sortedVec p - p)] at hnorm_le
    linarith
  have hp_eq : sortedVec p = p := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (sortedVec p - p)]) (norm_nonneg _)))
  exact hp_eq ▸ antitone_sortedVec p

/-- `projVecKNormBall` on `absVec z₀` reduces via `Tuple.sortDesc (absVec z₀).ofLp` to
`projVecKNormBall` on the sorted nonnegative vector `sortedVec (absVec z₀)`. -/
theorem projVecKNormBall_absVec_eq_permVec_sortedVec (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (z₀ : EuclideanSpace ℝ (Fin n)) :
    projVecKNormBall hk hkn hr (absVec z₀) =
      permVec (Tuple.sortDesc (absVec z₀).ofLp).symm
        (projVecKNormBall hk hkn hr (sortedVec (absVec z₀))) := by
  rw [sortedVec_eq_permVec_sortDesc, projVecKNormBall_permVec, permVec_symm_permVec]

/-- Explicit recovery of `projVecKNormBall hk hkn hr z₀` for any `z₀ : EuclideanSpace ℝ (Fin n)`
from the sorted nonnegative projection `projVecKNormBall hk hkn hr (sortedVec (absVec z₀))` by
unsorting via `(Tuple.sortDesc (absVec z₀).ofLp).symm` and restoring signs via `unitSignOf z₀`. -/
theorem projVecKNormBall_eq_signFlipVec_permVec_sortedVec_absVec (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) (z₀ : EuclideanSpace ℝ (Fin n)) :
    projVecKNormBall hk hkn hr z₀ =
      signFlipVec (unitSignOf z₀)
        (permVec (Tuple.sortDesc (absVec z₀).ofLp).symm
          (projVecKNormBall hk hkn hr (sortedVec (absVec z₀)))) := by
  rw [← projVecKNormBall_absVec_eq_permVec_sortedVec hk hkn hr z₀,
    ← projVecKNormBall_signFlipVec hk hkn hr (abs_unitSignOf z₀),
    signFlipVec_unitSignOf_absVec]

end VecKNormProjection

/-! ### 2. Sorted polyhedral formulation and augmented Stieltjes PLCP -/

section SortedPolyhedronAndPLCP

/-- Augmented isotonic difference matrix `E : Matrix (Fin n) (Fin n) ℝ` whose row `i` is
`diffMatrix n ⟨i.1, _⟩` for `i.1 + 1 < n` and the unit row `Pi.single i 1` at `i.1 + 1 = n`. -/
def augDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if h : i.1 + 1 < n then diffMatrix n ⟨i.1, by omega⟩ j
    else if j = i then 1 else 0
theorem augDiffMatrix_def (n : ℕ) :
    augDiffMatrix n = fun i j ↦
      if h : i.1 + 1 < n then diffMatrix n ⟨i.1, by omega⟩ j
      else if j = i then 1 else 0 := by rfl
@[simp, grind =] theorem augDiffMatrix_apply (n : ℕ) (i j : Fin n) :
    augDiffMatrix n i j =
      if h : i.1 + 1 < n then diffMatrix n ⟨i.1, by omega⟩ j
      else if j = i then 1 else 0 := by rfl

/-- For `i.1 + 1 < n`, row `i` of `augDiffMatrix n` equals `diffMatrix n ⟨i.1, _⟩`. -/
theorem augDiffMatrix_row_of_lt {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n) :
    augDiffMatrix n i = diffMatrix n ⟨i.1, by omega⟩ := by ext j; simp [hi]

/-- At the final row `i.1 + 1 = n`, row `i` of `augDiffMatrix n` equals `Pi.single i 1`. -/
theorem augDiffMatrix_row_last {n : ℕ} {i : Fin n} (hi : i.1 + 1 = n) :
    augDiffMatrix n i = Pi.single i 1 := by
  ext j; rw [augDiffMatrix_apply, dite_eq_right (by omega : ¬ i.1 + 1 < n)]
  rcases eq_or_ne j i with rfl | hne <;> simp [*]

@[simp] theorem augDiffMatrix_mulVec_of_lt {n : ℕ} (z : Fin n → ℝ) {i : Fin n}
    (hi : i.1 + 1 < n) : (augDiffMatrix n *ᵥ z) i = z i - z ⟨i.1 + 1, hi⟩ := by
  have hrow : (augDiffMatrix n *ᵥ z) i = (diffMatrix n *ᵥ z) ⟨i.1, by omega⟩ := by
    simp [mulVec, dotProduct, hi]
  rw [hrow, diffMatrix_mulVec_apply]

@[simp] theorem augDiffMatrix_mulVec_last {n : ℕ} (z : Fin n → ℝ) {i : Fin n}
    (hi : i.1 + 1 = n) : (augDiffMatrix n *ᵥ z) i = z i := by
  simp [mulVec, dotProduct, show ¬ i.1 + 1 < n by omega]

/-- Nonnegativity of `augDiffMatrix n *ᵥ z` characterizes nonincreasing nonnegative tuples:
`0 ≤ augDiffMatrix n *ᵥ z ↔ Antitone z ∧ ∀ i, 0 ≤ z i`. -/
theorem augDiffMatrix_mulVec_nonneg_iff {n : ℕ} {z : Fin n → ℝ} :
    0 ≤ augDiffMatrix n *ᵥ z ↔ Antitone z ∧ ∀ i, 0 ≤ z i := by
  constructor
  · intro hnn
    have hdiff : 0 ≤ diffMatrix n *ᵥ z := fun m ↦ by
      let i : Fin n := ⟨m.1, by omega⟩
      have hi : i.1 + 1 < n := by change m.1 + 1 < n; omega
      simpa [Pi.zero_apply, augDiffMatrix_mulVec_of_lt z hi, diffMatrix_mulVec_apply] using hnn i
    have hanti : Antitone z := antitone_iff_diffMatrix_mulVec_nonneg.mpr hdiff
    refine ⟨hanti, fun i ↦ ?_⟩
    let last : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
    have hlast_eq : last.1 + 1 = n := by dsimp [last]; have := i.isLt; omega
    have hlast_nn : 0 ≤ z last := by simpa [augDiffMatrix_mulVec_last z hlast_eq] using hnn last
    exact hlast_nn.trans (hanti (Fin.le_def.mpr (by dsimp [last]; omega)))
  · rintro ⟨hanti, hnn⟩ i
    rw [Pi.zero_apply]
    by_cases hi : i.1 + 1 < n
    · rw [augDiffMatrix_mulVec_of_lt z hi, sub_nonneg]
      exact hanti (Fin.le_def.mpr (Nat.le_succ i.1))
    · rw [augDiffMatrix_mulVec_last z (by omega)]; exact hnn i

/-- Upper-triangular all-ones matrix `augDiffMatrixInv n`, the explicit inverse of
`augDiffMatrix n`. -/
def augDiffMatrixInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ if i ≤ j then 1 else 0
theorem augDiffMatrixInv_def (n : ℕ) :
    augDiffMatrixInv n = fun i j ↦ if i ≤ j then 1 else 0 := by rfl
@[simp, grind =] theorem augDiffMatrixInv_apply (n : ℕ) (i j : Fin n) :
    augDiffMatrixInv n i j = if i ≤ j then 1 else 0 := by rfl

/-- Right-inverse identity `augDiffMatrix n * augDiffMatrixInv n = 1`. -/
theorem augDiffMatrix_mul_augDiffMatrixInv (n : ℕ) :
    augDiffMatrix n * augDiffMatrixInv n = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  change (augDiffMatrix n *ᵥ fun k ↦ augDiffMatrixInv n k j) i = if i = j then 1 else 0
  by_cases hi : i.1 + 1 < n
  · rw [augDiffMatrix_mulVec_of_lt _ hi, augDiffMatrixInv_apply, augDiffMatrixInv_apply]
    rcases eq_or_ne i j with rfl | hne
    · have hnot : ¬ (⟨i.1 + 1, hi⟩ : Fin n) ≤ i :=
        not_le_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self i.1))
      rw [ite_eq_left le_rfl, ite_eq_right hnot, sub_zero, ite_eq_left rfl]
    · rw [ite_eq_right hne]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rw [ite_eq_left (Fin.le_def.mpr hlt.le),
          ite_eq_left (Fin.le_def.mpr (show i.1 + 1 ≤ j.1 by omega)), sub_self]
      · have hn1 : ¬ i ≤ j := not_le_of_gt (Fin.lt_def.mpr hgt)
        have hn2 : ¬ (⟨i.1 + 1, hi⟩ : Fin n) ≤ j :=
          not_le_of_gt (Fin.lt_def.mpr (show j.1 < i.1 + 1 by omega))
        rw [ite_eq_right hn1, ite_eq_right hn2, sub_self]
  · rw [augDiffMatrix_mulVec_last _ (by omega), augDiffMatrixInv_apply]
    have hiff : (i ≤ j) ↔ i = j :=
      ⟨fun h ↦ Fin.ext (by have := Fin.le_def.mp h; omega), fun h ↦ h.le⟩
    by_cases hij : i = j <;> simp [hiff, hij]

/-- Left-inverse identity `augDiffMatrixInv n * augDiffMatrix n = 1`. -/
theorem augDiffMatrixInv_mul_augDiffMatrix (n : ℕ) :
    augDiffMatrixInv n * augDiffMatrix n = 1 :=
  mul_eq_one_comm.mp (augDiffMatrix_mul_augDiffMatrixInv n)

/-- Nonsingular inverse formula `(augDiffMatrix n)⁻¹ = augDiffMatrixInv n`. -/
theorem inv_augDiffMatrix (n : ℕ) : (augDiffMatrix n)⁻¹ = augDiffMatrixInv n :=
  inv_eq_right_inv (augDiffMatrix_mul_augDiffMatrixInv n)

/-- `augDiffMatrix n` is invertible in `Matrix (Fin n) (Fin n) ℝ` for every `n : ℕ`. -/
theorem isUnit_augDiffMatrix (n : ℕ) : IsUnit (augDiffMatrix n) :=
  isUnit_iff_exists_inv.mpr ⟨augDiffMatrixInv n, augDiffMatrix_mul_augDiffMatrixInv n⟩

/-- Explicit tridiagonal entry formula for `augDiffMatrix n * (augDiffMatrix n)ᵀ`: diagonal entries
are `2` for `i.1 + 1 < n` and `1` at `i.1 + 1 = n`, super- and sub-diagonal entries are `-1`, and
all other entries vanish. -/
theorem augDiffMatrix_mul_transpose_apply {n : ℕ} (i j : Fin n) :
    (augDiffMatrix n * (augDiffMatrix n)ᵀ) i j =
      if i = j then (if i.1 + 1 < n then 2 else 1)
      else if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then -1
      else 0 := by
  have hmv : (augDiffMatrix n * (augDiffMatrix n)ᵀ) i j =
      (augDiffMatrix n *ᵥ augDiffMatrix n j) i := by simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmv]
  have hval : ∀ a k : Fin n, augDiffMatrix n a k =
      if a.1 + 1 < n then (if k.1 = a.1 then 1 else if k.1 = a.1 + 1 then -1 else 0)
      else (if k.1 = a.1 then 1 else 0) := fun a k ↦ by
    rw [augDiffMatrix_apply]
    by_cases ha : a.1 + 1 < n
    · simp only [ha, ↓reduceDIte, ↓reduceIte, diffMatrix_apply]
    · simp only [ha, ↓reduceDIte, ↓reduceIte]
      rcases eq_or_ne k a with rfl | hka
      · simp
      · simp [hka, Fin.val_ne_of_ne hka]
  by_cases hi : i.1 + 1 < n
  · rw [augDiffMatrix_mulVec_of_lt _ hi, hval j i, hval j ⟨i.1 + 1, hi⟩]
    change (if j.1 + 1 < n then (if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0)
        else (if i.1 = j.1 then 1 else 0)) -
      (if j.1 + 1 < n then (if i.1 + 1 = j.1 then 1 else if i.1 + 1 = j.1 + 1 then -1 else 0)
        else (if i.1 + 1 = j.1 then 1 else 0)) = _
    rcases eq_or_ne i j with rfl | hne
    · simp only [hi, ↓reduceIte]; norm_num
    · rw [ite_eq_right hne]
      have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      by_cases hj : j.1 + 1 < n
      · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right hne_val,
          ite_eq_right (by omega : i.1 + 1 ≠ j.1 + 1)]
        by_cases h1 : j.1 = i.1 + 1
        · rw [ite_eq_left (Or.inl h1), ite_eq_right (by omega : i.1 ≠ j.1 + 1),
            ite_eq_left h1.symm]; norm_num
        · rw [ite_eq_right (Ne.symm h1)]
          by_cases h2 : i.1 = j.1 + 1
          · rw [ite_eq_left (Or.inr h2), ite_eq_left h2]; norm_num
          · rw [ite_eq_right h2, ite_eq_right (by tauto)]; norm_num
      · have hj_last : j.1 + 1 = n := by have := j.isLt; omega
        rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hne_val]
        by_cases h1 : j.1 = i.1 + 1
        · rw [ite_eq_left (Or.inl h1), ite_eq_left h1.symm]; norm_num
        · rw [ite_eq_right (Ne.symm h1),
            ite_eq_right (by omega : ¬ (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1)), sub_zero]
  · rw [augDiffMatrix_mulVec_last _ (by omega), hval j i]
    rcases eq_or_ne i j with rfl | hne
    · simp [hi]
    · rw [ite_eq_right hne]
      have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      have hj : j.1 + 1 < n := by have := i.isLt; have := j.isLt; omega
      rw [ite_eq_left hj, ite_eq_right hne_val]
      by_cases h2 : i.1 = j.1 + 1 <;> simp [h2, show j.1 ≠ i.1 + 1 by omega]

/-- `augDiffMatrix n * (augDiffMatrix n)ᵀ` is a $Z$-matrix for every `n : ℕ`. -/
theorem isZMatrix_augDiffMatrix_mul_transpose (n : ℕ) :
    (augDiffMatrix n * (augDiffMatrix n)ᵀ).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [augDiffMatrix_mul_transpose_apply, ite_eq_right hij]; split_ifs <;> norm_num

/-- `augDiffMatrix n * (augDiffMatrix n)ᵀ` is positive definite for every `n : ℕ`. -/
theorem posDef_augDiffMatrix_mul_transpose (n : ℕ) :
    (augDiffMatrix n * (augDiffMatrix n)ᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose], fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [show x ⬝ᵥ (augDiffMatrix n * (augDiffMatrix n)ᵀ) *ᵥ x =
      ((augDiffMatrix n)ᵀ *ᵥ x) ⬝ᵥ ((augDiffMatrix n)ᵀ *ᵥ x) by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]]
  have hET : IsUnit (augDiffMatrix n)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_augDiffMatrix n)
  have hv : (augDiffMatrix n)ᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx
    (Matrix.mulVec_injective_iff_isUnit.mpr hET (h0.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (single_le_sum (fun j _ ↦ mul_self_nonneg (((augDiffMatrix n)ᵀ *ᵥ x) j)) (mem_univ i))

/-- `augDiffMatrix n * (augDiffMatrix n)ᵀ` is a Stieltjes matrix (symmetric positive definite
$Z$-matrix) for every `n : ℕ`. -/
theorem isStieltjes_augDiffMatrix_mul_transpose (n : ℕ) :
    (augDiffMatrix n * (augDiffMatrix n)ᵀ).IsStieltjes :=
  Matrix.isStieltjes_iff_posDef.mpr
    ⟨isZMatrix_augDiffMatrix_mul_transpose n, posDef_augDiffMatrix_mul_transpose n⟩

/-- Direction vector identity: for all `1 ≤ k` and `k ≤ n`,
`-augDiffMatrix n *ᵥ (topOnesVec n k).ofLp = -Pi.single ⟨k - 1, _⟩ 1`. -/
theorem neg_augDiffMatrix_mulVec_topOnesVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    -augDiffMatrix n *ᵥ (topOnesVec n k).ofLp = -Pi.single ⟨k - 1, by omega⟩ 1 := by
  ext i; simp only [Matrix.neg_mulVec, Pi.neg_apply]; congr 1
  set idx : Fin n := ⟨k - 1, by omega⟩
  by_cases hi : i.1 + 1 < n
  · rw [augDiffMatrix_mulVec_of_lt _ hi, topOnesVec_ofLp_apply, topOnesVec_ofLp_apply]
    change (if i.1 < k then (1 : ℝ) else 0) - (if i.1 + 1 < k then 1 else 0) =
      (Pi.single idx (1 : ℝ) : Fin n → ℝ) i
    rcases eq_or_ne i idx with rfl | hne
    · rw [Pi.single_eq_same, ite_eq_left (by dsimp [idx]; omega),
        ite_eq_right (by dsimp [idx]; omega), sub_zero]
    · rw [Pi.single_eq_of_ne hne]
      have hne_val : i.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h)
      by_cases hik : i.1 < k
      · rw [ite_eq_left hik, ite_eq_left (by omega), sub_self]
      · rw [ite_eq_right hik, ite_eq_right (by omega), sub_self]
  · rw [augDiffMatrix_mulVec_last _ (by omega), topOnesVec_ofLp_apply]
    rcases eq_or_ne i idx with rfl | hne
    · rw [Pi.single_eq_same, ite_eq_left (by dsimp [idx]; omega)]
    · rw [Pi.single_eq_of_ne hne]
      have hne_val : i.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h)
      exact ite_eq_right (by omega)

/-- Constraint matrix `V : Matrix (Fin (n + 1)) (Fin n) ℝ` of the sorted vector-$k$-norm QP:
row `0` is `(topOnesVec n k).ofLp` and row `i.succ` is `-augDiffMatrix n i`. -/
def vecKNormConstraintMatrix (n k : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Fin.cases (topOnesVec n k).ofLp (fun i ↦ -augDiffMatrix n i)
theorem vecKNormConstraintMatrix_def (n k : ℕ) :
    vecKNormConstraintMatrix n k =
      Fin.cases (topOnesVec n k).ofLp (fun i ↦ -augDiffMatrix n i) := by rfl
@[simp, grind =] theorem vecKNormConstraintMatrix_zero (n k : ℕ) :
    vecKNormConstraintMatrix n k 0 = (topOnesVec n k).ofLp := by rfl
@[simp, grind =] theorem vecKNormConstraintMatrix_succ (n k : ℕ) (i : Fin n) :
    vecKNormConstraintMatrix n k i.succ = -augDiffMatrix n i := by rfl

/-- Right-hand side vector `v = (r, 0, ..., 0) : Fin (n + 1) → ℝ` of the sorted vector-$k$-norm
polyhedral region. -/
def vecKNormRhs (n : ℕ) (r : ℝ) : Fin (n + 1) → ℝ := Fin.cases r (fun _ ↦ 0)
theorem vecKNormRhs_def (n : ℕ) (r : ℝ) : vecKNormRhs n r = Fin.cases r (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem vecKNormRhs_zero (n : ℕ) (r : ℝ) : vecKNormRhs n r 0 = r := by rfl
@[simp, grind =] theorem vecKNormRhs_succ (n : ℕ) (r : ℝ) (i : Fin n) :
    vecKNormRhs n r i.succ = 0 := by rfl

/-- Polyhedral feasible set `{z ∈ ℝ^n | ∑_{i < k} z_i ≤ r ∧ Antitone z ∧ ∀ i, 0 ≤ z_i}` of the
sorted vector-$k$-norm projection formulation. -/
def sortedVecKNormFeasibleSet (n k : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | (∑ i : Fin n, if i.1 < k then z.ofLp i else 0) ≤ r ∧
    Antitone z.ofLp ∧ ∀ i, 0 ≤ z.ofLp i}
theorem sortedVecKNormFeasibleSet_def (n k : ℕ) (r : ℝ) :
    sortedVecKNormFeasibleSet n k r =
      {z | (∑ i : Fin n, if i.1 < k then z.ofLp i else 0) ≤ r ∧
        Antitone z.ofLp ∧ ∀ i, 0 ≤ z.ofLp i} := by rfl
@[simp, grind =] theorem mem_sortedVecKNormFeasibleSet_iff {n k : ℕ} {r : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sortedVecKNormFeasibleSet n k r ↔
      (∑ i : Fin n, if i.1 < k then z.ofLp i else 0) ≤ r ∧
        Antitone z.ofLp ∧ ∀ i, 0 ≤ z.ofLp i := by rfl

/-- `sortedVecKNormFeasibleSet n k r` consists precisely of the nonincreasing nonnegative vectors
in `vecKNormBall n k r`. -/
theorem mem_sortedVecKNormFeasibleSet_iff_mem_vecKNormBall {n k : ℕ} {r : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sortedVecKNormFeasibleSet n k r ↔
      z ∈ vecKNormBall n k r ∧ Antitone z.ofLp ∧ ∀ i, 0 ≤ z.ofLp i := by
  rw [mem_sortedVecKNormFeasibleSet_iff, mem_vecKNormBall_iff]
  refine ⟨fun ⟨hsum, hanti, hnn⟩ ↦ ⟨?_, hanti, hnn⟩, fun ⟨hball, hanti, hnn⟩ ↦ ⟨?_, hanti, hnn⟩⟩
  · rwa [vecKNorm_of_nonneg k hnn, topKSum_of_antitone hanti k]
  · rwa [vecKNorm_of_nonneg k hnn, topKSum_of_antitone hanti k] at hball

/-- Polyhedral linear-inequality characterization `V *ᵥ z.ofLp ≤ v` of
`sortedVecKNormFeasibleSet n k r`. -/
theorem mem_sortedVecKNormFeasibleSet_iff_mulVec_le {n k : ℕ} {r : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sortedVecKNormFeasibleSet n k r ↔
      vecKNormConstraintMatrix n k *ᵥ z.ofLp ≤ vecKNormRhs n r := by
  rw [mem_sortedVecKNormFeasibleSet_iff, ← augDiffMatrix_mulVec_nonneg_iff,
    show (vecKNormConstraintMatrix n k *ᵥ z.ofLp ≤ vecKNormRhs n r) ↔
      ∀ j : Fin (n + 1), (vecKNormConstraintMatrix n k *ᵥ z.ofLp) j ≤ vecKNormRhs n r j from
      Pi.le_def, Fin.forall_fin_succ]
  have h0 : (vecKNormConstraintMatrix n k *ᵥ z.ofLp) 0 =
      ∑ i : Fin n, if i.1 < k then z.ofLp i else 0 := by simp [mulVec, dotProduct]
  have hsucc : ∀ i : Fin n,
      (vecKNormConstraintMatrix n k *ᵥ z.ofLp) i.succ = -(augDiffMatrix n *ᵥ z.ofLp) i :=
    fun i ↦ by simp [mulVec, dotProduct]
  rw [h0, vecKNormRhs_zero]
  refine and_congr_right fun _ ↦ ⟨fun hnn i ↦ ?_, fun hle i ↦ ?_⟩
  · have hi : 0 ≤ (augDiffMatrix n *ᵥ z.ofLp) i := hnn i
    rw [hsucc i, vecKNormRhs_succ]; linarith
  · have hi := hle i; rw [hsucc i, vecKNormRhs_succ] at hi; rw [Pi.zero_apply]; linarith

/-- Whenever `∀ i, 0 ≤ z₀.ofLp i`, `projVecKNormBall hk hkn hr (sortedVec z₀)` belongs to
`sortedVecKNormFeasibleSet n k r`. -/
theorem projVecKNormBall_sortedVec_mem_sortedVecKNormFeasibleSet {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ∀ i, 0 ≤ z₀.ofLp i) :
    projVecKNormBall hk hkn hr (sortedVec z₀) ∈ sortedVecKNormFeasibleSet n k r := by
  have hsort_nn : ∀ i, 0 ≤ (sortedVec z₀).ofLp i := fun i ↦ by
    rw [sortedVec_eq_permVec_sortDesc]; exact hz₀ _
  exact mem_sortedVecKNormFeasibleSet_iff_mem_vecKNormBall.mpr
    ⟨projVecKNormBall_mem hk hkn hr (sortedVec z₀),
      antitone_projVecKNormBall_of_antitone hk hkn hr (antitone_sortedVec z₀),
      projVecKNormBall_nonneg_of_nonneg hk hkn hr hsort_nn⟩

/-- Equivalence of the sorted vector-$k$-norm QP with `projVecKNormBall hk hkn hr (sortedVec z₀)`
whenever `∀ i, 0 ≤ z₀.ofLp i` (in particular for `absVec z₀`). -/
theorem isMinOn_sortedVecKNormFeasibleSet_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ z : EuclideanSpace ℝ (Fin n)} (hz₀ : ∀ i, 0 ≤ z₀.ofLp i) :
    (z ∈ sortedVecKNormFeasibleSet n k r ∧
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w - sortedVec z₀‖ ^ 2)
          (sortedVecKNormFeasibleSet n k r) z) ↔
      z = projVecKNormBall hk hkn hr (sortedVec z₀) := by
  set s₀ := sortedVec z₀
  set p := projVecKNormBall hk hkn hr s₀
  have hpS : p ∈ sortedVecKNormFeasibleSet n k r :=
    projVecKNormBall_sortedVec_mem_sortedVecKNormFeasibleSet hk hkn hr hz₀
  rw [isMinOn_iff]
  refine ⟨fun ⟨hzS, hmin⟩ ↦ ?_, ?_⟩
  · have hle := hmin p hpS
    have hvi := inner_projVecKNormBall_le_zero hk hkn hr s₀
      (mem_sortedVecKNormFeasibleSet_iff_mem_vecKNormBall.mp hzS).1
    have hsq : ‖s₀ - z‖ ^ 2 = ‖s₀ - p‖ ^ 2 - 2 * inner ℝ (s₀ - p) (z - p) + ‖z - p‖ ^ 2 := by
      rw [show s₀ - z = (s₀ - p) - (z - p) by abel, norm_sub_sq_real (s₀ - p) (z - p)]
    rw [norm_sub_rev z s₀, norm_sub_rev p s₀] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (z - p)]) (norm_nonneg _)))
  · rintro rfl; refine ⟨hpS, fun w hw ↦ ?_⟩
    have hvi := inner_projVecKNormBall_le_zero hk hkn hr s₀
      (mem_sortedVecKNormFeasibleSet_iff_mem_vecKNormBall.mp hw).1
    have hsq : ‖s₀ - w‖ ^ 2 = ‖s₀ - p‖ ^ 2 - 2 * inner ℝ (s₀ - p) (w - p) + ‖w - p‖ ^ 2 := by
      rw [show s₀ - w = (s₀ - p) - (w - p) by abel, norm_sub_sq_real (s₀ - p) (w - p)]
    rw [norm_sub_rev p s₀, norm_sub_rev w s₀]
    nlinarith [sq_nonneg ‖w - p‖]

/-- Penalized subproblem KKT / LCP equivalence for `M = E * Eᵀ`, `q = E *ᵥ s₀.ofLp`, and
`d = -E *ᵥ (topOnesVec n k).ofLp`: `u` solves `LCP(E * Eᵀ, q + lam • d)` if and only if
`z := WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + Eᵀ *ᵥ u)` lies in the monotone
nonnegative cone `{w | Antitone w.ofLp ∧ ∀ i, 0 ≤ w.ofLp i}` and minimizes the penalized objective
`(1 / 2) * ‖w - s₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) w - r)` over that cone. -/
theorem isLCPSolution_augDiffMatrix_penalized_iff {n : ℕ} (k : ℕ) (r lam : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    let E := augDiffMatrix n
    let z : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + Eᵀ *ᵥ u)
    let K : Set (EuclideanSpace ℝ (Fin n)) := {w | Antitone w.ofLp ∧ ∀ i, 0 ≤ w.ofLp i}
    Complementarity.IsLCPSolution (E * Eᵀ)
        (E *ᵥ s₀.ofLp + lam • (-E *ᵥ (topOnesVec n k).ofLp)) u ↔
      z ∈ K ∧ IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ‖w - s₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) w - r)) K z := by
  intro E z K
  set c : EuclideanSpace ℝ (Fin n) := s₀ - lam • topOnesVec n k
  have hz_c : z.ofLp = c.ofLp + Eᵀ *ᵥ u := by ext i; simp [z, c]
  have hEz : (E * Eᵀ) *ᵥ u + (E *ᵥ s₀.ofLp + lam • (-E *ᵥ (topOnesVec n k).ofLp)) =
      E *ᵥ z.ofLp := by
    ext i
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, ← Matrix.mulVec_mulVec, hz_c,
      Matrix.mulVec_add, Pi.add_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.neg_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have hobj_diff : ∀ w : EuclideanSpace ℝ (Fin n),
      ((1 / 2 : ℝ) * ‖w - s₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) w - r)) -
        ((1 / 2 : ℝ) * ‖z - s₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) z - r)) =
      (1 / 2 : ℝ) * ‖w - z‖ ^ 2 - inner ℝ (c - z) (w - z) := fun w ↦ by
    have hnorm : ‖w - s₀‖ ^ 2 - ‖z - s₀‖ ^ 2 =
        ‖w - z‖ ^ 2 + 2 * inner ℝ (z - s₀) (w - z) := by
      rw [show w - s₀ = (z - s₀) + (w - z) by abel, norm_add_sq_real (z - s₀) (w - z)]; ring
    have hinn : inner ℝ (c - z) (w - z) =
        inner ℝ (s₀ - z) (w - z) - lam * (inner ℝ (topOnesVec n k) w -
          inner ℝ (topOnesVec n k) z) := by
      rw [show c - z = (s₀ - z) - lam • topOnesVec n k by dsimp [c]; abel,
        inner_sub_left, real_inner_smul_left, ← inner_sub_right]
    have hneg : inner ℝ (z - s₀) (w - z) = -inner ℝ (s₀ - z) (w - z) := by
      rw [show z - s₀ = -(s₀ - z) by abel, inner_neg_left]
    linarith
  have hinn_u : ∀ y : EuclideanSpace ℝ (Fin n),
      inner ℝ (c - z) (y - z) = -(u ⬝ᵥ (E *ᵥ y.ofLp - E *ᵥ z.ofLp)) := fun y ↦ by
    have hcz : (c - z).ofLp = -(Eᵀ *ᵥ u) := by
      ext i; have hi := congrFun hz_c i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    have htr : (Eᵀ *ᵥ u) ⬝ᵥ (y.ofLp - z.ofLp) = u ⬝ᵥ (E *ᵥ (y.ofLp - z.ofLp)) := by
      simp only [dotProduct, mulVec, Matrix.transpose_apply, sum_mul, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    calc inner ℝ (c - z) (y - z)
        = (y - z).ofLp ⬝ᵥ (c - z).ofLp := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      _ = (y.ofLp - z.ofLp) ⬝ᵥ -(Eᵀ *ᵥ u) := by rw [hcz]; rfl
      _ = -((Eᵀ *ᵥ u) ⬝ᵥ (y.ofLp - z.ofLp)) := by rw [dotProduct_neg, dotProduct_comm]
      _ = -(u ⬝ᵥ (E *ᵥ y.ofLp - E *ᵥ z.ofLp)) := by rw [htr, Matrix.mulVec_sub]
  rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero, hEz, isMinOn_iff]
  constructor
  · rintro ⟨hu_nn, hEz_nn, hdot⟩
    refine ⟨augDiffMatrix_mulVec_nonneg_iff.mp hEz_nn, fun w hw ↦ ?_⟩
    have hEw_nn : 0 ≤ E *ᵥ w.ofLp := augDiffMatrix_mulVec_nonneg_iff.mpr hw
    have hvi : inner ℝ (c - z) (w - z) ≤ 0 := by
      rw [hinn_u w, dotProduct_sub, hdot, sub_zero, neg_nonpos]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) (hEw_nn i)
    linarith [hobj_diff w, sq_nonneg ‖w - z‖]
  · rintro ⟨hzK, hmin⟩
    have hEz_nn : 0 ≤ E *ᵥ z.ofLp := augDiffMatrix_mulVec_nonneg_iff.mpr hzK
    have hvi : ∀ y ∈ K, inner ℝ (c - z) (y - z) ≤ 0 := fun y hy ↦ by
      by_contra hpos; push Not at hpos
      set δ := inner ℝ (c - z) (y - z)
      have hyz_ne : ‖y - z‖ ^ 2 ≠ 0 := fun h0 ↦ by
        have hyz0 : y - z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        have hpos' : 0 < inner ℝ (c - z) (y - z) := hpos
        rw [hyz0, inner_zero_right] at hpos'; exact lt_irrefl 0 hpos'
      have hyz_pos : 0 < ‖y - z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hyz_ne.symm
      set t : ℝ := min 1 (δ / ‖y - z‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hyz_pos)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_le_div : t * ‖y - z‖ ^ 2 ≤ δ := (le_div_iff₀ hyz_pos).mp (min_le_right _ _)
      let w : EuclideanSpace ℝ (Fin n) := (1 - t) • z + t • y
      have hwK : w ∈ K := ⟨fun i j hij ↦ add_le_add
        (mul_le_mul_of_nonneg_left (hzK.1 hij) (sub_nonneg.mpr ht_le_one))
        (mul_le_mul_of_nonneg_left (hy.1 hij) ht_pos.le),
        fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le_one) (hzK.2 i))
          (mul_nonneg ht_pos.le (hy.2 i))⟩
      have hwz : w - z = t • (y - z) := by ext i; simp [w]; ring
      have hle := hmin w hwK
      have hdiff := hobj_diff w
      rw [hwz, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, real_inner_smul_right] at hdiff
      nlinarith
    have hu_nn : ∀ i : Fin n, 0 ≤ u i := fun i ↦ by
      let v : Fin n → ℝ := augDiffMatrixInv n *ᵥ Pi.single i 1
      have hEv : E *ᵥ v = Pi.single i 1 := by
        simp only [E, v, Matrix.mulVec_mulVec, augDiffMatrix_mul_augDiffMatrixInv,
          Matrix.one_mulVec]
      let y : EuclideanSpace ℝ (Fin n) := z + WithLp.toLp 2 v
      have hy_mv : E *ᵥ y.ofLp = E *ᵥ z.ofLp + Pi.single i 1 := by
        rw [show y.ofLp = z.ofLp + v from rfl, Matrix.mulVec_add, hEv]
      have hyK : y ∈ K := augDiffMatrix_mulVec_nonneg_iff.mp fun j ↦ by
        rw [Pi.zero_apply, show augDiffMatrix n *ᵥ y.ofLp = E *ᵥ y.ofLp from rfl, hy_mv,
          Pi.add_apply]
        have hsingle : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
          rcases eq_or_ne j i with rfl | hne <;> simp [*]
        have hzj : 0 ≤ (E *ᵥ z.ofLp) j := hEz_nn j
        linarith
      have hy_vi := hvi y hyK
      rw [hinn_u y, hy_mv, add_sub_cancel_left] at hy_vi
      simpa using hy_vi
    have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have h0_vi := hvi 0 h0K
    rw [hinn_u 0, WithLp.ofLp_zero, Matrix.mulVec_zero, zero_sub, dotProduct_neg,
      neg_neg] at h0_vi
    exact ⟨hu_nn, hEz_nn, le_antisymm h0_vi
      (sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) (hEz_nn i))⟩

/-- Parametric LCP optimality for the sorted vector-$k$-norm projection problem: for `1 ≤ k`,
`k ≤ n`, `0 ≤ r`, and a nonincreasing nonnegative vector `s₀`, if `0 ≤ lam`, `u` solves
`LCP(E * Eᵀ, E *ᵥ s₀.ofLp + lam • (-E *ᵥ (topOnesVec n k).ofLp))`, and the recovered primal
vector `z := WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + Eᵀ *ᵥ u)` satisfies budget
feasibility `inner ℝ (topOnesVec n k) z ≤ r` and complementarity
`lam * (r - inner ℝ (topOnesVec n k) z) = 0`, then `z = projVecKNormBall hk hkn hr s₀`. -/
theorem eq_projVecKNormBall_of_augDiffMatrix_plcp {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {s₀ : EuclideanSpace ℝ (Fin n)} (hs₀_nn : ∀ i, 0 ≤ s₀.ofLp i)
    (hs₀_anti : Antitone s₀.ofLp) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin n → ℝ}
    (hlcp : Complementarity.IsLCPSolution (augDiffMatrix n * (augDiffMatrix n)ᵀ)
      (augDiffMatrix n *ᵥ s₀.ofLp + lam • (-augDiffMatrix n *ᵥ (topOnesVec n k).ofLp)) u)
    (hbud : inner ℝ (topOnesVec n k)
      (WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + (augDiffMatrix n)ᵀ *ᵥ u)) ≤ r)
    (hcomp : lam * (r - inner ℝ (topOnesVec n k)
      (WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + (augDiffMatrix n)ᵀ *ᵥ u))) = 0) :
    WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + (augDiffMatrix n)ᵀ *ᵥ u) =
      projVecKNormBall hk hkn hr s₀ := by
  let E := augDiffMatrix n
  set z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (s₀.ofLp - lam • (topOnesVec n k).ofLp + Eᵀ *ᵥ u)
  obtain ⟨hzK, hminK⟩ := (isLCPSolution_augDiffMatrix_penalized_iff k r lam s₀ u).mp hlcp
  have hz_sort : z ∈ sortedVecKNormFeasibleSet n k r := by
    rw [mem_sortedVecKNormFeasibleSet_iff, ← inner_topOnesVec_left]
    exact ⟨hbud, hzK.1, hzK.2⟩
  have hs₀_eq : sortedVec s₀ = s₀ := sortedVec_eq_self_of_antitone hs₀_anti
  rw [← hs₀_eq, ← isMinOn_sortedVecKNormFeasibleSet_iff hk hkn hr hs₀_nn]
  refine ⟨hz_sort, isMinOn_iff.mpr fun w hw ↦ ?_⟩
  rw [hs₀_eq]
  rcases mem_sortedVecKNormFeasibleSet_iff.mp hw with ⟨hw_bud, hw_anti, hw_nn⟩
  have hpen := isMinOn_iff.mp hminK w ⟨hw_anti, hw_nn⟩
  dsimp only at hpen
  have hlam_w : lam * (inner ℝ (topOnesVec n k) w - r) ≤ 0 := by
    rw [inner_topOnesVec_left]; exact mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hw_bud)
  linarith

end SortedPolyhedronAndPLCP

/-! ### 3. Two-step threshold dichotomy and ESGS reduction -/

section TwoStepAndESGS
variable {n k : ℕ}

/-- Two-step threshold dichotomy for sorted nonnegative input `z₀`: the `k`-th largest entry of
`projVecKNormBall hk hkn hr z₀` is either `0` (Case (i)) or strictly positive (Case (ii)). -/
theorem kthSortedVal_projVecKNormBall_eq_zero_or_pos (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp) :
    kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0 ∨
      0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) := by
  set zbar := projVecKNormBall hk hkn hr z₀
  have hanti : Antitone zbar.ofLp := antitone_projVecKNormBall_of_antitone hk hkn hr hz₀_anti
  have hnn : 0 ≤ kthSortedVal k hk hkn zbar := by
    rw [kthSortedVal_def, sortedVec_eq_self_of_antitone hanti]
    exact projVecKNormBall_nonneg_of_nonneg hk hkn hr hz₀_nn _
  exact (eq_or_lt_of_le hnn).imp_left Eq.symm

/-- Case (i) tail vanishing: if `z₀` is sorted and nonnegative and
`kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0`, then every entry of
`projVecKNormBall hk hkn hr z₀` from index `k - 1` onward vanishes. -/
theorem projVecKNormBall_eq_zero_of_ge_of_kthSortedVal_eq_zero (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp)
    (hz0 : kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0)
    {i : Fin n} (hi : k - 1 ≤ i.1) :
    (projVecKNormBall hk hkn hr z₀).ofLp i = 0 := by
  set zbar := projVecKNormBall hk hkn hr z₀
  have hanti : Antitone zbar.ofLp := antitone_projVecKNormBall_of_antitone hk hkn hr hz₀_anti
  have hkth : zbar.ofLp ⟨k - 1, by omega⟩ = 0 := by
    rwa [kthSortedVal_def, sortedVec_eq_self_of_antitone hanti] at hz0
  exact le_antisymm ((hanti (Fin.le_def.mpr hi)).trans_eq hkth)
    (projVecKNormBall_nonneg_of_nonneg hk hkn hr hz₀_nn i)

/-- Case (i) `(k - 1)`-dimensional nonnegative $\ell_1$-ball / simplex reduction: when
`kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0`, the prefix
`fun i : Fin (k - 1) ↦ z̄.ofLp ⟨i.1, _⟩` minimizes `∑ i : Fin (k - 1), (u_i - z₀_i)^2` over
`{u : EuclideanSpace ℝ (Fin (k - 1)) | Antitone u.ofLp ∧ (∀ i, 0 ≤ u.ofLp i) ∧
∑ i : Fin (k - 1), u.ofLp i ≤ r}`. -/
theorem isMinOn_prefix_of_kthSortedVal_projVecKNormBall_eq_zero (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp)
    (hz0 : kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0) :
    let zbar := projVecKNormBall hk hkn hr z₀
    let ubar : EuclideanSpace ℝ (Fin (k - 1)) :=
      WithLp.toLp 2 (fun i : Fin (k - 1) ↦ zbar.ofLp ⟨i.1, by omega⟩)
    let S : Set (EuclideanSpace ℝ (Fin (k - 1))) :=
      {u | Antitone u.ofLp ∧ (∀ i, 0 ≤ u.ofLp i) ∧ ∑ i : Fin (k - 1), u.ofLp i ≤ r}
    ubar ∈ S ∧
      IsMinOn (fun u : EuclideanSpace ℝ (Fin (k - 1)) ↦
        ∑ i : Fin (k - 1), (u.ofLp i - z₀.ofLp ⟨i.1, by omega⟩) ^ 2) S ubar := by
  intro zbar ubar S
  have hzbar_anti : Antitone zbar.ofLp :=
    antitone_projVecKNormBall_of_antitone hk hkn hr hz₀_anti
  have hzbar_nn : ∀ i, 0 ≤ zbar.ofLp i := projVecKNormBall_nonneg_of_nonneg hk hkn hr hz₀_nn
  have htail0 : ∀ i : Fin n, k - 1 ≤ i.1 → zbar.ofLp i = 0 := fun i hi ↦
    projVecKNormBall_eq_zero_of_ge_of_kthSortedVal_eq_zero hk hkn hr hz₀_nn hz₀_anti hz0 hi
  have hsum_cast : ∀ f : Fin n → ℝ,
      (∑ i : Fin (k - 1), f ⟨i.1, by omega⟩) = ∑ j : Fin n, if j.1 < k - 1 then f j else 0 :=
    fun f ↦ by
      have hkn1 : k - 1 ≤ n := by omega
      rw [← sum_filter]
      have hmap : (univ.filter fun j : Fin n ↦ j.1 < k - 1) = univ.map (Fin.castLEEmb hkn1) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
      rw [hmap, sum_map]; rfl
  have hubar_S : ubar ∈ S := by
    refine ⟨fun i j hij ↦ hzbar_anti (Fin.le_def.mpr (Fin.le_def.mp hij)),
      fun i ↦ hzbar_nn ⟨i.1, by omega⟩, ?_⟩
    change ∑ i : Fin (k - 1), zbar.ofLp ⟨i.1, by omega⟩ ≤ r
    rw [hsum_cast zbar.ofLp]
    refine (sum_le_sum fun j _ ↦ ?_).trans
      ((topKSum_of_antitone hzbar_anti k).symm.trans_le
        ((vecKNorm_of_nonneg k hzbar_nn).symm.trans_le (vecKNorm_projVecKNormBall_le hk hkn hr z₀)))
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hzbar_nn j
    · exact le_rfl
  refine ⟨hubar_S, isMinOn_iff.mpr fun u ⟨hu_anti, hu_nn, hu_bud⟩ ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j : Fin n ↦ if hj : j.1 < k - 1 then u.ofLp ⟨j.1, hj⟩ else 0)
  have hy_nn : ∀ j : Fin n, 0 ≤ y.ofLp j := fun j ↦ by
    dsimp [y]; split_ifs with hj
    · exact hu_nn ⟨j.1, hj⟩
    · exact le_rfl
  have hy_anti : Antitone y.ofLp := fun i j hij ↦ by
    have hij_val := Fin.le_def.mp hij
    by_cases hi : i.1 < k - 1 <;> by_cases hj : j.1 < k - 1
    · simp only [y, hi, hj, ↓reduceDIte]; exact hu_anti (Fin.le_def.mpr hij_val)
    · simp only [y, hi, hj, ↓reduceDIte]; exact hu_nn ⟨i.1, hi⟩
    · omega
    · simp [y, hi, hj]
  have hy_mem : y ∈ vecKNormBall n k r := by
    rw [mem_vecKNormBall_iff, vecKNorm_of_nonneg k hy_nn, topKSum_of_antitone hy_anti k]
    have heq : (∑ j : Fin n, if j.1 < k then y.ofLp j else 0) =
        ∑ i : Fin (k - 1), u.ofLp i := by
      have h1 : (∑ j : Fin n, if j.1 < k then y.ofLp j else 0) =
          ∑ j : Fin n, if j.1 < k - 1 then y.ofLp j else 0 :=
        sum_congr rfl fun j _ ↦ by
          by_cases hj1 : j.1 < k - 1
          · rw [ite_eq_left (by omega), ite_eq_left hj1]
          · rw [ite_eq_right hj1]
            split_ifs with hjk
            · simp [y, hj1]
            · rfl
      rw [h1, ← hsum_cast y.ofLp]
      exact sum_congr rfl fun i _ ↦ by simp [y, i.isLt]
    linarith
  have hnorm_le : ‖z₀ - zbar‖ ^ 2 ≤ ‖z₀ - y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projVecKNormBall_le hk hkn hr z₀ hy_mem) 2
  have hsplit_norm : ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin n, k - 1 ≤ j.1 → w.ofLp j = 0) →
      ‖z₀ - w‖ ^ 2 =
        (∑ i : Fin (k - 1), (w.ofLp ⟨i.1, by omega⟩ - z₀.ofLp ⟨i.1, by omega⟩) ^ 2) +
          ∑ j ∈ gammaIdx n (k - 1), (z₀.ofLp j) ^ 2 := fun w hw0 ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      sum_univ_eq_add_alpha_beta_gamma (n := n) (le_refl (k - 1)),
      betaIdx_self, sum_empty, add_zero]
    congr 1
    · rw [hsum_cast (fun j : Fin n ↦ (w.ofLp j - z₀.ofLp j) ^ 2), alphaIdx_def, sum_filter]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      split_ifs <;> ring
    · refine sum_congr rfl fun j hj ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
        hw0 j (mem_gammaIdx_iff.mp hj), sub_zero, sq]
  have hz_norm := hsplit_norm zbar htail0
  have hy_norm := hsplit_norm y (fun j hj ↦ by simp [y, show ¬ j.1 < k - 1 by omega])
  have hy_sum : (∑ i : Fin (k - 1), (y.ofLp ⟨i.1, by omega⟩ - z₀.ofLp ⟨i.1, by omega⟩) ^ 2) =
      ∑ i : Fin (k - 1), (u.ofLp i - z₀.ofLp ⟨i.1, by omega⟩) ^ 2 :=
    sum_congr rfl fun i _ ↦ by
      have hyi : y.ofLp ⟨i.1, by omega⟩ = u.ofLp i := by simp [y, i.isLt]
      rw [hyi]
  dsimp only [ubar]; linarith

/-- If the smallest entry `(projTopKSumBall hk hkn r z₀).ofLp ⟨n - 1, _⟩` is nonnegative for a
nonincreasing input `z₀`, then `projVecKNormBall hk hkn hr z₀` coincides with
`projTopKSumBall hk hkn r z₀`. -/
theorem projVecKNormBall_eq_projTopKSumBall_of_last_nonneg (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_anti : Antitone z₀.ofLp)
    (hlast : 0 ≤ (projTopKSumBall hk hkn r z₀).ofLp ⟨n - 1, by omega⟩) :
    projVecKNormBall hk hkn hr z₀ = projTopKSumBall hk hkn r z₀ := by
  symm; rw [eq_projVecKNormBall_iff hk hkn hr]
  set xbar := projTopKSumBall hk hkn r z₀
  have hxbar_anti : Antitone xbar.ofLp := antitone_projTopKSumBall_of_antitone hk hkn r hz₀_anti
  have hxbar_nn : ∀ i : Fin n, 0 ≤ xbar.ofLp i := fun i ↦
    hlast.trans (hxbar_anti (Fin.le_def.mpr (show i.1 ≤ n - 1 by have := i.isLt; omega)))
  refine ⟨?_, fun y hy ↦ inner_projTopKSumBall_le_zero hk hkn r z₀
    (vecKNormBall_subset_topKSumBall n k r hy)⟩
  rw [mem_vecKNormBall_iff, vecKNorm_of_nonneg k hxbar_nn]
  exact topKSum_projTopKSumBall_le hk hkn r z₀

/-- When `z₀` is sorted and nonnegative and
`0 ≤ kthSortedVal k hk hkn (projTopKSumBall hk hkn r z₀)`, every coordinate of
`projTopKSumBall hk hkn r z₀` is nonnegative, and hence
`projVecKNormBall hk hkn hr z₀ = projTopKSumBall hk hkn r z₀`. -/
theorem projVecKNormBall_eq_projTopKSumBall_of_kthSortedVal_nonneg (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp)
    (hkth : 0 ≤ kthSortedVal k hk hkn (projTopKSumBall hk hkn r z₀)) :
    projVecKNormBall hk hkn hr z₀ = projTopKSumBall hk hkn r z₀ := by
  apply projVecKNormBall_eq_projTopKSumBall_of_last_nonneg hk hkn hr hz₀_anti
  rcases le_or_gt (topKSum k z₀) r with hfeas | hinfeas
  · rw [projTopKSumBall_eq_self hk hkn hfeas]; exact hz₀_nn _
  · obtain ⟨hp_eq, hcand_eq, hxbar_anti, hp₀, hp₁, _⟩ :=
      esgsLoop_eq_breakPair hk hkn hz₀_anti hinfeas
    set p := esgsLoop r z₀ (k - 1) k (by omega) le_rfl hkn
    set xbar := projTopKSumBall hk hkn r z₀
    let last : Fin n := ⟨n - 1, by omega⟩
    rcases lt_or_ge last.1 p.2 with hlt | hge
    · have hp2 : p.2 = breakK1 k hk hkn xbar := congrArg Prod.snd hp_eq
      have hnb : ¬ breakK1 k hk hkn xbar ≤ last.1 := by omega
      rw [breakK1_le_iff, not_lt, sortedVec_eq_self_of_antitone hxbar_anti] at hnb
      exact hkth.trans hnb
    · have hcx : esgsCandidate r z₀ k p.1 p.2 = xbar := hcand_eq
      rw [← hcx, esgsCandidate_ofLp_of_mem_gammaIdx r z₀ k (hp₀.le.trans hp₁)
        (mem_gammaIdx_iff.mpr hge)]
      exact hz₀_nn last

/-- ESGS substitution under nonnegativity of the `k`-th sorted value of `esgsProj`: for sorted
nonnegative `z₀`, `0 ≤ kthSortedVal k hk hkn (esgsProj hk hkn r z₀)` implies
`projVecKNormBall hk hkn hr z₀ = esgsProj hk hkn r z₀`. -/
theorem projVecKNormBall_eq_esgsProj_of_kthSortedVal_nonneg (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp)
    (hkth : 0 ≤ kthSortedVal k hk hkn (esgsProj hk hkn r z₀)) :
    projVecKNormBall hk hkn hr z₀ = esgsProj hk hkn r z₀ := by
  have hesgs := esgsProj_eq_projTopKSumBall hk hkn r hz₀_anti
  rw [hesgs] at hkth ⊢
  exact projVecKNormBall_eq_projTopKSumBall_of_kthSortedVal_nonneg hk hkn hr hz₀_nn hz₀_anti hkth

/-- Case (ii) KKT coincidence: if `z₀` is sorted and nonnegative and
`0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀)`, then
`projVecKNormBall hk hkn hr z₀ = projTopKSumBall hk hkn r z₀`. -/
theorem projVecKNormBall_eq_projTopKSumBall_of_kthSortedVal_pos (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp)
    (hpos : 0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀)) :
    projVecKNormBall hk hkn hr z₀ = projTopKSumBall hk hkn r z₀ := by
  set zbar := projVecKNormBall hk hkn hr z₀
  set xbar := projTopKSumBall hk hkn r z₀
  have hzbar_nn : ∀ i, 0 ≤ zbar.ofLp i := projVecKNormBall_nonneg_of_nonneg hk hkn hr hz₀_nn
  have hzbar_anti : Antitone zbar.ofLp := antitone_projVecKNormBall_of_antitone hk hkn hr hz₀_anti
  have hkth_pos : 0 < zbar.ofLp ⟨k - 1, by omega⟩ := by
    rwa [kthSortedVal_def, sortedVec_eq_self_of_antitone hzbar_anti] at hpos
  let S : Finset (Fin n) := univ.filter fun i : Fin n ↦ 0 < zbar.ofLp i
  set m : ℕ := S.card
  have hm_le_n : m ≤ n := by simpa [m] using card_le_univ S
  have hS_eq : S = alphaIdx n m := by
    refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [card_alphaIdx hm_le_n])
    rw [mem_alphaIdx_iff]
    have hle := card_le_card (s := alphaIdx n (j.1 + 1)) (t := S) fun i hi ↦ by
      simp only [S, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.trans_le (hzbar_anti (Fin.le_def.mpr (by rw [mem_alphaIdx_iff] at hi; omega)))
    rwa [card_alphaIdx j.isLt] at hle
  have hlt_m_iff : ∀ i : Fin n, i.1 < m ↔ 0 < zbar.ofLp i := fun i ↦ by
    rw [← mem_alphaIdx_iff, ← hS_eq]; simp [S]
  have hge_m_eq_zero : ∀ i : Fin n, m ≤ i.1 → zbar.ofLp i = 0 := fun i hi ↦
    le_antisymm (le_of_not_gt ((hlt_m_iff i).not.mp (by omega))) (hzbar_nn i)
  have hkm : k ≤ m := by
    have hmem : k - 1 < m := (hlt_m_iff ⟨k - 1, by omega⟩).mpr hkth_pos
    omega
  set δ : ℝ := zbar.ofLp ⟨m - 1, by omega⟩
  have hδ_pos : 0 < δ := (hlt_m_iff ⟨m - 1, by omega⟩).mp (by change m - 1 < m; omega)
  have hδ_le : ∀ i : Fin n, i.1 < m → δ ≤ zbar.ofLp i := fun i hi ↦
    hzbar_anti (Fin.le_def.mpr (show i.1 ≤ m - 1 by omega))
  have hz₀_tail : ∀ i : Fin n, m ≤ i.1 → z₀.ofLp i = 0 := by
    let ytilde : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < m then zbar.ofLp i else min δ (z₀.ofLp i))
    have hyt_nn : ∀ i : Fin n, 0 ≤ ytilde.ofLp i := fun i ↦ by
      dsimp [ytilde]; split_ifs
      · exact hzbar_nn i
      · exact le_min hδ_pos.le (hz₀_nn i)
    have hyt_anti : Antitone ytilde.ofLp := fun i j hij ↦ by
      have hij_val := Fin.le_def.mp hij
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [ytilde, hi, hj, ↓reduceIte]; exact hzbar_anti hij
      · simp only [ytilde, hi, hj, ↓reduceIte]
        exact (min_le_left δ (z₀.ofLp j)).trans (hδ_le i hi)
      · omega
      · simp only [ytilde, hi, hj, ↓reduceIte]; exact min_le_min_left δ (hz₀_anti hij)
    have hyt_mem : ytilde ∈ vecKNormBall n k r := by
      rw [mem_vecKNormBall_iff, vecKNorm_of_nonneg k hyt_nn, topKSum_of_antitone hyt_anti k]
      have heq : (∑ i : Fin n, if i.1 < k then ytilde.ofLp i else 0) =
          ∑ i : Fin n, if i.1 < k then zbar.ofLp i else 0 :=
        sum_congr rfl fun i _ ↦ by
          split_ifs with hik
          · simp [ytilde, hik.trans_le hkm]
          · rfl
      rw [heq, ← topKSum_of_antitone hzbar_anti k, ← vecKNorm_of_nonneg k hzbar_nn]
      exact vecKNorm_projVecKNormBall_le hk hkn hr z₀
    have hvi_yt := inner_projVecKNormBall_le_zero hk hkn hr z₀ hyt_mem
    rw [PiLp.inner_apply] at hvi_yt
    have hterm_nn : ∀ j : Fin n,
        0 ≤ inner ℝ ((z₀ - zbar).ofLp j) ((ytilde - zbar).ofLp j) := fun j ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, ytilde]
      split_ifs with hj
      · simp
      · rw [hge_m_eq_zero j (not_lt.mp hj), sub_zero, sub_zero]
        exact mul_nonneg (le_min hδ_pos.le (hz₀_nn j)) (hz₀_nn j)
    have hall0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
      (le_antisymm hvi_yt (sum_nonneg fun j _ ↦ hterm_nn j))
    intro i hi
    have hi0 := hall0 i (mem_univ i)
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, ytilde,
      ite_eq_right (not_lt.mpr hi), hge_m_eq_zero i hi, sub_zero] at hi0
    rcases mul_eq_zero.mp hi0 with hmin0 | hz0_i
    · rcases le_total δ (z₀.ofLp i) with hle | hle
      · rw [min_eq_left hle] at hmin0; linarith
      · rwa [min_eq_right hle] at hmin0
    · exact hz0_i
  have hxbar_anti : Antitone xbar.ofLp := antitone_projTopKSumBall_of_antitone hk hkn r hz₀_anti
  have hxbar_bud : (∑ i : Fin n, if i.1 < k then xbar.ofLp i else 0) ≤ r :=
    (topKSum_of_antitone hxbar_anti k).symm.trans_le (topKSum_projTopKSumBall_le hk hkn r z₀)
  have hzbar_bud : (∑ i : Fin n, if i.1 < k then zbar.ofLp i else 0) ≤ r := by
    have hb := vecKNorm_projVecKNormBall_le hk hkn hr z₀
    rwa [vecKNorm_of_nonneg k hzbar_nn, topKSum_of_antitone hzbar_anti k] at hb
  set B : ℝ := ‖xbar‖ + 1
  have hB_pos : 0 < B := by positivity
  have hxbar_abs : ∀ i : Fin n, |xbar.ofLp i| ≤ B := fun i ↦ by
    have hi_sq : (xbar.ofLp i) ^ 2 ≤ ‖xbar‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine (le_of_eq (by simp [sq])).trans
        (single_le_sum (fun j _ ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) (mem_univ i))
    have hi_abs : |xbar.ofLp i| ≤ ‖xbar‖ := by
      nlinarith [abs_nonneg (xbar.ofLp i), norm_nonneg xbar, sq_abs (xbar.ofLp i)]
    linarith
  set ε : ℝ := min (1 / 2) (δ / (4 * B))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hεB : ε * B ≤ δ / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (min_le_right (1 / 2) (δ / (4 * B)))
    linarith
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦
      if i.1 < m then (1 - ε) * zbar.ofLp i + ε * xbar.ofLp i
      else max (ε * xbar.ofLp i) 0)
  have hw_head_nn : ∀ i : Fin n, i.1 < m → 0 ≤ (1 - ε) * zbar.ofLp i + ε * xbar.ofLp i :=
    fun i hi ↦ by
      have h1 : δ / 2 ≤ (1 - ε) * zbar.ofLp i := by nlinarith [hδ_le i hi, hδ_pos]
      have h2 : -B ≤ xbar.ofLp i := neg_le_of_abs_le (hxbar_abs i)
      have h3 : -(ε * B) ≤ ε * xbar.ofLp i := by nlinarith [hε_pos]
      linarith
  have hw_nn : ∀ i : Fin n, 0 ≤ w.ofLp i := fun i ↦ by
    dsimp [w]; split_ifs with hi
    · exact hw_head_nn i hi
    · exact le_max_right _ _
  have hw_anti : Antitone w.ofLp := fun i j hij ↦ by
    have hij_val := Fin.le_def.mp hij
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [w, hi, hj, ↓reduceIte]
      exact add_le_add (mul_le_mul_of_nonneg_left (hzbar_anti hij) (by linarith))
        (mul_le_mul_of_nonneg_left (hxbar_anti hij) hε_pos.le)
    · simp only [w, hi, hj, ↓reduceIte]
      refine max_le ?_ (hw_head_nn i hi)
      have h1 : ε * xbar.ofLp j ≤ ε * xbar.ofLp i :=
        mul_le_mul_of_nonneg_left (hxbar_anti hij) hε_pos.le
      have h2 : 0 ≤ (1 - ε) * zbar.ofLp i := mul_nonneg (by linarith) (hzbar_nn i)
      linarith
    · omega
    · simp only [w, hi, hj, ↓reduceIte]
      exact max_le_max_right 0 (mul_le_mul_of_nonneg_left (hxbar_anti hij) hε_pos.le)
  have hw_mem : w ∈ vecKNormBall n k r := by
    rw [mem_vecKNormBall_iff, vecKNorm_of_nonneg k hw_nn, topKSum_of_antitone hw_anti k]
    have heq : (∑ i : Fin n, if i.1 < k then w.ofLp i else 0) =
        (1 - ε) * (∑ i : Fin n, if i.1 < k then zbar.ofLp i else 0) +
          ε * (∑ i : Fin n, if i.1 < k then xbar.ofLp i else 0) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with hik
      · dsimp [w]; rw [ite_eq_left (hik.trans_le hkm)]
      · ring
    rw [heq]; nlinarith
  have hvi_w := inner_projVecKNormBall_le_zero hk hkn hr z₀ hw_mem
  have hvi_scale : inner ℝ (z₀ - zbar) (w - zbar) = ε * inner ℝ (z₀ - zbar) (xbar - zbar) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, w]
    split_ifs with hi
    · ring
    · have him : m ≤ i.1 := not_lt.mp hi
      rw [hz₀_tail i him, hge_m_eq_zero i him]; ring
  have hvi_xbar : inner ℝ (z₀ - zbar) (xbar - zbar) ≤ 0 :=
    nonpos_of_mul_nonpos_right (hvi_scale ▸ hvi_w) hε_pos
  have hvi_zbar : inner ℝ (z₀ - xbar) (zbar - xbar) ≤ 0 :=
    inner_projTopKSumBall_le_zero hk hkn r z₀
      (vecKNormBall_subset_topKSumBall n k r (projVecKNormBall_mem hk hkn hr z₀))
  have hnorm0 : ‖zbar - xbar‖ ^ 2 ≤ 0 := by
    have hsum : inner ℝ (zbar - xbar) (zbar - xbar) =
        inner ℝ (z₀ - xbar) (zbar - xbar) + inner ℝ (z₀ - zbar) (xbar - zbar) := by
      rw [show zbar - xbar = (z₀ - xbar) - (z₀ - zbar) by abel, inner_sub_left,
        ← show zbar - xbar = (z₀ - xbar) - (z₀ - zbar) by abel,
        show xbar - zbar = -(zbar - xbar) by abel, inner_neg_right]
      ring
    rw [← real_inner_self_eq_norm_sq]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (zbar - xbar)]) (norm_nonneg _)))

/-- Case (ii) ESGS coincidence: for sorted nonnegative `z₀`, if
`0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀)`, then
`projVecKNormBall hk hkn hr z₀ = esgsProj hk hkn r z₀`. -/
theorem projVecKNormBall_eq_esgsProj_of_kthSortedVal_pos (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp)
    (hpos : 0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀)) :
    projVecKNormBall hk hkn hr z₀ = esgsProj hk hkn r z₀ :=
  (projVecKNormBall_eq_projTopKSumBall_of_kthSortedVal_pos hk hkn hr hz₀_nn hz₀_anti hpos).trans
    (esgsProj_eq_projTopKSumBall hk hkn r hz₀_anti).symm

/-- Exact Case (ii) threshold equivalence: for sorted nonnegative `z₀`,
`0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀)` holds if and only if
`0 < kthSortedVal k hk hkn (esgsProj hk hkn r z₀)`. -/
theorem kthSortedVal_projVecKNormBall_pos_iff (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp) :
    0 < kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) ↔
      0 < kthSortedVal k hk hkn (esgsProj hk hkn r z₀) := by
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · rwa [← projVecKNormBall_eq_esgsProj_of_kthSortedVal_pos hk hkn hr hz₀_nn hz₀_anti hpos]
  · rwa [projVecKNormBall_eq_esgsProj_of_kthSortedVal_nonneg hk hkn hr hz₀_nn hz₀_anti hpos.le]

/-- Exact Case (i) threshold equivalence: for sorted nonnegative `z₀`,
`kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0` holds if and only if
`kthSortedVal k hk hkn (esgsProj hk hkn r z₀) ≤ 0`. -/
theorem kthSortedVal_projVecKNormBall_eq_zero_iff (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 ≤ r) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_nn : ∀ i, 0 ≤ z₀.ofLp i)
    (hz₀_anti : Antitone z₀.ofLp) :
    kthSortedVal k hk hkn (projVecKNormBall hk hkn hr z₀) = 0 ↔
      kthSortedVal k hk hkn (esgsProj hk hkn r z₀) ≤ 0 := by
  have hdich := kthSortedVal_projVecKNormBall_eq_zero_or_pos hk hkn hr hz₀_nn hz₀_anti
  rw [← not_lt, ← kthSortedVal_projVecKNormBall_pos_iff hk hkn hr hz₀_nn hz₀_anti]
  exact ⟨fun h0 hlt ↦ (ne_of_gt hlt) h0, fun hnlt ↦ hdich.resolve_right hnlt⟩

end TwoStepAndESGS

end Papers.arxiv_2310_07224
