module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Papers.arxiv_2304_12168.TriangleSupport

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Extension of the Triangle Algorithm to Linear Programming Feasibility

This module formalizes Section 6 (`\label{sec6}`, lines 1616–1655) of Chun Lau and Bahman
Kalantari, *"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms"* (`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Nonnegative orthant, positive-part projection, and LP feasibility sets (`IsNonnegVec`,
   `posPartVec`, `lpFeasibleSet`, `lpNormalFeasibleSet`)**: coordinatewise nonnegativity,
   orthogonal Jordan decomposition `c = posPartVec c - posPartVec (-c)`, the LP feasibility set
   `Ω = {x : A x = b ∧ x ≥ 0}` (`\label{vrend1}`, bridged to
   `LinearProgramming.IsPrimalFeasible`), and `{x : Aᵀ A x = Aᵀ b ∧ x ≥ 0}`.
2. **Normal-equation equivalence and Remark 6 separation (Proposition 4, Remark 6)**:
   least-squares optimality over `{x : x ≥ 0}`, coincidence
   `lpNormalFeasibleSet A b = lpFeasibleSet A b` when `(lpFeasibleSet A b).Nonempty`, the Jordan
   construction of unsolvable `b' = A x₂ + b` with `(lpNormalFeasibleSet A b').Nonempty`, and
   `2 × 2` separation and joint-infeasibility witnesses.
3. **Nonnegative central ellipsoid, support optimization, and LP Distance Duality
   (`nonnegEllipsoid`, `lpSupportPivot`, Proposition 5 `\label{vrend2}`)**: rank-deficient
   counterexamples on `{x : A x ∈ ellipsoid A ρ ∧ x ≥ 0}`, unique maximization at
   `(ρ / ‖posPartVec c‖) • posPartVec c` over `{x : ‖x‖ ≤ ρ ∧ x ≥ 0}` (and when `ker A = ⊥`),
   image-space support maximization over `nonnegEllipsoid A ρ`, LP Distance Duality, and global
   Farkas infeasibility certification when `posPartVec (taSupportDir A b b') = 0`.

## Main declarations

- `Papers.arxiv_2304_12168.IsNonnegVec`, `Papers.arxiv_2304_12168.posPartVec`,
  `Papers.arxiv_2304_12168.sub_posPartVec_neg`,
  `Papers.arxiv_2304_12168.inner_posPartVec_neg`,
  `Papers.arxiv_2304_12168.inner_le_inner_posPartVec_of_isNonnegVec`.
- `Papers.arxiv_2304_12168.lpFeasibleSet`,
  `Papers.arxiv_2304_12168.mem_lpFeasibleSet_iff_isPrimalFeasible`,
  `Papers.arxiv_2304_12168.lpNormalFeasibleSet`,
  `Papers.arxiv_2304_12168.toEuclideanLin_eq_of_mem_lpNormalFeasibleSet`,
  `Papers.arxiv_2304_12168.lpNormalFeasibleSet_eq_lpFeasibleSet`,
  `Papers.arxiv_2304_12168.lpFeasibleSet_empty_and_mem_lpNormalFeasibleSet_pinv`,
  `Papers.arxiv_2304_12168.exists_lpFeasibleSet_empty_and_lpNormalFeasibleSet_nonempty_fin_two`,
  `Papers.arxiv_2304_12168.exists_lpFeasibleSet_empty_and_lpNormalFeasibleSet_empty_fin_two`.
- `Papers.arxiv_2304_12168.nonnegEllipsoid`, `Papers.arxiv_2304_12168.lpSupportPivot`,
  `Papers.arxiv_2304_12168.exists_unbounded_inner_posPartVec_on_ellipsoid_preimage_fin_two`,
  `Papers.arxiv_2304_12168.exists_gt_rho_norm_posPartVec_of_bounded_lpFeasibleSet`,
  `Papers.arxiv_2304_12168.max_inner_posPartVec_on_closedBall_nonneg`,
  `Papers.arxiv_2304_12168.max_inner_posPartVec_of_ker_eq_bot`,
  `Papers.arxiv_2304_12168.mem_nonnegEllipsoid_iff_forall_inner_le`,
  `Papers.arxiv_2304_12168.lpFeasibleSet_eq_empty_of_posPartVec_taSupportDir_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec6}`:
  - Equation (28) (`\label{vrend1}`, lines 1618–1625): `IsNonnegVec`, `lpFeasibleSet`,
    `mem_lpFeasibleSet_iff_isPrimalFeasible`, `lpNormalFeasibleSet`,
    `lpFeasibleSet_subset_lpNormalFeasibleSet`.
  - Proposition 4 (lines 1627–1632): `norm_sub_le_of_mem_lpNormalFeasibleSet`,
    `toEuclideanLin_eq_of_mem_lpNormalFeasibleSet`, `lpNormalFeasibleSet_eq_lpFeasibleSet`.
  - Remark 6 (lines 1634–1637): `lpFeasibleSet_empty_and_mem_lpNormalFeasibleSet_of_decomp`,
    `lpFeasibleSet_empty_and_mem_lpNormalFeasibleSet_pinv`,
    `exists_lpFeasibleSet_empty_and_lpNormalFeasibleSet_nonempty_fin_two`,
    `exists_lpFeasibleSet_empty_and_lpNormalFeasibleSet_empty_fin_two`.
  - Proposition 5 (`\label{vrend2}`, eq. 29, lines 1644–1653): `posPartVec`, `nonnegEllipsoid`,
    `exists_unbounded_inner_posPartVec_on_ellipsoid_preimage_fin_two`,
    `exists_gt_rho_norm_posPartVec_of_bounded_lpFeasibleSet`,
    `inner_posPartVec_eq_mul_norm_iff`, `max_inner_posPartVec_on_closedBall_nonneg`,
    `max_inner_posPartVec_of_ker_eq_bot`, `lpSupportPivot`, `inner_sub_lpSupportPivot`,
    `mem_nonnegEllipsoid_iff_forall_inner_le`,
    `lpFeasibleSet_eq_empty_of_posPartVec_taSupportDir_eq_zero`.

## Formalization notes

- **Statement discrepancy in Proposition 5 (`\label{vrend2}`, Section 6, lines 1644–1650)**:
  Over `{x : A x ∈ E_{A, ρ} ∧ x ≥ 0}`, when `ker A ≠ ⊥` the functional `⟪c_+, x⟫_ℝ` can be
  unbounded above (`A = diag(1, 0)`, `ρ = 1`, `c = (1, 1)` in
  `exists_unbounded_inner_posPartVec_on_ellipsoid_preimage_fin_two`), and even under nonempty
  bounded `Ω = lpFeasibleSet A b` (`ρ = 1`) it can exceed `ρ ‖c_+‖` (`A = [1, 1]`, `b = [1]`,
  `c = (1, 0)`, `x = (√2, 0)` in `exists_gt_rho_norm_posPartVec_of_bounded_lpFeasibleSet`). Over
  `{x : ‖x‖ ≤ ρ ∧ x ≥ 0}` (`0 < ρ`, `c_+ ≠ 0`), `x_* = (ρ / ‖c_+‖) • c_+` uniquely maximizes
  `⟪c_+, x⟫_ℝ` and `⟪c, x⟫_ℝ` (`max_inner_posPartVec_on_closedBall_nonneg`, matching the preimage
  when `ker A = ⊥` in `max_inner_posPartVec_of_ker_eq_bot`), while in image space `lpSupportPivot`
  maximizes `⟪b - b', v⟫_ℝ` over `nonnegEllipsoid A ρ` (`inner_sub_lpSupportPivot`).
-/

public section

namespace Papers.arxiv_2304_12168

open Matrix hiding posPartVec posPartVec_def posPartVec_zero
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Nonnegative orthant and positive-part Jordan decomposition -/

section NonnegCone
variable {n : Type*}

/-- Coordinatewise nonnegativity predicate `x ≥ 0` on `EuclideanSpace ℝ n` via
`ProperCone.nonnegOrthant n`. -/
def IsNonnegVec (x : EuclideanSpace ℝ n) : Prop := x ∈ ProperCone.nonnegOrthant n
/-- Definitional unfolding of `IsNonnegVec`. -/
theorem isNonnegVec_def (x : EuclideanSpace ℝ n) : IsNonnegVec x ↔ ∀ i : n, 0 ≤ x.ofLp i := by rfl
/-- Characterization of `IsNonnegVec` as membership in `ProperCone.nonnegOrthant n`. -/
theorem isNonnegVec_iff_mem_nonnegOrthant {x : EuclideanSpace ℝ n} :
    IsNonnegVec x ↔ x ∈ ProperCone.nonnegOrthant n := by rfl
@[simp, grind =]
theorem isNonnegVec_iff {x : EuclideanSpace ℝ n} : IsNonnegVec x ↔ ∀ i : n, 0 ≤ x.ofLp i := by rfl
/-- The zero vector lies in the nonnegative orthant. -/
theorem isNonnegVec_zero : IsNonnegVec (0 : EuclideanSpace ℝ n) :=
  (ProperCone.nonnegOrthant n).zero_mem
/-- Closure of `IsNonnegVec` under vector addition. -/
theorem IsNonnegVec.add {x y : EuclideanSpace ℝ n} (hx : IsNonnegVec x) (hy : IsNonnegVec y) :
    IsNonnegVec (x + y) := (ProperCone.nonnegOrthant n).add_mem hx hy
/-- Closure of `IsNonnegVec` under nonnegative scalar multiplication. -/
theorem IsNonnegVec.smul {x : EuclideanSpace ℝ n} {a : ℝ} (ha : 0 ≤ a) (hx : IsNonnegVec x) :
    IsNonnegVec (a • x) := (ProperCone.nonnegOrthant n).smul_mem hx ha
/-- Convexity of `{x : EuclideanSpace ℝ n | IsNonnegVec x}`. -/
theorem convex_setOf_isNonnegVec : Convex ℝ {x : EuclideanSpace ℝ n | IsNonnegVec x} :=
  (ProperCone.nonnegOrthant n).convex
/-- Topological closedness of `{x : EuclideanSpace ℝ n | IsNonnegVec x}`. -/
theorem isClosed_setOf_isNonnegVec : IsClosed {x : EuclideanSpace ℝ n | IsNonnegVec x} :=
  (ProperCone.nonnegOrthant n).isClosed

/-- Coordinatewise positive part `c_+` of `c : EuclideanSpace ℝ n` (`(c_+)_i = max c_i 0`),
lifted from `Matrix.posPartVec`. -/
noncomputable def posPartVec (c : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Matrix.posPartVec c.ofLp)
/-- Definitional expansion of `posPartVec`. -/
theorem posPartVec_def (c : EuclideanSpace ℝ n) :
    posPartVec c = WithLp.toLp 2 fun i ↦ max (c.ofLp i) 0 := by rfl
/-- Underlying function equality `(posPartVec c).ofLp = Matrix.posPartVec c.ofLp`. -/
theorem ofLp_posPartVec_eq_matrix_posPartVec (c : EuclideanSpace ℝ n) :
    (posPartVec c).ofLp = Matrix.posPartVec c.ofLp := by rfl
@[simp, grind =]
theorem ofLp_posPartVec (c : EuclideanSpace ℝ n) (i : n) :
    (posPartVec c).ofLp i = max (c.ofLp i) 0 := by rfl
@[simp, grind =]
theorem posPartVec_zero : posPartVec (0 : EuclideanSpace ℝ n) = 0 :=
  WithLp.ofLp_injective 2 (by simp [ofLp_posPartVec_eq_matrix_posPartVec])
/-- Nonnegativity of `posPartVec c`. -/
theorem isNonnegVec_posPartVec (c : EuclideanSpace ℝ n) : IsNonnegVec (posPartVec c) :=
  Matrix.posPartVec_nonneg c.ofLp
private lemma posPartVec_eq_self_of_isNonnegVec {c : EuclideanSpace ℝ n} (hc : IsNonnegVec c) :
    posPartVec c = c := WithLp.ofLp_injective 2 (funext fun i ↦ max_eq_left (hc i))
/-- `posPartVec c = 0` holds if and only if every coordinate of `c` is nonpositive. -/
theorem posPartVec_eq_zero_iff {c : EuclideanSpace ℝ n} :
    posPartVec c = 0 ↔ ∀ i : n, c.ofLp i ≤ 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ WithLp.ofLp_injective 2 (funext fun i ↦ max_eq_right (h i))⟩
  exact max_eq_right_iff.mp (by simpa using congrArg (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) h)
/-- **Jordan decomposition**: `posPartVec c - posPartVec (-c) = c`. -/
theorem sub_posPartVec_neg (c : EuclideanSpace ℝ n) : posPartVec c - posPartVec (-c) = c := by
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  simp only [PiLp.sub_apply, ofLp_posPartVec, PiLp.neg_apply]
  rcases le_total 0 (c.ofLp i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]

end NonnegCone

section NonnegConeFintype
variable {n : Type*} [Fintype n]

/-- Nonnegativity of the Euclidean inner product of two nonnegative vectors. -/
theorem IsNonnegVec.inner_nonneg {x y : EuclideanSpace ℝ n} (hx : IsNonnegVec x)
    (hy : IsNonnegVec y) : 0 ≤ ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i)
/-- **Orthogonality of positive and negative parts**: `⟪posPartVec c, posPartVec (-c)⟫_ℝ = 0`. -/
theorem inner_posPartVec_neg (c : EuclideanSpace ℝ n) :
    ⟪posPartVec c, posPartVec (-c)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [ofLp_posPartVec, PiLp.neg_apply, RCLike.inner_apply, conj_trivial]
  rcases le_total 0 (c.ofLp i) with hi | hi
  · rw [max_eq_right (neg_nonpos.mpr hi), zero_mul]
  · rw [max_eq_right hi, mul_zero]
/-- **Pythagorean norm decomposition**: `‖c‖ ^ 2 = ‖posPartVec c‖ ^ 2 + ‖posPartVec (-c)‖ ^ 2`. -/
theorem norm_sq_eq_norm_posPartVec_sq_add (c : EuclideanSpace ℝ n) :
    ‖c‖ ^ 2 = ‖posPartVec c‖ ^ 2 + ‖posPartVec (-c)‖ ^ 2 := by
  nth_rw 1 [← sub_posPartVec_neg c]
  rw [norm_sub_sq_real, inner_posPartVec_neg, mul_zero, sub_zero]
/-- Self-pairing identity `⟪c, posPartVec c⟫_ℝ = ‖posPartVec c‖ ^ 2`. -/
theorem inner_self_posPartVec (c : EuclideanSpace ℝ n) :
    ⟪c, posPartVec c⟫_ℝ = ‖posPartVec c‖ ^ 2 := by
  nth_rw 1 [← sub_posPartVec_neg c]
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (posPartVec c),
    inner_posPartVec_neg, sub_zero]
/-- **Conical support dominance**: if `IsNonnegVec x`, then `⟪c, x⟫_ℝ ≤ ⟪posPartVec c, x⟫_ℝ`. -/
theorem inner_le_inner_posPartVec_of_isNonnegVec (c : EuclideanSpace ℝ n)
    {x : EuclideanSpace ℝ n} (hx : IsNonnegVec x) : ⟪c, x⟫_ℝ ≤ ⟪posPartVec c, x⟫_ℝ := by
  nth_rw 1 [← sub_posPartVec_neg c]; rw [inner_sub_left]
  linarith [(isNonnegVec_posPartVec (-c)).inner_nonneg hx]

end NonnegConeFintype

/-! ### LP feasibility set `Ω`, nonnegative normal system, Proposition 4, and Remark 6 -/

section LPFeasibleSet
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- The nonnegative linear-programming feasibility set `Ω = {x | A x = b ∧ x ≥ 0}`. -/
def lpFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Set (EuclideanSpace ℝ n) :=
  {x | A.toEuclideanLin x = b ∧ IsNonnegVec x}
/-- Definitional unfolding of `lpFeasibleSet`. -/
theorem lpFeasibleSet_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    lpFeasibleSet A b = {x | A.toEuclideanLin x = b ∧ IsNonnegVec x} := by rfl
@[simp, grind =]
theorem mem_lpFeasibleSet_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    x ∈ lpFeasibleSet A b ↔ A.toEuclideanLin x = b ∧ IsNonnegVec x := by rfl
/-- Equivalence between Euclidean `lpFeasibleSet` and standard-form
`LinearProgramming.IsPrimalFeasible`. -/
theorem mem_lpFeasibleSet_iff_isPrimalFeasible {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    x ∈ lpFeasibleSet A b ↔ LinearProgramming.IsPrimalFeasible A b.ofLp x.ofLp := by
  rw [mem_lpFeasibleSet_iff, LinearProgramming.isPrimalFeasible_iff, isNonnegVec_iff,
    ← (WithLp.ofLp_injective 2).eq_iff]
  rfl
/-- Convexity of `lpFeasibleSet A b`. -/
theorem convex_lpFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Convex ℝ (lpFeasibleSet A b) := fun _ hx _ hy _ _ hu hv huv ↦
  ⟨by rw [map_add, map_smul, map_smul, hx.1, hy.1, ← add_smul, huv, one_smul],
    convex_setOf_isNonnegVec hx.2 hy.2 hu hv huv⟩
/-- Topological closedness of `lpFeasibleSet A b` when `m` is finite. -/
theorem isClosed_lpFeasibleSet [Finite m] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsClosed (lpFeasibleSet A b) := by
  cases nonempty_fintype m
  have heq : lpFeasibleSet A b =
      A.toEuclideanLin ⁻¹' {b} ∩ {x : EuclideanSpace ℝ n | IsNonnegVec x} := by rfl
  rw [heq]
  exact (isClosed_singleton.preimage A.toEuclideanLin.continuous_of_finiteDimensional).inter
    isClosed_setOf_isNonnegVec

end LPFeasibleSet

section LPNormalFeasibleSet
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The nonnegative normal-equation solution set `{x | Aᵀ A x = Aᵀ b ∧ x ≥ 0}`. -/
def lpNormalFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Set (EuclideanSpace ℝ n) :=
  {x | (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b ∧ IsNonnegVec x}
/-- Definitional unfolding of `lpNormalFeasibleSet`. -/
theorem lpNormalFeasibleSet_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    lpNormalFeasibleSet A b =
      {x | (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b ∧ IsNonnegVec x} := by rfl
@[simp, grind =]
theorem mem_lpNormalFeasibleSet_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    x ∈ lpNormalFeasibleSet A b ↔
      (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b ∧ IsNonnegVec x := by rfl
/-- Convexity of `lpNormalFeasibleSet A b`. -/
theorem convex_lpNormalFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Convex ℝ (lpNormalFeasibleSet A b) := by
  change Convex ℝ (lpFeasibleSet (Aᵀ * A) (Aᵀ.toEuclideanLin b)); exact convex_lpFeasibleSet _ _
/-- Topological closedness of `lpNormalFeasibleSet A b`. -/
theorem isClosed_lpNormalFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsClosed (lpNormalFeasibleSet A b) := by
  change IsClosed (lpFeasibleSet (Aᵀ * A) (Aᵀ.toEuclideanLin b)); exact isClosed_lpFeasibleSet _ _

private lemma transpose_mul_toEuclideanLin_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [toLpLin_apply, mulVec_mulVec])

/-- Inclusion `lpFeasibleSet A b ⊆ lpNormalFeasibleSet A b`. -/
theorem lpFeasibleSet_subset_lpNormalFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    lpFeasibleSet A b ⊆ lpNormalFeasibleSet A b :=
  fun _ ⟨hx_eq, hx_nn⟩ ↦ ⟨by rw [transpose_mul_toEuclideanLin_apply, hx_eq], hx_nn⟩
/-- **Constrained residual optimality**: every `xBar ∈ lpNormalFeasibleSet A b` minimizes
`‖A x - b‖` over `{x | IsNonnegVec x}`. -/
theorem norm_sub_le_of_mem_lpNormalFeasibleSet {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {xBar : EuclideanSpace ℝ n} (hxBar : xBar ∈ lpNormalFeasibleSet A b) :
    IsNonnegVec xBar ∧
      (∀ x : EuclideanSpace ℝ n, IsNonnegVec x →
        ‖A.toEuclideanLin xBar - b‖ ≤ ‖A.toEuclideanLin x - b‖) ∧
      IsMinOn (fun x ↦ ‖A.toEuclideanLin x - b‖) {x | IsNonnegVec x} xBar := by
  have hall := isLeastSquaresSol_iff.mp (isLeastSquaresSol_iff_transpose_normal_eq.mpr hxBar.1)
  exact ⟨hxBar.2, fun x _ ↦ hall x, fun x _ ↦ hall x⟩
/-- **Nonnegative normal-equation exactness under feasibility**: if `(lpFeasibleSet A b).Nonempty`
and `xBar ∈ lpNormalFeasibleSet A b`, then `A.toEuclideanLin xBar = b` and
`xBar ∈ lpFeasibleSet A b`. -/
theorem toEuclideanLin_eq_of_mem_lpNormalFeasibleSet {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {xBar : EuclideanSpace ℝ n} (hfeas : (lpFeasibleSet A b).Nonempty)
    (hxBar : xBar ∈ lpNormalFeasibleSet A b) :
    A.toEuclideanLin xBar = b ∧ xBar ∈ lpFeasibleSet A b := by
  obtain ⟨x₀, hx₀_eq, hx₀_nn⟩ := hfeas
  have hle := (norm_sub_le_of_mem_lpNormalFeasibleSet hxBar).2.1 x₀ hx₀_nn
  rw [hx₀_eq, sub_self, norm_zero] at hle
  have heq : A.toEuclideanLin xBar = b := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  exact ⟨heq, heq, hxBar.2⟩
/-- **Coincidence of nonnegative feasible and normal solution sets**: when
`(lpFeasibleSet A b).Nonempty`, `lpNormalFeasibleSet A b = lpFeasibleSet A b`. -/
theorem lpNormalFeasibleSet_eq_lpFeasibleSet {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hfeas : (lpFeasibleSet A b).Nonempty) : lpNormalFeasibleSet A b = lpFeasibleSet A b :=
  Set.Subset.antisymm (fun _ hx ↦ (toEuclideanLin_eq_of_mem_lpNormalFeasibleSet hfeas hx).2)
    (lpFeasibleSet_subset_lpNormalFeasibleSet A b)

/-- **General Jordan-type separation construction**: if `A x = b` is unsolvable,
`(Aᵀ * A).toEuclideanLin x' = Aᵀ.toEuclideanLin b`, and `x' = x₁ - x₂` with `IsNonnegVec x₁`,
then `b' = A x₂ + b` has `lpFeasibleSet A b' = ∅` while `x₁ ∈ lpNormalFeasibleSet A b'`. -/
theorem lpFeasibleSet_empty_and_mem_lpNormalFeasibleSet_of_decomp {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x' x₁ x₂ : EuclideanSpace ℝ n}
    (hinfeas : ¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b)
    (hnormal : (Aᵀ * A).toEuclideanLin x' = Aᵀ.toEuclideanLin b)
    (hdecomp : x' = x₁ - x₂) (hx₁ : IsNonnegVec x₁) :
    let b' := A.toEuclideanLin x₂ + b
    (¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b') ∧
      lpFeasibleSet A b' = ∅ ∧ x₁ ∈ lpNormalFeasibleSet A b' := by
  dsimp only
  have hunsolv : ¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = A.toEuclideanLin x₂ + b := by
    rintro ⟨x, hx⟩; exact hinfeas ⟨x - x₂, by rw [map_sub, hx, add_sub_cancel_left]⟩
  have hempty : lpFeasibleSet A (A.toEuclideanLin x₂ + b) = ∅ := by
    ext x; simp only [mem_lpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx _ ↦ hunsolv ⟨x, hx⟩
  have hx₁_eq : x₁ = x' + x₂ := by rw [hdecomp, sub_add_cancel]
  refine ⟨hunsolv, hempty, ?_, hx₁⟩
  rw [hx₁_eq, map_add, hnormal, transpose_mul_toEuclideanLin_apply, map_add, add_comm]
/-- **Moore–Penrose / Jordan separation specialization**: if `A x = b` is unsolvable, setting
`x' = A.pinv.toEuclideanLin b`, `x₁ = posPartVec x'`, `x₂ = posPartVec (-x')`, and
`b' = A x₂ + b` yields `IsNonnegVec x₁`, `IsNonnegVec x₂`, `lpFeasibleSet A b' = ∅`, and
`x₁ ∈ lpNormalFeasibleSet A b'`. -/
theorem lpFeasibleSet_empty_and_mem_lpNormalFeasibleSet_pinv {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (hinfeas : ¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    let x' := A.pinv.toEuclideanLin b
    let b' := A.toEuclideanLin (posPartVec (-x')) + b
    IsNonnegVec (posPartVec x') ∧ IsNonnegVec (posPartVec (-x')) ∧
      (¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b') ∧
      lpFeasibleSet A b' = ∅ ∧ posPartVec x' ∈ lpNormalFeasibleSet A b' :=
  ⟨isNonnegVec_posPartVec _, isNonnegVec_posPartVec _,
    lpFeasibleSet_empty_and_mem_lpNormalFeasibleSet_of_decomp hinfeas
      (isLeastSquaresSol_iff_transpose_normal_eq.mp (isLeastSquaresSol_pinv A b))
      (sub_posPartVec_neg _).symm (isNonnegVec_posPartVec _)⟩

end LPNormalFeasibleSet

section Remark6Witnesses

private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])

/-- **`Fin 2` separation witness between `lpFeasibleSet` and `lpNormalFeasibleSet`**: on
`A = diag(1, 0)` and `b = (1, 1)`, `lpFeasibleSet A b = ∅` whereas
`(1, 0) ∈ lpNormalFeasibleSet A b`. -/
theorem exists_lpFeasibleSet_empty_and_lpNormalFeasibleSet_nonempty_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b xBar : EuclideanSpace ℝ (Fin 2)),
      lpFeasibleSet A b = ∅ ∧ xBar ∈ lpNormalFeasibleSet A b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hATA : Aᵀ * A = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨A, b, xBar, ?_, ?_⟩
  · ext x; simp only [mem_lpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx _
    have h1 : (0 : ℝ) = 1 := by
      simpa [A, b, toLpLin_apply, mulVec_diagonal] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hx
    norm_num at h1
  · refine ⟨?_, fun i ↦ by fin_cases i <;> simp [xBar]⟩
    rw [hATA, hAT,
      show A.toEuclideanLin xBar = WithLp.toLp 2 ![1, 0] by
        simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 0,
      show A.toEuclideanLin b = WithLp.toLp 2 ![1, 0] by
        simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 1]

/-- **`Fin 2` joint infeasibility witness**: on `A = 1` and `b = (-1, 0)`, both
`lpFeasibleSet A b = ∅` and `lpNormalFeasibleSet A b = ∅`. -/
theorem exists_lpFeasibleSet_empty_and_lpNormalFeasibleSet_empty_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      lpFeasibleSet A b = ∅ ∧ lpNormalFeasibleSet A b = ∅ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hempty : lpFeasibleSet A b = ∅ := by
    ext x; simp only [mem_lpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hnn
    have hx_eq : x = b := by simpa [A, toEuclideanLin] using hx
    have h0 := hnn 0; rw [hx_eq] at h0; norm_num [b] at h0
  have hnorm_eq : lpNormalFeasibleSet A b = lpFeasibleSet A b := by
    simp [lpNormalFeasibleSet_def, lpFeasibleSet_def, A, toEuclideanLin]
  exact ⟨A, b, hempty, hnorm_eq.trans hempty⟩

end Remark6Witnesses

/-! ### Nonnegative central ellipsoid `nonnegEllipsoid` and support optimization -/

section NonnegEllipsoid
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- The nonnegative truncated central ellipsoid
`E⁺_{A, ρ} = {y | ∃ x, ‖x‖ ≤ ρ ∧ IsNonnegVec x ∧ A x = y}` associated with `A : Matrix m n ℝ`. -/
def nonnegEllipsoid (A : Matrix m n ℝ) (ρ : ℝ) : Set (EuclideanSpace ℝ m) :=
  {y | ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ ∧ IsNonnegVec x ∧ A.toEuclideanLin x = y}
/-- Definitional unfolding of `nonnegEllipsoid`. -/
theorem nonnegEllipsoid_def (A : Matrix m n ℝ) (ρ : ℝ) :
    nonnegEllipsoid A ρ =
      {y | ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ ∧ IsNonnegVec x ∧ A.toEuclideanLin x = y} := by rfl
@[simp, grind =]
theorem mem_nonnegEllipsoid_iff {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m} :
    y ∈ nonnegEllipsoid A ρ ↔
      ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ ∧ IsNonnegVec x ∧ A.toEuclideanLin x = y := by rfl
/-- Linear-image representation of `nonnegEllipsoid A ρ`. -/
theorem nonnegEllipsoid_eq_image (A : Matrix m n ℝ) (ρ : ℝ) :
    nonnegEllipsoid A ρ =
      A.toEuclideanLin '' (Metric.closedBall 0 ρ ∩ {x : EuclideanSpace ℝ n | IsNonnegVec x}) := by
  ext y; simp only [mem_nonnegEllipsoid_iff, Set.mem_image, Set.mem_inter_iff,
    Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq, isNonnegVec_iff, and_assoc]
/-- Inclusion `nonnegEllipsoid A ρ ⊆ ellipsoid A ρ`. -/
theorem nonnegEllipsoid_subset_ellipsoid (A : Matrix m n ℝ) (ρ : ℝ) :
    nonnegEllipsoid A ρ ⊆ ellipsoid A ρ := fun _ ⟨x, hx, _, hAx⟩ ↦ ⟨x, hx, hAx⟩
/-- For `0 ≤ ρ`, the origin belongs to `nonnegEllipsoid A ρ`. -/
theorem zero_mem_nonnegEllipsoid (A : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : EuclideanSpace ℝ m) ∈ nonnegEllipsoid A ρ :=
  ⟨0, by simpa using hρ, isNonnegVec_zero, map_zero _⟩
/-- Convexity of `nonnegEllipsoid A ρ`. -/
theorem convex_nonnegEllipsoid (A : Matrix m n ℝ) (ρ : ℝ) : Convex ℝ (nonnegEllipsoid A ρ) := by
  rw [nonnegEllipsoid_eq_image]
  exact ((convex_closedBall 0 ρ).inter convex_setOf_isNonnegVec).linear_image A.toEuclideanLin
/-- Compactness of `nonnegEllipsoid A ρ` in `EuclideanSpace ℝ m`. -/
theorem isCompact_nonnegEllipsoid [Finite m] (A : Matrix m n ℝ) (ρ : ℝ) :
    IsCompact (nonnegEllipsoid A ρ) := by
  cases nonempty_fintype m; rw [nonnegEllipsoid_eq_image]
  exact ((isCompact_closedBall 0 ρ).inter_right isClosed_setOf_isNonnegVec).image
    A.toEuclideanLin.continuous_of_finiteDimensional
/-- Closedness of `nonnegEllipsoid A ρ` in `EuclideanSpace ℝ m`. -/
theorem isClosed_nonnegEllipsoid [Finite m] (A : Matrix m n ℝ) (ρ : ℝ) :
    IsClosed (nonnegEllipsoid A ρ) := (isCompact_nonnegEllipsoid A ρ).isClosed
/-- Equivalence of `b ∈ nonnegEllipsoid A ρ` with `∃ x ∈ lpFeasibleSet A b, ‖x‖ ≤ ρ`. -/
theorem mem_nonnegEllipsoid_iff_exists_mem_lpFeasibleSet {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ρ : ℝ} :
    b ∈ nonnegEllipsoid A ρ ↔ ∃ x ∈ lpFeasibleSet A b, ‖x‖ ≤ ρ :=
  ⟨fun ⟨x, hnorm, hnn, hAx⟩ ↦ ⟨x, ⟨hAx, hnn⟩, hnorm⟩,
    fun ⟨x, ⟨hAx, hnn⟩, hnorm⟩ ↦ ⟨x, hnorm, hnn, hAx⟩⟩
/-- Bounded-`Ω` inclusion into `nonnegEllipsoid A ρ`. -/
theorem mem_nonnegEllipsoid_of_mem_lpFeasibleSet {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ : ℝ} {x : EuclideanSpace ℝ n} (hx : x ∈ lpFeasibleSet A b) (hnorm : ‖x‖ ≤ ρ) :
    b ∈ nonnegEllipsoid A ρ := ⟨x, hnorm, hx.2, hx.1⟩

end NonnegEllipsoid

section Prop5Counterexamples

private lemma norm_sq_toLp_fin_two (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  nlinarith [(norm_sq_toLp_fin_two u v).trans h,
    norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]

private lemma ones_fin_one_two_toEuclideanLin (x : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)).toEuclideanLin x =
      WithLp.toLp 2 ![x.ofLp 0 + x.ofLp 1] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [toLpLin_apply, mulVec, dotProduct])

/-- **Unbounded preimage objective when `ker A ≠ ⊥`**: on `A = diag(1, 0)`, `ρ = 1`, and
`c = (1, 1)`, for every `M : ℝ` there exists `x ≥ 0` with `A x ∈ ellipsoid A ρ` and
`M < ⟪posPartVec c, x⟫_ℝ`. -/
theorem exists_unbounded_inner_posPartVec_on_ellipsoid_preimage_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ posPartVec c ≠ 0 ∧
        ∀ M : ℝ, ∃ x : EuclideanSpace ℝ (Fin 2),
          A.toEuclideanLin x ∈ ellipsoid A ρ ∧ IsNonnegVec x ∧ M < ⟪posPartVec c, x⟫_ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hc_eq : posPartVec c = c :=
    posPartVec_eq_self_of_isNonnegVec (fun i ↦ by fin_cases i <;> simp [c])
  have hc_ne : posPartVec c ≠ 0 := by
    rw [hc_eq]; intro h
    have h0 : (1 : ℝ) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  refine ⟨A, 1, c, zero_lt_one, hc_ne, fun M ↦ ?_⟩
  let t : ℝ := max M 0 + 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
  have hAx : A.toEuclideanLin x = 0 := WithLp.ofLp_injective 2
    (by ext i; fin_cases i <;> simp [A, x, toLpLin_apply, mulVec_diagonal])
  refine ⟨x, hAx ▸ zero_mem_ellipsoid A zero_le_one, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact le_rfl
    · dsimp [x, t]; positivity
  · rw [hc_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [c, x, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    linarith [le_max_left M 0, show t = max M 0 + 1 from rfl]

/-- **Preimage witness exceeding `ρ ‖c_+‖` under nonempty bounded `Ω`**: on
`A = [1, 1] : Matrix (Fin 1) (Fin 2) ℝ`, `b = [1]`, `ρ = 1`, and `c = (1, 0)`,
`lpFeasibleSet A b` is nonempty and bounded by `ρ = 1`, yet `x = (√2, 0) ≥ 0` satisfies
`A x ∈ ellipsoid A 1` while `⟪posPartVec c, x⟫_ℝ = √2 > 1 = ρ * ‖posPartVec c‖`. -/
theorem exists_gt_rho_norm_posPartVec_of_bounded_lpFeasibleSet :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ)
      (c x : EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ (lpFeasibleSet A b).Nonempty ∧
        (∀ y ∈ lpFeasibleSet A b, ‖y‖ ≤ ρ) ∧ posPartVec c ≠ 0 ∧
        A.toEuclideanLin x ∈ ellipsoid A ρ ∧ IsNonnegVec x ∧
        ρ * ‖posPartVec c‖ < ⟪posPartVec c, x⟫_ℝ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
  have hc_eq : posPartVec c = c :=
    posPartVec_eq_self_of_isNonnegVec (fun i ↦ by fin_cases i <;> simp [c])
  have hc_norm : ‖posPartVec c‖ = 1 := by
    rw [hc_eq]; exact norm_toLp_fin_two_eq zero_le_one (by norm_num)
  have hc_ne : posPartVec c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hc_norm; norm_num at hc_norm
  have hfeas : (lpFeasibleSet A b).Nonempty :=
    ⟨c, by rw [ones_fin_one_two_toEuclideanLin]; simp [b, c],
      fun i ↦ by fin_cases i <;> simp [c]⟩
  have hbdd : ∀ y ∈ lpFeasibleSet A b, ‖y‖ ≤ 1 := by
    rintro y ⟨hy_eq, hy_nn⟩; rw [ones_fin_one_two_toEuclideanLin] at hy_eq
    have hsum : y.ofLp 0 + y.ofLp 1 = 1 := by
      simpa [b] using congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hy_eq
    have hy_sq : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    refine (sq_le_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    nlinarith [hy_nn 0, hy_nn 1, mul_nonneg (hy_nn 0) (hy_nn 1)]
  have hx_ell : A.toEuclideanLin x ∈ ellipsoid A 1 := by
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    have hz_norm : ‖z‖ = 1 := norm_toLp_fin_two_eq zero_le_one
      (by have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith)
    refine ⟨z, hz_norm.le, ?_⟩
    rw [ones_fin_one_two_toEuclideanLin, ones_fin_one_two_toEuclideanLin]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [x, z])
  have hx_nn : IsNonnegVec x := fun i ↦ by fin_cases i <;> simp [x, Real.sqrt_nonneg]
  have hinner : ⟪posPartVec c, x⟫_ℝ = Real.sqrt 2 := by
    rw [hc_eq, PiLp.inner_apply, Fin.sum_univ_two]; simp [c, x, RCLike.inner_apply]
  refine ⟨A, b, 1, c, x, zero_lt_one, hfeas, hbdd, hc_ne, hx_ell, hx_nn, ?_⟩
  rw [hc_norm, mul_one, hinner]; exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)

end Prop5Counterexamples

section Prop5ExactOptimization
variable {n : Type*} [Fintype n]

/-- **Truncated-ball support bound**: `‖x‖ ≤ ρ` implies
`⟪posPartVec c, x⟫_ℝ ≤ ρ * ‖posPartVec c‖`. -/
theorem inner_posPartVec_le_of_norm_le {ρ : ℝ} (c : EuclideanSpace ℝ n)
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ ρ) : ⟪posPartVec c, x⟫_ℝ ≤ ρ * ‖posPartVec c‖ := by
  calc ⟪posPartVec c, x⟫_ℝ ≤ ‖posPartVec c‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖posPartVec c‖ * ρ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = ρ * ‖posPartVec c‖ := mul_comm _ _

private lemma norm_smul_posPartVec_eq {ρ : ℝ} {c : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ)
    (hc : posPartVec c ≠ 0) : ‖(ρ / ‖posPartVec c‖) • posPartVec c‖ = ρ := by
  have hpos : 0 < ‖posPartVec c‖ := norm_pos_iff.mpr hc
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hpos.le),
    div_mul_cancel₀ _ hpos.ne']

private lemma isNonnegVec_smul_posPartVec {ρ : ℝ} (hρ : 0 ≤ ρ) (c : EuclideanSpace ℝ n) :
    IsNonnegVec ((ρ / ‖posPartVec c‖) • posPartVec c) :=
  (isNonnegVec_posPartVec c).smul (div_nonneg hρ (norm_nonneg _))

private lemma inner_posPartVec_smul_posPartVec {ρ : ℝ} {c : EuclideanSpace ℝ n}
    (hc : posPartVec c ≠ 0) :
    ⟪posPartVec c, (ρ / ‖posPartVec c‖) • posPartVec c⟫_ℝ = ρ * ‖posPartVec c‖ := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)]

private lemma inner_self_smul_posPartVec {ρ : ℝ} {c : EuclideanSpace ℝ n}
    (hc : posPartVec c ≠ 0) :
    ⟪c, (ρ / ‖posPartVec c‖) • posPartVec c⟫_ℝ = ρ * ‖posPartVec c‖ := by
  rw [inner_smul_right, inner_self_posPartVec, sq, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)]

/-- **Unique maximization of `⟪posPartVec c, x⟫_ℝ` on `‖x‖ ≤ ρ`**: for `0 ≤ ρ`,
`posPartVec c ≠ 0`, and `‖x‖ ≤ ρ`, `⟪posPartVec c, x⟫_ℝ = ρ * ‖posPartVec c‖` holds if and only
if `x = (ρ / ‖posPartVec c‖) • posPartVec c`. -/
theorem inner_posPartVec_eq_mul_norm_iff {ρ : ℝ} {c x : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ)
    (hc : posPartVec c ≠ 0) (hx : ‖x‖ ≤ ρ) :
    ⟪posPartVec c, x⟫_ℝ = ρ * ‖posPartVec c‖ ↔
      x = (ρ / ‖posPartVec c‖) • posPartVec c := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ inner_posPartVec_smul_posPartVec hc⟩
  set xStar := (ρ / ‖posPartVec c‖) • posPartVec c
  have hne : ‖posPartVec c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hxStar_norm : ‖xStar‖ = ρ := norm_smul_posPartVec_eq hρ hc
  have hinner : ⟪x, xStar⟫_ℝ = ρ ^ 2 := by
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, heq]; field_simp [hne]
  have hsq_le : ‖x‖ ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (norm_nonneg x) hρ).mpr hx
  have hdiff : ‖x - xStar‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real, hinner, hxStar_norm]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _))))

/-- **Primal truncated-ball nonnegative linear maximization**: for `0 < ρ` and `posPartVec c ≠ 0`,
`x_* = (ρ / ‖posPartVec c‖) • posPartVec c` satisfies `‖x_*‖ = ρ`, `IsNonnegVec x_*`,
`⟪posPartVec c, x_*⟫_ℝ = ρ * ‖posPartVec c‖`, `⟪c, x_*⟫_ℝ = ρ * ‖posPartVec c‖`, and uniquely
maximizes both `⟪posPartVec c, x⟫_ℝ` and `⟪c, x⟫_ℝ` over `{x | ‖x‖ ≤ ρ ∧ IsNonnegVec x}`. -/
theorem max_inner_posPartVec_on_closedBall_nonneg {ρ : ℝ} (hρ : 0 < ρ) {c : EuclideanSpace ℝ n}
    (hc : posPartVec c ≠ 0) :
    let xStar := (ρ / ‖posPartVec c‖) • posPartVec c
    ‖xStar‖ = ρ ∧ IsNonnegVec xStar ∧
      ⟪posPartVec c, xStar⟫_ℝ = ρ * ‖posPartVec c‖ ∧
      ⟪c, xStar⟫_ℝ = ρ * ‖posPartVec c‖ ∧
      ∀ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ → IsNonnegVec x →
        ⟪c, x⟫_ℝ ≤ ⟪posPartVec c, x⟫_ℝ ∧
        ⟪posPartVec c, x⟫_ℝ ≤ ρ * ‖posPartVec c‖ ∧
        (⟪posPartVec c, x⟫_ℝ = ρ * ‖posPartVec c‖ ↔ x = xStar) ∧
        (⟪c, x⟫_ℝ = ρ * ‖posPartVec c‖ ↔ x = xStar) :=
  ⟨norm_smul_posPartVec_eq hρ.le hc, isNonnegVec_smul_posPartVec hρ.le c,
    inner_posPartVec_smul_posPartVec hc, inner_self_smul_posPartVec hc,
    fun _ hx hnn ↦ ⟨inner_le_inner_posPartVec_of_isNonnegVec c hnn,
      inner_posPartVec_le_of_norm_le c hx,
      inner_posPartVec_eq_mul_norm_iff hρ.le hc hx,
      ⟨fun heq ↦ (inner_posPartVec_eq_mul_norm_iff hρ.le hc hx).mp
        (le_antisymm (inner_posPartVec_le_of_norm_le c hx)
          (heq ▸ inner_le_inner_posPartVec_of_isNonnegVec c hnn)),
        fun h ↦ h ▸ inner_self_smul_posPartVec hc⟩⟩⟩

end Prop5ExactOptimization

section Prop5InjectiveAndDuality
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
/-- When `LinearMap.ker A.toEuclideanLin = ⊥`, `{x | A x ∈ ellipsoid A ρ ∧ IsNonnegVec x}`
coincides with `{x | ‖x‖ ≤ ρ ∧ IsNonnegVec x}`. -/
theorem ellipsoid_preimage_eq_closedBall_of_ker_eq_bot {A : Matrix m n ℝ}
    (hker : LinearMap.ker A.toEuclideanLin = ⊥) (ρ : ℝ) :
    {x : EuclideanSpace ℝ n | A.toEuclideanLin x ∈ ellipsoid A ρ ∧ IsNonnegVec x} =
      {x : EuclideanSpace ℝ n | ‖x‖ ≤ ρ ∧ IsNonnegVec x} := by
  have hinj : Function.Injective A.toEuclideanLin := LinearMap.ker_eq_bot.mp hker
  ext x; simp only [Set.mem_ofPred_eq, mem_ellipsoid_iff]
  exact ⟨fun ⟨⟨z, hz, hAz⟩, hnn⟩ ↦ ⟨hinj hAz ▸ hz, hnn⟩, fun ⟨hx, hnn⟩ ↦ ⟨⟨x, hx, rfl⟩, hnn⟩⟩

omit [Fintype m] [DecidableEq m] in
/-- **Nonnegative ellipsoid-preimage maximization under `ker A = ⊥`**: if
`LinearMap.ker A.toEuclideanLin = ⊥`, `0 < ρ`, and `posPartVec c ≠ 0`, then
`x_* = (ρ / ‖posPartVec c‖) • posPartVec c` satisfies
`A x_* = (ρ / ‖posPartVec c‖) • A (posPartVec c) ∈ nonnegEllipsoid A ρ` and uniquely maximizes
`⟪posPartVec c, x⟫_ℝ` and `⟪c, x⟫_ℝ` over `{x | A x ∈ ellipsoid A ρ ∧ IsNonnegVec x}`. -/
theorem max_inner_posPartVec_of_ker_eq_bot {A : Matrix m n ℝ}
    (hker : LinearMap.ker A.toEuclideanLin = ⊥) {ρ : ℝ} (hρ : 0 < ρ)
    {c : EuclideanSpace ℝ n} (hc : posPartVec c ≠ 0) :
    let xStar := (ρ / ‖posPartVec c‖) • posPartVec c
    A.toEuclideanLin xStar = (ρ / ‖posPartVec c‖) • A.toEuclideanLin (posPartVec c) ∧
      A.toEuclideanLin xStar ∈ nonnegEllipsoid A ρ ∧
      A.toEuclideanLin xStar ∈ ellipsoid A ρ ∧ IsNonnegVec xStar ∧
      ⟪posPartVec c, xStar⟫_ℝ = ρ * ‖posPartVec c‖ ∧
      ⟪c, xStar⟫_ℝ = ρ * ‖posPartVec c‖ ∧
      ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x ∈ ellipsoid A ρ → IsNonnegVec x →
        ⟪c, x⟫_ℝ ≤ ⟪posPartVec c, x⟫_ℝ ∧
        ⟪posPartVec c, x⟫_ℝ ≤ ρ * ‖posPartVec c‖ ∧
        (⟪posPartVec c, x⟫_ℝ = ρ * ‖posPartVec c‖ ↔ x = xStar) ∧
        (⟪c, x⟫_ℝ = ρ * ‖posPartVec c‖ ↔ x = xStar) := by
  dsimp only
  obtain ⟨hnorm, hnn, hip, hic, hall⟩ := max_inner_posPartVec_on_closedBall_nonneg hρ hc
  have hmem_nn : A.toEuclideanLin ((ρ / ‖posPartVec c‖) • posPartVec c) ∈ nonnegEllipsoid A ρ :=
    ⟨_, hnorm.le, hnn, rfl⟩
  refine ⟨map_smul _ _ _, hmem_nn, nonnegEllipsoid_subset_ellipsoid A ρ hmem_nn, hnn, hip, hic,
    fun x hx_ell hx_nn ↦ hall x ?_ hx_nn⟩
  have hmem : x ∈ {z : EuclideanSpace ℝ n | ‖z‖ ≤ ρ ∧ IsNonnegVec z} := by
    rw [← ellipsoid_preimage_eq_closedBall_of_ker_eq_bot hker ρ]; exact ⟨hx_ell, hx_nn⟩
  exact hmem.1

/-- The LP Triangle Algorithm support pivot `v⁺_ρ = (ρ / ‖c_+‖) • A c_+` on `nonnegEllipsoid A ρ`,
where `c_+ = posPartVec (taSupportDir A b b')`. -/
noncomputable def lpSupportPivot (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  let cPlus := posPartVec (taSupportDir A b b')
  (ρ / ‖cPlus‖) • A.toEuclideanLin cPlus
/-- Definitional expansion of `lpSupportPivot`. -/
theorem lpSupportPivot_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    lpSupportPivot A ρ b b' =
      (let cPlus := posPartVec (taSupportDir A b b')
       (ρ / ‖cPlus‖) • A.toEuclideanLin cPlus) := by rfl
@[simp, grind =]
theorem lpSupportPivot_zero_radius (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m) :
    lpSupportPivot A 0 b b' = 0 := by simp [lpSupportPivot_def]
@[simp, grind =]
theorem lpSupportPivot_self (A : Matrix m n ℝ) (ρ : ℝ) (b : EuclideanSpace ℝ m) :
    lpSupportPivot A ρ b b = 0 := by simp [lpSupportPivot_def]
/-- **Image-space support bound on `nonnegEllipsoid A ρ`**: every `v ∈ nonnegEllipsoid A ρ`
satisfies `⟪b - b', v⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖`. -/
theorem inner_sub_le_of_mem_nonnegEllipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (hv : v ∈ nonnegEllipsoid A ρ) :
    ⟪b - b', v⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖ := by
  obtain ⟨x, hx_norm, hx_nn, rfl⟩ := hv; rw [← inner_taSupportDir_right]
  exact (inner_le_inner_posPartVec_of_isNonnegVec _ hx_nn).trans
    (inner_posPartVec_le_of_norm_le _ hx_norm)
/-- When `0 ≤ ρ` and `posPartVec (taSupportDir A b b') ≠ 0`, `lpSupportPivot A ρ b b'` belongs to
`nonnegEllipsoid A ρ`. -/
theorem lpSupportPivot_mem_nonnegEllipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ)
    (hc : posPartVec (taSupportDir A b b') ≠ 0) :
    lpSupportPivot A ρ b b' ∈ nonnegEllipsoid A ρ := by
  set cPlus := posPartVec (taSupportDir A b b')
  refine ⟨(ρ / ‖cPlus‖) • cPlus, (norm_smul_posPartVec_eq hρ hc).le,
    isNonnegVec_smul_posPartVec hρ _, ?_⟩
  rw [lpSupportPivot_def, map_smul]
/-- **Support attainment at `lpSupportPivot`**: whenever `posPartVec (taSupportDir A b b') ≠ 0`,
`⟪b - b', lpSupportPivot A ρ b b'⟫_ℝ = ρ * ‖posPartVec (taSupportDir A b b')‖`. -/
theorem inner_sub_lpSupportPivot {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (hc : posPartVec (taSupportDir A b b') ≠ 0) :
    ⟪b - b', lpSupportPivot A ρ b b'⟫_ℝ = ρ * ‖posPartVec (taSupportDir A b b')‖ := by
  rw [lpSupportPivot_def]; dsimp only
  rw [← map_smul, ← inner_taSupportDir_right, inner_self_smul_posPartVec hc]
/-- **Strict-pivot threshold for `lpSupportPivot`**: for `0 ≤ ρ` and
`posPartVec (taSupportDir A b b') ≠ 0`, `lpSupportPivot A ρ b b'` is a strict ellipsoid pivot
if and only if `⟪b - b', b⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖`. -/
theorem isStrictEllipsoidPivot_lpSupportPivot_iff {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ)
    (hc : posPartVec (taSupportDir A b b') ≠ 0) :
    IsStrictEllipsoidPivot A ρ b b' (lpSupportPivot A ρ b b') ↔
      ⟪b - b', b⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖ := by
  rw [isStrictEllipsoidPivot_iff_inner_le, inner_sub_lpSupportPivot hc]
  exact ⟨And.right, fun h ↦
    ⟨nonnegEllipsoid_subset_ellipsoid A ρ (lpSupportPivot_mem_nonnegEllipsoid hρ hc), h⟩⟩
/-- Invariance of `nonnegEllipsoid A ρ` under the Triangle Algorithm segment update with
`lpSupportPivot A ρ b b'`. -/
theorem taNextIterate_lpSupportPivot_mem_nonnegEllipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) (hb' : b' ∈ nonnegEllipsoid A ρ) (hne : b' ≠ b)
    (hc : posPartVec (taSupportDir A b b') ≠ 0)
    (hle : ⟪b - b', b⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖) :
    taNextIterate b b' (lpSupportPivot A ρ b b') ∈ nonnegEllipsoid A ρ :=
  (convex_nonnegEllipsoid A ρ).segment_subset hb' (lpSupportPivot_mem_nonnegEllipsoid hρ hc)
    (((isStrictEllipsoidPivot_lpSupportPivot_iff hρ hc).mpr hle).taNextIterate_mem_segment hne)

private lemma exists_mem_nonnegEllipsoid_mul_norm_lt_inner {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) (hb : b ∉ nonnegEllipsoid A ρ) :
    ∃ bStar ∈ nonnegEllipsoid A ρ,
      bStar ≠ b ∧ ρ * ‖posPartVec (taSupportDir A b bStar)‖ < ⟪b - bStar, b⟫_ℝ := by
  obtain ⟨bStar, hbStar, hdist⟩ := (isCompact_nonnegEllipsoid A ρ).exists_infDist_eq_dist
    ⟨0, zero_mem_nonnegEllipsoid A hρ⟩ b
  have hiInf : ‖b - bStar‖ = ⨅ w : nonnegEllipsoid A ρ, ‖b - w‖ := by
    rw [← dist_eq_norm, ← hdist, Metric.infDist_eq_iInf]; simp only [dist_eq_norm]
  have hvar : ∀ v ∈ nonnegEllipsoid A ρ, ⟪b - bStar, v - bStar⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_nonnegEllipsoid A ρ) hbStar).mp hiInf
  have hne : bStar ≠ b := fun h ↦ hb (h ▸ hbStar)
  have hlt_b : ⟪b - bStar, bStar⟫_ℝ < ⟪b - bStar, b⟫_ℝ := by
    have hpos : 0 < ‖b - bStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
    rw [← real_inner_self_eq_norm_sq, inner_sub_right] at hpos; linarith
  refine ⟨bStar, hbStar, hne, ?_⟩
  rcases eq_or_ne (posPartVec (taSupportDir A b bStar)) 0 with hc | hc
  · have h0 := hvar 0 (zero_mem_nonnegEllipsoid A hρ)
    rw [zero_sub, inner_neg_right, neg_nonpos] at h0
    rw [hc, norm_zero, mul_zero]; exact h0.trans_lt hlt_b
  · have hpiv := hvar _ (lpSupportPivot_mem_nonnegEllipsoid hρ hc)
    rw [inner_sub_right, sub_nonpos, inner_sub_lpSupportPivot hc] at hpiv
    exact hpiv.trans_lt hlt_b

/-- **LP Distance Duality on `nonnegEllipsoid A ρ`**: for `0 < ρ`, `b ∈ nonnegEllipsoid A ρ`
(`∃ x ∈ lpFeasibleSet A b, ‖x‖ ≤ ρ`) holds if and only if every `b' ∈ nonnegEllipsoid A ρ` with
`b' ≠ b` satisfies `⟪b - b', b⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖`. -/
theorem mem_nonnegEllipsoid_iff_forall_inner_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 < ρ) :
    b ∈ nonnegEllipsoid A ρ ↔
      ∀ b' ∈ nonnegEllipsoid A ρ, b' ≠ b →
        ⟪b - b', b⟫_ℝ ≤ ρ * ‖posPartVec (taSupportDir A b b')‖ := by
  refine ⟨fun hb _ _ _ ↦ inner_sub_le_of_mem_nonnegEllipsoid hb, fun hall ↦ ?_⟩
  by_contra hb
  obtain ⟨bStar, hbStar, hne, hlt⟩ := exists_mem_nonnegEllipsoid_mul_norm_lt_inner hρ.le hb
  exact (hall bStar hbStar hne).not_gt hlt

/-- **Global Farkas infeasibility certificate**: if `posPartVec (taSupportDir A b b') = 0` and
`0 < ⟪b - b', b⟫_ℝ`, then `lpFeasibleSet A b = ∅` (no `x ≥ 0` of any norm satisfies `A x = b`). -/
theorem lpFeasibleSet_eq_empty_of_posPartVec_taSupportDir_eq_zero {A : Matrix m n ℝ}
    {b b' : EuclideanSpace ℝ m} (hc : posPartVec (taSupportDir A b b') = 0)
    (hpos : 0 < ⟪b - b', b⟫_ℝ) :
    lpFeasibleSet A b = ∅ := by
  ext x; simp only [mem_lpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hnn
  have hle : ⟪b - b', b⟫_ℝ ≤ 0 := by
    calc ⟪b - b', b⟫_ℝ = ⟪b - b', A.toEuclideanLin x⟫_ℝ := by rw [hx]
      _ = ⟪taSupportDir A b b', x⟫_ℝ := (inner_taSupportDir_right A b b' x).symm
      _ ≤ ⟪posPartVec (taSupportDir A b b'), x⟫_ℝ :=
            inner_le_inner_posPartVec_of_isNonnegVec _ hnn
      _ = 0 := by rw [hc, inner_zero_left]
  exact hpos.not_ge hle

end Prop5InjectiveAndDuality

end Papers.arxiv_2304_12168
