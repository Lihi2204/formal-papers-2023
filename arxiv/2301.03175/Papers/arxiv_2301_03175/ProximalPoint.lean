module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import PaperLib.Optimization.FirstOrder.ProximalMoreau.Basic
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Data.EReal.Operations

/-!
# Weighted Proximal Point Algorithm Setup and Subgradient Characterization

This module formalizes the foundational setup of Guoyong Gu and Junfeng Yang, *Tight Convergence
Rate in Subgradient Norm of the Proximal Point Algorithm* (`arXiv:2301.03175v1`), on canonical
`PaperLib` and `TauCeti` carriers: the $B$-weighted inner product (`Matrix.weightedInner`), the
induced norm (`Matrix.weightedNorm B`) and its exact dual norm (`Matrix.weightedNorm B⁻¹`),
positive-definite matrix square-root bridges via `CFC.sqrt B`, shift invariance for closed proper
convex extended-real functions (`Optimization.ProxMoreau.IsClosedProperConvex`), and the
step-scaled $B$-weighted proximal operator and proximal point algorithm (PPA) iteration sequences.

All declarations live in `namespace Papers.arxiv_2301_03175` and all proofs use only standard
Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2301.03175v1`)

*  (lines 99–110): `Optimization.ProxMoreau.IsClosedProperConvex`,
  `isClosed_real_epigraph_iff_lowerSemicontinuous`, `apply_ne_top_of_isMinOn`,
  `apply_ne_bot_and_ne_top_of_isMinOn`, `zero_mem_subdifferential_of_isMinOn`.
* Weighted inner product and dual norm (lines 112–123):
  `weightedInner_eq_inner_toEuclideanLin_left`, `weightedInner_symm`,
  `weightedInner_self_eq_weightedNorm_sq`, `weightedNorm_smul_matrix_of_nonneg`,
  `weightedNorm_smul_matrix_sq_of_nonneg`, `weightedNorm_inv_one`,
  `isHermitian_sqrt_of_posSemidef`, `posDef_sqrt`, `weightedNorm_eq_norm_sqrt`,
  `weightedNorm_inv_eq_norm_inv_sqrt`, `sqrt_toEuclideanLin_inv_sqrt`,
  `inv_sqrt_toEuclideanLin_sqrt`, `inner_toEuclideanLin_inv_sqrt`,
  `weightedNorm_inv_toEuclideanLin`, `abs_inner_le_weightedNorm_mul_weightedNorm_inv`,
  `inner_le_weightedNorm_mul_weightedNorm_inv`, `isGreatest_inner_eq_weightedNorm_inv`.
*  (lines 124–128): `scaledWeightedProxObj`, `scaledWeightedProxSet`,
  `scaledWeightedProx`, `scaledWeightedProxSet_eq_variableMetricProxSet`,
  `existsUnique_mem_scaledWeightedProxSet`, `scaledWeightedProx_mem_scaledWeightedProxSet`,
  `eq_scaledWeightedProx_iff_mem_scaledWeightedProxSet`, `scaledWeightedProx_one_eq_proximalMap`,
  `scaledWeightedProx_one_eq_proxOp`.
*  and  (lines 132–144): `ppaIter`, `IsPPASeq`, `isPPASeq_ppaIter`,
  `eq_ppaIter_of_isPPASeq`, `apply_isPPASeq_ne_top`, `apply_isPPASeq_ne_bot`.
*  (lines 146–153): `mem_scaledWeightedProxSet_iff_mem_subdifferential`,
  `eq_scaledWeightedProx_iff_mem_subdifferential`,
  `smul_sub_scaledWeightedProx_mem_subdifferential`, `ppa_subgradient_mem`.
* Translation and value-shift reduction (lines 284–286): `shiftAtMin`,
  `isClosedProperConvex_shiftAtMin`, `isMinOn_shiftAtMin_zero`,
  `mem_subdifferential_shiftAtMin_iff`, `subdifferential_shiftAtMin`,
  `mem_scaledWeightedProxSet_shiftAtMin_iff`, `scaledWeightedProx_shiftAtMin`,
  `isPPASeq_shiftAtMin_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_03175

open Set Topology
open Optimization.ProxMoreau
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace NNReal

/-! ### Weighted Inner Product, Dual Weighted Norm, and Positive-Definite Square Roots -/

section WeightedInnerAndSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a symmetric real matrix `B`, the weighted inner product `B.weightedInner x y` equals
`⟪B.toEuclideanLin x, y⟫_ℝ`. -/
theorem weightedInner_eq_inner_toEuclideanLin_left {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    B.weightedInner x y = ⟪B.toEuclideanLin x, y⟫_ℝ := by
  rw [Matrix.weightedInner_def, Matrix.inner_toEuclideanLin_comm_of_isSymm hB, real_inner_comm]

/-- For a symmetric real matrix `B`, `B.weightedInner` is symmetric. -/
theorem weightedInner_symm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x y : EuclideanSpace ℝ ι) :
    B.weightedInner x y = B.weightedInner y x := by
  rw [Matrix.weightedInner_def, Matrix.weightedInner_def,
    Matrix.inner_toEuclideanLin_comm_of_isSymm hB]

/-- For a positive-semidefinite real matrix `B`, `B.weightedInner x x` equals
`Matrix.weightedNorm B x ^ 2`. -/
theorem weightedInner_self_eq_weightedNorm_sq {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    B.weightedInner x x = Matrix.weightedNorm B x ^ 2 := by
  rw [Matrix.weightedInner_def, Matrix.weightedNorm_sq_of_posSemidef hB]

/-- Scaling the metric matrix by `c ≥ 0` scales `Matrix.weightedNorm` by `√c`. -/
theorem weightedNorm_smul_matrix_of_nonneg (B : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (c • B) x = √c * Matrix.weightedNorm B x := by
  rw [Matrix.weightedNorm_def, Matrix.weightedNorm_def, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, Real.sqrt_mul hc]

/-- Scaling the metric matrix by `c ≥ 0` scales `Matrix.weightedNorm _ x ^ 2` by `c`. -/
theorem weightedNorm_smul_matrix_sq_of_nonneg (B : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (c • B) x ^ 2 = c * Matrix.weightedNorm B x ^ 2 := by
  rw [weightedNorm_smul_matrix_of_nonneg B hc x, mul_pow, Real.sq_sqrt hc]

/-- Under the identity metric `B = 1`, the dual weighted norm `Matrix.weightedNorm 1⁻¹ u` coincides
with the standard Euclidean norm `‖u‖`. -/
theorem weightedNorm_inv_one (u : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (1 : Matrix ι ι ℝ)⁻¹ u = ‖u‖ := by
  simp

end WeightedInnerAndSqrt

section SqrtPosDef

variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- The continuous-functional-calculus square root `CFC.sqrt B` of a positive-semidefinite real
matrix `B` is Hermitian (hence symmetric). -/
theorem isHermitian_sqrt_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (CFC.sqrt B).IsHermitian := by
  rw [CFC.sqrt_eq_real_sqrt B hB.nonneg, Matrix.isHermitian_iff_isSelfAdjoint]
  exact cfcₙ_predicate Real.sqrt B

open scoped Classical in
private lemma transpose_sqrt_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (CFC.sqrt B)ᵀ = CFC.sqrt B := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_sqrt_of_posSemidef hB).eq

open scoped Classical in
private lemma transpose_sqrt_mul_sqrt_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (CFC.sqrt B)ᵀ * CFC.sqrt B = B := by
  rw [transpose_sqrt_of_posSemidef hB, CFC.sqrt_mul_sqrt_self B hB.nonneg]

open scoped Classical in
/-- For a positive-definite real matrix `B`, its symmetric square root `CFC.sqrt B` is positive
definite. -/
theorem posDef_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    (CFC.sqrt B).PosDef := by
  have hunit : IsUnit (CFC.sqrt B) :=
    (Matrix.isUnit_iff_posDef_of_transpose_mul_self
      (transpose_sqrt_mul_sqrt_of_posSemidef hB.posSemidef)).mpr hB
  exact Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
    ⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B),
      Matrix.mulVec_injective_iff_isUnit.mpr hunit⟩

end SqrtPosDef

section DualWeightedNormAndSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive-semidefinite real matrix `B`, the weighted norm `Matrix.weightedNorm B x` equals
the Euclidean norm `‖(CFC.sqrt B).toEuclideanLin x‖`. -/
theorem weightedNorm_eq_norm_sqrt {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B x = ‖(CFC.sqrt B).toEuclideanLin x‖ :=
  Matrix.weightedNorm_eq_norm_toEuclideanLin (transpose_sqrt_mul_sqrt_of_posSemidef hB) x

/-- For a positive-definite real matrix `B`, the dual weighted norm `Matrix.weightedNorm B⁻¹ u`
equals `‖(CFC.sqrt B)⁻¹.toEuclideanLin u‖`. -/
theorem weightedNorm_inv_eq_norm_inv_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (u : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B⁻¹ u = ‖(CFC.sqrt B)⁻¹.toEuclideanLin u‖ := by
  rw [weightedNorm_eq_norm_sqrt hB.inv.posSemidef u, hB.posSemidef.inv_sqrt]

/-- Applying `(CFC.sqrt B).toEuclideanLin` after `(CFC.sqrt B)⁻¹.toEuclideanLin` is the identity
when `B.PosDef`. -/
theorem sqrt_toEuclideanLin_inv_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (x : EuclideanSpace ℝ ι) :
    (CFC.sqrt B).toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin x) = x := by
  have hdet : IsUnit (CFC.sqrt B).det := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_sqrt hB).isUnit
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hdet]
  simp [Matrix.toEuclideanLin]

/-- Applying `(CFC.sqrt B)⁻¹.toEuclideanLin` after `(CFC.sqrt B).toEuclideanLin` is the identity
when `B.PosDef`. -/
theorem inv_sqrt_toEuclideanLin_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (x : EuclideanSpace ℝ ι) :
    (CFC.sqrt B)⁻¹.toEuclideanLin ((CFC.sqrt B).toEuclideanLin x) = x := by
  have hdet : IsUnit (CFC.sqrt B).det := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_sqrt hB).isUnit
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hdet]
  simp [Matrix.toEuclideanLin]

/-- Change-of-variables identity $\langle B (B^{-1/2} x), B^{-1/2} y \rangle = \langle x, y \rangle$
for a positive-definite real matrix `B`. -/
theorem inner_toEuclideanLin_inv_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (x y : EuclideanSpace ℝ ι) :
    ⟪B.toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin x),
      (CFC.sqrt B)⁻¹.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hBx : B.toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin x) =
      (CFC.sqrt B)ᵀ.toEuclideanLin x := by
    conv_lhs => enter [1]; rw [← transpose_sqrt_mul_sqrt_of_posSemidef hB.posSemidef]
    rw [Matrix.mul_toEuclideanLin_apply, sqrt_toEuclideanLin_inv_sqrt hB]
  rw [hBx, real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    Matrix.transpose_transpose, sqrt_toEuclideanLin_inv_sqrt hB, real_inner_comm]

/-- Isometric duality `‖B z‖_{B⁻¹} = ‖z‖_B` for a positive-definite real matrix `B`. -/
theorem weightedNorm_inv_toEuclideanLin {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (z : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B⁻¹ (B.toEuclideanLin z) = Matrix.weightedNorm B z := by
  have hBz : B.toEuclideanLin z =
      (CFC.sqrt B).toEuclideanLin ((CFC.sqrt B).toEuclideanLin z) := by
    conv_lhs => enter [1]; rw [← transpose_sqrt_mul_sqrt_of_posSemidef hB.posSemidef]
    rw [transpose_sqrt_of_posSemidef hB.posSemidef, Matrix.mul_toEuclideanLin_apply]
  rw [weightedNorm_inv_eq_norm_inv_sqrt hB, weightedNorm_eq_norm_sqrt hB.posSemidef, hBz,
    inv_sqrt_toEuclideanLin_sqrt hB]

/-- Dual-norm Cauchy–Schwarz inequality `|⟪z, u⟫_ℝ| ≤ ‖z‖_B * ‖u‖_{B⁻¹}` for positive-definite
`B`. -/
theorem abs_inner_le_weightedNorm_mul_weightedNorm_inv {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (z u : EuclideanSpace ℝ ι) :
    |⟪z, u⟫_ℝ| ≤ Matrix.weightedNorm B z * Matrix.weightedNorm B⁻¹ u := by
  have hpair : ⟪z, u⟫_ℝ =
      ⟪(CFC.sqrt B).toEuclideanLin z, (CFC.sqrt B)⁻¹.toEuclideanLin u⟫_ℝ := by
    conv_lhs => rw [← sqrt_toEuclideanLin_inv_sqrt hB u]
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, transpose_sqrt_of_posSemidef hB.posSemidef]
  rw [hpair, weightedNorm_eq_norm_sqrt hB.posSemidef, weightedNorm_inv_eq_norm_inv_sqrt hB]
  exact abs_real_inner_le_norm _ _

/-- One-sided dual-norm Cauchy–Schwarz inequality `⟪z, u⟫_ℝ ≤ ‖z‖_B * ‖u‖_{B⁻¹}` for
positive-definite `B`. -/
theorem inner_le_weightedNorm_mul_weightedNorm_inv {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (z u : EuclideanSpace ℝ ι) :
    ⟪z, u⟫_ℝ ≤ Matrix.weightedNorm B z * Matrix.weightedNorm B⁻¹ u :=
  (le_abs_self _).trans (abs_inner_le_weightedNorm_mul_weightedNorm_inv hB z u)

/-- Exact dual-norm characterization: for a positive-definite real matrix `B`, the dual weighted
norm `Matrix.weightedNorm B⁻¹ u` is the maximum of `⟪x, u⟫_ℝ` over the `B`-weighted unit ball
`{x | Matrix.weightedNorm B x ≤ 1}`. -/
theorem isGreatest_inner_eq_weightedNorm_inv {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (u : EuclideanSpace ℝ ι) :
    IsGreatest {r : ℝ | ∃ x : EuclideanSpace ℝ ι, Matrix.weightedNorm B x ≤ 1 ∧ ⟪x, u⟫_ℝ = r}
      (Matrix.weightedNorm B⁻¹ u) := by
  refine ⟨?_, fun r ⟨x, hx, hr⟩ ↦ hr ▸ (inner_le_weightedNorm_mul_weightedNorm_inv hB x u).trans ?_⟩
  · by_cases hu : u = 0
    · exact ⟨0, by simp, by simp [hu]⟩
    · set c : ℝ := Matrix.weightedNorm B⁻¹ u
      have hc_ne : c ≠ 0 := (Matrix.weightedNorm_eq_zero_iff_of_posDef hB.inv).not.mpr hu
      have hc_pos : 0 < c := lt_of_le_of_ne (Matrix.weightedNorm_nonneg B⁻¹ u) hc_ne.symm
      refine ⟨c⁻¹ • B⁻¹.toEuclideanLin u, ?_, ?_⟩
      · have hBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin u) = u := by
          rw [← Matrix.mul_toEuclideanLin_apply,
            Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)]
          simp [Matrix.toEuclideanLin]
        rw [Matrix.weightedNorm_smul, ← weightedNorm_inv_toEuclideanLin hB, hBinv,
          abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_ne]
      · rw [real_inner_smul_left, real_inner_comm,
          ← Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef]
        change c⁻¹ * c ^ 2 = c
        field_simp
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (Matrix.weightedNorm_nonneg B⁻¹ u)

end DualWeightedNormAndSqrt

/-! ### Closed Proper Convex Functions $\mathcal{F}_{0,\infty}$ and Shift Invariance -/

section ClosedProperConvex

/-- **Closedness of the real epigraph versus lower semicontinuity.** For any extended-real
functional `f : E → EReal` that never takes the value `⊥`, its real epigraph
`{p : E × ℝ | f p.1 ≤ p.2}` is closed in `E × ℝ` if and only if `f` is lower semicontinuous. -/
theorem isClosed_real_epigraph_iff_lowerSemicontinuous {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsClosed {p : E × ℝ | f p.1 ≤ p.2} ↔ LowerSemicontinuous f := by
  refine ⟨fun hclosed ↦ ?_, fun hlsc ↦
    hlsc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    rw [show f ⁻¹' Iic ⊥ = ∅ from eq_empty_of_forall_notMem fun x hx ↦ hbot x (le_bot_iff.mp hx)]
    exact isClosed_empty
  | coe r => exact hclosed.preimage (continuous_id.prodMk continuous_const)
  | top =>
    rw [show f ⁻¹' Iic ⊤ =
      univ from eq_univ_of_forall fun _ ↦ mem_preimage.mpr (mem_Iic.mpr le_top)]
    exact isClosed_univ

/-- Any global minimizer `xStar` of a proper extended-real functional `f` satisfies
`f xStar ≠ ⊤`. -/
theorem apply_ne_top_of_isMinOn {E : Type*} {f : E → EReal} (hf : TauCeti.IsProper f)
    {xStar : E} (hxStar : IsMinOn f univ xStar) :
    f xStar ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  exact ne_top_of_le_ne_top hx₀ (isMinOn_univ_iff.mp hxStar x₀)

/-- Any global minimizer `xStar` of a proper extended-real functional `f` has finite value
(`f xStar ≠ ⊥` and `f xStar ≠ ⊤`). -/
theorem apply_ne_bot_and_ne_top_of_isMinOn {E : Type*} {f : E → EReal} (hf : TauCeti.IsProper f)
    {xStar : E} (hxStar : IsMinOn f univ xStar) :
    f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ :=
  ⟨hf.ne_bot xStar, apply_ne_top_of_isMinOn hf hxStar⟩

/-- **Fermat's optimality rule** for proper extended-real functionals: if `xStar` minimizes `f`
globally on `E`, then `0 ∈ subdifferential B f xStar`. -/
theorem zero_mem_subdifferential_of_isMinOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : TauCeti.IsProper f) {xStar : E} (hxStar : IsMinOn f univ xStar) :
    (0 : F) ∈ TauCeti.subdifferential B f xStar :=
  (TauCeti.zero_mem_subdifferential_iff_isMinOn B hf xStar).mpr hxStar

/-- The shifted functional `x ↦ f (x + xStar) - (f xStar).toReal`, recentering a reference point
`xStar` at the origin with zero value when `f xStar` is finite. -/
def shiftAtMin {E : Type*} [AddGroup E] (f : E → EReal) (xStar : E) (x : E) : EReal :=
  f (x + xStar) - ((f xStar).toReal : EReal)

/-- Unfolded formula for `shiftAtMin`. -/
theorem shiftAtMin_def {E : Type*} [AddGroup E] (f : E → EReal) (xStar x : E) :
    shiftAtMin f xStar x = f (x + xStar) - ((f xStar).toReal : EReal) := by rfl

@[simp, grind =]
theorem shiftAtMin_zero_of_ne {E : Type*} [AddGroup E] {f : E → EReal} {xStar : E}
    (hbot : f xStar ≠ ⊥) (htop : f xStar ≠ ⊤) :
    shiftAtMin f xStar 0 = 0 := by
  set r := (f xStar).toReal
  have hfx : f xStar = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [shiftAtMin_def, zero_add, show ((f xStar).toReal : EReal) = (r : EReal) from rfl, hfx,
    ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- Shifting by `xStar` and subtracting `(f xStar).toReal` preserves `IsClosedProperConvex` on any
topological additive group over `ℝ`. -/
theorem isClosedProperConvex_shiftAtMin {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {f : E → EReal} (hf : IsClosedProperConvex f)
    (xStar : E) :
    IsClosedProperConvex (shiftAtMin f xStar) := by
  set r := (f xStar).toReal
  have hbot : ∀ x, shiftAtMin f xStar x ≠ ⊥ := fun x ↦ by
    rw [shiftAtMin_def]
    induction hfx : f (x + xStar) with
    | bot => exact absurd hfx (hf.ne_bot (x + xStar))
    | coe s => simp [← EReal.coe_sub]
    | top => simp
  have hprop : TauCeti.IsProper (shiftAtMin f xStar) := by
    obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
    refine TauCeti.isProper_iff.mpr ⟨hbot, y₀ - xStar, ?_⟩
    rw [shiftAtMin_def, sub_add_cancel, sub_eq_add_neg]
    exact EReal.add_ne_top hy₀ (by simp)
  have hepi : {p : E × ℝ | shiftAtMin f xStar p.1 ≤ p.2} =
      (fun p : E × ℝ ↦ (p.1 + xStar, p.2 + r)) ⁻¹' {q : E × ℝ | f q.1 ≤ q.2} := by
    ext ⟨x, t⟩
    simp only [mem_ofPred_eq, mem_preimage, shiftAtMin_def]
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
      EReal.coe_add]
  have hconv : Convex ℝ {p : E × ℝ | shiftAtMin f xStar p.1 ≤ p.2} := by
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    rw [hepi, mem_preimage] at h₁ h₂ ⊢
    have hx : a • x₁ + b • x₂ + xStar = a • (x₁ + xStar) + b • (x₂ + xStar) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    have ht : a * t₁ + b * t₂ + r = a * (t₁ + r) + b * (t₂ + r) := by linear_combination -r * hab
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← hx, ← ht] using
      hf.convex_epigraph h₁ h₂ ha hb hab
  have hlsc : LowerSemicontinuous (shiftAtMin f xStar) := by
    rw [← isClosed_real_epigraph_iff_lowerSemicontinuous hbot, hepi]
    exact ((isClosed_real_epigraph_iff_lowerSemicontinuous hf.ne_bot).mpr
      hf.lowerSemicontinuous).preimage
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
  exact isClosedProperConvex_iff.mpr ⟨hprop, hconv, hlsc⟩

/-- If `xStar` globally minimizes `f`, then `0` globally minimizes `shiftAtMin f xStar`. -/
theorem isMinOn_shiftAtMin_zero {E : Type*} [AddGroup E] {f : E → EReal} {xStar : E}
    (hxStar : IsMinOn f univ xStar) :
    IsMinOn (shiftAtMin f xStar) univ 0 := by
  rw [isMinOn_univ_iff] at hxStar ⊢
  intro x
  rw [shiftAtMin_def, shiftAtMin_def, zero_add]
  exact EReal.sub_le_sub (hxStar (x + xStar)) le_rfl

/-- Subdifferentials of `shiftAtMin f xStar` at `x` coincide with subdifferentials of `f` at
`x + xStar`. -/
theorem mem_subdifferential_shiftAtMin_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (xStar x : E)
    (g : F) :
    g ∈ TauCeti.subdifferential B (shiftAtMin f xStar) x ↔
      g ∈ TauCeti.subdifferential B f (x + xStar) := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  have hsub_bot : shiftAtMin f xStar x ≠ ⊥ ↔ f (x + xStar) ≠ ⊥ := by
    rw [shiftAtMin_def]
    induction f (x + xStar) with
    | bot => simp
    | coe s => simp [← EReal.coe_sub]
    | top => simp
  have hsub_top : shiftAtMin f xStar x ≠ ⊤ ↔ f (x + xStar) ≠ ⊤ := by
    rw [shiftAtMin_def]
    induction f (x + xStar) with
    | bot => simp
    | coe s => simp [← EReal.coe_sub]
    | top => simp
  rw [hsub_bot, hsub_top]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ ?_
  have hfx : f (x + xStar) = (((f (x + xStar)).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  have hineq (z : E) :
      shiftAtMin f xStar x + (B (z - x) g : EReal) ≤ shiftAtMin f xStar z ↔
        f (x + xStar) + (B ((z + xStar) - (x + xStar)) g : EReal) ≤ f (z + xStar) := by
    rw [add_sub_add_right_eq_sub, shiftAtMin_def, shiftAtMin_def, hfx]
    induction f (z + xStar) with
    | bot =>
      rw [EReal.bot_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
      exact ⟨fun h ↦ absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _),
        fun h ↦ absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)⟩
    | coe t =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    | top => simp
  exact ⟨fun h w ↦ by simpa only [sub_add_cancel] using (hineq (w - xStar)).mp (h (w - xStar)),
    fun h z ↦ (hineq z).mpr (h (z + xStar))⟩

/-- Set equality between the subdifferentials of `shiftAtMin f xStar` at `x` and of `f` at
`x + xStar`. -/
theorem subdifferential_shiftAtMin {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (xStar x : E) :
    TauCeti.subdifferential B (shiftAtMin f xStar) x =
      TauCeti.subdifferential B f (x + xStar) :=
  Set.ext (mem_subdifferential_shiftAtMin_iff B f xStar x)

end ClosedProperConvex

/-! ### Step-Scaled $B$-Weighted Proximal Mapping and Proximal Point Algorithm -/

section ProximalPointAlgorithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The step-scaled $B$-weighted proximal objective
`y ↦ α * f y + (1 / 2) * Matrix.weightedNorm B (y - x) ^ 2` anchored at `x` with step size
`α : ℝ`. -/
def scaledWeightedProxObj (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x y : EuclideanSpace ℝ ι) : EReal :=
  (α : EReal) * f y + (((1 / 2 : ℝ) * Matrix.weightedNorm B (y - x) ^ 2 : ℝ) : EReal)

/-- Unfolded formula for `scaledWeightedProxObj`. -/
theorem scaledWeightedProxObj_def (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x y : EuclideanSpace ℝ ι) :
    scaledWeightedProxObj B f α x y =
      (α : EReal) * f y + (((1 / 2 : ℝ) * Matrix.weightedNorm B (y - x) ^ 2 : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem scaledWeightedProxObj_self (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProxObj B f α x x = (α : EReal) * f x := by
  simp [scaledWeightedProxObj_def]

/-- The set of global minimizers of `scaledWeightedProxObj B f α x`. -/
def scaledWeightedProxSet (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {y | ∀ z, scaledWeightedProxObj B f α x y ≤ scaledWeightedProxObj B f α x z}

/-- Unfolded formula for `scaledWeightedProxSet`. -/
theorem scaledWeightedProxSet_def (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProxSet B f α x =
      {y | ∀ z, scaledWeightedProxObj B f α x y ≤ scaledWeightedProxObj B f α x z} := by rfl

@[simp, grind =]
theorem mem_scaledWeightedProxSet_iff {B : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → EReal}
    {α : ℝ} {x y : EuclideanSpace ℝ ι} :
    y ∈ scaledWeightedProxSet B f α x ↔
      ∀ z, scaledWeightedProxObj B f α x y ≤ scaledWeightedProxObj B f α x z := by
  rw [scaledWeightedProxSet_def]; rfl

/-- The step-scaled $B$-weighted proximal operator $\mathrm{prox}_{\alpha f}(x)$, realized via
`TauCeti.variableMetricProx (α⁻¹ • B) f x`. -/
def scaledWeightedProx (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  TauCeti.variableMetricProx (α⁻¹ • B) f x

/-- Unfolded formula for `scaledWeightedProx`. -/
theorem scaledWeightedProx_def (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (α : ℝ) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProx B f α x = TauCeti.variableMetricProx (α⁻¹ • B) f x := by rfl

/-- For `0 < α`, `scaledWeightedProxObj B f α x y` equals `(α : EReal)` times
`TauCeti.variableMetricProxObj (α⁻¹ • B) f x y`. -/
theorem scaledWeightedProxObj_eq_coe_mul_variableMetricProxObj (B : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) {α : ℝ} (hα : 0 < α) (x y : EuclideanSpace ℝ ι) :
    scaledWeightedProxObj B f α x y =
      (α : EReal) * TauCeti.variableMetricProxObj (α⁻¹ • B) f x y := by
  rw [scaledWeightedProxObj_def, TauCeti.variableMetricProxObj_def,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hα.le) (EReal.coe_ne_top α),
    ← EReal.coe_mul, weightedNorm_smul_matrix_sq_of_nonneg B (inv_nonneg.mpr hα.le)]
  congr 2
  have hne : α ≠ 0 := hα.ne'
  field_simp

/-- For `0 < α`, the minimizer set `scaledWeightedProxSet B f α x` coincides with
`TauCeti.variableMetricProxSet (α⁻¹ • B) f x`. -/
theorem scaledWeightedProxSet_eq_variableMetricProxSet (B : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProxSet B f α x = TauCeti.variableMetricProxSet (α⁻¹ • B) f x := by
  ext y
  rw [mem_scaledWeightedProxSet_iff, TauCeti.mem_variableMetricProxSet_iff]
  refine forall_congr' fun z ↦ ?_
  rw [scaledWeightedProxObj_eq_coe_mul_variableMetricProxObj B f hα x y,
    scaledWeightedProxObj_eq_coe_mul_variableMetricProxObj B f hα x z,
    EReal.coe_mul_le_coe_mul_iff hα]

/-- **Existence and uniqueness of the step-scaled $B$-weighted proximal minimizer.** For
`B.PosDef`, `IsClosedProperConvex f`, and `0 < α`, every `x` admits a unique minimizer
`y ∈ scaledWeightedProxSet B f α x`. -/
theorem existsUnique_mem_scaledWeightedProxSet {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ ι) :
    ∃! y : EuclideanSpace ℝ ι, y ∈ scaledWeightedProxSet B f α x := by
  rw [scaledWeightedProxSet_eq_variableMetricProxSet B f hα x]
  exact TauCeti.existsUnique_mem_variableMetricProxSet (hB.smul (inv_pos.mpr hα))
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous x

/-- Under `B.PosDef`, `IsClosedProperConvex f`, and `0 < α`, `scaledWeightedProx B f α x` lies in
`scaledWeightedProxSet B f α x`. -/
theorem scaledWeightedProx_mem_scaledWeightedProxSet {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ ι) :
    scaledWeightedProx B f α x ∈ scaledWeightedProxSet B f α x := by
  rw [scaledWeightedProx_def, scaledWeightedProxSet_eq_variableMetricProxSet B f hα x]
  exact TauCeti.variableMetricProx_mem_variableMetricProxSet (hB.smul (inv_pos.mpr hα))
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous x

/-- Under `B.PosDef`, `IsClosedProperConvex f`, and `0 < α`, `y = scaledWeightedProx B f α x` if
and only if `y ∈ scaledWeightedProxSet B f α x`. -/
theorem eq_scaledWeightedProx_iff_mem_scaledWeightedProxSet {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f) {α : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ ι} :
    y = scaledWeightedProx B f α x ↔ y ∈ scaledWeightedProxSet B f α x :=
  ⟨fun hy ↦ hy ▸ scaledWeightedProx_mem_scaledWeightedProxSet hB hf hα x, fun hy ↦
    (existsUnique_mem_scaledWeightedProxSet hB hf hα x).unique hy
      (scaledWeightedProx_mem_scaledWeightedProxSet hB hf hα x)⟩

/-- **Fermat subgradient characterization of `scaledWeightedProxSet`.** For `B.PosDef`, proper `f`
with convex real epigraph, and `0 < α`, `y ∈ scaledWeightedProxSet B f α x` if and only if
`α⁻¹ • B.toEuclideanLin (x - y) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y`. -/
theorem mem_scaledWeightedProxSet_iff_mem_subdifferential {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ p.2}) {α : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ ι} :
    y ∈ scaledWeightedProxSet B f α x ↔
      α⁻¹ • B.toEuclideanLin (x - y) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y := by
  rw [scaledWeightedProxSet_eq_variableMetricProxSet B f hα x,
    TauCeti.mem_variableMetricProxSet_iff_mem_subdifferential (hB.smul (inv_pos.mpr hα)) hf hconv,
    map_smul, LinearMap.smul_apply]

/-- Subdifferential characterization of `scaledWeightedProx`: for `B.PosDef`,
`IsClosedProperConvex f`, and `0 < α`, `y = scaledWeightedProx B f α x` if and only if
`α⁻¹ • B.toEuclideanLin (x - y) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y`. -/
theorem eq_scaledWeightedProx_iff_mem_subdifferential {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f) {α : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ ι} :
    y = scaledWeightedProx B f α x ↔
      α⁻¹ • B.toEuclideanLin (x - y) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y := by
  rw [eq_scaledWeightedProx_iff_mem_scaledWeightedProxSet hB hf hα,
    mem_scaledWeightedProxSet_iff_mem_subdifferential hB hf.isProper hf.convex_epigraph hα]

/-- Fermat's rule at the proximal point `scaledWeightedProx B f α x`:
`α⁻¹ • B.toEuclideanLin (x - scaledWeightedProx B f α x)` belongs to the subdifferential of `f` at
`scaledWeightedProx B f α x`. -/
theorem smul_sub_scaledWeightedProx_mem_subdifferential {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ ι) :
    α⁻¹ • B.toEuclideanLin (x - scaledWeightedProx B f α x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (scaledWeightedProx B f α x) :=
  (eq_scaledWeightedProx_iff_mem_subdifferential hB hf hα).mp rfl

/-- Under `B.PosDef`, `IsClosedProperConvex f`, and `0 < α`, `f` is never `⊤` at
`scaledWeightedProx B f α x`. -/
theorem apply_scaledWeightedProx_ne_top {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ ι) :
    f (scaledWeightedProx B f α x) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (smul_sub_scaledWeightedProx_mem_subdifferential hB hf hα x)

/-- For any proper functional `f`, `f` is never `⊥` at `scaledWeightedProx B f α x`. -/
theorem apply_scaledWeightedProx_ne_bot (B : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.IsProper f) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    f (scaledWeightedProx B f α x) ≠ ⊥ :=
  hf.ne_bot _

/-- Under the identity metric `B = 1` and `0 < α`, `scaledWeightedProx 1 f α x` coincides with
`TauCeti.proximalMap f α.toNNReal x` for proper `f` with convex real epigraph. -/
theorem scaledWeightedProx_one_eq_proximalMap {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ p.2})
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProx (1 : Matrix ι ι ℝ) f α x = TauCeti.proximalMap f α.toNNReal x := by
  have hτ : (0 : ℝ≥0) < α.toNNReal := Real.toNNReal_pos.mpr hα
  have hset : TauCeti.variableMetricProxSet (α⁻¹ • (1 : Matrix ι ι ℝ)) f x =
      TauCeti.moreauYosidaResolvent f α.toNNReal x := by
    ext y
    rw [TauCeti.mem_variableMetricProxSet_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    have hpen (w : EuclideanSpace ℝ ι) :
        ((edist x w ^ 2 / (2 * α.toNNReal) : ENNReal) : EReal) =
          (((1 / 2 : ℝ) * Matrix.weightedNorm (α⁻¹ • (1 : Matrix ι ι ℝ)) (w - x) ^ 2 : ℝ) :
            EReal) := by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev,
        weightedNorm_smul_matrix_sq_of_nonneg 1 (inv_nonneg.mpr hα.le),
        Matrix.weightedNorm_one, Real.coe_toNNReal α hα.le]
      congr 1
      field_simp
    simp only [TauCeti.variableMetricProxObj_def, hpen]
  rw [scaledWeightedProx_def]
  by_cases hne : (TauCeti.moreauYosidaResolvent f α.toNNReal x).Nonempty
  · have hsub := TauCeti.subsingleton_moreauYosidaResolvent hf hconv hτ x
    have hmem₁ : TauCeti.variableMetricProx (α⁻¹ • (1 : Matrix ι ι ℝ)) f x ∈
        TauCeti.moreauYosidaResolvent f α.toNNReal x := by
      rw [← hset]
      exact TauCeti.variableMetricProx_mem_of_nonempty (by rwa [hset])
    exact hsub hmem₁ (TauCeti.proximalMap_mem_of_nonempty hne)
  · have hne' : ¬ (TauCeti.variableMetricProxSet (α⁻¹ • (1 : Matrix ι ι ℝ)) f x).Nonempty := by
      rwa [hset]
    rw [TauCeti.variableMetricProx_def, TauCeti.proximalMap_def]
    simp only [hne', hne, ↓reduceDIte]

/-- Under the identity metric `B = 1` and `0 < α`, `scaledWeightedProx 1 f α x` coincides with
`Optimization.ProxMoreau.proxOp α f x` for proper `f` with convex real epigraph. -/
theorem scaledWeightedProx_one_eq_proxOp {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ p.2})
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProx (1 : Matrix ι ι ℝ) f α x = proxOp α f x := by
  rw [proxOp_def, scaledWeightedProx_one_eq_proximalMap hf hconv hα x]

/-- Translation covariance of `scaledWeightedProxSet` under `shiftAtMin f xStar`. -/
theorem mem_scaledWeightedProxSet_shiftAtMin_iff (B : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) (xStar : EuclideanSpace ℝ ι) {α : ℝ} (hα : 0 < α)
    (x y : EuclideanSpace ℝ ι) :
    y ∈ scaledWeightedProxSet B (shiftAtMin f xStar) α (x - xStar) ↔
      y + xStar ∈ scaledWeightedProxSet B f α x := by
  set r := (f xStar).toReal
  rw [mem_scaledWeightedProxSet_iff, mem_scaledWeightedProxSet_iff]
  have hobj (w : EuclideanSpace ℝ ι) :
      scaledWeightedProxObj B (shiftAtMin f xStar) α (x - xStar) w =
        scaledWeightedProxObj B f α x (w + xStar) - ((α * r : ℝ) : EReal) := by
    rw [scaledWeightedProxObj_def, scaledWeightedProxObj_def, shiftAtMin_def,
      show ((f xStar).toReal : EReal) = (r : EReal) from rfl,
      show w - (x - xStar) = (w + xStar) - x by abel,
      EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hα.le) (EReal.coe_ne_top α),
      ← EReal.coe_mul, EReal.sub_coe_add_eq_add_sub]
  have hineq (z : EuclideanSpace ℝ ι) :
      scaledWeightedProxObj B (shiftAtMin f xStar) α (x - xStar) y ≤
          scaledWeightedProxObj B (shiftAtMin f xStar) α (x - xStar) z ↔
        scaledWeightedProxObj B f α x (y + xStar) ≤
          scaledWeightedProxObj B f α x (z + xStar) := by
    rw [hobj y, hobj z]
    exact ⟨fun h ↦ by
        rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
          EReal.sub_add_cancel] at h
        exact h,
      fun h ↦ EReal.sub_le_sub h le_rfl⟩
  exact ⟨fun h w ↦ by simpa only [sub_add_cancel] using (hineq (w - xStar)).mp (h (w - xStar)),
    fun h z ↦ (hineq z).mpr (h (z + xStar))⟩

/-- Translation covariance of `scaledWeightedProx` under `shiftAtMin f xStar`. -/
theorem scaledWeightedProx_shiftAtMin {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    (xStar : EuclideanSpace ℝ ι) {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    scaledWeightedProx B (shiftAtMin f xStar) α (x - xStar) =
      scaledWeightedProx B f α x - xStar := by
  symm
  rw [eq_scaledWeightedProx_iff_mem_scaledWeightedProxSet hB
      (isClosedProperConvex_shiftAtMin hf xStar) hα,
    mem_scaledWeightedProxSet_shiftAtMin_iff B f xStar hα, sub_add_cancel]
  exact scaledWeightedProx_mem_scaledWeightedProxSet hB hf hα x

/-- Iterative proximal point algorithm (PPA) sequence starting at `x₀` with step-size sequence
`α : ℕ → ℝ`: `x 0 = x₀` and `x (i + 1) = scaledWeightedProx B f (α (i + 1)) (x i)`. -/
def ppaIter (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | i + 1 => scaledWeightedProx B f (α (i + 1)) (ppaIter B f α x₀ i)

/-- Stepwise match formula for `ppaIter`. -/
theorem ppaIter_def (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    ppaIter B f α x₀ i =
      match i with
      | 0 => x₀
      | j + 1 => scaledWeightedProx B f (α (j + 1)) (ppaIter B f α x₀ j) := by
  cases i <;> rfl

@[simp, grind =]
theorem ppaIter_zero (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ppaIter B f α x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ppaIter_succ (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    ppaIter B f α x₀ (i + 1) = scaledWeightedProx B f (α (i + 1)) (ppaIter B f α x₀ i) := by rfl

/-- Predicate stating that `x : ℕ → EuclideanSpace ℝ ι` is a PPA trajectory for `f` with metric `B`
and step sizes `α`: for every `i ≥ 1`, `x i ∈ scaledWeightedProxSet B f (α i) (x (i - 1))`. -/
def IsPPASeq (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (α : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ i, 1 ≤ i → x i ∈ scaledWeightedProxSet B f (α i) (x (i - 1))

/-- Unfolded definition of `IsPPASeq`. -/
theorem isPPASeq_def (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (α : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) :
    IsPPASeq B f α x = (∀ i, 1 ≤ i → x i ∈ scaledWeightedProxSet B f (α i) (x (i - 1))) := by rfl

@[simp, grind =]
theorem isPPASeq_iff {B : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → EReal} {α : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} :
    IsPPASeq B f α x ↔ ∀ i, 1 ≤ i → x i ∈ scaledWeightedProxSet B f (α i) (x (i - 1)) := by
  rw [isPPASeq_def]

/-- Under `B.PosDef`, `IsClosedProperConvex f`, and positive step sizes `α i > 0` for `i ≥ 1`,
`ppaIter B f α x₀` satisfies `IsPPASeq B f α`. -/
theorem isPPASeq_ppaIter {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) (x₀ : EuclideanSpace ℝ ι) :
    IsPPASeq B f α (ppaIter B f α x₀) := by
  rw [isPPASeq_iff]
  intro i hi
  cases i with
  | zero => omega
  | succ j =>
    simp only [ppaIter_succ, Nat.add_sub_cancel]
    exact scaledWeightedProx_mem_scaledWeightedProxSet hB hf (hα (j + 1) hi) (ppaIter B f α x₀ j)

/-- Uniqueness of the PPA trajectory: any sequence `x` satisfying `IsPPASeq B f α x` equals
`ppaIter B f α (x 0)`. -/
theorem eq_ppaIter_of_isPPASeq {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) (i : ℕ) :
    x i = ppaIter B f α (x 0) i := by
  induction i with
  | zero => rfl
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    rw [ppaIter_succ, ← ih, eq_scaledWeightedProx_iff_mem_scaledWeightedProxSet hB hf
      (hα (j + 1) hj1)]
    exact hx (j + 1) hj1

/-- Translation invariance of `IsPPASeq` under `shiftAtMin f xStar`. -/
theorem isPPASeq_shiftAtMin_iff (B : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (xStar : EuclideanSpace ℝ ι) {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    (x : ℕ → EuclideanSpace ℝ ι) :
    IsPPASeq B (shiftAtMin f xStar) α (fun i ↦ x i - xStar) ↔ IsPPASeq B f α x := by
  rw [isPPASeq_iff, isPPASeq_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  simpa only [sub_add_cancel] using
    mem_scaledWeightedProxSet_shiftAtMin_iff B f xStar (hα i hi) (x (i - 1)) (x i - xStar)

/-- Fermat subgradient inclusion along a PPA trajectory: for every `i ≥ 1`,
`(α i)⁻¹ • B.toEuclideanLin (x (i - 1) - x i)` belongs to `∂f(x i)`. -/
theorem ppa_subgradient_mem {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) {i : ℕ} (hi : 1 ≤ i) :
    (α i)⁻¹ • B.toEuclideanLin (x (i - 1) - x i) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (x i) :=
  (mem_scaledWeightedProxSet_iff_mem_subdifferential hB hf.isProper hf.convex_epigraph
    (hα i hi)).mp (hx i hi)

/-- At every positive step `i ≥ 1` of a PPA trajectory, `f (x i) ≠ ⊤`. -/
theorem apply_isPPASeq_ne_top {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) {i : ℕ} (hi : 1 ≤ i) :
    f (x i) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (ppa_subgradient_mem hB hf hα hx hi)

/-- At every positive step `i ≥ 1` of a PPA trajectory, `f (x i) ≠ ⊥`. -/
theorem apply_isPPASeq_ne_bot {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) {i : ℕ} (hi : 1 ≤ i) :
    f (x i) ≠ ⊥ :=
  TauCeti.ne_bot_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (ppa_subgradient_mem hB hf hα hx hi)

end ProximalPointAlgorithm

end Papers.arxiv_2301_03175

end

end
