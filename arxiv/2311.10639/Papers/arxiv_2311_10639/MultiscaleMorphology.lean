module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Hauch, Claudia Redenbach,
   "Mathematical morphology on directional data", arXiv:2311.10639 (v1),
   https://arxiv.org/abs/2311.10639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2311_10639.DirectionalDepth
public import Papers.arxiv_2311_10639.GreyScaleMorphology

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Directional Multi-Scale Structuring Functions, Great-Circle Rotations, and Semigroup Laws

Formalization of Section 4.1 and the Appendix of Konstantin Hauch and Claudia Redenbach,
*Mathematical morphology on directional data*, `arXiv:2311.10639v1`, under standard Lean axioms.
Multi-scale directional morphological operators (Section 4.2) and the Section 5.2 small-scale
integer-grid identity live in `Papers.arxiv_2311_10639.MultiscaleOperators`.

## Main declarations

* **Great-circle plane rotations $R_{\mu, x}(\alpha) \in \mathrm{SO}(d)$**: `greatCircleRot`,
  1-parameter group laws (`greatCircleRot_zero`, `greatCircleRot_add`, `greatCircleRot_neg`),
  exact alignment `soSphereAct (greatCircleRot hd μ x (sphericalDist 1 μ x)) x = μ`, and for
  $d = 3$ invariance of the rotation axis $x \times \mu$ and great circle $\mathcal{GC}_{\mu, x}$,
  plus colatitude transport in spherical coordinates.
* **Rotation angle $\alpha_t(i)$, directional structuring function $b_t(i) \in \mathrm{SO}(d)$,
  infimal convolution, and semigroup theorems**: `multiscaleAngle`, `dirStructuringFun`,
  `realInfConv`, `dirStructuringDotAdd`, the Appendix quadratic infimal convolution minimizer
  `j* = (s / (t + s)) • i`, the restricted Appendix semigroup law, and the unrestricted monoid
  semigroup law (`realInfConv_multiscaleAngle`, `dirStructuringDotAdd_eq`) for all $t, s \ge 0$.
* **Truncated rotation operations $x - b_t(i)$ and $x + b_t(i)$, Remark 1, and Properties 1--3**:
  `alphaMinus`, `alphaPlus`, `dirRotMinus`, `dirRotPlus`, 3D spherical-coordinate specializations
  `sphericalRotMinus` and `sphericalRotPlus`, geodesic distance monotonicity, pole fixation at
  $\mu$ and $-\mu$, Remark 1 sharpness witnesses (untruncated overflow and truncated semigroup
  failure), ordering relation (`angularProjDepth_dirRotPlus_le_le_dirRotMinus`), and Properties 1--3
  of $b_t$.

## Source correspondence

* Section 4.1 (`templateArxiv.tex`, lines 678--920, Figure 2, Remark 1): `greatCircleRot`,
  `multiscaleAngle`, `dirStructuringFun`, `realInfConv`, `dirStructuringDotAdd`,
  `alphaMinus`, `alphaPlus`, `dirRotMinus`, `dirRotPlus`, `sphericalRotMinus`,
  `sphericalRotPlus`, `angularProjDepth_dirRotPlus_le_le_dirRotMinus`, `dirRot_zero`.
* Appendix (`templateArxiv.tex`, lines 1482--1518): `realInfConv_quadratic_eq`,
  `realInfConv_multiscaleAngle_of_lt_pi`, `realInfConv_multiscaleAngle`, `dirStructuringDotAdd_eq`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2311_10639

/-! ### 1. Great-Circle Plane Rotation $R_{\mu, x}(\alpha) \in \mathrm{SO}(d)$ -/

/-- Deterministic unit-orthogonal fallback vector to `x` in dimension `d ≥ 2` when `x = ±μ`. -/
@[expose] noncomputable def fallbackPerpSeed {d : ℕ} (hd : 2 ≤ d) (x : UnitSphere d) :
    EuclideanSpace ℝ (Fin d) :=
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨1, by omega⟩
  let w0 : EuclideanSpace ℝ (Fin d) := e0 - ⟪(x : EuclideanSpace ℝ (Fin d)), e0⟫ • (x : _)
  let w1 : EuclideanSpace ℝ (Fin d) := e1 - ⟪(x : EuclideanSpace ℝ (Fin d)), e1⟫ • (x : _)
  @ite _ (w0 ≠ 0) (Classical.propDecidable _) w0 w1

private theorem fallbackPerpSeed_spec {d : ℕ} (hd : 2 ≤ d) (x : UnitSphere d) :
    fallbackPerpSeed hd x ≠ 0 ∧
      ⟪(x : EuclideanSpace ℝ (Fin d)), fallbackPerpSeed hd x⟫ = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : E := EuclideanSpace.basisFun (Fin d) ℝ i0
  let e1 : E := EuclideanSpace.basisFun (Fin d) ℝ i1
  let w0 : E := e0 - ⟪(x : E), e0⟫ • (x : E)
  let w1 : E := e1 - ⟪(x : E), e1⟫ • (x : E)
  have hx_norm : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hx_sq : ⟪(x : E), (x : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
  have hw0_perp : ⟪(x : E), w0⟫ = 0 := by
    simp only [w0, inner_sub_right, real_inner_smul_right, hx_sq, mul_one, sub_self]
  have hw1_perp : ⟪(x : E), w1⟫ = 0 := by
    simp only [w1, inner_sub_right, real_inner_smul_right, hx_sq, mul_one, sub_self]
  dsimp only [fallbackPerpSeed]
  by_cases hw0 : w0 ≠ 0
  · rw [ite_eq_left hw0]; exact ⟨hw0, hw0_perp⟩
  · rw [ite_eq_right hw0]
    refine ⟨?_, hw1_perp⟩
    intro hw1
    have hw0' : w0 = 0 := not_not.mp hw0
    have he0 : e0 = ⟪(x : E), e0⟫ • (x : E) := sub_eq_zero.mp hw0'
    have he1 : e1 = ⟪(x : E), e1⟫ • (x : E) := sub_eq_zero.mp hw1
    have h01 : ⟪e0, e1⟫ = 0 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 hi01
    have h00 : ⟪e0, e0⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i0, one_pow]
    have h11 : ⟪e1, e1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i1, one_pow]
    have hmul : ⟪(x : E), e0⟫ * ⟪(x : E), e1⟫ = 0 := by
      have h' : ⟪⟪(x : E), e0⟫ • (x : E), ⟪(x : E), e1⟫ • (x : E)⟫ = 0 := by
        rw [← he0, ← he1, h01]
      rwa [real_inner_smul_left, real_inner_smul_right, hx_sq, mul_one] at h'
    have hsq0 : ⟪(x : E), e0⟫ ^ 2 = 1 := by
      have h' : ⟪⟪(x : E), e0⟫ • (x : E), ⟪(x : E), e0⟫ • (x : E)⟫ = 1 := by rw [← he0, h00]
      rw [real_inner_smul_left, real_inner_smul_right, hx_sq, mul_one, ← sq] at h'
      exact h'
    have hsq1 : ⟪(x : E), e1⟫ ^ 2 = 1 := by
      have h' : ⟪⟪(x : E), e1⟫ • (x : E), ⟪(x : E), e1⟫ • (x : E)⟫ = 1 := by rw [← he1, h11]
      rw [real_inner_smul_left, real_inner_smul_right, hx_sq, mul_one, ← sq] at h'
      exact h'
    rcases mul_eq_zero.mp hmul with h | h <;>
      [rw [h, zero_pow two_ne_zero] at hsq0; rw [h, zero_pow two_ne_zero] at hsq1] <;>
      norm_num at *

/-- Orthonormal second basis vector in the great-circle plane through `x` and `μ` (extended
deterministically at `x = ±μ`). -/
@[expose] noncomputable def greatCircleAxis2 {d : ℕ} (hd : 2 ≤ d)
    (μ x : UnitSphere d) : EuclideanSpace ℝ (Fin d) :=
  let E := EuclideanSpace ℝ (Fin d)
  let w : E := (μ : E) - ⟪(x : E), (μ : E)⟫ • (x : E)
  let seed : E := @ite _ (w ≠ 0) (Classical.propDecidable _) w (fallbackPerpSeed hd x)
  ‖seed‖⁻¹ • seed

/-- `greatCircleAxis2 hd μ x` is a unit vector orthogonal to `x`. -/
theorem greatCircleAxis2_orthonormal {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) :
    ‖greatCircleAxis2 hd μ x‖ = 1 ∧
      ⟪(x : EuclideanSpace ℝ (Fin d)), greatCircleAxis2 hd μ x⟫ = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let w : E := (μ : E) - ⟪(x : E), (μ : E)⟫ • (x : E)
  let seed : E := @ite _ (w ≠ 0) (Classical.propDecidable _) w (fallbackPerpSeed hd x)
  have hx_norm : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hx_sq : ⟪(x : E), (x : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
  have hw_perp : ⟪(x : E), w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, hx_sq, mul_one, sub_self]
  obtain ⟨hfb_ne, hfb_perp⟩ := fallbackPerpSeed_spec hd x
  have hseed_ne : seed ≠ 0 := by
    dsimp only [seed]; split_ifs with hw
    · exact hw
    · exact hfb_ne
  have hseed_perp : ⟪(x : E), seed⟫ = 0 := by
    dsimp only [seed]; split_ifs
    · exact hw_perp
    · exact hfb_perp
  dsimp only [greatCircleAxis2]
  refine ⟨?_, ?_⟩
  · change ‖‖seed‖⁻¹ • seed‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hseed_ne)]
  · change ⟪(x : E), ‖seed‖⁻¹ • seed⟫ = 0
    rw [real_inner_smul_right, hseed_perp, mul_zero]

/-- Away from the poles `x = μ` and `x = -μ`, `greatCircleAxis2 hd μ x` equals the normalized
Gram--Schmidt projection of `μ` orthogonal to `x`. -/
theorem greatCircleAxis2_eq_of_ne {d : ℕ} (hd : 2 ≤ d) {μ x : UnitSphere d}
    (hne : x ≠ μ) (hneg : x ≠ -μ) :
    let E := EuclideanSpace ℝ (Fin d)
    let w : E := (μ : E) - ⟪(x : E), (μ : E)⟫ • (x : E)
    greatCircleAxis2 hd μ x = ‖w‖⁻¹ • w := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let w : E := (μ : E) - ⟪(x : E), (μ : E)⟫ • (x : E)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hμ : (μ : E) = ⟪(x : E), (μ : E)⟫ • (x : E) := sub_eq_zero.mp hw0
    have hμ_sq : ⟪(μ : E), (μ : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow]
    have hx_sq : ⟪(x : E), (x : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
    have hsq : ⟪(x : E), (μ : E)⟫ ^ 2 = 1 := by
      have h' : ⟪⟪(x : E), (μ : E)⟫ • (x : E), ⟪(x : E), (μ : E)⟫ • (x : E)⟫ = 1 := by
        rw [← hμ, hμ_sq]
      rwa [real_inner_smul_left, real_inner_smul_right, hx_sq, mul_one, ← sq] at h'
    rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · exact hne ((inner_unitSphere_eq_one_iff x μ).mp h1)
    · exact hneg ((inner_unitSphere_eq_neg_one_iff x μ).mp hneg1)
  dsimp only [greatCircleAxis2]
  rw [ite_eq_left hw_ne]

/-- Planar rotation linear map in the oriented orthonormal 2-plane spanned by `(e₁, e₂)`. -/
@[expose] noncomputable def planeRotLin {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := v + (Real.cos α - 1) • (⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂) +
    Real.sin α • (⟪e₁, v⟫ • e₂ - ⟪e₂, v⟫ • e₁)
  map_add' u v := by
    simp only [inner_add_right, add_smul, smul_add, smul_sub]
    abel
  map_smul' c v := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_add, smul_sub, smul_smul]
    module

/-- Pointwise evaluation of `planeRotLin e₁ e₂ α` on a vector `v`. -/
theorem planeRotLin_apply {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    planeRotLin e₁ e₂ α v =
      v + (Real.cos α - 1) • (⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂) +
        Real.sin α • (⟪e₁, v⟫ • e₂ - ⟪e₂, v⟫ • e₁) := rfl

private theorem planeRotLin_zero {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) :
    planeRotLin e₁ e₂ 0 = LinearMap.id := by
  ext v; simp [planeRotLin]

private theorem planeRotLin_comp {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α β : ℝ) :
    (planeRotLin e₁ e₂ α).comp (planeRotLin e₁ e₂ β) = planeRotLin e₁ e₂ (α + β) := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
  ext v
  simp only [LinearMap.coe_comp, Function.comp_apply, planeRotLin, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hi1 : ⟪e₁, v + (Real.cos β - 1) • (⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂) +
      Real.sin β • (⟪e₁, v⟫ • e₂ - ⟪e₂, v⟫ • e₁)⟫ =
      Real.cos β * ⟪e₁, v⟫ - Real.sin β * ⟪e₂, v⟫ := by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h11, he₁₂,
      mul_one, mul_zero]
    ring
  have hi2 : ⟪e₂, v + (Real.cos β - 1) • (⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂) +
      Real.sin β • (⟪e₁, v⟫ • e₂ - ⟪e₂, v⟫ • e₁)⟫ =
      Real.sin β * ⟪e₁, v⟫ + Real.cos β * ⟪e₂, v⟫ := by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h21, h22,
      mul_one, mul_zero]
    ring
  rw [hi1, hi2, Real.cos_add, Real.sin_add]
  have hcoe : ∀ x y : EuclideanSpace ℝ (Fin d), x = y → x.ofLp = y.ofLp := fun _ _ h ↦ by rw [h]
  apply congrFun; apply congrArg WithLp.ofLp
  module

private theorem inner_planeRotLin {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪planeRotLin e₁ e₂ α u, planeRotLin e₁ e₂ α v⟫ = ⟪u, v⟫ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
  simp only [planeRotLin, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h11, h22,
    he₁₂, h21]
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  rw [real_inner_comm u e₁, real_inner_comm v e₁, real_inner_comm u e₂, real_inner_comm v e₂]
  linear_combination (⟪u, e₁⟫ * ⟪v, e₁⟫ + ⟪u, e₂⟫ * ⟪v, e₂⟫) * hsc

/-- Matrix of `planeRotLin e₁ e₂ α` with respect to the standard Euclidean basis. -/
@[expose] noncomputable def planeRotMat {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (planeRotLin e₁ e₂ α)

/-- Definitional unfolding of `planeRotMat`. -/
theorem planeRotMat_def {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    planeRotMat e₁ e₂ α = Matrix.toEuclideanLin.symm (planeRotLin e₁ e₂ α) := rfl

/-- Action of `planeRotMat e₁ e₂ α` by matrix-vector multiplication on a vector `v`. -/
theorem planeRotMat_mulVec {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (planeRotMat e₁ e₂ α *ᵥ v.ofLp) = planeRotLin e₁ e₂ α v := by
  change Matrix.toEuclideanLin (planeRotMat e₁ e₂ α) v = planeRotLin e₁ e₂ α v
  simp [planeRotMat]

private theorem planeRotMat_mem_orthogonalGroup {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α : ℝ) :
    planeRotMat e₁ e₂ α ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  let _ : StarRing ℝ := starRingOfComm
  change (planeRotMat e₁ e₂ α)ᵀ * planeRotMat e₁ e₂ α = 1
  ext i j
  let ei := EuclideanSpace.basisFun (Fin d) ℝ i
  let ej := EuclideanSpace.basisFun (Fin d) ℝ j
  have hmul : ∀ (m : Fin d) (k : Fin d),
      (planeRotMat e₁ e₂ α *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ m).ofLp) k =
        planeRotMat e₁ e₂ α k m := fun m k ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hsingle : (EuclideanSpace.basisFun (Fin d) ℝ m).ofLp = Pi.single m (1 : ℝ) := by
      rw [EuclideanSpace.basisFun_apply]; rfl
    rw [hsingle, Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hdot : ((planeRotMat e₁ e₂ α)ᵀ * planeRotMat e₁ e₂ α) i j =
      ⟪WithLp.toLp 2 (planeRotMat e₁ e₂ α *ᵥ ei.ofLp),
        WithLp.toLp 2 (planeRotMat e₁ e₂ α *ᵥ ej.ofLp)⟫ := by
    rw [Matrix.mul_apply', PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (planeRotMat e₁ e₂ α)ᵀ i k * planeRotMat e₁ e₂ α k j =
      (planeRotMat e₁ e₂ α *ᵥ ej.ofLp) k * (planeRotMat e₁ e₂ α *ᵥ ei.ofLp) k
    rw [hmul i k, hmul j k, Matrix.transpose_apply, mul_comm]
  rw [hdot, planeRotMat_mulVec, planeRotMat_mulVec, inner_planeRotLin he₁ he₂ he₁₂]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, one_pow]
  · rw [Matrix.one_apply_ne hij]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 hij

private theorem planeRotMat_mul {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α β : ℝ) :
    planeRotMat e₁ e₂ α * planeRotMat e₁ e₂ β = planeRotMat e₁ e₂ (α + β) := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (planeRotMat e₁ e₂ α * planeRotMat e₁ e₂ β) =
    Matrix.toLpLin 2 2 (planeRotMat e₁ e₂ (α + β))
  rw [Matrix.toLpLin_mul_same]
  have hL : ∀ γ, Matrix.toLpLin 2 2 (planeRotMat e₁ e₂ γ) = planeRotLin e₁ e₂ γ := fun γ ↦ by
    change Matrix.toEuclideanLin (planeRotMat e₁ e₂ γ) = planeRotLin e₁ e₂ γ
    simp [planeRotMat]
  rw [hL, hL, hL]
  exact planeRotLin_comp he₁ he₂ he₁₂ α β

private theorem planeRotMat_mem_specialOrthogonalGroup {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α : ℝ) :
    planeRotMat e₁ e₂ α ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨planeRotMat_mem_orthogonalGroup he₁ he₂ he₁₂ α, ?_⟩
  have hsq : planeRotMat e₁ e₂ (α / 2) * planeRotMat e₁ e₂ (α / 2) = planeRotMat e₁ e₂ α := by
    rw [planeRotMat_mul he₁ he₂ he₁₂, add_halves]
  have hdet_sq : (planeRotMat e₁ e₂ α).det = ((planeRotMat e₁ e₂ (α / 2)).det) ^ 2 := by
    rw [← hsq, Matrix.det_mul, sq]
  let _ : StarRing ℝ := starRingOfComm
  have hunit := Matrix.det_of_mem_unitary (planeRotMat_mem_orthogonalGroup he₁ he₂ he₁₂ (α / 2))
  have horth_det : ((planeRotMat e₁ e₂ (α / 2)).det) ^ 2 = 1 := by
    simpa [Unitary.mem_iff, star_trivial, sq] using hunit.1
  rw [hdet_sq, horth_det]

/-- Great-circle plane rotation $R_{\mu, x}(\alpha) \in \mathrm{SO}(d)$ for `2 ≤ d` and
`μ, x : UnitSphere d`, rotating in the oriented orthonormal 2-plane spanned by `x` and the unit
orthogonalized direction toward `μ` (extending deterministically when `x = ±μ`). -/
@[expose] noncomputable def greatCircleRot {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (α : ℝ) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  let e₁ : EuclideanSpace ℝ (Fin d) := (x : EuclideanSpace ℝ (Fin d))
  let e₂ : EuclideanSpace ℝ (Fin d) := greatCircleAxis2 hd μ x
  ⟨planeRotMat e₁ e₂ α,
    by exact (planeRotMat_mem_specialOrthogonalGroup (norm_eq_of_mem_sphere x)
      (greatCircleAxis2_orthonormal hd μ x).1
      (greatCircleAxis2_orthonormal hd μ x).2 α)⟩

/-- Definitional unfolding of `greatCircleRot`. -/
theorem greatCircleRot_def {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (α : ℝ) :
    (greatCircleRot hd μ x α : Matrix (Fin d) (Fin d) ℝ) =
      planeRotMat (x : EuclideanSpace ℝ (Fin d)) (greatCircleAxis2 hd μ x) α := by rfl

/-- At angle `0`, `greatCircleRot hd μ x 0` is the identity rotation `1`. -/
@[simp] theorem greatCircleRot_zero {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) :
    greatCircleRot hd μ x 0 = 1 := by
  apply Subtype.ext
  apply Matrix.toEuclideanLin.injective
  have h0 : Matrix.toEuclideanLin (greatCircleRot hd μ x 0 : Matrix (Fin d) (Fin d) ℝ) =
      planeRotLin (x : EuclideanSpace ℝ (Fin d)) (greatCircleAxis2 hd μ x) 0 := by
    simp [greatCircleRot_def, planeRotMat]
  rw [h0, planeRotLin_zero]
  change LinearMap.id = Matrix.toLpLin 2 2 1
  rw [Matrix.toLpLin_one]

/-- One-parameter group composition law for `greatCircleRot hd μ x`. -/
theorem greatCircleRot_add {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (α β : ℝ) :
    greatCircleRot hd μ x (α + β) = greatCircleRot hd μ x α * greatCircleRot hd μ x β := by
  apply Subtype.ext
  exact (planeRotMat_mul (norm_eq_of_mem_sphere x) (greatCircleAxis2_orthonormal hd μ x).1
    (greatCircleAxis2_orthonormal hd μ x).2 α β).symm

/-- Inverse law for `greatCircleRot hd μ x`. -/
theorem greatCircleRot_neg {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (α : ℝ) :
    greatCircleRot hd μ x (-α) = (greatCircleRot hd μ x α)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← greatCircleRot_add, neg_add_cancel, greatCircleRot_zero]

/-- Action of `greatCircleRot hd μ x α` on `x` inside `EuclideanSpace ℝ (Fin d)`. -/
theorem soAct_greatCircleRot_self {d : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (α : ℝ) :
    soAct (greatCircleRot hd μ x α) x =
      Real.cos α • (x : EuclideanSpace ℝ (Fin d)) +
        Real.sin α • greatCircleAxis2 hd μ x := by
  rw [soAct_def, greatCircleRot_def, planeRotMat_mulVec]
  let e₂ := greatCircleAxis2 hd μ x
  have h11 : ⟪(x : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have h21 : ⟪e₂, (x : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
    rw [real_inner_comm]; exact (greatCircleAxis2_orthonormal hd μ x).2
  change (x : EuclideanSpace ℝ (Fin d)) +
      (Real.cos α - 1) • (⟪(x : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫ •
        (x : EuclideanSpace ℝ (Fin d)) + ⟪e₂, (x : EuclideanSpace ℝ (Fin d))⟫ • e₂) +
      Real.sin α • (⟪(x : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫ • e₂ -
        ⟪e₂, (x : EuclideanSpace ℝ (Fin d))⟫ • (x : EuclideanSpace ℝ (Fin d))) =
    Real.cos α • (x : EuclideanSpace ℝ (Fin d)) + Real.sin α • e₂
  rw [h11, h21, one_smul, one_smul, zero_smul, zero_smul, add_zero, sub_zero]
  module

/-- Exact inner product of `soSphereAct (greatCircleRot hd μ x α) x` with `μ`. -/
theorem inner_soSphereAct_greatCircleRot_self {d : ℕ} (hd : 2 ≤ d)
    (μ x : UnitSphere d) (α : ℝ) :
    ⟪(soSphereAct (greatCircleRot hd μ x α) x : EuclideanSpace ℝ (Fin d)),
        (μ : EuclideanSpace ℝ (Fin d))⟫ =
      Real.cos (Metric.sphericalDist 1 μ x - α) := by
  let E := EuclideanSpace ℝ (Fin d)
  set θ := Metric.sphericalDist 1 μ x
  have hcosθ : Real.cos θ = ⟪(x : E), (μ : E)⟫ := by
    rw [show θ = Real.arccos ⟪(μ : E), (x : E)⟫ from sphericalDist_unitSphere_eq_arccos_inner μ x,
      real_inner_comm (μ : E) (x : E)]
    exact Real.cos_arccos (inner_unitSphere_mem_Icc μ x).1 (inner_unitSphere_mem_Icc μ x).2
  have hsinθ : Real.sin θ = √(1 - ⟪(x : E), (μ : E)⟫ ^ 2) := by
    rw [show θ = Real.arccos ⟪(μ : E), (x : E)⟫ from sphericalDist_unitSphere_eq_arccos_inner μ x,
      real_inner_comm (μ : E) (x : E), Real.sin_arccos]
  rw [coe_soSphereAct, soAct_greatCircleRot_self, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, Real.cos_sub]
  rcases eq_or_ne x μ with rfl | hne
  · have hθ0 : θ = 0 := sphericalDist_self zero_le_one x
    have hxμ : ⟪(x : E), (x : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
    have h2 : ⟪greatCircleAxis2 hd x x, (x : E)⟫ = 0 := by
      rw [real_inner_comm]; exact (greatCircleAxis2_orthonormal hd x x).2
    rw [hθ0, Real.cos_zero, Real.sin_zero, hxμ, h2]
    ring
  · rcases eq_or_ne x (-μ) with rfl | hneg
    · have hθpi : θ = Real.pi := by
        rw [show θ = Real.arccos ⟪(μ : E), ((-μ : UnitSphere d) : E)⟫ from
            sphericalDist_unitSphere_eq_arccos_inner μ (-μ),
          coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere μ, one_pow, Real.arccos_neg_one]
      have hxμ : ⟪((-μ : UnitSphere d) : E), (μ : E)⟫ = -1 := by
        rw [coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere μ, one_pow]
      have h2 : ⟪greatCircleAxis2 hd μ (-μ), (μ : E)⟫ = 0 := by
        have hperp := (greatCircleAxis2_orthonormal hd μ (-μ)).2
        rw [coe_neg_sphere, inner_neg_left, neg_eq_zero, real_inner_comm] at hperp
        exact hperp
      rw [hθpi, Real.cos_pi, Real.sin_pi, hxμ, h2]
      ring
    · rw [greatCircleAxis2_eq_of_ne hd hne hneg]
      let w : E := (μ : E) - ⟪(x : E), (μ : E)⟫ • (x : E)
      have hx_sq : ⟪(x : E), (x : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
      have hμ_sq : ⟪(μ : E), (μ : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow]
      have hw_sq : ‖w‖ ^ 2 = 1 - ⟪(x : E), (μ : E)⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hx_sq, hμ_sq, real_inner_comm (μ : E) (x : E)]
        ring
      have hw_norm : ‖w‖ = Real.sin θ := by
        rw [hsinθ, ← Real.sqrt_sq (norm_nonneg w), hw_sq]
      have hw_dot : ⟪w, (μ : E)⟫ = ‖w‖ ^ 2 := by
        rw [hw_sq]
        simp only [w, inner_sub_left, real_inner_smul_left, hμ_sq]
        ring
      have hax : ⟪‖w‖⁻¹ • w, (μ : E)⟫ = Real.sin θ := by
        rw [real_inner_smul_left, hw_dot, hw_norm]
        have hsin_pos : 0 < Real.sin θ := by
          rw [show θ = Real.arccos ⟪(μ : E), (x : E)⟫ from
            sphericalDist_unitSphere_eq_arccos_inner μ x]
          exact sin_arccos_inner_pos_of_ne_of_ne_neg hne.symm (fun h ↦ hneg (by rw [h, neg_neg]))
        field_simp [hsin_pos.ne']
      have hw_eq : (μ : E) - Real.cos θ • (x : E) = w := by simp [w, hcosθ]
      have hsub_ax : ⟪‖(μ : E) - Real.cos θ • (x : E)‖⁻¹ •
          ((μ : E) - Real.cos θ • (x : E)), (μ : E)⟫ = Real.sin θ := by
        rw [hw_eq]; exact hax
      rw [← hcosθ, hsub_ax]; ring

/-- Exact specification of `R_{μ, x}(θ)`: rotating `x` by the geodesic angle `θ = d(μ, x)`
around the great circle produces `μ`. -/
theorem soSphereAct_greatCircleRot_sphericalDist {d : ℕ} (hd : 2 ≤ d)
    (μ x : UnitSphere d) :
    soSphereAct (greatCircleRot hd μ x (Metric.sphericalDist 1 μ x)) x = μ := by
  rw [← inner_unitSphere_eq_one_iff]
  have h := inner_soSphereAct_greatCircleRot_self hd μ x (Metric.sphericalDist 1 μ x)
  rwa [sub_self, Real.cos_zero] at h

/-- When `x ≠ μ` and `x ≠ -μ` in `UnitSphere 3`, `greatCircleRot` fixes the rotation axis
`cross3 x μ`. -/
theorem soAct_greatCircleRot_cross3 {μ x : UnitSphere 3} (hne : x ≠ μ) (hneg : x ≠ -μ)
    (α : ℝ) :
    soAct (greatCircleRot (by decide) μ x α)
        (cross3 (x : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))) =
      cross3 (x : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let ax : E := cross3 (x : E) (μ : E)
  let e₂ : E := greatCircleAxis2 (by decide) μ x
  rw [soAct_def, greatCircleRot_def, planeRotMat_mulVec]
  have hax_x : ⟪(x : E), ax⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3_left _ _
  have hax_e₂ : ⟪e₂, ax⟫ = 0 := by
    have he2 : e₂ = greatCircleAxis2 (by decide) μ x := rfl
    rw [he2, greatCircleAxis2_eq_of_ne (by decide) hne hneg, real_inner_smul_left]
    have hμ_ax : ⟪(μ : E), ax⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3_right _ _
    simp only [inner_sub_left, real_inner_smul_left]
    rw [hμ_ax, hax_x]; simp
  change ax + (Real.cos α - 1) • (⟪(x : E), ax⟫ • (x : E) + ⟪e₂, ax⟫ • e₂) +
      Real.sin α • (⟪(x : E), ax⟫ • e₂ - ⟪e₂, ax⟫ • (x : E)) = ax
  rw [hax_x, hax_e₂, zero_smul, zero_smul, add_zero, sub_zero, smul_zero, smul_zero, add_zero,
    add_zero]

/-- In dimension 3, `greatCircleRot` preserves `greatCircle3D μ x` whenever `x ≠ μ` and `x ≠ -μ`. -/
theorem mem_greatCircle3D_soSphereAct_greatCircleRot {μ x y : UnitSphere 3}
    (hne : x ≠ μ) (hneg : x ≠ -μ) (hy : y ∈ greatCircle3D μ x) (α : ℝ) :
    soSphereAct (greatCircleRot (by decide) μ x α) y ∈ greatCircle3D μ x := by
  let R := greatCircleRot (by decide) μ x α
  let ax := cross3 (x : EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3))
  rw [greatCircle3D_def, Set.mem_ofPred_eq, coe_soSphereAct]
  change ⟪ax, soAct R (y : EuclideanSpace ℝ (Fin 3))⟫ = 0
  have hfix := soAct_greatCircleRot_cross3 hne hneg α
  change soAct R ax = ax at hfix
  rw [← hfix, inner_soAct]
  exact hy

/-- In 3D spherical coordinates, for `θ ∈ (0, π)`,
`greatCircleRot northPole3 (sphericalCoord φ θ) α` shifts the colatitude by `-α` while keeping the
longitude `φ` fixed. -/
theorem soSphereAct_greatCircleRot_sphericalCoord {φ θ α : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    soSphereAct (greatCircleRot (by decide) northPole3 (sphericalCoord φ θ) α)
        (sphericalCoord φ θ) =
      sphericalCoord φ (θ - α) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let x : UnitSphere 3 := sphericalCoord φ θ
  have hx_ne : x ≠ northPole3 := by
    intro h
    have hc := congrArg colatitude h
    rw [colatitude_sphericalCoord φ hθ, northPole3_def,
      colatitude_sphericalCoord_of_mem_Icc 0 ⟨le_rfl, Real.pi_pos.le⟩] at hc
    exact hθ.1.ne' hc
  have hx_neg : x ≠ -northPole3 := by
    intro h
    have hc := congrArg (fun z : UnitSphere 3 ↦ (z : E).ofLp 2) h
    have h1 : (x : E).ofLp 2 = Real.cos θ := rfl
    have h2 : ((-northPole3 : UnitSphere 3) : E).ofLp 2 = -1 := by
      rw [coe_neg_sphere]; simp [coe_northPole3]
    rw [h1, h2, ← Real.cos_pi] at hc
    have hinj := Real.strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hc
    exact hθ.2.ne hinj
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let w : E := (northPole3 : E) - ⟪(x : E), (northPole3 : E)⟫ • (x : E)
  have hinner : ⟪(x : E), (northPole3 : E)⟫ = Real.cos θ := by rw [inner_northPole3]; rfl
  have hw_coords : w = WithLp.toLp 2
      ![-(Real.cos θ * Real.sin θ * Real.cos φ), -(Real.cos θ * Real.sin θ * Real.sin φ),
        Real.sin θ ^ 2] := by
    apply PiLp.ext; intro i
    have hw_i : w.ofLp i = (northPole3 : E).ofLp i - ⟪(x : E), (northPole3 : E)⟫ * (x : E).ofLp i :=
      rfl
    rw [hw_i, hinner]
    fin_cases i
    · change (northPole3 : E).ofLp 0 - Real.cos θ * (x : E).ofLp 0 =
        -(Real.cos θ * Real.sin θ * Real.cos φ)
      have h0 : (northPole3 : E).ofLp 0 = 0 := by simp [coe_northPole3]
      have hx0 : (x : E).ofLp 0 = Real.sin θ * Real.cos φ := rfl
      rw [h0, hx0]; ring
    · change (northPole3 : E).ofLp 1 - Real.cos θ * (x : E).ofLp 1 =
        -(Real.cos θ * Real.sin θ * Real.sin φ)
      have h1 : (northPole3 : E).ofLp 1 = 0 := by simp [coe_northPole3]
      have hx1 : (x : E).ofLp 1 = Real.sin θ * Real.sin φ := rfl
      rw [h1, hx1]; ring
    · change (northPole3 : E).ofLp 2 - Real.cos θ * (x : E).ofLp 2 = Real.sin θ ^ 2
      have h2 : (northPole3 : E).ofLp 2 = 1 := by simp [coe_northPole3]
      have hx2 : (x : E).ofLp 2 = Real.cos θ := rfl
      rw [h2, hx2, ← Real.sin_sq_add_cos_sq θ]; ring
  have hw_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw_coords, PiLp.inner_apply, Fin.sum_univ_three]
    have hsc_φ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have hsc_θ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    simp only [RCLike.inner_apply, conj_trivial]
    change -(Real.cos θ * Real.sin θ * Real.cos φ) * -(Real.cos θ * Real.sin θ * Real.cos φ) +
      -(Real.cos θ * Real.sin θ * Real.sin φ) * -(Real.cos θ * Real.sin θ * Real.sin φ) +
      Real.sin θ ^ 2 * Real.sin θ ^ 2 = Real.sin θ ^ 2
    linear_combination
      Real.cos θ ^ 2 * Real.sin θ ^ 2 * hsc_φ + Real.sin θ ^ 2 * hsc_θ
  have hw_norm : ‖w‖ = Real.sin θ :=
    (sq_eq_sq₀ (norm_nonneg w) hsin_pos.le).mp hw_sq
  have he₂ : greatCircleAxis2 (by decide) northPole3 x =
      WithLp.toLp 2 ![-(Real.cos θ * Real.cos φ), -(Real.cos θ * Real.sin φ), Real.sin θ] := by
    rw [greatCircleAxis2_eq_of_ne (by decide) hx_ne hx_neg]
    change ‖w‖⁻¹ • w = _
    rw [hw_norm, hw_coords]
    apply PiLp.ext; intro i; fin_cases i
    · change (Real.sin θ)⁻¹ * -(Real.cos θ * Real.sin θ * Real.cos φ) =
        -(Real.cos θ * Real.cos φ)
      field_simp [hsin_pos.ne']
    · change (Real.sin θ)⁻¹ * -(Real.cos θ * Real.sin θ * Real.sin φ) =
        -(Real.cos θ * Real.sin φ)
      field_simp [hsin_pos.ne']
    · change (Real.sin θ)⁻¹ * Real.sin θ ^ 2 = Real.sin θ
      field_simp [hsin_pos.ne']
  apply Subtype.ext
  rw [coe_soSphereAct, soAct_greatCircleRot_self, he₂, coe_sphericalCoord]
  apply PiLp.ext; intro i; fin_cases i
  · change Real.cos α * (Real.sin θ * Real.cos φ) + Real.sin α * (-(Real.cos θ * Real.cos φ)) =
      Real.sin (θ - α) * Real.cos φ
    rw [Real.sin_sub]; ring
  · change Real.cos α * (Real.sin θ * Real.sin φ) + Real.sin α * (-(Real.cos θ * Real.sin φ)) =
      Real.sin (θ - α) * Real.sin φ
    rw [Real.sin_sub]; ring
  · change Real.cos α * Real.cos θ + Real.sin α * Real.sin θ = Real.cos (θ - α)
    rw [Real.cos_sub]; ring

/-! ### 2. Rotation Angle $\alpha_t(i)$, Structuring Function $b_t(i)$, and Semigroup Law -/

/-- Scale-dependent rotation angle $\alpha_t(i) = \min(\|i\|_2^2 / t, \pi)$ for $t > 0$, extended
cleanly to $t \le 0$ (`0` at `i = 0`, `π` for `i ≠ 0`). -/
@[expose] noncomputable def multiscaleAngle {q : ℕ} (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  @ite _ (0 < t) (Classical.propDecidable _) (min (‖i‖ ^ 2 / t) Real.pi)
    (@ite _ (i = 0) (Classical.propDecidable _) 0 Real.pi)

/-- Definitional unfolding of `multiscaleAngle`. -/
theorem multiscaleAngle_def {q : ℕ} (t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleAngle t i =
      @ite _ (0 < t) (Classical.propDecidable _) (min (‖i‖ ^ 2 / t) Real.pi)
        (@ite _ (i = 0) (Classical.propDecidable _) 0 Real.pi) := rfl

/-- Unfolding lemma for `multiscaleAngle` when `0 < t`, matching $\min(\|i\|_2^2 / t, \pi)$. -/
theorem multiscaleAngle_of_pos {q : ℕ} {t : ℝ} (ht : 0 < t) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleAngle t i = min (‖i‖ ^ 2 / t) Real.pi := by
  classical simp [multiscaleAngle, ht]

/-- Unfolding lemma for `multiscaleAngle` when `t ≤ 0`. -/
theorem multiscaleAngle_of_nonpos {q : ℕ} {t : ℝ} (ht : t ≤ 0) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleAngle t i = if i = 0 then 0 else Real.pi := by
  classical simp [multiscaleAngle, ht.not_gt]

/-- At the origin `0 ∈ ℝ^q`, `multiscaleAngle t 0 = 0` for all `t : ℝ`. -/
@[simp] theorem multiscaleAngle_zero_right {q : ℕ} (t : ℝ) :
    multiscaleAngle t (0 : EuclideanSpace ℝ (Fin q)) = 0 := by
  classical
  by_cases ht : 0 < t
  · rw [multiscaleAngle_of_pos ht, norm_zero, zero_pow two_ne_zero, zero_div]
    exact min_eq_left Real.pi_pos.le
  · rw [multiscaleAngle_of_nonpos (not_lt.mp ht)]; simp

/-- Non-negativity of `multiscaleAngle`. -/
theorem multiscaleAngle_nonneg {q : ℕ} (t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    0 ≤ multiscaleAngle t i := by
  by_cases ht : 0 < t
  · rw [multiscaleAngle_of_pos ht]
    exact le_min (div_nonneg (sq_nonneg _) ht.le) Real.pi_pos.le
  · rw [multiscaleAngle_of_nonpos (not_lt.mp ht)]
    split_ifs <;> [exact le_rfl; exact Real.pi_pos.le]

/-- Upper bound `multiscaleAngle t i ≤ π`. -/
theorem multiscaleAngle_le_pi {q : ℕ} (t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleAngle t i ≤ Real.pi := by
  by_cases ht : 0 < t
  · rw [multiscaleAngle_of_pos ht]; exact min_le_right _ _
  · rw [multiscaleAngle_of_nonpos (not_lt.mp ht)]
    split_ifs <;> [exact Real.pi_pos.le; exact le_rfl]

/-- `multiscaleAngle t i` always lies in `[0, π]`. -/
theorem multiscaleAngle_mem_Icc {q : ℕ} (t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleAngle t i ∈ Icc 0 Real.pi :=
  ⟨multiscaleAngle_nonneg t i, multiscaleAngle_le_pi t i⟩

/-- Symmetry `α_t(-i) = α_t(i)` of `multiscaleAngle t`. -/
theorem isSymmetricFun_multiscaleAngle {q : ℕ} (t : ℝ) :
    IsSymmetricFun (multiscaleAngle (q := q) t) := by
  rw [isSymmetricFun_iff]; intro i
  by_cases ht : 0 < t
  · simp [multiscaleAngle_of_pos ht]
  · simp [multiscaleAngle_of_nonpos (not_lt.mp ht)]

/-- Radial monotonicity of `multiscaleAngle`: `‖i‖ ≤ ‖j‖ → α_t(i) ≤ α_t(j)`. -/
theorem multiscaleAngle_mono_norm {q : ℕ} (t : ℝ) {i j : EuclideanSpace ℝ (Fin q)}
    (hij : ‖i‖ ≤ ‖j‖) : multiscaleAngle t i ≤ multiscaleAngle t j := by
  by_cases ht : 0 < t
  · rw [multiscaleAngle_of_pos ht, multiscaleAngle_of_pos ht]
    refine min_le_min (div_le_div_of_nonneg_right ?_ ht.le) le_rfl
    exact pow_le_pow_left₀ (norm_nonneg i) hij 2
  · rw [multiscaleAngle_of_nonpos (not_lt.mp ht), multiscaleAngle_of_nonpos (not_lt.mp ht)]
    by_cases hi : i = 0
    · rw [ite_eq_left hi]; split_ifs <;> [exact le_rfl; exact Real.pi_pos.le]
    · have hj : j ≠ 0 := fun h ↦ hi (norm_eq_zero.mp (le_antisymm (by simpa [h] using hij)
        (norm_nonneg i)))
      rw [ite_eq_right hi, ite_eq_right hj]

/-- Scale antitonicity of `multiscaleAngle`: for `0 ≤ s ≤ t`, `α_t(i) ≤ α_s(i)`. -/
theorem multiscaleAngle_anti_scale {q : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i : EuclideanSpace ℝ (Fin q)) : multiscaleAngle t i ≤ multiscaleAngle s i := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · by_cases hi : i = 0
    · subst hi; simp
    · rw [multiscaleAngle_of_nonpos le_rfl, ite_eq_right hi]
      exact multiscaleAngle_le_pi t i
  · have ht_pos : 0 < t := hs_pos.trans_le hst
    rw [multiscaleAngle_of_pos ht_pos, multiscaleAngle_of_pos hs_pos]
    exact min_le_min (div_le_div_of_nonneg_left (sq_nonneg _) hs_pos hst) le_rfl

/-- Directional structuring function $b_t(i) = R_{\mu, x}(\alpha_t(i)) \in \mathrm{SO}(d)$. -/
@[expose] noncomputable def dirStructuringFun {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  greatCircleRot hd μ x (multiscaleAngle t i)

/-- Definitional unfolding of `dirStructuringFun`. -/
theorem dirStructuringFun_def {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    dirStructuringFun hd μ x t i = greatCircleRot hd μ x (multiscaleAngle t i) := rfl

/-- Symmetry `b_t(-i) = b_t(i)` of `dirStructuringFun`. -/
theorem isSymmetricFun_dirStructuringFun {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ) :
    IsSymmetricFun (dirStructuringFun (q := q) hd μ x t) := by
  rw [isSymmetricFun_iff]; intro i
  simp [dirStructuringFun, isSymmetricFun_iff.mp (isSymmetricFun_multiscaleAngle (q := q) t) i]

/-- At the origin `0 ∈ ℝ^q`, `dirStructuringFun hd μ x t 0 = 1`. -/
@[simp] theorem dirStructuringFun_zero {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ) :
    dirStructuringFun hd μ x t (0 : EuclideanSpace ℝ (Fin q)) = 1 := by
  simp [dirStructuringFun]

/-- Real-valued infimal convolution $(f \Box g)(i) = \inf_{j \in \mathbb{R}^q} (f(i - j) + g(j))$.
-/
@[expose] noncomputable def realInfConv {q : ℕ} (f g : EuclideanSpace ℝ (Fin q) → ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  sInf (Set.range fun j ↦ f (i - j) + g j)

/-- Definitional unfolding lemma for `realInfConv`. -/
theorem realInfConv_def {q : ℕ} (f g : EuclideanSpace ℝ (Fin q) → ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    realInfConv f g i = sInf (Set.range fun j ↦ f (i - j) + g j) := by rfl

/-- Commutativity of `realInfConv`: `realInfConv f g = realInfConv g f`. -/
theorem realInfConv_comm {q : ℕ} (f g : EuclideanSpace ℝ (Fin q) → ℝ) :
    realInfConv f g = realInfConv g f := by
  ext i; simp only [realInfConv_def]; congr 1; ext y; constructor
  · rintro ⟨j, rfl⟩; exact ⟨i - j, by simp [add_comm]⟩
  · rintro ⟨j, rfl⟩; exact ⟨i - j, by simp [add_comm]⟩

/-- Structuring-function composition $(b_t \dot{+} b_s)(i) =
R_{\mu, x}((\alpha_t \Box \alpha_s)(i))$ in $\mathrm{SO}(d)$. -/
@[expose] noncomputable def dirStructuringDotAdd {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d)
    (t s : ℝ) (i : EuclideanSpace ℝ (Fin q)) : Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  greatCircleRot hd μ x (realInfConv (multiscaleAngle t) (multiscaleAngle s) i)

/-- Definitional unfolding of `dirStructuringDotAdd`. -/
theorem dirStructuringDotAdd_def {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t s : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    dirStructuringDotAdd hd μ x t s i =
      greatCircleRot hd μ x (realInfConv (multiscaleAngle t) (multiscaleAngle s) i) := rfl

/-- The quadratic infimal-convolution minimizer $j^* = \frac{s}{t + s} i$ lies on the line
segment $\overline{0 i}$ and satisfies $\|j^*\|_2 = \frac{s}{t + s}\|i\|_2$ and
$\|i - j^*\|_2 = \frac{t}{t + s}\|i\|_2$. -/
theorem appendix_minimizer_spec {q : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i : EuclideanSpace ℝ (Fin q)) :
    let jStar : EuclideanSpace ℝ (Fin q) := (s / (t + s)) • i
    jStar ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin q)) i ∧
      ‖jStar‖ = (s / (t + s)) * ‖i‖ ∧
      ‖i - jStar‖ = (t / (t + s)) * ‖i‖ := by
  have hts : 0 < t + s := add_pos ht hs
  let jStar : EuclideanSpace ℝ (Fin q) := (s / (t + s)) • i
  refine ⟨⟨t / (t + s), s / (t + s), div_nonneg ht.le hts.le, div_nonneg hs.le hts.le,
      by rw [← add_div, div_self hts.ne'], by simp⟩, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hts.le)]
  · have hij : i - jStar = (t / (t + s)) • i := by
      dsimp only [jStar]
      have hone : (1 : ℝ) • i - (s / (t + s)) • i = (1 - s / (t + s)) • i :=
        (sub_smul (1 : ℝ) (s / (t + s)) i).symm
      rw [one_smul] at hone
      rw [hone]
      congr 1; field_simp [hts.ne']; ring
    rw [hij, norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hts.le)]

private theorem quadratic_infConv_lower {q : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i j : EuclideanSpace ℝ (Fin q)) :
    ‖i‖ ^ 2 / (t + s) ≤ ‖i - j‖ ^ 2 / t + ‖j‖ ^ 2 / s := by
  have hts : 0 < t + s := add_pos ht hs
  have hn : ‖i‖ ≤ ‖i - j‖ + ‖j‖ := by simpa [sub_add_cancel] using norm_add_le (i - j) j
  have hsq : ‖i‖ ^ 2 ≤ (‖i - j‖ + ‖j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg i) hn 2
  have hcross : (s * ‖i - j‖ - t * ‖j‖) ^ 2 ≥ 0 := sq_nonneg _
  rw [div_le_iff₀ hts]
  have hmul : ‖i‖ ^ 2 ≤ (t + s) * (‖i - j‖ ^ 2 / t + ‖j‖ ^ 2 / s) := by
    have hrew : (t + s) * (‖i - j‖ ^ 2 / t + ‖j‖ ^ 2 / s) - (‖i - j‖ + ‖j‖) ^ 2 =
        (s * ‖i - j‖ - t * ‖j‖) ^ 2 / (t * s) := by
      field_simp [ht.ne', hs.ne']; ring
    have hnonneg : 0 ≤ (s * ‖i - j‖ - t * ‖j‖) ^ 2 / (t * s) :=
      div_nonneg hcross (mul_pos ht hs).le
    linarith
  linarith

/-- Exact quadratic infimal convolution:
`realInfConv (fun u ↦ ‖u‖^2 / t) (fun u ↦ ‖u‖^2 / s) i = ‖i‖^2 / (t + s)` for `0 < t, 0 < s`. -/
theorem realInfConv_quadratic_eq {q : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i : EuclideanSpace ℝ (Fin q)) :
    realInfConv (fun u ↦ ‖u‖ ^ 2 / t) (fun u ↦ ‖u‖ ^ 2 / s) i = ‖i‖ ^ 2 / (t + s) := by
  have hts : 0 < t + s := add_pos ht hs
  let jStar : EuclideanSpace ℝ (Fin q) := (s / (t + s)) • i
  obtain ⟨_, hj_norm, hij_norm⟩ := appendix_minimizer_spec ht hs i
  have hval : ‖i - jStar‖ ^ 2 / t + ‖jStar‖ ^ 2 / s = ‖i‖ ^ 2 / (t + s) := by
    rw [hij_norm, hj_norm]; field_simp [ht.ne', hs.ne', hts.ne']
  have hbdd : BddBelow (Set.range fun j ↦ ‖i - j‖ ^ 2 / t + ‖j‖ ^ 2 / s) :=
    ⟨‖i‖ ^ 2 / (t + s), by rintro _ ⟨j, rfl⟩; exact quadratic_infConv_lower ht hs i j⟩
  rw [realInfConv_def]
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · exact (csInf_le hbdd ⟨jStar, rfl⟩).trans_eq hval
  · rintro _ ⟨j, rfl⟩; exact quadratic_infConv_lower ht hs i j

/-- Unrestricted monoid semigroup law for `multiscaleAngle`: for all `0 ≤ t, 0 ≤ s` and every
`i : EuclideanSpace ℝ (Fin q)`, `realInfConv (multiscaleAngle t) (multiscaleAngle s) i =
multiscaleAngle (t + s) i`. -/
theorem realInfConv_multiscaleAngle {q : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (i : EuclideanSpace ℝ (Fin q)) :
    realInfConv (multiscaleAngle t) (multiscaleAngle s) i = multiscaleAngle (t + s) i := by
  have hbdd : BddBelow (Set.range fun j ↦ multiscaleAngle t (i - j) + multiscaleAngle s j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact add_nonneg (multiscaleAngle_nonneg t (i - j)) (multiscaleAngle_nonneg s j)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_add, realInfConv_def]
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
    · have h0 : multiscaleAngle 0 (i - i) + multiscaleAngle s i = multiscaleAngle s i := by
        rw [sub_self, multiscaleAngle_zero_right, zero_add]
      exact (csInf_le hbdd ⟨i, rfl⟩).trans_eq h0
    · rintro _ ⟨j, rfl⟩
      dsimp only
      by_cases hij : i - j = 0
      · have heq : j = i := (sub_eq_zero.mp hij).symm
        rw [hij, multiscaleAngle_zero_right, zero_add, heq]
      · rw [multiscaleAngle_of_nonpos le_rfl, ite_eq_right hij]
        exact (multiscaleAngle_le_pi s i).trans
          (le_add_of_nonneg_right (multiscaleAngle_nonneg s j))
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [add_zero, realInfConv_def]
      refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
      · have h0 : multiscaleAngle t (i - (0 : EuclideanSpace ℝ (Fin q))) +
            multiscaleAngle 0 (0 : EuclideanSpace ℝ (Fin q)) = multiscaleAngle t i := by
          rw [sub_zero, multiscaleAngle_zero_right, add_zero]
        exact (csInf_le hbdd
          ⟨(0 : EuclideanSpace ℝ (Fin q)), rfl⟩).trans_eq h0
      · rintro _ ⟨j, rfl⟩
        dsimp only
        by_cases hj : j = 0
        · rw [hj, sub_zero, multiscaleAngle_zero_right, add_zero]
        · rw [multiscaleAngle_of_nonpos le_rfl (t := 0) j, ite_eq_right hj]
          exact (multiscaleAngle_le_pi t i).trans
            (le_add_of_nonneg_left (multiscaleAngle_nonneg t _))
    · have hts : 0 < t + s := add_pos ht_pos hs_pos
      rw [realInfConv_def, multiscaleAngle_of_pos hts]
      refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
      · let jStar : EuclideanSpace ℝ (Fin q) := (s / (t + s)) • i
        obtain ⟨_, hj_norm, hij_norm⟩ := appendix_minimizer_spec ht_pos hs_pos i
        have hsum_quad : ‖i - jStar‖ ^ 2 / t + ‖jStar‖ ^ 2 / s = ‖i‖ ^ 2 / (t + s) := by
          rw [hij_norm, hj_norm]; field_simp [ht_pos.ne', hs_pos.ne', hts.ne']
        have hterm : multiscaleAngle t (i - jStar) + multiscaleAngle s jStar ≤
            ‖i‖ ^ 2 / (t + s) := by
          rw [multiscaleAngle_of_pos ht_pos, multiscaleAngle_of_pos hs_pos, ← hsum_quad]
          exact add_le_add (min_le_left _ _) (min_le_left _ _)
        have hterm_pi : multiscaleAngle t (i - (0 : EuclideanSpace ℝ (Fin q))) +
            multiscaleAngle s (0 : EuclideanSpace ℝ (Fin q)) ≤ Real.pi := by
          rw [sub_zero, multiscaleAngle_zero_right, add_zero]
          exact multiscaleAngle_le_pi t i
        exact le_min ((csInf_le hbdd ⟨jStar, rfl⟩).trans hterm)
          ((csInf_le hbdd ⟨(0 : EuclideanSpace ℝ (Fin q)), rfl⟩).trans hterm_pi)
      · rintro _ ⟨j, rfl⟩
        dsimp only
        rw [multiscaleAngle_of_pos ht_pos, multiscaleAngle_of_pos hs_pos]
        have h1 : ‖i‖ ^ 2 / (t + s) ≤ ‖i - j‖ ^ 2 / t + ‖j‖ ^ 2 / s :=
          quadratic_infConv_lower ht_pos hs_pos i j
        rcases min_cases (‖i - j‖ ^ 2 / t) Real.pi with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
          rcases min_cases (‖j‖ ^ 2 / s) Real.pi with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · rw [hm1, hm2]; exact (min_le_left _ _).trans h1
        · rw [hm1, hm2]
          exact (min_le_right _ _).trans
            (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) ht_pos.le))
        · rw [hm1, hm2]
          exact (min_le_right _ _).trans
            (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hs_pos.le))
        · rw [hm1, hm2]
          exact (min_le_right _ _).trans (le_add_of_nonneg_right Real.pi_pos.le)

/-- When `0 < t, 0 < s` and `‖i‖^2 / (t + s) ≤ π`, `(α_t □ α_s)(i)` agrees with the
untruncated quadratic infimal convolution. -/
theorem realInfConv_multiscaleAngle_eq_quadratic {q : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {i : EuclideanSpace ℝ (Fin q)} (hi : ‖i‖ ^ 2 / (t + s) ≤ Real.pi) :
    realInfConv (multiscaleAngle t) (multiscaleAngle s) i =
      realInfConv (fun u ↦ ‖u‖ ^ 2 / t) (fun u ↦ ‖u‖ ^ 2 / s) i := by
  rw [realInfConv_multiscaleAngle ht.le hs.le, realInfConv_quadratic_eq ht hs,
    multiscaleAngle_of_pos (add_pos ht hs), min_eq_left hi]

/-- When `0 < t, 0 < s` and either `‖i‖^2 / t < π` or `‖i‖^2 / s < π`, the bound
`‖i‖^2 / (t + s) ≤ π` holds, so both the semigroup identity and agreement with the untruncated
quadratic infimal convolution follow. -/
theorem realInfConv_multiscaleAngle_of_lt_pi {q : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {i : EuclideanSpace ℝ (Fin q)} (hi : ‖i‖ ^ 2 / t < Real.pi ∨ ‖i‖ ^ 2 / s < Real.pi) :
    realInfConv (multiscaleAngle t) (multiscaleAngle s) i = multiscaleAngle (t + s) i ∧
      realInfConv (multiscaleAngle t) (multiscaleAngle s) i =
        realInfConv (fun u ↦ ‖u‖ ^ 2 / t) (fun u ↦ ‖u‖ ^ 2 / s) i := by
  have hle : ‖i‖ ^ 2 / (t + s) ≤ Real.pi := by
    rcases hi with hit | his
    · exact (div_le_div_of_nonneg_left (sq_nonneg _) ht (by linarith)).trans hit.le
    · exact (div_le_div_of_nonneg_left (sq_nonneg _) hs (by linarith)).trans his.le
  exact ⟨realInfConv_multiscaleAngle ht.le hs.le i,
    realInfConv_multiscaleAngle_eq_quadratic ht hs hle⟩

/-- Full unrestricted semigroup law for the directional structuring function `b_t(i) ∈ SO(d)`:
for all `0 ≤ t, 0 ≤ s` and all `i : EuclideanSpace ℝ (Fin q)`,
`(b_t ∔ b_s)(i) = b_{t + s}(i)`. -/
theorem dirStructuringDotAdd_eq {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (i : EuclideanSpace ℝ (Fin q)) :
    dirStructuringDotAdd hd μ x t s i = dirStructuringFun hd μ x (t + s) i := by
  rw [dirStructuringDotAdd, dirStructuringFun, realInfConv_multiscaleAngle ht hs]

/-! ### 3. Truncated Rotation Operations $x - b_t(i)$, $x + b_t(i)$, Remark 1 & Properties 1--3 -/

/-- Truncated rotation angle toward `μ`: `α_- = min(α_t(i), d(μ, x))`. -/
@[expose] noncomputable def alphaMinus {d q : ℕ} (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  min (multiscaleAngle t i) (Metric.sphericalDist 1 μ x)

/-- Definitional unfolding of `alphaMinus`. -/
theorem alphaMinus_def {d q : ℕ} (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    alphaMinus μ x t i = min (multiscaleAngle t i) (Metric.sphericalDist 1 μ x) := by rfl

/-- Truncated rotation angle away from `μ`: `α_+ = min(α_t(i), π - d(μ, x))`. -/
@[expose] noncomputable def alphaPlus {d q : ℕ} (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  min (multiscaleAngle t i) (Real.pi - Metric.sphericalDist 1 μ x)

/-- Definitional unfolding of `alphaPlus`. -/
theorem alphaPlus_def {d q : ℕ} (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    alphaPlus μ x t i = min (multiscaleAngle t i) (Real.pi - Metric.sphericalDist 1 μ x) := by rfl

/-- `alphaMinus μ x t i` lies in `[0, d(μ, x)]`. -/
theorem alphaMinus_mem_Icc {d q : ℕ} (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    alphaMinus μ x t i ∈ Icc 0 (Metric.sphericalDist 1 μ x) :=
  ⟨le_min (multiscaleAngle_nonneg t i) (sphericalDist_nonneg zero_le_one μ x), min_le_right _ _⟩

/-- `alphaPlus μ x t i` lies in `[0, π - d(μ, x)]`. -/
theorem alphaPlus_mem_Icc {d q : ℕ} (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    alphaPlus μ x t i ∈ Icc 0 (Real.pi - Metric.sphericalDist 1 μ x) :=
  ⟨le_min (multiscaleAngle_nonneg t i)
      (sub_nonneg.mpr (by simpa using sphericalDist_le_mul_pi zero_le_one μ x)),
    min_le_right _ _⟩

/-- General-$d$ truncated rotation toward `μ`: `x - b_t(i) = R_{μ, x}(α_-) x`. -/
@[expose] noncomputable def dirRotMinus {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : UnitSphere d :=
  soSphereAct (greatCircleRot hd μ x (alphaMinus μ x t i)) x

/-- Definitional unfolding of `dirRotMinus`. -/
theorem dirRotMinus_def {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    dirRotMinus hd μ x t i = soSphereAct (greatCircleRot hd μ x (alphaMinus μ x t i)) x := rfl

/-- General-$d$ truncated rotation away from `μ`: `x + b_t(i) = R_{μ, x}(-α_+) x`. -/
@[expose] noncomputable def dirRotPlus {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : UnitSphere d :=
  soSphereAct (greatCircleRot hd μ x (-alphaPlus μ x t i)) x

/-- Definitional unfolding of `dirRotPlus`. -/
theorem dirRotPlus_def {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    dirRotPlus hd μ x t i = soSphereAct (greatCircleRot hd μ x (-alphaPlus μ x t i)) x := rfl

/-- Explicit 3D spherical-coordinate subtraction `x(φ, θ) - b_t(i) = x(φ, θ - α_-)`. -/
@[expose] noncomputable def sphericalRotMinus {q : ℕ} (φ θ t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : UnitSphere 3 :=
  sphericalCoord φ (θ - min (multiscaleAngle t i) θ)

/-- Definitional unfolding of `sphericalRotMinus`. -/
theorem sphericalRotMinus_def {q : ℕ} (φ θ t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    sphericalRotMinus φ θ t i = sphericalCoord φ (θ - min (multiscaleAngle t i) θ) := rfl

/-- Explicit 3D spherical-coordinate addition `x(φ, θ) + b_t(i) = x(φ, θ + α_+)`. -/
@[expose] noncomputable def sphericalRotPlus {q : ℕ} (φ θ t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : UnitSphere 3 :=
  sphericalCoord φ (θ + min (multiscaleAngle t i) (Real.pi - θ))

/-- Definitional unfolding of `sphericalRotPlus`. -/
theorem sphericalRotPlus_def {q : ℕ} (φ θ t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    sphericalRotPlus φ θ t i =
      sphericalCoord φ (θ + min (multiscaleAngle t i) (Real.pi - θ)) := rfl

/-- Exact geodesic distance of `dirRotMinus` from `μ`: `d(μ, x - b_t(i)) = d(μ, x) - α_-`. -/
theorem sphericalDist_dirRotMinus {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    Metric.sphericalDist 1 μ (dirRotMinus hd μ x t i) =
      Metric.sphericalDist 1 μ x - alphaMinus μ x t i := by
  have hmem := alphaMinus_mem_Icc μ x t i
  have hle : Metric.sphericalDist 1 μ x - alphaMinus μ x t i ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.mpr hmem.2,
      (sub_le_self _ hmem.1).trans (by simpa using sphericalDist_le_mul_pi zero_le_one μ x)⟩
  rw [sphericalDist_unitSphere_eq_arccos_inner, real_inner_comm]
  change Real.arccos ⟪(soSphereAct (greatCircleRot hd μ x (alphaMinus μ x t i)) x :
    EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫ = _
  rw [inner_soSphereAct_greatCircleRot_self, Real.arccos_cos hle.1 hle.2]

/-- Exact geodesic distance of `dirRotPlus` from `μ`: `d(μ, x + b_t(i)) = d(μ, x) + α_+`. -/
theorem sphericalDist_dirRotPlus {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    Metric.sphericalDist 1 μ (dirRotPlus hd μ x t i) =
      Metric.sphericalDist 1 μ x + alphaPlus μ x t i := by
  have hmem := alphaPlus_mem_Icc μ x t i
  have hle : Metric.sphericalDist 1 μ x + alphaPlus μ x t i ∈ Icc 0 Real.pi :=
    ⟨add_nonneg (sphericalDist_nonneg zero_le_one μ x) hmem.1, by linarith [hmem.2]⟩
  rw [sphericalDist_unitSphere_eq_arccos_inner, real_inner_comm]
  change Real.arccos ⟪(soSphereAct (greatCircleRot hd μ x (-alphaPlus μ x t i)) x :
    EuclideanSpace ℝ (Fin d)), (μ : EuclideanSpace ℝ (Fin d))⟫ = _
  rw [inner_soSphereAct_greatCircleRot_self, sub_neg_eq_add, Real.arccos_cos hle.1 hle.2]

/-- `dirRotMinus` reduces the geodesic distance to `μ`. -/
theorem sphericalDist_dirRotMinus_le {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    Metric.sphericalDist 1 μ (dirRotMinus hd μ x t i) ≤ Metric.sphericalDist 1 μ x := by
  rw [sphericalDist_dirRotMinus]; exact sub_le_self _ (alphaMinus_mem_Icc μ x t i).1

/-- `dirRotPlus` increases the geodesic distance to `μ`. -/
theorem le_sphericalDist_dirRotPlus {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    Metric.sphericalDist 1 μ x ≤ Metric.sphericalDist 1 μ (dirRotPlus hd μ x t i) := by
  rw [sphericalDist_dirRotPlus]; exact le_add_of_nonneg_right (alphaPlus_mem_Icc μ x t i).1

/-- For `θ ∈ (0, π)`, `dirRotMinus` relative to `northPole3` agrees identically with
`sphericalRotMinus`. -/
theorem dirRotMinus_sphericalCoord_eq {q : ℕ} {φ θ t : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (i : EuclideanSpace ℝ (Fin q)) :
    dirRotMinus (by decide) northPole3 (sphericalCoord φ θ) t i = sphericalRotMinus φ θ t i := by
  have hdist : Metric.sphericalDist 1 northPole3 (sphericalCoord φ θ) = θ := by
    rw [← colatitude_eq_sphericalDist, colatitude_sphericalCoord φ hθ]
  rw [dirRotMinus, soSphereAct_greatCircleRot_sphericalCoord hθ, alphaMinus, hdist]
  rfl

/-- For `θ ∈ (0, π)`, `dirRotPlus` relative to `northPole3` agrees identically with
`sphericalRotPlus`. -/
theorem dirRotPlus_sphericalCoord_eq {q : ℕ} {φ θ t : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (i : EuclideanSpace ℝ (Fin q)) :
    dirRotPlus (by decide) northPole3 (sphericalCoord φ θ) t i = sphericalRotPlus φ θ t i := by
  have hdist : Metric.sphericalDist 1 northPole3 (sphericalCoord φ θ) = θ := by
    rw [← colatitude_eq_sphericalDist, colatitude_sphericalCoord φ hθ]
  rw [dirRotPlus, soSphereAct_greatCircleRot_sphericalCoord hθ, alphaPlus, hdist, sub_neg_eq_add]
  rfl

/-- Depth agreement between `dirRotMinus` and `sphericalRotMinus` for all `θ ∈ [0, π]`. -/
theorem angularProjDepth_dirRotMinus_sphericalCoord_eq {q : ℕ} {φ θ t : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth northPole3 (dirRotMinus (by decide) northPole3 (sphericalCoord φ θ) t i) =
      angularProjDepth northPole3 (sphericalRotMinus φ θ t i) := by
  have hdist : Metric.sphericalDist 1 northPole3 (sphericalCoord φ θ) = θ := by
    rw [← colatitude_eq_sphericalDist, colatitude_sphericalCoord_of_mem_Icc φ hθ]
  rw [angularProjDepth_eq_cos_sphericalDist, sphericalDist_dirRotMinus, alphaMinus, hdist,
    angularProjDepth_northPole3]
  rfl

/-- Depth agreement between `dirRotPlus` and `sphericalRotPlus` for all `θ ∈ [0, π]`. -/
theorem angularProjDepth_dirRotPlus_sphericalCoord_eq {q : ℕ} {φ θ t : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth northPole3 (dirRotPlus (by decide) northPole3 (sphericalCoord φ θ) t i) =
      angularProjDepth northPole3 (sphericalRotPlus φ θ t i) := by
  have hdist : Metric.sphericalDist 1 northPole3 (sphericalCoord φ θ) = θ := by
    rw [← colatitude_eq_sphericalDist, colatitude_sphericalCoord_of_mem_Icc φ hθ]
  rw [angularProjDepth_eq_cos_sphericalDist, sphericalDist_dirRotPlus, alphaPlus, hdist,
    angularProjDepth_northPole3]
  rfl

/-- Pole fixation for `x - b_t(i)`: when `d(μ, x) ≤ α_t(i)`, `dirRotMinus` fixes the
vector at `μ`. -/
theorem dirRotMinus_eq_of_sphericalDist_le {d q : ℕ} (hd : 2 ≤ d) {μ x : UnitSphere d} {t : ℝ}
    {i : EuclideanSpace ℝ (Fin q)} (h : Metric.sphericalDist 1 μ x ≤ multiscaleAngle t i) :
    dirRotMinus hd μ x t i = μ := by
  rw [dirRotMinus, alphaMinus, min_eq_right h, soSphereAct_greatCircleRot_sphericalDist]

/-- Pole fixation for `x + b_t(i)`: when `π - d(μ, x) ≤ α_t(i)`, `dirRotPlus` fixes the
vector at `-μ`. -/
theorem dirRotPlus_eq_neg_of_pi_sub_le {d q : ℕ} (hd : 2 ≤ d) {μ x : UnitSphere d} {t : ℝ}
    {i : EuclideanSpace ℝ (Fin q)}
    (h : Real.pi - Metric.sphericalDist 1 μ x ≤ multiscaleAngle t i) :
    dirRotPlus hd μ x t i = -μ := by
  rw [← angularProjDepth_eq_zero_iff, angularProjDepth_eq_cos_sphericalDist,
    sphericalDist_dirRotPlus, alphaPlus, min_eq_right h]
  have hpi : Metric.sphericalDist 1 μ x + (Real.pi - Metric.sphericalDist 1 μ x) = Real.pi := by
    ring
  rw [hpi, Real.cos_pi]; norm_num

/-- Sharpness witness for overflow without truncation: rotating `x` past `μ` decreases
`D_μ^{proj}`, and rotating `x` past `-μ` increases `D_μ^{proj}`. -/
theorem exists_untruncated_rot_depth_reversal :
    let x₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 4)
    let x₂ : UnitSphere 3 := sphericalCoord 0 (3 * Real.pi / 4)
    angularProjDepth northPole3
        (soSphereAct (greatCircleRot (by decide) northPole3 x₁ (3 * Real.pi / 4)) x₁) <
      angularProjDepth northPole3 x₁ ∧
    angularProjDepth northPole3 x₂ <
      angularProjDepth northPole3
        (soSphereAct (greatCircleRot (by decide) northPole3 x₂ (-(3 * Real.pi / 4))) x₂) := by
  dsimp only
  let x₁ : UnitSphere 3 := sphericalCoord 0 (Real.pi / 4)
  let x₂ : UnitSphere 3 := sphericalCoord 0 (3 * Real.pi / 4)
  have h1 : Real.pi / 4 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : 3 * Real.pi / 4 ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [soSphereAct_greatCircleRot_sphericalCoord h1,
    soSphereAct_greatCircleRot_sphericalCoord h2,
    angularProjDepth_northPole3, angularProjDepth_northPole3,
    angularProjDepth_northPole3, angularProjDepth_northPole3]
  have hn : Real.pi / 4 - 3 * Real.pi / 4 = -(Real.pi / 2) := by ring
  have hp : 3 * Real.pi / 4 - -(3 * Real.pi / 4) = 3 * Real.pi / 2 := by ring
  have hcos_neg : Real.cos (-(Real.pi / 2)) = 0 := by simp
  have hcos_pos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = 2 * Real.pi - Real.pi / 2 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_two]
  have hcos_q : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hcos_3q : Real.cos (3 * Real.pi / 4) < 0 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  change (1 + Real.cos (Real.pi / 4 - 3 * Real.pi / 4)) / 2 < (1 + Real.cos (Real.pi / 4)) / 2 ∧
    (1 + Real.cos (3 * Real.pi / 4)) / 2 <
      (1 + Real.cos (3 * Real.pi / 4 - -(3 * Real.pi / 4))) / 2
  rw [hn, hp, hcos_neg, hcos_pos]
  constructor <;> linarith

/-- Semigroup failure with truncation: after composing two truncated rotations on a
fixed point `x`, or with discrete integer-grid infimal convolution at scale `t = s = 1` and
`i = 1`, `dirRotPlus (t + s)` differs from iterating `dirRotPlus`, and the integer-grid infimal
convolution equals `1 ≠ 1 / 2 = multiscaleAngle (1 + 1) i₁`. -/
theorem exists_truncated_semigroup_failure :
    let μ := northPole3
    let x := northPole3
    let i₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let i₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    dirRotPlus (by decide) μ (dirRotPlus (by decide) μ x 1 i₂) 1 i₂ ≠
      dirRotPlus (by decide) μ x (1 + 1) i₂ ∧
    sInf (Set.range fun z : ℤ ↦
        multiscaleAngle 1 (i₁ - (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) +
          multiscaleAngle 1 (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) ≠
      multiscaleAngle (1 + 1) i₁ := by
  dsimp only
  let μ := northPole3
  let x := northPole3
  let i₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let i₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hi₂_norm : ‖i₂‖ = 2 := by rw [PiLp.norm_single]; norm_num
  have hi₁_norm : ‖i₁‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hpi_le_4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  have hα1 : multiscaleAngle 1 i₂ = Real.pi := by
    rw [multiscaleAngle_of_pos zero_lt_one, hi₂_norm, div_one]
    exact min_eq_right (by linarith)
  have hα2 : multiscaleAngle (1 + 1) i₂ = 2 := by
    rw [multiscaleAngle_of_pos (by norm_num : (0 : ℝ) < 1 + 1), hi₂_norm,
      min_eq_left (by have := Real.pi_gt_three; norm_num; linarith)]
    norm_num
  have hdist_x : Metric.sphericalDist 1 μ x = 0 := sphericalDist_self zero_le_one μ
  have hrot1 : dirRotPlus (by decide) μ x 1 i₂ = -μ := by
    apply dirRotPlus_eq_neg_of_pi_sub_le
    rw [hdist_x, hα1, sub_zero]
  have hrot1_again : dirRotPlus (by decide) μ (-μ) 1 i₂ = -μ := by
    apply dirRotPlus_eq_neg_of_pi_sub_le
    rw [sphericalDist_unitSphere_eq_arccos_inner, coe_neg_sphere, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ, one_pow, Real.arccos_neg_one,
      sub_self]
    exact multiscaleAngle_nonneg 1 i₂
  have hrot2_dist : Metric.sphericalDist 1 μ (dirRotPlus (by decide) μ x (1 + 1) i₂) = 2 := by
    rw [sphericalDist_dirRotPlus, alphaPlus, hdist_x, hα2, zero_add, sub_zero,
      min_eq_left (by linarith [Real.pi_gt_three])]
  have hne1 : dirRotPlus (by decide) μ (dirRotPlus (by decide) μ x 1 i₂) 1 i₂ ≠
      dirRotPlus (by decide) μ x (1 + 1) i₂ := by
    intro heq
    have hd := congrArg (Metric.sphericalDist 1 μ) heq
    rw [hrot1, hrot1_again, hrot2_dist, sphericalDist_unitSphere_eq_arccos_inner,
      coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere μ,
      one_pow, Real.arccos_neg_one] at hd
    linarith [Real.pi_gt_three]
  have hα_half : multiscaleAngle (1 + 1) i₁ = 1 / 2 := by
    rw [multiscaleAngle_of_pos (by norm_num : (0 : ℝ) < 1 + 1), hi₁_norm,
      min_eq_left (by have := Real.pi_gt_three; norm_num; linarith)]
    norm_num
  have hlow : ∀ z : ℤ, 1 ≤
      multiscaleAngle 1 (i₁ - (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) +
        multiscaleAngle 1 (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
    intro z
    have hn1 : ‖i₁ - (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))‖ =
        |1 - (z : ℝ)| := by
      have hsub : i₁ - (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1)) =
          EuclideanSpace.single 0 (1 - (z : ℝ)) := by
        apply PiLp.ext; intro k; fin_cases k; simp [i₁, EuclideanSpace.single]
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
    have hn2 : ‖(EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = |(z : ℝ)| := by
      rw [PiLp.norm_single, Real.norm_eq_abs]
    rw [multiscaleAngle_of_pos zero_lt_one, multiscaleAngle_of_pos zero_lt_one, hn1, hn2,
      div_one, div_one, sq_abs, sq_abs]
    have h1_le_pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rcases le_or_gt z 0 with hz | hz
    · have h1z : (1 : ℝ) ≤ (1 - (z : ℝ)) ^ 2 := by
        have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
        nlinarith
      have hmin1 : 1 ≤ min ((1 - (z : ℝ)) ^ 2) Real.pi := le_min h1z h1_le_pi
      have hmin2 : 0 ≤ min ((z : ℝ) ^ 2) Real.pi := le_min (sq_nonneg _) Real.pi_pos.le
      linarith
    · have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
        have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz
        nlinarith
      have hmin2 : 1 ≤ min ((z : ℝ) ^ 2) Real.pi := le_min hz1 h1_le_pi
      have hmin1 : 0 ≤ min ((1 - (z : ℝ)) ^ 2) Real.pi := le_min (sq_nonneg _) Real.pi_pos.le
      linarith
  have hne2 : sInf (Set.range fun z : ℤ ↦
      multiscaleAngle 1 (i₁ - (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) +
        multiscaleAngle 1 (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) ≠
      multiscaleAngle (1 + 1) i₁ := by
    have hge : 1 ≤ sInf (Set.range fun z : ℤ ↦
        multiscaleAngle 1 (i₁ - (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) +
          multiscaleAngle 1 (EuclideanSpace.single 0 (z : ℝ) : EuclideanSpace ℝ (Fin 1))) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩; exact hlow z
    rw [hα_half]; linarith
  exact ⟨hne1, hne2⟩

/-- Ordering relation for the truncated multi-scale directional updates:
`D_μ^{proj}(x + b_t(i)) ≤ D_μ^{proj}(x) ≤ D_μ^{proj}(x - b_t(i))`. -/
theorem angularProjDepth_dirRotPlus_le_le_dirRotMinus {d q : ℕ} (hd : 2 ≤ d)
    (μ x : UnitSphere d) (t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth μ (dirRotPlus hd μ x t i) ≤ angularProjDepth μ x ∧
      angularProjDepth μ x ≤ angularProjDepth μ (dirRotMinus hd μ x t i) := by
  rw [angularProjDepth_le_iff_sphericalDist_le, angularProjDepth_le_iff_sphericalDist_le]
  exact ⟨le_sphericalDist_dirRotPlus hd μ x t i, sphericalDist_dirRotMinus_le hd μ x t i⟩

/-- Non-positivity of the depth shift under `dirRotPlus`:
`D_μ^{proj}(x + b_t(i)) - D_μ^{proj}(x) ≤ 0`. -/
theorem angularProjDepth_dirRotPlus_sub_nonpos {d q : ℕ} (hd : 2 ≤ d)
    (μ x : UnitSphere d) (t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth μ (dirRotPlus hd μ x t i) - angularProjDepth μ x ≤ 0 :=
  sub_nonpos.mpr (angularProjDepth_dirRotPlus_le_le_dirRotMinus hd μ x t i).1

/-- Radial antitonicity of `dirRotPlus` with respect to `D_μ^{proj}`:
`‖i‖ ≤ ‖j‖ → D_μ^{proj}(x + b_t(j)) ≤ D_μ^{proj}(x + b_t(i))`. -/
theorem angularProjDepth_dirRotPlus_anti_norm {d q : ℕ} (hd : 2 ≤ d)
    (μ x : UnitSphere d) (t : ℝ) {i j : EuclideanSpace ℝ (Fin q)} (hij : ‖i‖ ≤ ‖j‖) :
    angularProjDepth μ (dirRotPlus hd μ x t j) ≤
      angularProjDepth μ (dirRotPlus hd μ x t i) := by
  rw [angularProjDepth_le_iff_sphericalDist_le, sphericalDist_dirRotPlus,
    sphericalDist_dirRotPlus]
  exact add_le_add_right (min_le_min (multiscaleAngle_mono_norm t hij) le_rfl) _

/-- Origin identity and global depth maximum at `0 ∈ ℝ^q`:
`x + b_t(0) = x`, `x - b_t(0) = x`, `D_μ^{proj}(x + b_t(0)) = D_μ^{proj}(x)`, and
`D_μ^{proj}(x + b_t(i)) ≤ D_μ^{proj}(x + b_t(0))` for all `i`. -/
theorem dirRot_zero {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ) :
    dirRotPlus hd μ x t (0 : EuclideanSpace ℝ (Fin q)) = x ∧
      dirRotMinus hd μ x t (0 : EuclideanSpace ℝ (Fin q)) = x ∧
      angularProjDepth μ (dirRotPlus hd μ x t (0 : EuclideanSpace ℝ (Fin q))) =
        angularProjDepth μ x ∧
      (∀ i : EuclideanSpace ℝ (Fin q),
        angularProjDepth μ (dirRotPlus hd μ x t i) ≤
          angularProjDepth μ (dirRotPlus hd μ x t (0 : EuclideanSpace ℝ (Fin q)))) := by
  have hα0 : alphaPlus (q := q) μ x t 0 = 0 := by
    rw [alphaPlus, multiscaleAngle_zero_right]
    exact min_eq_left (sub_nonneg.mpr (by simpa using sphericalDist_le_mul_pi zero_le_one μ x))
  have hm0 : alphaMinus (q := q) μ x t 0 = 0 := by
    rw [alphaMinus, multiscaleAngle_zero_right]
    exact min_eq_left (sphericalDist_nonneg zero_le_one μ x)
  have hp : dirRotPlus hd μ x t (0 : EuclideanSpace ℝ (Fin q)) = x := by
    rw [dirRotPlus, hα0, neg_zero, greatCircleRot_zero, soSphereAct_one]
  have hm : dirRotMinus hd μ x t (0 : EuclideanSpace ℝ (Fin q)) = x := by
    rw [dirRotMinus, hm0, greatCircleRot_zero, soSphereAct_one]
  refine ⟨hp, hm, by rw [hp], fun i ↦ ?_⟩
  rw [hp]
  exact (angularProjDepth_dirRotPlus_le_le_dirRotMinus hd μ x t i).1

end Papers.arxiv_2311_10639
end
