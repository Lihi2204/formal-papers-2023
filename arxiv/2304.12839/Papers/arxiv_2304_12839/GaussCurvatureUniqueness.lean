/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad N. Ivaki, Emanuel Milman,
   "Uniqueness of solutions to a class of isotropic curvature problems", arXiv:2304.12839,
   https://arxiv.org/abs/2304.12839, DOI: https://doi.org/10.1016/j.aim.2023.109350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2304_12839.SpectralEstimate

import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import PaperLib.Geometry.Riemannian.SphereMoments

/-!
# Uniqueness for Gauss Curvature Solitons, Isotropic $L^p$-Minkowski, and Calabi Ellipsoids

Formalizes the first three uniqueness and classification results of Section 1 and Section 4 of
M. N. Ivaki and E. Milman, *Uniqueness of solutions to a class of isotropic curvature problems*
(`arXiv:2304.12839`, lines `77`--`86` and `264`--`320`), for all ambient sphere dimensions `n : ℕ`:

1. **Self-similar Gauss curvature flow (`\label{An+BCD}`, lines `77`--`80`, `266`--`285`)**:
   proves $(n + 1) \int_{\mathbb{S}^n} \|\bar{\nabla} h\|^2\, d\mu \le
   n \|\int_{\mathbb{S}^n} Dh\, d\mu\|^2 / \int_{\mathbb{S}^n} 1\, d\mu$ under $\mathcal{K} = h$
   and combines Cauchy--Schwarz with `ConvexBody.poincare_sphere_sub_avg_eq_iff` to deduce
   $K = \overline{B}(0, 1)$.
2. **Isotropic $L^p$-Minkowski uniqueness (`\label{thm:BCD}`, lines `289`--`306`)**: proves
   $\int_{\mathbb{S}^n} h^p Dh\, d\mu = \frac{n + 1 + p}{n}
   \int_{\mathbb{S}^n} h^p \bar{\nabla} h\, d\mu$ for `1 ≤ n` and all `p : ℝ`, the weighted
   gradient inequality under $\mathcal{K} = h^{1 - p}$, the $h^p$-weighted variance bound on
   $\bar{\nabla} h$ for $p > -(n + 1)$, and centered-ball uniqueness for all `n : ℕ` when either
   `Convex.barycenter K = 0` or `p ≤ -1` (with unit-ball specialization for `p ≠ n + 1` and
   $\mathcal{K}^\alpha = h$ corollary for $\alpha \in (\frac{1}{n + 2}, \frac{1}{2}]$).
3. **Jörgens--Calabi--Pogorelov theorem (`\label{Calabi}`, lines `83`--`85`, `308`--`320`)**:
   proves that every smooth strictly convex body with `0 ∈ interior K` solving
   `K.gaussCurvature = h^{n + 2}` ($\mathcal{K} = h^{n + 2}$) is an origin-symmetric unimodular
   ellipsoid `Papers.«arxiv-2304.12839».ellipsoidOfPosDef` ($\det S = 1$, satisfying
   `Convex.IsEllipsoid` and `ConvexBody.IsOriginEllipsoid`).
4. **Concrete `[Nontrivial]` witnesses**: positive witnesses on `unitBall (n + 1)` and sharpness
   witnesses at `p = n + 1` (`closedBall 0 2`), `p = -(n + 1)` (non-spherical unimodular ellipsoid),
   and `p = 1` (off-center translated unit ball).

## Main declarations

- **Self-similar Gauss curvature uniqueness**:
  `Papers.«arxiv-2304.12839».mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_innerSupportFun`
  and `Papers.«arxiv-2304.12839».eq_unitBall_of_gaussCurvature_eq_innerSupportFun`.
- **Isotropic $L^p$-Minkowski identities, variance estimate & ball uniqueness**:
  `Papers.«arxiv-2304.12839».integral_rpow_innerSupportFun_smul_gradient_eq`,
  `Papers.«arxiv-2304.12839».mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_rpow`,
  `Papers.«arxiv-2304.12839».integral_norm_sq_sub_avg_le_of_gaussCurvature_eq_rpow`,
  `Papers.«arxiv-2304.12839».eq_closedBall_of_gaussCurvature_eq_rpow`,
  `Papers.«arxiv-2304.12839».eq_unitBall_of_gaussCurvature_eq_rpow`,
  `Papers.«arxiv-2304.12839».eq_unitBall_of_gaussCurvature_rpow_eq_innerSupportFun`.
- **Jörgens--Calabi--Pogorelov ellipsoid theorem**:
  `Papers.«arxiv-2304.12839».isEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow`,
  `Papers.«arxiv-2304.12839».isOriginEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow`.
- **Concrete `[Nontrivial]` & sharpness witnesses**:
  `Papers.«arxiv-2304.12839».unitBall_gaussCurvature_eq_rpow_witness`,
  `Papers.«arxiv-2304.12839».closedBall_two_gaussCurvature_eq_rpow_critical_witness`,
  `Papers.«arxiv-2304.12839».exists_not_ball_gaussCurvature_eq_rpow_boundary_witness`,
  `Papers.«arxiv-2304.12839».shifted_unitBall_gaussCurvature_eq_rpow_one_not_centered_witness`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{An+BCD}`, `\eqref{key uniqueness}`, `\eqref{key uniqueness 2}`, `\eqref{key uniqueness 4}`
  (`lines 77`--`80`, `266`--`285`):
  `mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_innerSupportFun`,
  `eq_unitBall_of_gaussCurvature_eq_innerSupportFun`.
- `\label{thm:BCD}`, `\eqref{p-inq}`, `\eqref{integ estim}`, `line 81`, `line 304`
  (`lines 81`, `289`--`306`):
  `integral_rpow_innerSupportFun_smul_gradient_eq`,
  `mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_rpow`,
  `integral_norm_sq_sub_avg_le_of_gaussCurvature_eq_rpow`,
  `eq_closedBall_of_gaussCurvature_eq_rpow`,
  `eq_unitBall_of_gaussCurvature_eq_rpow`,
  `eq_unitBall_of_gaussCurvature_rpow_eq_innerSupportFun`.
- `\label{Calabi}` (`lines 83`--`85`, `308`--`320`):
  `isEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow`,
  `isOriginEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_12839

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private spherical, variance, and one-dimensional helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := sphere (0 : Euc n) 1

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private def northPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

private lemma integrable_of_continuous_toSphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Sph n → F} (hf : Continuous f) : Integrable f (volume : Measure (Euc n)).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma eq_zero_of_continuous_nonneg_integral_nonpos {n : ℕ} {g : Sph n → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hle : ∫ x, g x ∂(volume : Measure (Euc n)).toSphere ≤ 0) : ∀ x, g x = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have h0 : ∫ x, g x ∂σ = 0 := le_antisymm hle (integral_nonneg hg_nn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hg_nn)
    (integrable_of_continuous_toSphere hg_cont)).mp h0
  exact congrFun ((hg_cont.ae_eq_iff_eq σ continuous_zero).mp hae)

private lemma contDiffOn_gradient_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hy ↦ (((isC2Plus_iff.mp hK).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hy)).fderiv_right (m := 1) le_rfl).contDiffWithinAt)

private lemma continuous_gradient_sphere {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) :
    Continuous (fun x : Sph n ↦ gradient K.innerSupportFun x.1) :=
  (contDiffOn_gradient_innerSupportFun hK).continuousOn.comp_continuous continuous_subtype_val
    sphere_val_ne_zero

private lemma continuous_coe_sphereTangentEquiv_mgradient {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) :
    Continuous (fun x : Sph n ↦
      (sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) : Euc n)) :=
  ((continuous_gradient_sphere hK).sub
    (Continuous.smul (contMDiff_innerSupportFun_sphere hK).continuous
      continuous_subtype_val)).congr fun x ↦ by
    change gradient K.innerSupportFun x.1 - K.innerSupportFun x.1 • x.1 = _
    rw [gradient_innerSupportFun_eq_add_mgradient hK x, add_sub_cancel_left]

private lemma continuous_norm_sq_mgradient_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) :
    Continuous (fun x : Sph n ↦ ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2) :=
  ((continuous_coe_sphereTangentEquiv_mgradient hK).norm.pow 2).congr fun x ↦ by simp

private lemma contMDiff_rpow_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (q : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ K.innerSupportFun x.1 ^ q) := fun x ↦
  (Real.contDiffAt_rpow_const_of_ne (n := 1)
    (innerSupportFun_pos_of_zero_mem_interior h0 x).ne').contMDiffAt.comp x
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two x)

private lemma mgradient_rpow_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (q : ℝ) (x : Sph n) :
    mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.1 ^ q) x =
      (q * K.innerSupportFun x.1 ^ (q - 1)) •
        mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x :=
  mgradient_comp_hasDerivAt (f := K.innerSupportFun ∘ Subtype.val)
    (Real.hasDerivAt_rpow_const (Or.inl (innerSupportFun_pos_of_zero_mem_interior h0 x).ne'))
    (((contMDiff_innerSupportFun_sphere hK).of_le one_le_two).mdifferentiable one_ne_zero x)

private lemma integral_norm_sub_avg_sq_mul_eq {n : ℕ} {Y : Sph n → Euc n} (hY : Continuous Y)
    {w : Sph n → ℝ} (hw : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    let W : ℝ := ∫ x : Sph n, w x ∂σ
    let M : Euc n := ∫ x : Sph n, w x • Y x ∂σ
    (∫ x : Sph n, ‖Y x - W⁻¹ • M‖ ^ 2 * w x ∂σ) =
      (∫ x : Sph n, ‖Y x‖ ^ 2 * w x ∂σ) - ‖M‖ ^ 2 / W := by
  intro σ W M
  have hW_pos : 0 < W := integral_pos_of_continuous_pos_toSphere hw hw_pos
  let avg : Euc n := W⁻¹ • M
  have hpt (x : Sph n) :
      ‖Y x - avg‖ ^ 2 * w x =
        (‖Y x‖ ^ 2 * w x - 2 * ⟪avg, w x • Y x⟫_ℝ) + ‖avg‖ ^ 2 * w x := by
    have hsm : ⟪avg, w x • Y x⟫_ℝ = w x * ⟪Y x, avg⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    rw [norm_sub_sq_real, hsm]; ring
  have hint_sq : Integrable (fun x : Sph n ↦ ‖Y x‖ ^ 2 * w x) σ :=
    integrable_of_continuous_toSphere ((hY.norm.pow 2).mul hw)
  have hint_wY : Integrable (fun x : Sph n ↦ w x • Y x) σ :=
    integrable_of_continuous_toSphere (hw.smul hY)
  have hint_in : Integrable (fun x : Sph n ↦ 2 * ⟪avg, w x • Y x⟫_ℝ) σ :=
    ((innerSL ℝ avg).integrable_comp hint_wY).const_mul 2
  have hint_c : Integrable (fun x : Sph n ↦ ‖avg‖ ^ 2 * w x) σ :=
    (integrable_of_continuous_toSphere hw).const_mul (‖avg‖ ^ 2)
  have hcross : ∫ x : Sph n, ⟪avg, w x • Y x⟫_ℝ ∂σ = ‖M‖ ^ 2 / W := by
    change ∫ x : Sph n, (innerSL ℝ avg) (w x • Y x) ∂σ = ‖M‖ ^ 2 / W
    rw [(innerSL ℝ avg).integral_comp_comm hint_wY]; dsimp only [avg]
    rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  have hnorm_avg : ‖avg‖ ^ 2 * W = ‖M‖ ^ 2 / W := by
    dsimp only [avg]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), mul_pow, inv_pow]
    field_simp [hW_pos.ne']
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun x ↦ ‖Y x‖ ^ 2 * w x - 2 * ⟪avg, w x • Y x⟫_ℝ)
      (g := fun x ↦ ‖avg‖ ^ 2 * w x) (hint_sq.sub hint_in) hint_c,
    integral_sub (f := fun x ↦ ‖Y x‖ ^ 2 * w x) (g := fun x ↦ 2 * ⟪avg, w x • Y x⟫_ℝ)
      hint_sq hint_in, integral_const_mul, integral_const_mul, hcross, hnorm_avg]; ring

private lemma norm_integral_sq_le_mul_integral_norm_sq {n : ℕ} {Y : Sph n → Euc n}
    (hY : Continuous Y) :
    let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    ‖∫ x : Sph n, Y x ∂σ‖ ^ 2 ≤ (∫ _ : Sph n, (1 : ℝ) ∂σ) * ∫ x : Sph n, ‖Y x‖ ^ 2 ∂σ := by
  intro σ
  have hV_pos : 0 < ∫ _ : Sph n, (1 : ℝ) ∂σ := integral_one_toSphere_pos n
  have hvar := integral_norm_sub_avg_sq_mul_eq hY (continuous_const (y := (1 : ℝ)))
    (fun _ ↦ zero_lt_one)
  simp only [one_smul, mul_one] at hvar
  have hnn : 0 ≤ ∫ x : Sph n,
      ‖Y x - (∫ _ : Sph n, (1 : ℝ) ∂σ)⁻¹ • ∫ y : Sph n, Y y ∂σ‖ ^ 2 ∂σ :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hdiv : ‖∫ x : Sph n, Y x ∂σ‖ ^ 2 / ∫ _ : Sph n, (1 : ℝ) ∂σ ≤
      ∫ x : Sph n, ‖Y x‖ ^ 2 ∂σ := by linarith
  rwa [div_le_iff₀ hV_pos, mul_comm] at hdiv

private lemma integral_comp_neg_toSphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Sph n → F} (hf : Continuous f) :
    (∫ x : Sph n, f (-x) ∂(volume : Measure (Euc n)).toSphere) =
      ∫ x : Sph n, f x ∂(volume : Measure (Euc n)).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let L : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.neg ℝ
  let φ : Sph n → Sph n := fun u ↦
    ⟨L u.1, mem_sphere_zero_iff_norm.mpr (by rw [L.norm_map, norm_eq_of_mem_sphere u])⟩
  have hmap : Measure.map φ σ = σ := by
    have hm := L.map_toSphere (μ := (volume : Measure (Euc n)))
    rwa [L.measurePreserving.map_eq] at hm
  have hmeas : Measurable φ := (L.continuous.comp continuous_subtype_val).measurable.subtype_mk
  calc ∫ u : Sph n, f (-u) ∂σ = ∫ u : Sph n, f (φ u) ∂σ := rfl
    _ = ∫ v : Sph n, f v ∂(Measure.map φ σ) :=
        (integral_map hmeas.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ v : Sph n, f v ∂σ := by rw [hmap]

private lemma integral_coe_sphere_eq_zero {n : ℕ} :
    ∫ x : Sph n, x.1 ∂(volume : Measure (Euc n)).toSphere = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have heq : (∫ x : Sph n, x.1 ∂σ) = -∫ x : Sph n, x.1 ∂σ := by
    conv_lhs => rw [← integral_comp_neg_toSphere (f := fun x : Sph n ↦ x.1) continuous_subtype_val]
    exact integral_neg (fun x : Sph n ↦ x.1)
  exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [heq]; exact neg_add_cancel _ :
    (2 : ℝ) • ∫ x : Sph n, x.1 ∂σ = 0)).resolve_left two_ne_zero

private lemma eq_closedBall_fin_one_of_barycenter_eq_zero {K : ConvexBody (Euc 0)}
    (hK : K.IsC2Plus) (h0 : (0 : Euc 0) ∈ interior (K : Set (Euc 0)))
    (hbary : Convex.barycenter (K : Set (Euc 0)) = 0) :
    ∃ (r : ℝ) (hr : 0 < r), K = ConvexBody.closedBall (0 : Euc 0) r hr.le ∧
      (K : Set (Euc 0)) = Metric.closedBall 0 r ∧
      frontier (K : Set (Euc 0)) = Metric.sphere 0 r := by
  let σ : Measure (Sph 0) := (volume : Measure (Euc 0)).toSphere
  let u₀ : Sph 0 := northPole 0
  have heq_smul (y : Euc 0) : y = (y 0) • u₀.1 := by
    ext i; rw [show i = 0 from Fin.ext (by omega)]
    simp [u₀, northPole, EuclideanSpace.basisFun_apply]
  have hsphere_dich (x : Sph 0) : x = u₀ ∨ x = -u₀ := by
    have h1 := norm_eq_of_mem_sphere x
    rw [heq_smul x.1, norm_smul, norm_eq_of_mem_sphere u₀, mul_one, Real.norm_eq_abs] at h1
    rcases abs_eq zero_le_one |>.mp h1 with hx1 | hx1
    · left; exact Subtype.ext ((heq_smul x.1).trans (by rw [hx1, one_smul]))
    · right; exact Subtype.ext ((heq_smul x.1).trans (by rw [hx1, neg_one_smul]; rfl))
  have hcent := (integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero hK h0).mpr hbary
  have hgrad_rad (x : Sph 0) : gradient K.innerSupportFun x.1 = K.innerSupportFun x.1 • x.1 := by
    let w := sphereTangentEquiv x (mgradient (𝓡 0) (K.innerSupportFun ∘ Subtype.val) x)
    have hw0 : (w : Euc 0) = 0 := by
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
      rw [heq_smul w.1, real_inner_smul_right] at horth
      rcases hsphere_dich x with rfl | rfl
      · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow, mul_one] at horth
        exact (heq_smul w.1).trans (by rw [horth, zero_smul])
      · change (w : Euc 0) 0 * ⟪-u₀.1, u₀.1⟫_ℝ = 0 at horth
        rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow,
          mul_neg, mul_one, neg_eq_zero] at horth
        exact (heq_smul w.1).trans (by rw [horth, zero_smul])
    rw [gradient_innerSupportFun_eq_add_mgradient hK x, hw0, add_zero]
  have hint0 : ∫ x : Sph 0, (K.innerSupportFun x.1 ^ 2) • x.1 ∂σ = 0 := by
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).symm.trans hcent
    rw [principalRadiiSymm_zero, mul_one, hgrad_rad x, smul_smul, sq]
  let f (x : Sph 0) : Euc 0 := (K.innerSupportFun x.1 ^ 2) • x.1
  have hf_cont : Continuous f :=
    ((contMDiff_innerSupportFun_sphere hK).continuous.pow 2).smul continuous_subtype_val
  have hfn_int := integrable_of_continuous_toSphere (hf_cont.comp continuous_neg)
  have hsum0 : ∫ x : Sph 0, (f x + f (-x)) ∂σ = 0 := by
    rw [integral_add (f := f) (g := fun x ↦ f (-x))
      (integrable_of_continuous_toSphere hf_cont) hfn_int,
      integral_comp_neg_toSphere hf_cont, hint0, add_zero]
  have hsc0 : ∫ x : Sph 0, ⟪u₀.1, f x + f (-x)⟫_ℝ ∂σ = 0 := by
    change ∫ x : Sph 0, (innerSL ℝ u₀.1) (f x + f (-x)) ∂σ = 0
    rw [(innerSL ℝ u₀.1).integral_comp_comm (φ := fun x ↦ f x + f (-x))
      ((integrable_of_continuous_toSphere hf_cont).add hfn_int), hsum0, map_zero]
  have hconst_int (x : Sph 0) :
      ⟪u₀.1, f x + f (-x)⟫_ℝ = K.innerSupportFun u₀.1 ^ 2 - K.innerSupportFun (-u₀.1) ^ 2 := by
    rcases hsphere_dich x with rfl | rfl <;>
    · dsimp only [f]; simp [inner_add_right, real_inner_smul_right, norm_eq_of_mem_sphere u₀]; ring
  rw [integral_congr_ae (.of_forall hconst_int), integral_const, smul_eq_mul] at hsc0
  have hV_pos := integral_one_toSphere_pos 0
  rw [integral_const, smul_eq_mul, mul_one] at hV_pos
  have hsq_eq : K.innerSupportFun u₀.1 ^ 2 - K.innerSupportFun (-u₀.1) ^ 2 = 0 :=
    (mul_eq_zero.mp hsc0).resolve_left hV_pos.ne'
  have hpos₁ := innerSupportFun_pos_of_zero_mem_interior h0 u₀
  have hpos₂ := innerSupportFun_pos_of_zero_mem_interior h0 (-u₀)
  change 0 < K.innerSupportFun (-u₀.1) at hpos₂
  have heq_poles : K.innerSupportFun (-u₀).1 = K.innerSupportFun u₀.1 := by
    change K.innerSupportFun (-u₀.1) = K.innerSupportFun u₀.1; nlinarith
  exact ⟨K.innerSupportFun u₀.1, eq_closedBall_of_innerSupportFun_eq_const h0 fun x ↦ by
    rcases hsphere_dich x with rfl | rfl; · rfl
    · exact heq_poles⟩

end Helpers

/-! ### Section 1: Self-similar Gauss curvature solutions ($\mathcal{K} = h$) -/

section SelfSimilarGaussCurvature

variable {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Spherical Gradient Bound under $\mathcal{K} = h$**: for every `n : ℕ` and any `C²_+` convex
body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$,
`0 ∈ interior K`, and $\mathcal{K}(x) = h(x)$ on $\mathbb{S}^n$,
$$(n + 1) \int_{\mathbb{S}^n} \|\bar{\nabla} h\|_{\bar{g}}^2\, d\mu \le
  n \frac{\|\int_{\mathbb{S}^n} Dh\, d\mu\|^2}{\int_{\mathbb{S}^n} 1\, d\mu}.$$ -/
theorem mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_innerSupportFun
    (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1) :
    (n + 1 : ℝ) *
        (∫ x, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (n : ℝ) * ‖∫ x, gradient K.innerSupportFun x.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hh_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h := contMDiff_innerSupportFun_sphere hK
  have hcone_one (x : Sph n) : K.innerSupportFun x.1 * principalRadiiSymm n K x = 1 := by
    rw [principalRadiiSymm_top_eq_inv_gaussCurvature, hcurv x]
    exact mul_inv_cancel₀ (innerSupportFun_pos_of_zero_mem_interior h0 x).ne'
  have haff := integral_sub_mul_laplaceBeltrami_le hK hK3 h0
  simp_rw [hcone_one, mul_one, one_smul] at haff
  have hint_grad : Integrable (fun x : Sph n ↦ (n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2) σ :=
    (integrable_of_continuous_toSphere (continuous_norm_sq_mgradient_innerSupportFun hK)).const_mul
      (n : ℝ)
  have hint_lap : Integrable (fun x : Sph n ↦ h x * laplaceBeltrami (𝓡 n) h x) σ :=
    integrable_of_continuous_toSphere (hh_c2.continuous.mul (continuous_laplaceBeltrami hh_c2))
  have hibp : ∫ x : Sph n, h x * laplaceBeltrami (𝓡 n) h x ∂σ =
      -∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ := by
    rw [integral_mul_laplaceBeltrami_toSphere (hh_c2.of_le one_le_two) hh_c2]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq _))
  have hlhs :
      (∫ x : Sph n, ((n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 - h x * laplaceBeltrami (𝓡 n) h x) ∂σ) =
        (n + 1 : ℝ) * ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ := by
    rw [integral_sub hint_grad hint_lap, integral_const_mul, hibp]; ring
  exact hlhs ▸ haff

/-- **Uniqueness of Self-Similar Solutions to the Gauss Curvature Flow**: for every `n : ℕ` and
any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$, `0 ∈ interior K`, and $\mathcal{K}(x) = h(x)$ on
$\mathbb{S}^n$, `K` is the origin-centered closed unit ball `unitBall (n + 1)`. -/
theorem eq_unitBall_of_gaussCurvature_eq_innerSupportFun (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1) :
    K = unitBall (n + 1) ∧
      (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 1 ∧
      frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsupp : ∀ x : Sph 0, K.innerSupportFun x.1 = 1 := fun x ↦ by
      have hinv := inv_gaussCurvature_eq_principalRadiiSymm_top K x
      rw [principalRadiiSymm_zero, hcurv x] at hinv; exact inv_eq_one.mp hinv
    obtain ⟨_, hK_eq, hcoe, hfr⟩ := eq_closedBall_of_innerSupportFun_eq_const h0 hsupp
    exact ⟨hK_eq.trans (unitBall_def 1).symm, hcoe, hfr⟩
  · let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
    let V₀ : ℝ := ∫ _ : Sph n, (1 : ℝ) ∂σ
    have hV₀_pos : 0 < V₀ := integral_one_toSphere_pos n
    let avg : ℝ := (∫ y : Sph n, h y ∂σ) / V₀
    let Y (x : Sph n) : Euc n := gradient K.innerSupportFun x.1 - avg • x.1
    have hY_cont : Continuous Y :=
      (continuous_gradient_sphere hK).sub (continuous_subtype_val.const_smul avg)
    have hint_grad_eq : (∫ x : Sph n, gradient K.innerSupportFun x.1 ∂σ) = ∫ x : Sph n, Y x ∂σ := by
      have hint_g : Integrable (fun x : Sph n ↦ gradient K.innerSupportFun x.1) σ :=
        integrable_of_continuous_toSphere (continuous_gradient_sphere hK)
      have hint_ax : Integrable (fun x : Sph n ↦ avg • x.1) σ :=
        (integrable_of_continuous_toSphere continuous_subtype_val).smul avg
      dsimp only [Y]
      rw [integral_sub hint_g hint_ax, integral_smul, integral_coe_sphere_eq_zero, smul_zero,
        sub_zero]
    have hY_norm_sq (x : Sph n) : ‖Y x‖ ^ 2 = (h x - avg) ^ 2 + ‖mgradient (𝓡 n) h x‖ ^ 2 := by
      let w := sphereTangentEquiv x (mgradient (𝓡 n) h x)
      have hY_eq : Y x = (h x - avg) • x.1 + (w : Euc n) := by
        dsimp only [Y, h, Function.comp_apply, w]
        rw [gradient_innerSupportFun_eq_add_mgradient hK x, sub_smul]; abel
      have horth : ⟪(h x - avg) • x.1, (w : Euc n)⟫_ℝ = 0 := by
        rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2,
          mul_zero]
      rw [hY_eq, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_eq_of_mem_sphere x,
        mul_one, Real.norm_eq_abs, sq_abs, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    have hint_sub_sq : Integrable (fun x : Sph n ↦ (h x - avg) ^ 2) σ :=
      integrable_of_continuous_toSphere
        (((contMDiff_innerSupportFun_sphere hK).continuous.sub (continuous_const (y := avg))).pow 2)
    have hint_mgrad_sq : Integrable (fun x : Sph n ↦ ‖mgradient (𝓡 n) h x‖ ^ 2) σ :=
      integrable_of_continuous_toSphere (continuous_norm_sq_mgradient_innerSupportFun hK)
    have hcs : ‖∫ x : Sph n, gradient K.innerSupportFun x.1 ∂σ‖ ^ 2 / V₀ ≤
        (∫ x : Sph n, (h x - avg) ^ 2 ∂σ) + ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ := by
      rw [div_le_iff₀ hV₀_pos, mul_comm, hint_grad_eq]
      refine (norm_integral_sq_le_mul_integral_norm_sq hY_cont).trans (le_of_eq ?_)
      rw [← integral_add hint_sub_sq hint_mgrad_sq]
      exact congrArg (V₀ * ·) (integral_congr_ae (.of_forall hY_norm_sq))
    have hkey :=
      mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_innerSupportFun hK hK3 h0 hcurv
    have hmul_cs : (n : ℝ) * ‖∫ x : Sph n, gradient K.innerSupportFun x.1 ∂σ‖ ^ 2 / V₀ ≤
        (n : ℝ) * ((∫ x : Sph n, (h x - avg) ^ 2 ∂σ) +
          ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg n)
    have hmgrad_le : ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ ≤
        (n : ℝ) * ∫ x : Sph n, (h x - avg) ^ 2 ∂σ := by linarith
    have hpoinc_eq := le_antisymm
      (poincare_sphere_sub_avg_le hn (contMDiff_innerSupportFun_sphere hK)) hmgrad_le
    obtain ⟨c, v, hsupp⟩ :=
      (poincare_sphere_sub_avg_eq_iff hn (contMDiff_innerSupportFun_sphere hK)).mp hpoinc_eq
    obtain ⟨hc, hK_ball, _, _⟩ := eq_vadd_closedBall_of_innerSupportFun_eq_add_inner h0 hsupp
    have hcurv_rel (x : Sph n) : (c ^ n)⁻¹ = c + ⟪x.1, v⟫_ℝ := by
      have hx := (hcurv x).trans (hsupp x)
      rwa [hK_ball, gaussCurvature_vadd_closedBall v hc x] at hx
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have hv_zero : v = 0 := by
      rw [← b.sum_repr' v]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      let ui : Sph n := ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩
      have h1 := hcurv_rel ui; have h2 := hcurv_rel (-ui)
      change (c ^ n)⁻¹ = c + ⟪b i, v⟫_ℝ at h1; change (c ^ n)⁻¹ = c + ⟪-b i, v⟫_ℝ at h2
      rw [inner_neg_left] at h2
      have hbi : ⟪b i, v⟫_ℝ = 0 := by linarith
      rw [hbi, zero_smul]
    have hc_pow : c ^ (n + 1) = 1 := by
      have h1 := hcurv_rel (northPole n); rw [hv_zero, inner_zero_right, add_zero] at h1
      calc c ^ (n + 1) = c ^ n * c := pow_succ c n
        _ = c ^ n * (c ^ n)⁻¹ := congrArg (c ^ n * ·) h1.symm
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero n hc.ne')
    have hc_one : c = 1 :=
      (pow_left_inj₀ hc.le zero_le_one (Nat.succ_ne_zero n)).mp (hc_pow.trans (one_pow _).symm)
    subst hv_zero hc_one; rw [zero_vadd] at hK_ball
    have hK_unit : K = unitBall (n + 1) := hK_ball.trans (unitBall_def (n + 1)).symm
    exact ⟨hK_unit, by rw [hK_unit, coe_unitBall],
      by rw [hK_unit, coe_unitBall, frontier_closedBall 0 one_ne_zero]⟩

end SelfSimilarGaussCurvature

/-! ### Section 2: Isotropic $L^p$-Minkowski uniqueness ($\mathcal{K} = h^{1 - p}$) -/

section IsotropicLpMinkowski

variable {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma coneVolume_eq_rpow_of_gaussCurvature_eq_rpow
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {p : ℝ}
    (hcurv : ∀ x : Sph n, K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - p)) (x : Sph n) :
    K.innerSupportFun x.1 * principalRadiiSymm n K x = K.innerSupportFun x.1 ^ p := by
  have hh_pos := innerSupportFun_pos_of_zero_mem_interior h0 x
  calc K.innerSupportFun x.1 * principalRadiiSymm n K x
      = K.innerSupportFun x.1 ^ (1 : ℝ) * K.innerSupportFun x.1 ^ (p - 1) := by
          rw [Real.rpow_one, principalRadiiSymm_top_eq_inv_gaussCurvature, hcurv x,
            ← Real.rpow_neg hh_pos.le, neg_sub]
    _ = K.innerSupportFun x.1 ^ p := by rw [← Real.rpow_add hh_pos, add_sub_cancel]

/-- **Spherical Divergence Identity for $h^p Dh$**: for `1 ≤ n`, any `C²_+` convex body `K` in
$\mathbb{R}^{n+1}$ with `0 ∈ interior K`, and any real exponent `p : ℝ`,
$$\int_{\mathbb{S}^n} h(x)^p Dh(x)\, d\mu(x) =
  \frac{n + 1 + p}{n} \int_{\mathbb{S}^n} h(x)^p\, d\iota_x(\bar{\nabla} h(x))\, d\mu(x).$$ -/
theorem integral_rpow_innerSupportFun_smul_gradient_eq (hn : 1 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) (p : ℝ) :
    ∫ x, K.innerSupportFun x.1 ^ p • gradient K.innerSupportFun x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ((n + 1 + p : ℝ) / (n : ℝ)) •
        ∫ x, K.innerSupportFun x.1 ^ p •
            (sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) :
              EuclideanSpace ℝ (Fin (n + 1)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let w (x : Sph n) : Euc n := (sphereTangentEquiv x (mgradient (𝓡 n) h x) : Euc n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhp_cont : Continuous (fun x : Sph n ↦ K.innerSupportFun x.1 ^ p) :=
    (contMDiff_rpow_innerSupportFun hK h0 p).continuous
  have hint_lhs : Integrable (fun x : Sph n ↦
      K.innerSupportFun x.1 ^ p • gradient K.innerSupportFun x.1) σ :=
    integrable_of_continuous_toSphere (hhp_cont.smul (continuous_gradient_sphere hK))
  have hint_rhs : Integrable (fun x : Sph n ↦ K.innerSupportFun x.1 ^ p • w x) σ :=
    integrable_of_continuous_toSphere
      (hhp_cont.smul (continuous_coe_sphereTangentEquiv_mgradient hK))
  apply ext_inner_left ℝ; intro v
  rw [real_inner_smul_right,
    show ⟪v, ∫ x : Sph n, K.innerSupportFun x.1 ^ p • gradient K.innerSupportFun x.1 ∂σ⟫_ℝ =
      ∫ x : Sph n, (innerSL ℝ v) (K.innerSupportFun x.1 ^ p • gradient K.innerSupportFun x.1) ∂σ
      from ((innerSL ℝ v).integral_comp_comm hint_lhs).symm,
    show ⟪v, ∫ x : Sph n, K.innerSupportFun x.1 ^ p • w x ∂σ⟫_ℝ =
      ∫ x : Sph n, (innerSL ℝ v) (K.innerSupportFun x.1 ^ p • w x) ∂σ
      from ((innerSL ℝ v).integral_comp_comm hint_rhs).symm]
  let φ : Sph n → ℝ := fun y ↦ ⟪v, y.1⟫_ℝ
  have hφ_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ :=
    (innerSL ℝ v).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hφ_grad (x : Sph n) :
      (sphereTangentEquiv x (mgradient (𝓡 n) φ x) : Euc n) = v - ⟪x.1, v⟫_ℝ • x.1 := by
    have hgrad : HasGradientAt (fun z : Euc n ↦ ⟪v, z⟫_ℝ) v x.1 :=
      hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ v).hasFDerivAt
    have hproj : (ℝ ∙ x.1)ᗮ.starProjection v = v - ⟪x.1, v⟫_ℝ • x.1 := by
      refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
          mul_one, sub_self]
      · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.1)
    change (sphereTangentEquiv x (mgradient (𝓡 n) ((fun z : Euc n ↦ ⟪v, z⟫_ℝ) ∘ Subtype.val) x) :
      Euc n) = _
    rw [sphereTangentEquiv_mgradient_comp_coe hgrad.differentiableAt, hgrad.gradient,
      Submodule.coe_orthogonalProjectionOnto_apply, hproj]
  let G : Sph n → ℝ := fun y ↦ K.innerSupportFun y.1 ^ (p + 1)
  have hG_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 G := contMDiff_rpow_innerSupportFun hK h0 (p + 1)
  have hint_rad : Integrable (fun x : Sph n ↦ G x * φ x) σ :=
    integrable_of_continuous_toSphere (hG_c1.continuous.mul hφ_smooth.continuous)
  have hint_tan : Integrable (fun x : Sph n ↦ K.innerSupportFun x.1 ^ p * ⟪v, w x⟫_ℝ) σ :=
    integrable_of_continuous_toSphere
      (hhp_cont.mul ((continuous_const (y := v)).inner
        (continuous_coe_sphereTangentEquiv_mgradient hK)))
  have hdecomp :
      (∫ x : Sph n, (innerSL ℝ v) (K.innerSupportFun x.1 ^ p • gradient K.innerSupportFun x.1) ∂σ) =
        (∫ x : Sph n, G x * φ x ∂σ) + ∫ x : Sph n, K.innerSupportFun x.1 ^ p * ⟪v, w x⟫_ℝ ∂σ := by
    rw [← integral_add hint_rad hint_tan]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hh_pos := innerSupportFun_pos_of_zero_mem_interior h0 x
    dsimp only [G, φ, w, h]
    rw [innerSL_apply_apply, gradient_innerSupportFun_eq_add_mgradient hK x, smul_add,
      inner_add_right, smul_smul, real_inner_smul_right, real_inner_smul_right,
      Real.rpow_add hh_pos p 1, Real.rpow_one]
  have hrad_ibp : (∫ x : Sph n, G x * φ x ∂σ) =
      ((p + 1) / (n : ℝ)) * ∫ x : Sph n, K.innerSupportFun x.1 ^ p * ⟪v, w x⟫_ℝ ∂σ := by
    have hlap_rew : (∫ x : Sph n, G x * φ x ∂σ) =
        -(n : ℝ)⁻¹ * ∫ x : Sph n, G x * laplaceBeltrami (𝓡 n) φ x ∂σ := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [φ]
      rw [PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere v x]
      field_simp [hn_ne]
    rw [hlap_rew, integral_mul_laplaceBeltrami_toSphere hG_c1 (hφ_smooth.of_le (by simp)),
      mul_neg, neg_mul, neg_neg, div_eq_mul_inv, mul_comm (p + 1), mul_assoc,
      ← integral_const_mul (p + 1)]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [G]
    rw [mgradient_rpow_innerSupportFun hK h0 (p + 1) x, add_sub_cancel_right,
      real_inner_smul_left, ← (sphereTangentEquiv x).inner_map_map, Submodule.coe_inner,
      hφ_grad x, inner_sub_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (sphereTangentEquiv x (mgradient (𝓡 n) h x)).2, mul_zero, sub_zero, real_inner_comm _ v]
    dsimp only [w, h]; ring
  have hrhs_eq : (∫ x : Sph n, (innerSL ℝ v) (K.innerSupportFun x.1 ^ p • w x) ∂σ) =
      ∫ x : Sph n, K.innerSupportFun x.1 ^ p * ⟪v, w x⟫_ℝ ∂σ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [innerSL_apply_apply, real_inner_smul_right])
  rw [hdecomp, hrad_ibp, hrhs_eq]
  have hcoef : (p + 1) / (n : ℝ) + 1 = (n + 1 + p : ℝ) / (n : ℝ) := by field_simp [hn_ne]; ring
  linarith [congrArg (· * ∫ x : Sph n, K.innerSupportFun x.1 ^ p * ⟪v, w x⟫_ℝ ∂σ) hcoef]

/-- **Weighted Spherical Gradient Inequality under $\mathcal{K} = h^{1 - p}$**: for `1 ≤ n`,
any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$, `0 ∈ interior K`, and $\mathcal{K}(x) = h(x)^{1 - p}$ on
$\mathbb{S}^n$,
$$\frac{n + 1 + p}{n} \int_{\mathbb{S}^n} \|\bar{\nabla} h\|_{\bar{g}}^2\, h^p\, d\mu \le
  \frac{\|\int_{\mathbb{S}^n} h^p Dh\, d\mu\|^2}{\int_{\mathbb{S}^n} h^p\, d\mu}.$$ -/
theorem mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_rpow (hn : 1 ≤ n)
    (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) {p : ℝ}
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - p)) :
    ((n + 1 + p : ℝ) / (n : ℝ)) *
        (∫ x, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            K.innerSupportFun x.1 ^ p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      ‖∫ x, K.innerSupportFun x.1 ^ p • gradient K.innerSupportFun x.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
        ∫ x, K.innerSupportFun x.1 ^ p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h := contMDiff_innerSupportFun_sphere hK
  have haff := integral_sub_mul_laplaceBeltrami_le hK hK3 h0
  simp_rw [coneVolume_eq_rpow_of_gaussCurvature_eq_rpow h0 hcurv] at haff
  have hhp_cont := (contMDiff_rpow_innerSupportFun hK h0 p).continuous
  let G : Sph n → ℝ := fun y ↦ K.innerSupportFun y.1 ^ (p + 1)
  have hG_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 G := contMDiff_rpow_innerSupportFun hK h0 (p + 1)
  have hint₁ : Integrable (fun x : Sph n ↦
      (n : ℝ) * (‖mgradient (𝓡 n) h x‖ ^ 2 * K.innerSupportFun x.1 ^ p)) σ :=
    (integrable_of_continuous_toSphere
      ((continuous_norm_sq_mgradient_innerSupportFun hK).mul hhp_cont)).const_mul (n : ℝ)
  have hint₂ : Integrable (fun x : Sph n ↦ G x * laplaceBeltrami (𝓡 n) h x) σ :=
    integrable_of_continuous_toSphere (hG_c1.continuous.mul (continuous_laplaceBeltrami hh_c2))
  have hibp : ∫ x : Sph n, G x * laplaceBeltrami (𝓡 n) h x ∂σ =
      -(p + 1) * ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * K.innerSupportFun x.1 ^ p ∂σ := by
    rw [integral_mul_laplaceBeltrami_toSphere hG_c1 hh_c2, neg_mul, ← integral_const_mul]
    refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x ↦ ?_)); dsimp only [G]
    rw [mgradient_rpow_innerSupportFun hK h0 (p + 1) x, add_sub_cancel_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hlhs :
      (∫ x : Sph n, ((n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) h x) * K.innerSupportFun x.1 ^ p ∂σ) =
        (n + 1 + p : ℝ) *
          ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * K.innerSupportFun x.1 ^ p ∂σ := by
    have hsplit :
        (fun x : Sph n ↦ ((n : ℝ) * ‖mgradient (𝓡 n) h x‖ ^ 2 -
            K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) h x) * K.innerSupportFun x.1 ^ p) =
          fun x : Sph n ↦ (n : ℝ) * (‖mgradient (𝓡 n) h x‖ ^ 2 * K.innerSupportFun x.1 ^ p) -
            G x * laplaceBeltrami (𝓡 n) h x := funext fun x ↦ by
      have hh_pos := innerSupportFun_pos_of_zero_mem_interior h0 x
      dsimp only [G, h]; rw [Real.rpow_add hh_pos p 1, Real.rpow_one]; ring
    rw [hsplit, integral_sub hint₁ hint₂, integral_const_mul, hibp]; ring
  rw [hlhs] at haff
  have hdiv := div_le_div_of_nonneg_right haff hn_pos.le
  rwa [mul_div_right_comm, mul_div_assoc, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv

/-- **Weighted Spherical Gradient Variance Bound under $\mathcal{K} = h^{1 - p}$**: for `1 ≤ n`,
`-(n + 1 : ℝ) < p`, and any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support
function on $\mathbb{R}^{n+1} \setminus \{0\}$, `0 ∈ interior K`, and
$\mathcal{K}(x) = h(x)^{1 - p}$ on $\mathbb{S}^n$,
$$\int_{\mathbb{S}^n} \Bigl\|\bar{\nabla} h -
  \frac{\int_{\mathbb{S}^n} h^p \bar{\nabla} h\, d\mu}{\int_{\mathbb{S}^n} h^p\, d\mu}\Bigr\|^2
  h^p\, d\mu \le
  \frac{p + 1}{n}
  \frac{\|\int_{\mathbb{S}^n} h^p \bar{\nabla} h\, d\mu\|^2}{\int_{\mathbb{S}^n} h^p\, d\mu}.$$ -/
theorem integral_norm_sq_sub_avg_le_of_gaussCurvature_eq_rpow (hn : 1 ≤ n)
    (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : -(n + 1 : ℝ) < p)
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - p)) :
    (∫ x, ‖(sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) :
              EuclideanSpace ℝ (Fin (n + 1))) -
            ((∫ y, K.innerSupportFun y.1 ^ p
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)⁻¹ •
              ∫ y, K.innerSupportFun y.1 ^ p •
                  (sphereTangentEquiv y (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) y) :
                    EuclideanSpace ℝ (Fin (n + 1)))
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)‖ ^ 2 *
          K.innerSupportFun x.1 ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      ((p + 1) / (n : ℝ)) *
        ‖∫ x, K.innerSupportFun x.1 ^ p •
            (sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) :
              EuclideanSpace ℝ (Fin (n + 1)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
        ∫ x, K.innerSupportFun x.1 ^ p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let Y (x : Sph n) : Euc n := (sphereTangentEquiv x (mgradient (𝓡 n) h x) : Euc n)
  let w (x : Sph n) : ℝ := K.innerSupportFun x.1 ^ p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (n + 1 + p : ℝ) / (n : ℝ) := div_pos (by linarith) hn_pos
  have hw_cont : Continuous w := (contMDiff_rpow_innerSupportFun hK h0 p).continuous
  have hw_pos : ∀ x : Sph n, 0 < w x := fun x ↦
    Real.rpow_pos_of_pos (innerSupportFun_pos_of_zero_mem_interior h0 x) p
  have hW_pos : 0 < ∫ x : Sph n, w x ∂σ := integral_pos_of_continuous_pos_toSphere hw_cont hw_pos
  have hvar := integral_norm_sub_avg_sq_mul_eq (continuous_coe_sphereTangentEquiv_mgradient hK)
    hw_cont hw_pos
  have hnorm_Y : (∫ x : Sph n, ‖Y x‖ ^ 2 * w x ∂σ) =
      ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * w x ∂σ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [Y]; rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map])
  have hpinq := mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_rpow hn hK hK3 h0 hcurv
  rw [integral_rpow_innerSupportFun_smul_gradient_eq hn hK h0 p, norm_smul,
    Real.norm_of_nonneg hc_pos.le, mul_pow] at hpinq
  let M : Euc n := ∫ x : Sph n, w x • Y x ∂σ
  let W : ℝ := ∫ x : Sph n, w x ∂σ
  have hI2_le : (∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * w x ∂σ) ≤
      ((n + 1 + p : ℝ) / (n : ℝ)) * ‖M‖ ^ 2 / W := by
    have hdiv := div_le_div_of_nonneg_right hpinq hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
    refine hdiv.trans (le_of_eq ?_); dsimp only [M, W, w, Y, h, σ]
    field_simp [hc_pos.ne', hW_pos.ne']
  change (∫ x : Sph n, ‖Y x - W⁻¹ • M‖ ^ 2 * w x ∂σ) ≤ ((p + 1) / (n : ℝ)) * ‖M‖ ^ 2 / W
  rw [hvar, hnorm_Y]
  have hsub_eq : ((n + 1 + p : ℝ) / (n : ℝ)) * ‖M‖ ^ 2 / W - ‖M‖ ^ 2 / W =
      ((p + 1) / (n : ℝ)) * ‖M‖ ^ 2 / W := by field_simp [hn_pos.ne', hW_pos.ne']; ring
  linarith

/-- **Isotropic $L^p$-Minkowski Uniqueness**: for every `n : ℕ`, `-(n + 1 : ℝ) < p`, and any
`C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$, `0 ∈ interior K`, $\mathcal{K}(x) = h(x)^{1 - p}$ on
$\mathbb{S}^n$, and either `Convex.barycenter K = 0` or `p ≤ -1`, `K` is an origin-centered
Euclidean ball. -/
theorem eq_closedBall_of_gaussCurvature_eq_rpow (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : -(n + 1 : ℝ) < p)
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - p))
    (hcond : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∨ p ≤ -1) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hcond.elim (eq_closedBall_fin_one_of_barycenter_eq_zero hK h0) fun _ ↦ by
      norm_num at hp; linarith
  · let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhp_cont : Continuous (fun x : Sph n ↦ K.innerSupportFun x.1 ^ p) :=
      (contMDiff_rpow_innerSupportFun hK h0 p).continuous
    have hhp_pos : ∀ x : Sph n, 0 < K.innerSupportFun x.1 ^ p := fun x ↦
      Real.rpow_pos_of_pos (innerSupportFun_pos_of_zero_mem_interior h0 x) p
    rcases hcond with hbary | hp1
    · have hcent := (integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero hK h0).mpr hbary
      simp_rw [coneVolume_eq_rpow_of_gaussCurvature_eq_rpow h0 hcurv] at hcent
      have hpinq := mul_integral_norm_sq_mgradient_le_of_gaussCurvature_eq_rpow hn hK hK3 h0 hcurv
      rw [hcent, norm_zero, zero_pow two_ne_zero, zero_div] at hpinq
      have hint_nonpos := nonpos_of_mul_nonpos_right hpinq (div_pos (by linarith) hn_pos)
      have hall := eq_zero_of_continuous_nonneg_integral_nonpos
        ((continuous_norm_sq_mgradient_innerSupportFun hK).mul hhp_cont)
        (fun x ↦ mul_nonneg (sq_nonneg _) (hhp_pos x).le) hint_nonpos
      refine eq_closedBall_of_mgradient_innerSupportFun_eq_zero hn hK h0 fun x ↦ ?_
      have hx := (mul_eq_zero.mp (hall x)).resolve_right (hhp_pos x).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · let Y (x : Sph n) : Euc n := (sphereTangentEquiv x (mgradient (𝓡 n) h x) : Euc n)
      let avg : Euc n := (∫ y : Sph n, K.innerSupportFun y.1 ^ p ∂σ)⁻¹ •
        ∫ y : Sph n, K.innerSupportFun y.1 ^ p • Y y ∂σ
      have hvar_le :=
        integral_norm_sq_sub_avg_le_of_gaussCurvature_eq_rpow hn hK hK3 h0 hp hcurv
      have hW_pos := integral_pos_of_continuous_pos_toSphere hhp_cont hhp_pos
      have hrhs_nonpos :
          ((p + 1) / (n : ℝ)) * ‖∫ x : Sph n, K.innerSupportFun x.1 ^ p • Y x ∂σ‖ ^ 2 /
            (∫ x : Sph n, K.innerSupportFun x.1 ^ p ∂σ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le) (sq_nonneg _)) hW_pos.le
      have hall := eq_zero_of_continuous_nonneg_integral_nonpos
        ((((continuous_coe_sphereTangentEquiv_mgradient hK).sub continuous_const).norm.pow 2).mul
          hhp_cont) (fun x ↦ mul_nonneg (sq_nonneg _) (hhp_pos x).le) (hvar_le.trans hrhs_nonpos)
      have hY_eq (x : Sph n) : Y x = avg := by
        have hx := (mul_eq_zero.mp (hall x)).resolve_right (hhp_pos x).ne'
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
      have havg_zero : avg = 0 := by
        by_contra hne; let u := unitDir hne
        have horth : ⟪u.1, Y u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (sphereTangentEquiv u (mgradient (𝓡 n) h u)).2
        rw [hY_eq u] at horth; change ⟪‖avg‖⁻¹ • avg, avg⟫_ℝ = 0 at horth
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at horth
        linarith [mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (pow_pos (norm_pos_iff.mpr hne) 2)]
      refine eq_closedBall_of_mgradient_innerSupportFun_eq_zero hn hK h0 fun x ↦ ?_
      apply (sphereTangentEquiv x).injective; apply Subtype.ext
      rw [map_zero, Submodule.coe_zero]; exact (hY_eq x).trans havg_zero

/-- **Unit-Ball Specialization of Isotropic $L^p$-Minkowski Uniqueness (`p ≠ n + 1`)**: under the
hypotheses of `eq_closedBall_of_gaussCurvature_eq_rpow`, if in addition
`p ≠ (n + 1 : ℝ)`, then the radius is `1` and `K = unitBall (n + 1)`. -/
theorem eq_unitBall_of_gaussCurvature_eq_rpow (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : -(n + 1 : ℝ) < p) (hp_ne : p ≠ (n + 1 : ℝ))
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - p))
    (hcond : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∨ p ≤ -1) :
    K = unitBall (n + 1) ∧ (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 1 ∧
      frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 1 := by
  obtain ⟨r, hr, hK_eq, _, _⟩ := eq_closedBall_of_gaussCurvature_eq_rpow hK hK3 h0 hp hcurv hcond
  let x₀ := northPole n; have hx₀ := hcurv x₀
  have hsupp_r : (ConvexBody.closedBall (0 : Euc n) r hr.le).innerSupportFun x₀.1 = r := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
    simp [norm_eq_of_mem_sphere x₀]
  rw [hK_eq, gaussCurvature_closedBall_zero hr x₀, hsupp_r, ← Real.rpow_natCast r n,
    ← Real.rpow_neg hr.le] at hx₀
  have hlog := congrArg Real.log hx₀; rw [Real.log_rpow hr, Real.log_rpow hr] at hlog
  have hlog_zero : Real.log r = 0 :=
    (mul_eq_zero.mp (by linarith : (p - (n + 1 : ℝ)) * Real.log r = 0)).resolve_left
      (sub_ne_zero.mpr hp_ne)
  have hr_one : r = 1 :=
    ((Real.log_eq_zero.mp hlog_zero).resolve_left hr.ne').resolve_right (by linarith)
  subst hr_one; have hK_unit : K = unitBall (n + 1) := hK_eq.trans (unitBall_def (n + 1)).symm
  exact ⟨hK_unit, by rw [hK_unit, coe_unitBall],
    by rw [hK_unit, coe_unitBall, frontier_closedBall 0 one_ne_zero]⟩

/-- **Power-of-Gauss-Curvature Soliton Uniqueness ($\mathcal{K}^\alpha = h$)**: for `1 ≤ n`,
$\alpha \in (\frac{1}{n + 2}, \frac{1}{2}]$, and any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$
with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K` solving
$\mathcal{K}(x)^\alpha = h(x)$ on $\mathbb{S}^n$, `K = unitBall (n + 1)`. -/
theorem eq_unitBall_of_gaussCurvature_rpow_eq_innerSupportFun (hn : 1 ≤ n)
    (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {α : ℝ} (hα_lo : 1 / (n + 2 : ℝ) < α) (hα_hi : α ≤ 1 / 2)
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x ^ α = K.innerSupportFun x.1) :
    K = unitBall (n + 1) ∧ (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 1 ∧
      frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 1 := by
  have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hα_pos : 0 < α := (div_pos zero_lt_one hn2_pos).trans hα_lo
  let p : ℝ := 1 - α⁻¹
  have hp_lo : -(n + 1 : ℝ) < p := by
    have hinv_lt : α⁻¹ < (n + 2 : ℝ) := by rwa [one_div, inv_lt_comm₀ hn2_pos hα_pos] at hα_lo
    dsimp only [p]; linarith
  have hp_hi : p ≤ -1 := by
    have h := inv_anti₀ hα_pos hα_hi; norm_num at h; dsimp only [p]; linarith
  have hp_ne : p ≠ (n + 1 : ℝ) := by
    linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr (by omega)]
  refine eq_unitBall_of_gaussCurvature_eq_rpow hK hK3 h0 hp_lo hp_ne (fun x ↦ ?_) (Or.inr hp_hi)
  have hx := congrArg (fun t : ℝ ↦ t ^ α⁻¹) (hcurv x)
  rw [Real.rpow_rpow_inv (hK.gaussCurvature_pos x).le hα_pos.ne'] at hx; simpa [p] using hx

end IsotropicLpMinkowski

/-! ### Section 3: Jörgens--Calabi--Pogorelov theorem ($\mathcal{K} = h^{n+2}$) -/

section CalabiTheorem

/-- **Jörgens--Calabi--Pogorelov Ellipsoid Theorem**: for every `n : ℕ` and any `C²_+` convex body
`K` in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$ and
`0 ∈ interior K`, if $\mathcal{K}(x) = h(x)^{n + 2}$ on $\mathbb{S}^n$, then `K` is an
origin-symmetric unimodular ellipsoid `ellipsoidOfPosDef hS_sym hS_pos` with $\det S = 1$. -/
theorem isEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2)) :
    Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧ K.IsOriginSymmetric ∧
      ∃ (S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (hS_sym : S.IsSymmetric)
        (hS_pos : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 → 0 < ⟪v, S v⟫_ℝ),
        LinearMap.det S = 1 ∧ K = ellipsoidOfPosDef hS_sym hS_pos ∧
          ∀ z : EuclideanSpace ℝ (Fin (n + 1)), K.innerSupportFun z = Real.sqrt ⟪z, S z⟫_ℝ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsupp : ∀ x : Sph 0, K.innerSupportFun x.1 = 1 := fun x ↦ by
      have hpos := innerSupportFun_pos_of_zero_mem_interior h0 x
      have hinv := inv_gaussCurvature_eq_principalRadiiSymm_top K x
      rw [principalRadiiSymm_zero, hcurv x] at hinv
      have hsq : K.innerSupportFun x.1 ^ 2 = 1 := inv_eq_one.mp hinv; nlinarith
    obtain ⟨_, hK_ball, _, _⟩ := eq_closedBall_of_innerSupportFun_eq_const h0 hsupp
    have hK_unit : K = unitBall 1 := hK_ball.trans (unitBall_def 1).symm
    let S : Euc 0 →ₗ[ℝ] Euc 0 := LinearMap.id
    have hS_sym : S.IsSymmetric := fun _ _ ↦ rfl
    have hS_pos : ∀ v : Euc 0, v ≠ 0 → 0 < ⟪v, S v⟫_ℝ := fun v hv ↦ by
      rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hv) 2
    have hK_ell : K = ellipsoidOfPosDef hS_sym hS_pos := by
      rw [hK_unit, eq_iff_innerSupportFun_eq]; ext z
      rw [innerSupportFun_unitBall, innerSupportFun_ellipsoidOfPosDef, LinearMap.id_apply,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    refine ⟨hK_ell ▸ isEllipsoid_ellipsoidOfPosDef hS_sym hS_pos,
      hK_ell ▸ isOriginSymmetric_ellipsoidOfPosDef hS_sym hS_pos,
      S, hS_sym, hS_pos, LinearMap.det_id, hK_ell, fun z ↦ ?_⟩
    rw [hK_ell, innerSupportFun_ellipsoidOfPosDef]
  · let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    have hcurv_rpow : ∀ x : Sph n,
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - (-(n + 1 : ℝ))) := fun x ↦ by
      rw [hcurv x, show 1 - (-(n + 1 : ℝ)) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hcent : ∫ x : Sph n, (K.innerSupportFun x.1 * principalRadiiSymm n K x) •
        gradient K.innerSupportFun x.1 ∂σ = 0 := by
      simp_rw [coneVolume_eq_rpow_of_gaussCurvature_eq_rpow h0 hcurv_rpow]
      rw [integral_rpow_innerSupportFun_smul_gradient_eq hn hK h0 (-(n + 1 : ℝ)),
        add_neg_cancel, zero_div, zero_smul]
    have hlog_zero :
        (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) =
          fun _ ↦ 0 := funext fun y ↦ by
      rw [hcurv y, div_self (pow_ne_zero (n + 2)
        (innerSupportFun_pos_of_zero_mem_interior h0 y).ne'), Real.log_one]
    have haff : (∫ x : Sph n, ((n : ℝ) * ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
          K.innerSupportFun x.1 * laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) *
        (K.innerSupportFun x.1 * principalRadiiSymm n K x) ∂σ) = 0 := by
      rw [← integral_inner_gradient_coneVolume_mgradient_log_eq hK hK3 h0]
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_); dsimp only [Pi.zero_apply]
      rw [hlog_zero, mgradient_const, Pi.zero_apply, map_zero, Submodule.coe_zero,
        inner_zero_right, zero_mul]
    exact isUnimodularEllipsoid_of_forall_exists_inner_gradient_eq hK h0 hcurv
      (forall_exists_inner_gradient_eq_of_affine_eq_zero hn hK hK3 h0 hcent haff)

/-- **Jörgens--Calabi--Pogorelov Origin-Ellipsoid Corollary**: under the hypotheses of
`isEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow`, `K` satisfies
`ConvexBody.IsOriginEllipsoid`. -/
theorem isOriginEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcurv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2)) :
    K.IsOriginEllipsoid := by
  obtain ⟨_, _, S, hS_sym, hS_pos, _, hK_eq, _⟩ :=
    isEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow hK hK3 h0 hcurv
  exact hK_eq ▸ isOriginEllipsoid_ellipsoidOfPosDef (S := S) hS_sym hS_pos

end CalabiTheorem

/-! ### Section 4: Concrete `[Nontrivial]` and sharpness witnesses -/

section Witnesses

variable {n : ℕ}

/-- **Positive Witness on `unitBall (n + 1)`**: the Euclidean unit ball is `C^∞_+`, has
`0 ∈ interior` and `Convex.barycenter = 0`, and simultaneously solves $\mathcal{K} = h$,
$\mathcal{K} = h^{1 - p}$ for every `p : ℝ`, and $\mathcal{K} = h^{n + 2}$ on $\mathbb{S}^n$. -/
theorem unitBall_gaussCurvature_eq_rpow_witness :
    let K := unitBall (n + 1)
    K.IsC2Plus ∧
      ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.gaussCurvature x = K.innerSupportFun x.1) ∧
      (∀ (p : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - p)) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2)) := by
  intro K
  have hsmooth : ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
    rw [show K.innerSupportFun = fun z : Euc n ↦ ‖z‖ from funext (innerSupportFun_unitBall (n + 1))]
    exact fun z hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt
  have hbary : Convex.barycenter (K : Set (Euc n)) = 0 :=
    Convex.barycenter_eq_zero_of_neg_eq (by rw [coe_unitBall]; ext z; simp)
  refine ⟨isC2Plus_unitBall (n + 1), hsmooth, zero_mem_interior_unitBall (n + 1), hbary,
    fun x ↦ ?_, fun p x ↦ ?_, fun x ↦ ?_⟩
  · rw [gaussCurvature_unitBall, innerSupportFun_unitBall, norm_eq_of_mem_sphere x]
  · rw [gaussCurvature_unitBall, innerSupportFun_unitBall, norm_eq_of_mem_sphere x, Real.one_rpow]
  · rw [gaussCurvature_unitBall, innerSupportFun_unitBall, norm_eq_of_mem_sphere x, one_pow]

/-- **Critical Scale-Invariant Exponent Witness (`p = n + 1`)**: the centered ball of radius `2`
satisfies all hypotheses of `eq_closedBall_of_gaussCurvature_eq_rpow` at `p = n + 1`,
while `K ≠ unitBall (n + 1)`, confirming sharpness of `p ≠ (n + 1 : ℝ)` in
`eq_unitBall_of_gaussCurvature_eq_rpow`. -/
theorem closedBall_two_gaussCurvature_eq_rpow_critical_witness :
    let K := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2
      (by norm_num : (0 : ℝ) ≤ 2)
    K.IsC2Plus ∧
      ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - (n + 1 : ℝ))) ∧
      K ≠ unitBall (n + 1) := by
  intro K; have h2 : (0 : ℝ) < 2 := two_pos
  have hsupp (z : Euc n) : K.innerSupportFun z = (2 : ℝ) * ‖z‖ := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
    simp [InnerProductSpace.toDual_apply_apply]
  have hsmooth : ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
    rw [show K.innerSupportFun = fun z : Euc n ↦ (2 : ℝ) * ‖z‖ from funext hsupp]
    exact contDiffOn_const.mul (fun z hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt)
  have h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)) := by
    rw [coe_closedBall, mem_interior_iff_mem_nhds]; exact Metric.closedBall_mem_nhds 0 h2
  have hbary : Convex.barycenter (K : Set (Euc n)) = 0 :=
    Convex.barycenter_eq_zero_of_neg_eq (by rw [coe_closedBall]; ext z; simp)
  refine ⟨IsC2Plus.closedBall 0 h2, hsmooth, h0, hbary, fun x ↦ ?_, fun heq ↦ ?_⟩
  · change (ConvexBody.closedBall (0 : Euc n) 2 h2.le).gaussCurvature x = _
    rw [gaussCurvature_closedBall_zero h2 x, hsupp, norm_eq_of_mem_sphere x, mul_one,
      show 1 - (n + 1 : ℝ) = -(n : ℝ) by ring, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  · have hval := congrArg (fun L : ConvexBody (Euc n) ↦ L.innerSupportFun (northPole n).1) heq
    rw [hsupp, innerSupportFun_unitBall, norm_eq_of_mem_sphere (northPole n), mul_one] at hval
    norm_num at hval

/-- **Critical Centro-Affine Endpoint Witness (`p = -(n + 1)`, `1 ≤ n`)**: there exists a
`C^∞_+` origin-symmetric ellipsoid `K` with `0 ∈ interior K` and `Convex.barycenter K = 0`
solving $\mathcal{K} = h^{n + 2} = h^{1 - (-(n + 1))}$ on $\mathbb{S}^n$ that is not an Euclidean
ball of any radius, confirming both non-vacuity of
`isEllipsoid_of_gaussCurvature_eq_innerSupportFun_pow` and sharpness of
`-(n + 1 : ℝ) < p` in `eq_closedBall_of_gaussCurvature_eq_rpow`. -/
theorem exists_not_ball_gaussCurvature_eq_rpow_boundary_witness (hn : 1 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))), K.IsC2Plus ∧
      ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (n + 2)) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - (-(n + 1 : ℝ)))) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r := by
  obtain ⟨K, hK, hK_inf, h0, hsym, _, hcurv, hnotball⟩ := exists_unimodular_ellipsoid_not_ball hn
  refine ⟨K, hK, hK_inf, h0, Convex.barycenter_eq_zero_of_neg_eq hsym.neg_coe, hcurv,
    fun x ↦ ?_, hnotball⟩
  rw [hcurv x, show 1 - (-(n + 1 : ℝ)) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- **Off-Center Translation Witness at `p = 1`**: the shifted unit ball
$K = \frac{1}{2} e_0 + \overline{B}(0, 1)$ is `C^∞_+`, contains `0` in its interior, and solves
$\mathcal{K}(x) = 1 = h(x)^{1 - 1}$ with $1 > -(n + 1)$, yet has nonzero barycenter and is not an
origin-centered ball of any radius, confirming sharpness of `Convex.barycenter K = 0 ∨ p ≤ -1` in
`eq_closedBall_of_gaussCurvature_eq_rpow`. -/
theorem shifted_unitBall_gaussCurvature_eq_rpow_one_not_centered_witness :
    let a : EuclideanSpace ℝ (Fin (n + 1)) :=
      (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0
    let K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) := a +ᵥ unitBall (n + 1)
    K.IsC2Plus ∧
      ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      -(n + 1 : ℝ) < (1 : ℝ) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.gaussCurvature x = K.innerSupportFun x.1 ^ (1 - (1 : ℝ))) ∧
      Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ 0 ∧
      ¬ ∃ r : ℝ, 0 < r ∧ (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r := by
  intro a K; let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have ha_norm : ‖a‖ = 1 / 2 := by
    dsimp only [a]; rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 0, mul_one]; norm_num
  have hsupp : K.innerSupportFun = fun z : Euc n ↦ ⟪a, z⟫_ℝ + ‖z‖ := by
    ext z; rw [innerSupportFun_vadd, innerSupportFun_unitBall]
  have hsmooth : ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
    rw [hsupp]
    exact (innerSL ℝ a).contDiff.contDiffOn.add (fun z hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt)
  have hcoe : (K : Set (Euc n)) = Metric.closedBall a 1 := by
    rw [coe_vadd, coe_unitBall]; ext y; simp [dist_eq_norm, sub_eq_add_neg]
  have h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)) := by
    rw [hcoe, mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun y hy ↦ Metric.mem_closedBall.mpr ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy; rw [dist_eq_norm]; linarith [norm_sub_le y a]
  have hbary_ne : Convex.barycenter (K : Set (Euc n)) ≠ 0 := by
    dsimp only [K]
    rw [coe_vadd, Convex.barycenter_vadd_of_isCompact (unitBall (n + 1)).isCompact
      ⟨0, zero_mem_interior_unitBall (n + 1)⟩ a,
      Convex.barycenter_eq_zero_of_neg_eq (by rw [coe_unitBall]; ext z; simp), add_zero]
    exact norm_ne_zero_iff.mp (by rw [ha_norm]; norm_num)
  refine ⟨(isC2Plus_unitBall (n + 1)).vadd a, hsmooth, h0,
    by linarith [Nat.cast_nonneg (α := ℝ) n], fun x ↦ ?_, hbary_ne, fun ⟨_, _, hball⟩ ↦
      hbary_ne (hball ▸ Convex.barycenter_eq_zero_of_neg_eq (by ext z; simp))⟩
  dsimp only [K]; rw [unitBall_def, sub_self, Real.rpow_zero]
  simp [gaussCurvature_vadd_closedBall a zero_lt_one x]

end Witnesses

end Papers.arxiv_2304_12839
