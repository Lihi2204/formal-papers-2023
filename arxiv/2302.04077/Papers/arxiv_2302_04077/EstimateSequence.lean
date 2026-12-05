/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Nesterov Estimate Sequences for Composite Optimization

Composite Nesterov estimate-sequence theory from Appendix B of Ang, De Sterck, and Vavasis
(`arXiv:2302.04077`) on complete real Hilbert spaces under standard Lean axioms.

## Main declarations

* `smoothQuadOverestimator`, `compositeQuadOverestimator`, `apply_le_smoothQuadOverestimator`,
  `compositeObj_le_compositeQuadOverestimator`, `isMinOn_compositeQuadOverestimator_proxGradStep`,
  `existsUnique_isMinOn_compositeQuadOverestimator`, `gradMapping_eq_smul_sub_proxGradStep`,
  `compositeObj_proxGradStep_add_gradMapping_le`, `literal_quadModel_counterexample`.
* `IsEstimateSequenceOn`, `IsEstimateSequence`, `estimateLambda`, `estimatePhi`,
  `tendsto_estimateLambda_atTop_zero`, `convexOn_estimatePhi`, `isEstimateSequenceOn_estimatePhi`.
* `canonicalGamma`, `canonicalZ`, `canonicalPhiBar`, `estimatePhi_canonical_eq`,
  `hasFDerivAt_estimatePhi_canonical`, `isLeast_range_estimatePhi_canonical`.
* `sub_le_mul_estimateLambda_of_isEstimateSequenceOn`, `rate_bound_of_isEstimateSequenceOn`.
* `fastAlpha`, `fastGammaSeq`, `fastAlphaSeq`, `not_summable_fastAlphaSeq`,
  `estimateLambda_fastAlphaSeq_le`, `estimateLambda_fastAlphaSeq_lt`,
  `estimateLambda_fastAlphaSeq_lt_shifted`, `literal_lambda_rate_counterexample`.

## Source correspondence & errata

`appendix_FMGProx.tex` (`arXiv:2302.04077`):
`\label{eqn:f_model}`, `\label{Def0}`–`\label{Def2}`, Lemmas B.1–B.3, and Theorem B.4.
Errata: `(eqn:f_model)`/`(eqn:F_Model)`/`(eqn:g)` divide by `L` instead of multiplying by `L`
(`literal_quadModel_counterexample`), and Theorem B.4 (`lines 447–459, 567, 588–603`) counts `k`
steps instead of `k + 1` and mis-factors the linear `k` term (`literal_lambda_rate_counterexample`).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Quadratic over-estimator models, proximal-gradient minimizer, and erratum -/

section ModelDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth quadratic over-estimator `f y + ⟪grad_f y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2`. -/
def smoothQuadOverestimator (f : H → ℝ) (grad_f : H → H) (L : ℝ) (y x : H) : ℝ :=
  f y + ⟪grad_f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2
theorem smoothQuadOverestimator_def (f : H → ℝ) (grad_f : H → H) (L : ℝ) (y : H) :
    smoothQuadOverestimator f grad_f L y =
      fun x ↦ f y + ⟪grad_f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by rfl
@[simp, grind =] theorem smoothQuadOverestimator_apply (f : H → ℝ) (grad_f : H → H) (L : ℝ)
    (y x : H) : smoothQuadOverestimator f grad_f L y x =
      f y + ⟪grad_f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by rfl
theorem smoothQuadOverestimator_self (f : H → ℝ) (grad_f : H → H) (L : ℝ) (y : H) :
    smoothQuadOverestimator f grad_f L y y = f y := by simp

/-- Nonsmooth composite quadratic over-estimator `m_k(x; y) + (ψ x).toReal` centered at `y`. -/
def compositeQuadOverestimator (f : H → ℝ) (grad_f : H → H) (ψ : H → EReal) (L : ℝ)
    (y x : H) : ℝ := smoothQuadOverestimator f grad_f L y x + (ψ x).toReal
theorem compositeQuadOverestimator_def (f : H → ℝ) (grad_f : H → H) (ψ : H → EReal) (L : ℝ)
    (y : H) : compositeQuadOverestimator f grad_f ψ L y =
      fun x ↦ smoothQuadOverestimator f grad_f L y x + (ψ x).toReal := by rfl
@[simp, grind =] theorem compositeQuadOverestimator_apply (f : H → ℝ) (grad_f : H → H)
    (ψ : H → EReal) (L : ℝ) (y x : H) : compositeQuadOverestimator f grad_f ψ L y x =
      smoothQuadOverestimator f grad_f L y x + (ψ x).toReal := by rfl
theorem compositeQuadOverestimator_coe (f : H → ℝ) (grad_f : H → H) (g : H → ℝ) (L : ℝ) (y x : H) :
    compositeQuadOverestimator f grad_f (fun z ↦ (g z : EReal)) L y x =
      smoothQuadOverestimator f grad_f L y x + g x := by simp
theorem compositeQuadOverestimator_self (f : H → ℝ) (grad_f : H → H) (ψ : H → EReal) (L : ℝ)
    (y : H) : compositeQuadOverestimator f grad_f ψ L y y = TauCeti.compositeObj f ψ y := by
  rw [compositeQuadOverestimator_apply, smoothQuadOverestimator_self, TauCeti.compositeObj_def]

/-- Under `HasLipschitzGrad L f grad_f`, `smoothQuadOverestimator` globally majorizes `f`. -/
theorem apply_le_smoothQuadOverestimator {f : H → ℝ} {grad_f : H → H} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (y x : H) :
    f x ≤ smoothQuadOverestimator f grad_f L y x :=
  hf.apply_le_add_inner_add_div_norm_sq y x

/-- Under `HasLipschitzGrad L f grad_f`, `compositeQuadOverestimator` majorizes `compositeObj`
on `{x | ψ x ≠ ⊤}`. -/
theorem compositeObj_le_compositeQuadOverestimator {f : H → ℝ} {grad_f : H → H}
    {ψ : H → EReal} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad_f) (y : H) {x : H}
    (_hx : ψ x ≠ ⊤) :
    TauCeti.compositeObj f ψ x ≤ compositeQuadOverestimator f grad_f ψ L y x := by
  rw [TauCeti.compositeObj_def, compositeQuadOverestimator_apply]
  linarith [apply_le_smoothQuadOverestimator hf y x]

/-- At stepsize `(γ : ℝ) = 1 / L` (`0 < L`), `gradMapping` equals `L • (y - proxGradStep y)`. -/
theorem gradMapping_eq_smul_sub_proxGradStep (grad_f : H → H) (ψ : H → EReal)
    {L : ℝ} {γ : ℝ≥0} (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (y : H) :
    TauCeti.gradMapping grad_f ψ γ y = L • (y - TauCeti.proxGradStep grad_f ψ γ y) := by
  rw [TauCeti.gradMapping_of_pos grad_f ψ (NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hL)) y,
    hγ, one_div, inv_inv]
end ModelDefs

section ProxMinimizer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Subdifferential optimality `gradMapping grad_f ψ γ y ∈ (grad_f y + ·) '' ∂ψ(xStar)`. -/
theorem gradMapping_mem_add_subdifferential_proxGradStep (grad_f : H → H) {ψ : H → EReal}
    {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ) (y : H) :
    TauCeti.gradMapping grad_f ψ γ y ∈ (fun q ↦ grad_f y + q) ''
      TauCeti.subdifferential (innerₗ H) ψ (TauCeti.proxGradStep grad_f ψ γ y) :=
  ⟨TauCeti.gradMapping grad_f ψ γ y - grad_f y,
    TauCeti.gradMapping_sub_mem_subdifferential grad_f hψ hlsc hconv hγ y,
    by dsimp only; rw [add_comm, sub_add_cancel]⟩

/-- Quadratic growth of `compositeQuadOverestimator` around `xStar = proxGradStep grad_f ψ γ y`. -/
theorem compositeQuadOverestimator_proxGradStep_add_le (f : H → ℝ) (grad_f : H → H)
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (y : H)
    {x : H} (hx : ψ x ≠ ⊤) :
    let xStar := TauCeti.proxGradStep grad_f ψ γ y
    compositeQuadOverestimator f grad_f ψ L y xStar + L / 2 * ‖x - xStar‖ ^ 2 ≤
      compositeQuadOverestimator f grad_f ψ L y x := by
  dsimp only; set xStar := TauCeti.proxGradStep grad_f ψ γ y
  have hsub : L • (y - xStar) - grad_f y ∈ TauCeti.subdifferential (innerₗ H) ψ xStar := by
    dsimp only [xStar]; rw [← gradMapping_eq_smul_sub_proxGradStep grad_f ψ hL hγ y]
    exact TauCeti.gradMapping_sub_mem_subdifferential grad_f hψ hlsc hconv
      (NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hL)) y
  have hψ_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hx
  rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right,
    real_inner_comm (y - xStar) (x - xStar), real_inner_comm (grad_f y) (x - xStar)] at hψ_le
  have hnorm : ‖x - y‖ ^ 2 - ‖xStar - y‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * ⟪y - xStar, x - xStar⟫_ℝ := by
    rw [show x - y = (x - xStar) - (y - xStar) by abel, norm_sub_sq_real, norm_sub_rev xStar y,
      real_inner_comm (y - xStar) (x - xStar)]; ring
  have hgrad : ⟪grad_f y, x - y⟫_ℝ - ⟪grad_f y, xStar - y⟫_ℝ = ⟪grad_f y, x - xStar⟫_ℝ := by
    rw [← inner_sub_right, show (x - y) - (xStar - y) = x - xStar by abel]
  have hL_norm : L / 2 * ‖x - y‖ ^ 2 - L / 2 * ‖xStar - y‖ ^ 2 =
      L / 2 * ‖x - xStar‖ ^ 2 - L * ⟪y - xStar, x - xStar⟫_ℝ := by
    linear_combination (L / 2) * hnorm
  simp only [compositeQuadOverestimator_apply, smoothQuadOverestimator_apply]; linarith

/-- `proxGradStep grad_f ψ γ y` minimizes `compositeQuadOverestimator` over `{x | ψ x ≠ ⊤}`. -/
theorem isMinOn_compositeQuadOverestimator_proxGradStep (f : H → ℝ) (grad_f : H → H)
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (y : H) :
    IsMinOn (compositeQuadOverestimator f grad_f ψ L y) {x | ψ x ≠ ⊤}
      (TauCeti.proxGradStep grad_f ψ γ y) :=
  isMinOn_iff.2 fun x hx ↦ by
    have hle := compositeQuadOverestimator_proxGradStep_add_le f grad_f hψ hlsc hconv hL hγ y hx
    dsimp only at hle
    linarith [show 0 ≤ L / 2 * ‖x - TauCeti.proxGradStep grad_f ψ γ y‖ ^ 2 by positivity]

/-- Unique minimization of `compositeQuadOverestimator` on `{x | ψ x ≠ ⊤}`. -/
theorem existsUnique_isMinOn_compositeQuadOverestimator (f : H → ℝ) (grad_f : H → H)
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (y : H) :
    ∃! xStar : H, xStar ∈ {x | ψ x ≠ ⊤} ∧
      IsMinOn (compositeQuadOverestimator f grad_f ψ L y) {x | ψ x ≠ ⊤} xStar := by
  let xStar := TauCeti.proxGradStep grad_f ψ γ y
  have hxStar_dom : ψ xStar ≠ ⊤ := TauCeti.apply_proxGradStep_ne_top grad_f hψ hlsc hconv
    (NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hL)) y
  refine ⟨xStar, ⟨hxStar_dom,
    isMinOn_compositeQuadOverestimator_proxGradStep f grad_f hψ hlsc hconv hL hγ y⟩, ?_⟩
  rintro x ⟨hx_dom, hxmin⟩; by_contra hne
  have hqg := compositeQuadOverestimator_proxGradStep_add_le f grad_f hψ hlsc hconv hL hγ y hx_dom
  dsimp only at hqg
  linarith [isMinOn_iff.1 hxmin xStar hxStar_dom,
    mul_pos (half_pos hL) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))]

/-- Model majorization at `xStar = proxGradStep` under `HasLipschitzGrad L f grad_f`. -/
theorem compositeObj_proxGradStep_le_compositeQuadOverestimator {f : H → ℝ} {grad_f : H → H}
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (y : H) :
    TauCeti.compositeObj f ψ (TauCeti.proxGradStep grad_f ψ γ y) ≤
      compositeQuadOverestimator f grad_f ψ L y (TauCeti.proxGradStep grad_f ψ γ y) :=
  compositeObj_le_compositeQuadOverestimator hf y (TauCeti.apply_proxGradStep_ne_top grad_f hψ
    hlsc hconv (NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hL)) y)

/-- Three-point proximal lower bound: for convex `L`-smooth `f` (`0 < L`, `(γ : ℝ) = 1 / L`) and
`ψ x ≠ ⊤`, `F(xStar) + ⟪G(y), x - y⟫ + 1 / (2 * L) * ‖G(y)‖ ^ 2 ≤ F(x)`. -/
theorem compositeObj_proxGradStep_add_gradMapping_le {f : H → ℝ} {grad_f : H → H}
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f grad_f) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L)
    (y : H) {x : H} (hx : ψ x ≠ ⊤) :
    TauCeti.compositeObj f ψ (TauCeti.proxGradStep grad_f ψ γ y) +
        ⟪TauCeti.gradMapping grad_f ψ γ y, x - y⟫_ℝ +
        1 / (2 * L) * ‖TauCeti.gradMapping grad_f ψ γ y‖ ^ 2 ≤
      TauCeti.compositeObj f ψ x := by
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (hγ ▸ one_div_pos.2 hL)
  set xStar := TauCeti.proxGradStep grad_f ψ γ y; set g_y := TauCeti.gradMapping grad_f ψ γ y
  have ha0 : f xStar + (ψ xStar).toReal ≤
      f y + ⟪grad_f y, xStar - y⟫_ℝ + L / 2 * ‖xStar - y‖ ^ 2 + (ψ xStar).toReal := by
    simpa only [TauCeti.compositeObj_def, compositeQuadOverestimator_apply,
      smoothQuadOverestimator_apply] using
      compositeObj_proxGradStep_le_compositeQuadOverestimator hψ hlsc hconv hf_lip hL hγ y
  have hf_supp := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt y) x
  have hψ_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential grad_f hψ hlsc hconv hγ_pos y) hx
  rw [innerₗ_apply_apply, inner_sub_right, real_inner_comm g_y (x - xStar),
    real_inner_comm (grad_f y) (x - xStar)] at hψ_le
  have hdisp : xStar - y = -((1 / L) • g_y) := by
    have hstep := TauCeti.proxGradStep_eq_sub_smul_gradMapping grad_f ψ hγ_pos y
    rw [hγ] at hstep; change xStar = y - (1 / L) • g_y at hstep; rw [hstep]; abel
  have hinner_g : ⟪g_y, x - xStar⟫_ℝ = ⟪g_y, x - y⟫_ℝ + (1 / L) * ‖g_y‖ ^ 2 := by
    rw [show x - xStar = (x - y) - (xStar - y) by abel, hdisp, sub_neg_eq_add, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_disp : L / 2 * ‖xStar - y‖ ^ 2 = 1 / (2 * L) * ‖g_y‖ ^ 2 := by
    rw [hdisp, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L), mul_pow]
    have : L ≠ 0 := hL.ne'; field_simp
  have hgrad_cancel : ⟪grad_f y, xStar - y⟫_ℝ - ⟪grad_f y, x - y⟫_ℝ + ⟪grad_f y, x - xStar⟫_ℝ =
      0 := by
    rw [← inner_sub_right, ← inner_add_right,
      show (xStar - y) - (x - y) + (x - xStar) = (0 : H) by abel, inner_zero_right]
  have hsq_split : (1 / L) * ‖g_y‖ ^ 2 - 1 / (2 * L) * ‖g_y‖ ^ 2 = 1 / (2 * L) * ‖g_y‖ ^ 2 := by
    have : L ≠ 0 := hL.ne'; field_simp; ring
  rw [hinner_g] at hψ_le; rw [hnorm_disp] at ha0
  rw [TauCeti.compositeObj_def f ψ xStar, TauCeti.compositeObj_def f ψ x]; linarith

/-- Counterexample on `ℝ` with `f(x) = 2x^2`, `g = 0`, `L = 4`, `y = 1`: the literal `1 / (2 * L)`
model has unique minimizer `-15` with `M_lit(-15) = -30 < 450 = f(-15)`. -/
theorem literal_quadModel_counterexample :
    let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2; let grad_f : ℝ → ℝ := fun x ↦ 4 * x
    let L : ℝ := 4; let y : ℝ := 1
    let m_lit : ℝ → ℝ := fun x ↦ f y + ⟪grad_f y, x - y⟫_ℝ + 1 / (2 * L) * ‖x - y‖ ^ 2
    StrongConvexOn univ 4 f ∧ TauCeti.HasLipschitzGrad L f grad_f ∧
      IsMinOn m_lit univ (-15 : ℝ) ∧ (∀ x : ℝ, IsMinOn m_lit univ x → x = -15) ∧
      m_lit (-15) = -30 ∧ f (-15) = 450 ∧ m_lit (-15) < f (-15) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · exact strongConvexOn_iff_convex.2 ((convexOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by
      simp only [Real.norm_eq_abs, sq_abs]; ring)
  · refine ⟨by norm_num, fun x ↦ (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).hasFDerivAt).congr_fderiv
      (by ext; simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial]; ring), fun x y ↦ ?_⟩
    simp only [Real.norm_eq_abs]
    rw [show 4 * x - 4 * y = 4 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
  · rw [isMinOn_univ_iff]; intro x
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x + 15)]
  · intro x hmin; have hx := isMinOn_univ_iff.1 hmin (-15)
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hx
    nlinarith [sq_nonneg (x + 15)]
  · simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; norm_num
  · simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; norm_num
end ProxMinimizer

/-! ### 2. Nesterov estimate sequences and recursive construction -/

section EstimateDefs
variable {H : Type*}
/-- Domain-localized Nesterov estimate sequence `(φ, lam)` for `F` on `S ⊆ H`. -/
def IsEstimateSequenceOn (S : Set H) (F φ₀ : H → ℝ) (φ : ℕ → H → ℝ) (lam : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ lam k) ∧ Tendsto lam atTop (𝓝 0) ∧
    ∀ k, ∀ x ∈ S, φ k x ≤ (1 - lam k) * F x + lam k * φ₀ x
theorem isEstimateSequenceOn_def (S : Set H) (F φ₀ : H → ℝ) (φ : ℕ → H → ℝ) (lam : ℕ → ℝ) :
    IsEstimateSequenceOn S F φ₀ φ lam = ((∀ k, 0 ≤ lam k) ∧ Tendsto lam atTop (𝓝 0) ∧
      ∀ k, ∀ x ∈ S, φ k x ≤ (1 - lam k) * F x + lam k * φ₀ x) := by rfl
@[simp, grind =] theorem isEstimateSequenceOn_iff {S : Set H} {F φ₀ : H → ℝ} {φ : ℕ → H → ℝ}
    {lam : ℕ → ℝ} : IsEstimateSequenceOn S F φ₀ φ lam ↔ (∀ k, 0 ≤ lam k) ∧
      Tendsto lam atTop (𝓝 0) ∧ ∀ k, ∀ x ∈ S, φ k x ≤ (1 - lam k) * F x + lam k * φ₀ x := by rfl
/-- Global Nesterov estimate sequence `(φ, lam)` on `H`, i.e., `IsEstimateSequenceOn univ`. -/
def IsEstimateSequence (F φ₀ : H → ℝ) (φ : ℕ → H → ℝ) (lam : ℕ → ℝ) : Prop :=
  IsEstimateSequenceOn univ F φ₀ φ lam
theorem isEstimateSequence_def (F φ₀ : H → ℝ) (φ : ℕ → H → ℝ) (lam : ℕ → ℝ) :
    IsEstimateSequence F φ₀ φ lam = IsEstimateSequenceOn univ F φ₀ φ lam := by rfl
@[simp, grind =] theorem isEstimateSequence_iff {F φ₀ : H → ℝ} {φ : ℕ → H → ℝ} {lam : ℕ → ℝ} :
    IsEstimateSequence F φ₀ φ lam ↔ (∀ k, 0 ≤ lam k) ∧ Tendsto lam atTop (𝓝 0) ∧
      ∀ k x, φ k x ≤ (1 - lam k) * F x + lam k * φ₀ x := by simp [isEstimateSequence_def]
end EstimateDefs

/-- Multiplicative decay sequence `λ^0 = 1`, `λ^{k + 1} = (1 - α^k) λ^k`. -/
def estimateLambda (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - α k) * estimateLambda α k
@[simp, grind =] theorem estimateLambda_zero (α : ℕ → ℝ) : estimateLambda α 0 = 1 := by rfl
@[simp, grind =] theorem estimateLambda_succ (α : ℕ → ℝ) (k : ℕ) :
    estimateLambda α (k + 1) = (1 - α k) * estimateLambda α k := by rfl
theorem estimateLambda_def (α : ℕ → ℝ) (k : ℕ) :
    estimateLambda α k = Nat.casesOn k 1 (fun m ↦ (1 - α m) * estimateLambda α m) := by
  cases k <;> rfl
/-- Closed-form finite product formula `estimateLambda α k = ∏ i ∈ Finset.range k, (1 - α i)`. -/
theorem estimateLambda_eq_prod (α : ℕ → ℝ) (k : ℕ) :
    estimateLambda α k = ∏ i ∈ Finset.range k, (1 - α i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [estimateLambda_succ, ih, Finset.prod_range_succ, mul_comm]
/-- Strict positivity `0 < estimateLambda α k` whenever `α i < 1` for all `i`. -/
theorem estimateLambda_pos {α : ℕ → ℝ} (hα : ∀ i, α i < 1) (k : ℕ) : 0 < estimateLambda α k := by
  rw [estimateLambda_eq_prod]; exact Finset.prod_pos fun i _ ↦ sub_pos.2 (hα i)
/-- Nonnegativity `0 ≤ estimateLambda α k` whenever `α i ≤ 1` for all `i`. -/
theorem estimateLambda_nonneg {α : ℕ → ℝ} (hα : ∀ i, α i ≤ 1) (k : ℕ) :
    0 ≤ estimateLambda α k := by
  rw [estimateLambda_eq_prod]; exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hα i)
/-- Strict monotone decrease of `estimateLambda α` when `α k ∈ Ioo 0 1` for all `k`. -/
theorem strictAnti_estimateLambda {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Ioo 0 1) :
    StrictAnti (estimateLambda α) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [estimateLambda_succ]; nlinarith [estimateLambda_pos (fun i ↦ (hα i).2) k, (hα k).1]
/-- Convergence `estimateLambda α k → 0` when `α k ∈ Ioo 0 1` for all `k` and `¬ Summable α`. -/
theorem tendsto_estimateLambda_atTop_zero {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Ioo 0 1)
    (hsum : ¬ Summable α) : Tendsto (estimateLambda α) atTop (𝓝 0) := by
  have hnonneg : ∀ k, 0 ≤ estimateLambda α k :=
    fun k ↦ (estimateLambda_pos (fun i ↦ (hα i).2) k).le
  have hle_exp : ∀ k, estimateLambda α k ≤ Real.exp (-∑ i ∈ Finset.range k, α i) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [estimateLambda_succ, Finset.sum_range_succ, neg_add, Real.exp_add, mul_comm (Real.exp _)]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-α k)]) ih
        (hnonneg k) (Real.exp_nonneg _)
  have hdiv : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, α i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i ↦ (hα i).1.le).1 hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)) hnonneg hle_exp

section EstimatePhi
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Recursive composite lower-model sequence `φ^0 = φ₀`,
`φ^{k + 1}(x) = (1 - α^k) φ^k(x) + α^k (F(x̃^k) + ⟪g^k, x - y^k⟫ + 1 / (2 L) ‖g^k‖ ^ 2)`. -/
def estimatePhi (F : H → ℝ) (L : ℝ) (φ₀ : H → ℝ) (α : ℕ → ℝ) (y xTilde gSeq : ℕ → H) :
    ℕ → H → ℝ
  | 0, x => φ₀ x
  | k + 1, x => (1 - α k) * estimatePhi F L φ₀ α y xTilde gSeq k x +
      α k * (F (xTilde k) + ⟪gSeq k, x - y k⟫_ℝ + 1 / (2 * L) * ‖gSeq k‖ ^ 2)
@[simp, grind =] theorem estimatePhi_zero (F : H → ℝ) (L : ℝ) (φ₀ : H → ℝ) (α : ℕ → ℝ)
    (y xTilde gSeq : ℕ → H) (x : H) : estimatePhi F L φ₀ α y xTilde gSeq 0 x = φ₀ x := by rfl
@[simp, grind =] theorem estimatePhi_succ (F : H → ℝ) (L : ℝ) (φ₀ : H → ℝ) (α : ℕ → ℝ)
    (y xTilde gSeq : ℕ → H) (k : ℕ) (x : H) :
    estimatePhi F L φ₀ α y xTilde gSeq (k + 1) x =
      (1 - α k) * estimatePhi F L φ₀ α y xTilde gSeq k x +
        α k * (F (xTilde k) + ⟪gSeq k, x - y k⟫_ℝ + 1 / (2 * L) * ‖gSeq k‖ ^ 2) := by rfl
theorem estimatePhi_def (F : H → ℝ) (L : ℝ) (φ₀ : H → ℝ) (α : ℕ → ℝ)
    (y xTilde gSeq : ℕ → H) (k : ℕ) :
    estimatePhi F L φ₀ α y xTilde gSeq k = Nat.casesOn k φ₀ (fun m x ↦
      (1 - α m) * estimatePhi F L φ₀ α y xTilde gSeq m x +
        α m * (F (xTilde m) + ⟪gSeq m, x - y m⟫_ℝ + 1 / (2 * L) * ‖gSeq m‖ ^ 2)) := by
  cases k <;> rfl
/-- Convexity of `φ₀` is preserved across all iterates `estimatePhi ... k` when `α k ∈ Icc 0 1`. -/
theorem convexOn_estimatePhi {F : H → ℝ} {L : ℝ} {φ₀ : H → ℝ} {α : ℕ → ℝ}
    {y xTilde gSeq : ℕ → H} (hφ₀ : ConvexOn ℝ univ φ₀) (hα : ∀ k, α k ∈ Icc 0 1) (k : ℕ) :
    ConvexOn ℝ univ (estimatePhi F L φ₀ α y xTilde gSeq k) := by
  induction k with
  | zero => exact hφ₀
  | succ k ih =>
    have haff : ConvexOn ℝ univ
        (fun x : H ↦ F (xTilde k) + ⟪gSeq k, x - y k⟫_ℝ + 1 / (2 * L) * ‖gSeq k‖ ^ 2) :=
      ((LinearMap.convexOn (innerₗ H (gSeq k)) convex_univ).add
        (convexOn_const (F (xTilde k) - ⟪gSeq k, y k⟫_ℝ + 1 / (2 * L) * ‖gSeq k‖ ^ 2)
          convex_univ)).congr fun x _ ↦ by
        simp only [Pi.add_apply, innerₗ_apply_apply, inner_sub_right]; ring
    exact ((ih.smul (sub_nonneg.2 (hα k).2)).add (haff.smul (hα k).1)).congr fun x _ ↦ by
      simp [estimatePhi_succ, smul_eq_mul]
/-- Abstract recursive construction of an estimate sequence on `S` from supporting lower bounds. -/
theorem isEstimateSequenceOn_estimatePhi_of_lowerBound {S : Set H} {F : H → ℝ} {L : ℝ}
    {φ₀ : H → ℝ} {α : ℕ → ℝ} {y xTilde gSeq : ℕ → H} (hα : ∀ k, α k ∈ Ioo 0 1)
    (hsum : ¬ Summable α) (hlow : ∀ k, ∀ x ∈ S,
      F (xTilde k) + ⟪gSeq k, x - y k⟫_ℝ + 1 / (2 * L) * ‖gSeq k‖ ^ 2 ≤ F x) :
    IsEstimateSequenceOn S F φ₀ (estimatePhi F L φ₀ α y xTilde gSeq) (estimateLambda α) := by
  refine ⟨fun k ↦ (estimateLambda_pos (fun i ↦ (hα i).2) k).le,
    tendsto_estimateLambda_atTop_zero hα hsum, fun k ↦ ?_⟩
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx; rw [estimatePhi_succ, estimateLambda_succ]
    linarith [mul_le_mul_of_nonneg_left (ih x hx) (sub_nonneg.2 (hα k).2.le),
      mul_le_mul_of_nonneg_left (hlow k x hx) (hα k).1.le]
/-- Composite proximal-gradient construction of a Nesterov estimate sequence on `{x | ψ x ≠ ⊤}`. -/
theorem isEstimateSequenceOn_estimatePhi [CompleteSpace H] {f : H → ℝ} {grad_f : H → H}
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} {φ₀ : H → ℝ} {α : ℕ → ℝ} {y xTilde gSeq : ℕ → H}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f grad_f) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L)
    (hα : ∀ k, α k ∈ Ioo 0 1) (hsum : ¬ Summable α)
    (hxTilde : ∀ k, xTilde k = TauCeti.proxGradStep grad_f ψ γ (y k))
    (hgSeq : ∀ k, gSeq k = TauCeti.gradMapping grad_f ψ γ (y k)) :
    IsEstimateSequenceOn {x | ψ x ≠ ⊤} (TauCeti.compositeObj f ψ) φ₀
      (estimatePhi (TauCeti.compositeObj f ψ) L φ₀ α y xTilde gSeq) (estimateLambda α) :=
  isEstimateSequenceOn_estimatePhi_of_lowerBound hα hsum fun k _ hx ↦ by
    rw [hxTilde k, hgSeq k]
    exact compositeObj_proxGradStep_add_gradMapping_le hψ hlsc hconv hf_conv hf_lip hL hγ (y k) hx
/-- Real-valued regularizer specialization (`g : H → ℝ`) yielding a global `IsEstimateSequence`. -/
theorem isEstimateSequence_estimatePhi_coe [CompleteSpace H] {f g : H → ℝ} {grad_f : H → H}
    {L : ℝ} {γ : ℝ≥0} {φ₀ : H → ℝ} {α : ℕ → ℝ} {y xTilde gSeq : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f grad_f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (hα : ∀ k, α k ∈ Ioo 0 1) (hsum : ¬ Summable α)
    (hxTilde : ∀ k, xTilde k = TauCeti.proxGradStep grad_f (fun z ↦ (g z : EReal)) γ (y k))
    (hgSeq : ∀ k, gSeq k = TauCeti.gradMapping grad_f (fun z ↦ (g z : EReal)) γ (y k)) :
    IsEstimateSequence (fun x ↦ f x + g x) φ₀
      (estimatePhi (fun x ↦ f x + g x) L φ₀ α y xTilde gSeq) (estimateLambda α) := by
  let ψ : H → EReal := fun z ↦ (g z : EReal)
  have hψ_lsc := continuous_coe_real_ereal.comp_lowerSemicontinuous hg_lsc
    EReal.coe_strictMono.monotone
  have hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := by
    simpa only [ψ, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
  have hES := isEstimateSequenceOn_estimatePhi (φ₀ := φ₀) (TauCeti.isProper_coe g) hψ_lsc
    hψ_conv hf_conv hf_lip hL hγ hα hsum hxTilde hgSeq
  rw [show TauCeti.compositeObj f ψ = fun x ↦ f x + g x from
    funext fun x ↦ TauCeti.compositeObj_coe f g x] at hES
  exact isEstimateSequence_iff.2 ⟨hES.1, hES.2.1, fun k x ↦ hES.2.2 k x (EReal.coe_ne_top (g x))⟩
end EstimatePhi

/-! ### 3. Canonical quadratic closed form of `estimatePhi` -/

/-- Canonical curvature sequence `γ^0 = γ₀`, `γ^{k + 1} = (1 - α^k) γ^k`. -/
def canonicalGamma (γ₀ : ℝ) (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 => (1 - α k) * canonicalGamma γ₀ α k
@[simp, grind =] theorem canonicalGamma_zero (γ₀ : ℝ) (α : ℕ → ℝ) :
    canonicalGamma γ₀ α 0 = γ₀ := by rfl
@[simp, grind =] theorem canonicalGamma_succ (γ₀ : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    canonicalGamma γ₀ α (k + 1) = (1 - α k) * canonicalGamma γ₀ α k := by rfl
theorem canonicalGamma_def (γ₀ : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    canonicalGamma γ₀ α k =
      Nat.casesOn k γ₀ (fun m ↦ (1 - α m) * canonicalGamma γ₀ α m) := by cases k <;> rfl

/-- Factorization `canonicalGamma γ₀ α k = estimateLambda α k * γ₀`. -/
theorem canonicalGamma_eq_mul_estimateLambda (γ₀ : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    canonicalGamma γ₀ α k = estimateLambda α k * γ₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [canonicalGamma_succ, ih, estimateLambda_succ, mul_assoc]

/-- Strict positivity of `canonicalGamma γ₀ α k` when `0 < γ₀` and `α i < 1` for all `i`. -/
theorem canonicalGamma_pos {γ₀ : ℝ} {α : ℕ → ℝ} (hγ₀ : 0 < γ₀) (hα : ∀ i, α i < 1) (k : ℕ) :
    0 < canonicalGamma γ₀ α k := by
  rw [canonicalGamma_eq_mul_estimateLambda]; exact mul_pos (estimateLambda_pos hα k) hγ₀

section CanonicalVectors
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical quadratic center sequence `z^0 = z₀`, `z^{k + 1} = z^k - (α^k / γ^{k + 1}) • g^k`. -/
def canonicalZ (z₀ : H) (γ₀ : ℝ) (α : ℕ → ℝ) (gSeq : ℕ → H) : ℕ → H
  | 0 => z₀
  | k + 1 => canonicalZ z₀ γ₀ α gSeq k - (α k / canonicalGamma γ₀ α (k + 1)) • gSeq k
@[simp, grind =] theorem canonicalZ_zero (z₀ : H) (γ₀ : ℝ) (α : ℕ → ℝ) (gSeq : ℕ → H) :
    canonicalZ z₀ γ₀ α gSeq 0 = z₀ := by rfl
@[simp, grind =] theorem canonicalZ_succ (z₀ : H) (γ₀ : ℝ) (α : ℕ → ℝ) (gSeq : ℕ → H) (k : ℕ) :
    canonicalZ z₀ γ₀ α gSeq (k + 1) =
      canonicalZ z₀ γ₀ α gSeq k - (α k / canonicalGamma γ₀ α (k + 1)) • gSeq k := by rfl
theorem canonicalZ_def (z₀ : H) (γ₀ : ℝ) (α : ℕ → ℝ) (gSeq : ℕ → H) (k : ℕ) :
    canonicalZ z₀ γ₀ α gSeq k = Nat.casesOn k z₀
      (fun m ↦ canonicalZ z₀ γ₀ α gSeq m - (α m / canonicalGamma γ₀ α (m + 1)) • gSeq m) := by
  cases k <;> rfl

/-- Canonical minimum-value sequence `φ̄^k` of the quadratic estimate functions `φ^k`. -/
def canonicalPhiBar (F_init L γ₀ : ℝ) (α : ℕ → ℝ) (z₀ : H) (y : ℕ → H)
    (F_tilde : ℕ → ℝ) (gSeq : ℕ → H) : ℕ → ℝ
  | 0 => F_init
  | k + 1 =>
    (1 - α k) * canonicalPhiBar F_init L γ₀ α z₀ y F_tilde gSeq k + α k * F_tilde k +
      (α k / 2) * (1 / L - α k / canonicalGamma γ₀ α (k + 1)) * ‖gSeq k‖ ^ 2 +
      α k * ⟪gSeq k, canonicalZ z₀ γ₀ α gSeq k - y k⟫_ℝ
@[simp, grind =] theorem canonicalPhiBar_zero (F_init L γ₀ : ℝ) (α : ℕ → ℝ) (z₀ : H) (y : ℕ → H)
    (F_tilde : ℕ → ℝ) (gSeq : ℕ → H) :
    canonicalPhiBar F_init L γ₀ α z₀ y F_tilde gSeq 0 = F_init := by rfl
@[simp, grind =] theorem canonicalPhiBar_succ (F_init L γ₀ : ℝ) (α : ℕ → ℝ) (z₀ : H) (y : ℕ → H)
    (F_tilde : ℕ → ℝ) (gSeq : ℕ → H) (k : ℕ) :
    canonicalPhiBar F_init L γ₀ α z₀ y F_tilde gSeq (k + 1) =
      (1 - α k) * canonicalPhiBar F_init L γ₀ α z₀ y F_tilde gSeq k + α k * F_tilde k +
        (α k / 2) * (1 / L - α k / canonicalGamma γ₀ α (k + 1)) * ‖gSeq k‖ ^ 2 +
        α k * ⟪gSeq k, canonicalZ z₀ γ₀ α gSeq k - y k⟫_ℝ := by rfl
theorem canonicalPhiBar_def (F_init L γ₀ : ℝ) (α : ℕ → ℝ) (z₀ : H) (y : ℕ → H)
    (F_tilde : ℕ → ℝ) (gSeq : ℕ → H) (k : ℕ) :
    canonicalPhiBar F_init L γ₀ α z₀ y F_tilde gSeq k = Nat.casesOn k F_init (fun m ↦
      (1 - α m) * canonicalPhiBar F_init L γ₀ α z₀ y F_tilde gSeq m + α m * F_tilde m +
        (α m / 2) * (1 / L - α m / canonicalGamma γ₀ α (m + 1)) * ‖gSeq m‖ ^ 2 +
        α m * ⟪gSeq m, canonicalZ z₀ γ₀ α gSeq m - y m⟫_ℝ) := by cases k <;> rfl

/-- Closed-form quadratic identity `φ^k(x) = φ̄^k + γ^k / 2 * ‖x - z^k‖ ^ 2`. -/
theorem estimatePhi_canonical_eq (F : H → ℝ) {F_init L γ₀ : ℝ} {α : ℕ → ℝ} (z₀ : H)
    (y xTilde gSeq : ℕ → H) (hγ₀ : 0 < γ₀) (hα : ∀ i, α i < 1) (k : ℕ) (x : H) :
    estimatePhi F L (fun u ↦ F_init + γ₀ / 2 * ‖u - z₀‖ ^ 2) α y xTilde gSeq k x =
      canonicalPhiBar F_init L γ₀ α z₀ y (fun m ↦ F (xTilde m)) gSeq k +
        canonicalGamma γ₀ α k / 2 * ‖x - canonicalZ z₀ γ₀ α gSeq k‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [estimatePhi_succ, ih, canonicalPhiBar_succ]
    set γk1 := canonicalGamma γ₀ α (k + 1); set zk := canonicalZ z₀ γ₀ α gSeq k
    have hγk1_ne : γk1 ≠ 0 := (canonicalGamma_pos hγ₀ hα (k + 1)).ne'
    have hγ_step : (1 - α k) * (canonicalGamma γ₀ α k / 2) = γk1 / 2 := by
      dsimp only [γk1]; rw [canonicalGamma_succ]; ring
    have hnorm_z : ‖x - canonicalZ z₀ γ₀ α gSeq (k + 1)‖ ^ 2 =
        ‖x - zk‖ ^ 2 + 2 * (α k / γk1) * ⟪gSeq k, x - zk⟫_ℝ + (α k / γk1) ^ 2 * ‖gSeq k‖ ^ 2 := by
      have hsplit : x - canonicalZ z₀ γ₀ α gSeq (k + 1) = (x - zk) + (α k / γk1) • gSeq k := by
        dsimp only [zk, γk1]; rw [canonicalZ_succ]; abel
      rw [hsplit, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_comm (x - zk) (gSeq k)]; ring
    have hquad : γk1 / 2 * ‖x - canonicalZ z₀ γ₀ α gSeq (k + 1)‖ ^ 2 =
        γk1 / 2 * ‖x - zk‖ ^ 2 + α k * ⟪gSeq k, x - zk⟫_ℝ +
          α k ^ 2 / (2 * γk1) * ‖gSeq k‖ ^ 2 := by rw [hnorm_z]; field_simp
    have hinner_diff : ⟪gSeq k, x - y k⟫_ℝ - ⟪gSeq k, x - zk⟫_ℝ = ⟪gSeq k, zk - y k⟫_ℝ := by
      rw [← inner_sub_right, show (x - y k) - (x - zk) = zk - y k by abel]
    have hL_coeff : α k * (1 / (2 * L) * ‖gSeq k‖ ^ 2) - α k ^ 2 / (2 * γk1) * ‖gSeq k‖ ^ 2 =
        (α k / 2) * (1 / L - α k / γk1) * ‖gSeq k‖ ^ 2 := by
      rw [show (1 : ℝ) / (2 * L) = (1 / 2) * (1 / L) by rw [one_div_mul_one_div_rev, mul_comm L 2]]
      ring
    linear_combination ‖x - zk‖ ^ 2 * hγ_step + hL_coeff + α k * hinner_diff - hquad

/-- Fréchet derivative of `estimatePhi` equals `innerSL ℝ (γ^k • (x - z^k))`. -/
theorem hasFDerivAt_estimatePhi_canonical (F : H → ℝ) {F_init L γ₀ : ℝ} {α : ℕ → ℝ} (z₀ : H)
    (y xTilde gSeq : ℕ → H) (hγ₀ : 0 < γ₀) (hα : ∀ i, α i < 1) (k : ℕ) (x : H) :
    HasFDerivAt (estimatePhi F L (fun u ↦ F_init + γ₀ / 2 * ‖u - z₀‖ ^ 2) α y xTilde gSeq k)
      (innerSL ℝ (canonicalGamma γ₀ α k • (x - canonicalZ z₀ γ₀ α gSeq k))) x := by
  rw [funext (estimatePhi_canonical_eq F z₀ y xTilde gSeq hγ₀ hα k)]
  set zk := canonicalZ z₀ γ₀ α gSeq k; set γk := canonicalGamma γ₀ α k
  have hd_norm := ((hasStrictFDerivAt_norm_sq (x - zk)).hasFDerivAt.const_mul (γk / 2)).comp x
    ((hasFDerivAt_id x).sub (hasFDerivAt_const zk x))
  refine ((hasFDerivAt_const _ x).add hd_norm).congr_fderiv ?_
  ext v; simp only [zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, sub_zero, innerSL_apply_apply, nsmul_eq_mul, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul]; ring

/-- `canonicalPhiBar` is the global minimum value of `estimatePhi` (attained at `canonicalZ`). -/
theorem isLeast_range_estimatePhi_canonical (F : H → ℝ) {F_init L γ₀ : ℝ} {α : ℕ → ℝ} (z₀ : H)
    (y xTilde gSeq : ℕ → H) (hγ₀ : 0 < γ₀) (hα : ∀ i, α i < 1) (k : ℕ) :
    IsLeast
      (range (estimatePhi F L (fun u ↦ F_init + γ₀ / 2 * ‖u - z₀‖ ^ 2) α y xTilde gSeq k))
      (canonicalPhiBar F_init L γ₀ α z₀ y (fun m ↦ F (xTilde m)) gSeq k) := by
  refine ⟨⟨canonicalZ z₀ γ₀ α gSeq k, ?_⟩, ?_⟩
  · rw [estimatePhi_canonical_eq F z₀ y xTilde gSeq hγ₀ hα k]; simp
  · rintro _ ⟨x, rfl⟩; rw [estimatePhi_canonical_eq F z₀ y xTilde gSeq hγ₀ hα k]
    linarith [mul_nonneg (half_pos (canonicalGamma_pos hγ₀ hα k)).le
      (sq_nonneg ‖x - canonicalZ z₀ γ₀ α gSeq k‖)]
end CanonicalVectors

/-! ### 4. Abstract suboptimality rate bound from an estimate sequence -/

section RateBound
variable {H : Type*} [NormedAddCommGroup H]
/-- Suboptimality bound `F(x^k) - F(x^*) ≤ λ^k (F(x^0) - F(x^*) + γ₀ / 2 * ‖x^0 - x^*‖ ^ 2)`. -/
theorem sub_le_mul_estimateLambda_of_isEstimateSequenceOn {S : Set H} {F : H → ℝ} {γ₀ : ℝ}
    {φ : ℕ → H → ℝ} {lam φBar : ℕ → ℝ} {x : ℕ → H} {xStar : H}
    (hES : IsEstimateSequenceOn S F (fun z ↦ F (x 0) + γ₀ / 2 * ‖z - x 0‖ ^ 2) φ lam)
    (hxStar : xStar ∈ S) (hF_le : ∀ k, F (x k) ≤ φBar k)
    (hφBar_le : ∀ k, ∀ z ∈ S, φBar k ≤ φ k z) (k : ℕ) :
    F (x k) - F xStar ≤ lam k * (F (x 0) - F xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2) := by
  have h1 : F (x k) ≤ φ k xStar := (hF_le k).trans (hφBar_le k xStar hxStar)
  have h2 := hES.2.2 k xStar hxStar
  dsimp only at h2; rw [norm_sub_rev xStar (x 0)] at h2; linarith
/-- Suboptimality sandwich and objective convergence `F(x^k) → F(x^*)` on `S`. -/
theorem rate_bound_of_isEstimateSequenceOn {S : Set H} {F : H → ℝ} {γ₀ : ℝ}
    {φ : ℕ → H → ℝ} {lam φBar : ℕ → ℝ} {x : ℕ → H} {xStar : H}
    (hES : IsEstimateSequenceOn S F (fun z ↦ F (x 0) + γ₀ / 2 * ‖z - x 0‖ ^ 2) φ lam)
    (hxStar : xStar ∈ S) (hxStar_min : ∀ z ∈ S, F xStar ≤ F z)
    (hx : ∀ k, x k ∈ S ∧ F (x k) ≤ φBar k ∧ ∀ z ∈ S, φBar k ≤ φ k z) :
    (∀ k, 0 ≤ F (x k) - F xStar ∧
      F (x k) - F xStar ≤ lam k * (F (x 0) - F xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2)) ∧
      Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F xStar)) := by
  have hnonneg : ∀ k, 0 ≤ F (x k) - F xStar := fun k ↦ sub_nonneg.2 (hxStar_min (x k) (hx k).1)
  have hupper := sub_le_mul_estimateLambda_of_isEstimateSequenceOn hES hxStar
    (fun k ↦ (hx k).2.1) (fun k ↦ (hx k).2.2)
  refine ⟨fun k ↦ ⟨hnonneg k, hupper k⟩, ?_⟩
  have hlim0 : Tendsto (fun k ↦ lam k * (F (x 0) - F xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      hES.2.1.mul_const (F (x 0) - F xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2)
  have hsub0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0 hnonneg hupper
  simpa only [sub_add_cancel, zero_add] using hsub0.add_const (F xStar)
end RateBound

/-! ### 5. Optimal $\mathcal{O}(1 / k^2)$ decay of $\lambda^k$ and erratum counterexample -/

/-- Positive root `(-γ + √(γ ^ 2 + 4 * L * γ)) / (2 * L)` of `L * α ^ 2 = (1 - α) * γ`. -/
def fastAlpha (L γ : ℝ) : ℝ := (-γ + √(γ ^ 2 + 4 * L * γ)) / (2 * L)
theorem fastAlpha_def (L γ : ℝ) :
    fastAlpha L γ = (-γ + √(γ ^ 2 + 4 * L * γ)) / (2 * L) := by rfl
@[simp, grind =] theorem fastAlpha_zero_right (L : ℝ) : fastAlpha L 0 = 0 := by simp [fastAlpha_def]
@[simp, grind =] theorem fastAlpha_zero_left (γ : ℝ) : fastAlpha 0 γ = 0 := by simp [fastAlpha_def]
/-- Coupled Nesterov curvature sequence `γ^0 = γ₀`, `γ^{k + 1} = (1 - fastAlpha L γ^k) * γ^k`. -/
def fastGammaSeq (L γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 => (1 - fastAlpha L (fastGammaSeq L γ₀ k)) * fastGammaSeq L γ₀ k
/-- Coupled Nesterov extrapolation stepsize sequence `α^k = fastAlpha L (fastGammaSeq L γ₀ k)`. -/
def fastAlphaSeq (L γ₀ : ℝ) (k : ℕ) : ℝ := fastAlpha L (fastGammaSeq L γ₀ k)
theorem fastAlphaSeq_def (L γ₀ : ℝ) (k : ℕ) :
    fastAlphaSeq L γ₀ k = fastAlpha L (fastGammaSeq L γ₀ k) := by rfl
@[simp, grind =] theorem fastGammaSeq_zero (L γ₀ : ℝ) : fastGammaSeq L γ₀ 0 = γ₀ := by rfl
@[simp, grind =] theorem fastGammaSeq_succ (L γ₀ : ℝ) (k : ℕ) :
    fastGammaSeq L γ₀ (k + 1) = (1 - fastAlphaSeq L γ₀ k) * fastGammaSeq L γ₀ k := by rfl
theorem fastGammaSeq_def (L γ₀ : ℝ) (k : ℕ) :
    fastGammaSeq L γ₀ k =
      Nat.casesOn k γ₀ (fun m ↦ (1 - fastAlphaSeq L γ₀ m) * fastGammaSeq L γ₀ m) := by
  cases k <;> rfl
/-- `fastGammaSeq L γ₀` coincides with `canonicalGamma γ₀ (fastAlphaSeq L γ₀)`. -/
theorem fastGammaSeq_eq_canonicalGamma (L γ₀ : ℝ) (k : ℕ) :
    fastGammaSeq L γ₀ k = canonicalGamma γ₀ (fastAlphaSeq L γ₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fastGammaSeq_succ, canonicalGamma_succ, ih]
/-- For `0 < L` and `0 < γ`, `fastAlpha L γ ∈ Ioo 0 1`. -/
theorem fastAlpha_mem_Ioo {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) : fastAlpha L γ ∈ Ioo 0 1 := by
  rw [fastAlpha_def, mem_Ioo]
  have hdisc_gt : γ < √(γ ^ 2 + 4 * L * γ) := by rw [Real.lt_sqrt hγ.le]; nlinarith
  have hdisc_lt : √(γ ^ 2 + 4 * L * γ) < γ + 2 * L := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
/-- Quadratic balance `L * (fastAlpha L γ) ^ 2 = (1 - fastAlpha L γ) * γ` (`0 < L`, `0 ≤ γ`). -/
theorem mul_sq_fastAlpha_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) :
    L * (fastAlpha L γ) ^ 2 = (1 - fastAlpha L γ) * γ := by
  rw [fastAlpha_def]; set s := √(γ ^ 2 + 4 * L * γ)
  have hs_sq : s ^ 2 = γ ^ 2 + 4 * L * γ := Real.sq_sqrt (by positivity)
  have hL_ne : L ≠ 0 := hL.ne'
  have hexp : (-γ + s) ^ 2 = 2 * γ ^ 2 - 2 * γ * s + 4 * L * γ := by linear_combination hs_sq
  calc
    L * ((-γ + s) / (2 * L)) ^ 2 = (-γ + s) ^ 2 / (4 * L) := by field_simp; ring
    _ = (2 * γ ^ 2 - 2 * γ * s + 4 * L * γ) / (4 * L) := by rw [hexp]
    _ = (1 - (-γ + s) / (2 * L)) * γ := by field_simp; ring
/-- Uniqueness of the positive root of `L * α ^ 2 = (1 - α) * γ` (`0 < L`, `0 ≤ γ`, `0 < α`). -/
theorem eq_fastAlpha_of_mul_sq_eq {L γ α : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ) (hα : 0 < α)
    (heq : L * α ^ 2 = (1 - α) * γ) : α = fastAlpha L γ := by
  have hsq : (2 * L * α + γ) ^ 2 = γ ^ 2 + 4 * L * γ := by nlinarith
  rw [fastAlpha_def, ← hsq, Real.sqrt_sq (by positivity)]; have : L ≠ 0 := hL.ne'; field_simp; ring
/-- Positivity of `fastGammaSeq L γ₀ k` for all `k` when `0 < L` and `0 < γ₀`. -/
theorem fastGammaSeq_pos {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) (k : ℕ) :
    0 < fastGammaSeq L γ₀ k := by
  induction k with
  | zero => exact hγ₀
  | succ k ih => rw [fastGammaSeq_succ]; exact mul_pos (sub_pos.2 (fastAlpha_mem_Ioo hL ih).2) ih
/-- Every `fastAlphaSeq L γ₀ k` lies in `Ioo 0 1` when `0 < L` and `0 < γ₀`. -/
theorem fastAlphaSeq_mem_Ioo {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) (k : ℕ) :
    fastAlphaSeq L γ₀ k ∈ Ioo 0 1 := fastAlpha_mem_Ioo hL (fastGammaSeq_pos hL hγ₀ k)
/-- Stepwise quadratic balance `L * (fastAlphaSeq L γ₀ k) ^ 2 = fastGammaSeq L γ₀ (k + 1)`. -/
theorem mul_sq_fastAlphaSeq_eq_fastGammaSeq_succ {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀)
    (k : ℕ) : L * (fastAlphaSeq L γ₀ k) ^ 2 = fastGammaSeq L γ₀ (k + 1) := by
  rw [fastGammaSeq_succ, fastAlphaSeq_def]
  exact mul_sq_fastAlpha_eq hL (fastGammaSeq_pos hL hγ₀ k).le

private lemma inv_sqrt_estimateLambda_fastAlphaSeq_step {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀)
    (k : ℕ) : let lam := estimateLambda (fastAlphaSeq L γ₀); let r := √(γ₀ / L)
    1 / 2 * r < 1 / √(lam (k + 1)) - 1 / √(lam k) ∧
      1 / √(lam (k + 1)) - 1 / √(lam k) < r ∧ fastAlphaSeq L γ₀ k = r * √(lam (k + 1)) := by
  intro lam r; have hα_mem := fastAlphaSeq_mem_Ioo hL hγ₀
  have hlam_k : 0 < lam k := estimateLambda_pos (fun i ↦ (hα_mem i).2) k
  have hlam_k1 : 0 < lam (k + 1) := estimateLambda_pos (fun i ↦ (hα_mem i).2) (k + 1)
  have hlam_lt : lam (k + 1) < lam k := strictAnti_estimateLambda hα_mem (Nat.lt_succ_self k)
  set θk := 1 / √(lam k); set θk1 := 1 / √(lam (k + 1))
  have hsk : 0 < √(lam k) := Real.sqrt_pos.2 hlam_k
  have hsk1 : 0 < √(lam (k + 1)) := Real.sqrt_pos.2 hlam_k1
  have hθk_pos : 0 < θk := div_pos zero_lt_one hsk
  have hθk1_pos : 0 < θk1 := div_pos zero_lt_one hsk1
  have hθ_lt : θk < θk1 := one_div_lt_one_div_of_lt hsk1 (Real.sqrt_lt_sqrt hlam_k1.le hlam_lt)
  have hbal := mul_sq_fastAlphaSeq_eq_fastGammaSeq_succ hL hγ₀ k
  rw [fastGammaSeq_eq_canonicalGamma, canonicalGamma_eq_mul_estimateLambda] at hbal
  have hα_sq : (fastAlphaSeq L γ₀ k) ^ 2 = (r * √(lam (k + 1))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hγ₀.le hL.le), Real.sq_sqrt hlam_k1.le]
    have : L ≠ 0 := hL.ne'; field_simp at hbal ⊢; linarith
  have hα_eq : fastAlphaSeq L γ₀ k = r * √(lam (k + 1)) := by
    nlinarith [(hα_mem k).1, mul_nonneg (Real.sqrt_nonneg (γ₀ / L)) hsk1.le,
      sq_nonneg (fastAlphaSeq L γ₀ k - r * √(lam (k + 1)))]
  have hθ_sq_diff : (θk1 + θk) * (θk1 - θk) = θk1 * r := by
    have hstep : lam (k + 1) = (1 - r * √(lam (k + 1))) * lam k := hα_eq ▸ estimateLambda_succ _ k
    suffices θk1 ^ 2 - θk ^ 2 = θk1 * r by linarith
    dsimp only [θk, θk1]; rw [div_pow, div_pow, one_pow, Real.sq_sqrt hlam_k1.le,
      Real.sq_sqrt hlam_k.le]
    have := hlam_k.ne'; have := hlam_k1.ne'; have := hsk1.ne'
    have hsq_k1 := Real.mul_self_sqrt hlam_k1.le; field_simp; nlinarith
  exact ⟨by nlinarith [sub_pos.2 hθ_lt], by nlinarith [sub_pos.2 hθ_lt], hα_eq⟩

private lemma inv_sqrt_estimateLambda_fastAlphaSeq_bounds {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀)
    (k : ℕ) : 1 + (k : ℝ) / 2 * √(γ₀ / L) ≤ 1 / √(estimateLambda (fastAlphaSeq L γ₀) k) ∧
      1 / √(estimateLambda (fastAlphaSeq L γ₀) k) ≤ 1 + (k : ℝ) * √(γ₀ / L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hlo, hhi, -⟩ := inv_sqrt_estimateLambda_fastAlphaSeq_step hL hγ₀ k
    push_cast; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Divergence of the coupled Nesterov stepsize series: `¬ Summable (fastAlphaSeq L γ₀)`. -/
theorem not_summable_fastAlphaSeq {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) :
    ¬ Summable (fastAlphaSeq L γ₀) := by
  intro hsum; set r := √(γ₀ / L); have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hγ₀ hL)
  have hharm : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [show (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ by
      ext k; push_cast; rw [one_div]]
    exact mt (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).1 Real.not_summable_natCast_inv
  refine hharm ((summable_mul_left_iff (a := r / (1 + r))
    (div_ne_zero hr_pos.ne' (by positivity))).1 (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) hsum))
  have hs_pos : 0 < √(estimateLambda (fastAlphaSeq L γ₀) (k + 1)) :=
    Real.sqrt_pos.2 (estimateLambda_pos (fun i ↦ (fastAlphaSeq_mem_Ioo hL hγ₀ i).2) (k + 1))
  have hθ_le : 1 / √(estimateLambda (fastAlphaSeq L γ₀) (k + 1)) ≤ (1 + r) * ((k : ℝ) + 1) := by
    have hθ_hi := (inv_sqrt_estimateLambda_fastAlphaSeq_bounds hL hγ₀ (k + 1)).2
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast at hθ_hi; nlinarith
  have hinv_ge : 1 / ((1 + r) * ((k : ℝ) + 1)) ≤ √(estimateLambda (fastAlphaSeq L γ₀) (k + 1)) := by
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (div_pos zero_lt_one hs_pos) hθ_le
  rw [(inv_sqrt_estimateLambda_fastAlphaSeq_step hL hγ₀ k).2.2,
    show (r / (1 + r)) * (1 / ((k : ℝ) + 1)) = r * (1 / ((1 + r) * ((k : ℝ) + 1))) by
      rw [div_mul_div_comm, mul_one, mul_one_div]]
  exact mul_le_mul_of_nonneg_left hinv_ge hr_pos.le

private lemma inv_sqrt_ratio_eq {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) (k : ℕ) :
    1 + (k : ℝ) / 2 * √(γ₀ / L) = (2 * √L + √γ₀ * (k : ℝ)) / (2 * √L) := by
  rw [Real.sqrt_div hγ₀.le]; have : √L ≠ 0 := (Real.sqrt_pos.2 hL).ne'; field_simp

/-- Optimal global $\mathcal{O}(1 / k^2)$ upper bound `λ^k ≤ 4 * L / (2 * √L + √γ₀ * k) ^ 2`. -/
theorem estimateLambda_fastAlphaSeq_le {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) (k : ℕ) :
    0 < estimateLambda (fastAlphaSeq L γ₀) k ∧
      estimateLambda (fastAlphaSeq L γ₀) k ≤ 4 * L / (2 * √L + √γ₀ * (k : ℝ)) ^ 2 := by
  have hlam_pos := estimateLambda_pos (fun i ↦ (fastAlphaSeq_mem_Ioo hL hγ₀ i).2) k
  refine ⟨hlam_pos, ?_⟩
  have hlo := inv_sqrt_ratio_eq hL hγ₀ k ▸ (inv_sqrt_estimateLambda_fastAlphaSeq_bounds hL hγ₀ k).1
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have h1 := one_div_le_one_div_of_le (div_pos (by positivity) (by positivity)) hlo
  rw [one_div_div, div_one, one_div_div] at h1
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt hlam_pos.le, div_pow, mul_pow, Real.sq_sqrt hL.le] at hsq
  simpa only [show (2 : ℝ) ^ 2 * L = 4 * L by ring] using hsq

/-- Strict optimal $\mathcal{O}(1 / k^2)$ upper bound for `k ≥ 1`:
`λ^k < 4 * L / (2 * √L + √γ₀ * k) ^ 2`. -/
theorem estimateLambda_fastAlphaSeq_lt {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) {k : ℕ}
    (hk : 1 ≤ k) :
    estimateLambda (fastAlphaSeq L γ₀) k < 4 * L / (2 * √L + √γ₀ * (k : ℝ)) ^ 2 := by
  have hlam_pos := estimateLambda_pos (fun i ↦ (fastAlphaSeq_mem_Ioo hL hγ₀ i).2) k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hgt : 1 + ((m + 1 : ℕ) : ℝ) / 2 * √(γ₀ / L) <
      1 / √(estimateLambda (fastAlphaSeq L γ₀) (m + 1)) := by
    push_cast; linarith [(inv_sqrt_estimateLambda_fastAlphaSeq_bounds hL hγ₀ m).1,
      (inv_sqrt_estimateLambda_fastAlphaSeq_step hL hγ₀ m).1]
  rw [inv_sqrt_ratio_eq hL hγ₀ (m + 1)] at hgt; have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have h1 := one_div_lt_one_div_of_lt (div_pos (by positivity) (by positivity)) hgt
  rw [one_div_div, div_one, one_div_div] at h1
  have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hlam_pos.le, div_pow, mul_pow, Real.sq_sqrt hL.le] at hsq
  simpa only [show (2 : ℝ) ^ 2 * L = 4 * L by ring] using hsq

/-- Repaired expanded-denominator strict upper bound whenever `0 < 2 * √L + √γ₀ * (k - 1)`. -/
theorem estimateLambda_fastAlphaSeq_lt_shifted {L γ₀ : ℝ} (hL : 0 < L) (hγ₀ : 0 < γ₀) {k : ℕ}
    (hden : 0 < 2 * √L + √γ₀ * ((k : ℝ) - 1)) :
    estimateLambda (fastAlphaSeq L γ₀) k <
      4 * L / ((2 * √L - √γ₀) ^ 2 + 2 * √γ₀ * (2 * √L - √γ₀) * (k : ℝ) + γ₀ * (k : ℝ) ^ 2) := by
  have hsγ : 0 < √γ₀ := Real.sqrt_pos.2 hγ₀
  have hden_eq : (2 * √L + √γ₀ * ((k : ℝ) - 1)) ^ 2 =
      (2 * √L - √γ₀) ^ 2 + 2 * √γ₀ * (2 * √L - √γ₀) * (k : ℝ) + γ₀ * (k : ℝ) ^ 2 := by
    linear_combination (k : ℝ) ^ 2 * Real.sq_sqrt hγ₀.le
  rw [← hden_eq]
  exact (estimateLambda_fastAlphaSeq_le hL hγ₀ k).2.trans_lt
    (div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hden)
      (pow_lt_pow_left₀ (by linarith) hden.le two_ne_zero))

/-- Counterexample refuting the literal denominator
`d_lit(L, γ₀, k) = (2 * √L - √γ₀) ^ 2 + 2 * γ₀ * (2 * √L - 1) * k + γ₀ * k ^ 2` at `(1, 4, 0)`
and `(100, 100, 1)`. -/
theorem literal_lambda_rate_counterexample :
    let d_lit : ℝ → ℝ → ℕ → ℝ := fun L γ₀ k ↦
      (2 * √L - √γ₀) ^ 2 + 2 * γ₀ * (2 * √L - 1) * (k : ℝ) + γ₀ * (k : ℝ) ^ 2
    (d_lit 1 4 0 = 0 ∧ estimateLambda (fastAlphaSeq 1 4) 0 = 1) ∧
      (0 < d_lit 100 100 1 ∧
        4 * 100 / d_lit 100 100 1 < estimateLambda (fastAlphaSeq 100 100) 1) := by
  dsimp only
  have hs4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs100 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨by simp [hs4], by simp⟩, ?_⟩
  have hd100 : (2 * √(100 : ℝ) - √(100 : ℝ)) ^ 2 +
      2 * 100 * (2 * √(100 : ℝ) - 1) * ((1 : ℕ) : ℝ) + 100 * ((1 : ℕ) : ℝ) ^ 2 = 4000 := by
    rw [hs100]; norm_num
  rw [hd100]; refine ⟨by norm_num, ?_⟩
  rw [estimateLambda_succ, estimateLambda_zero, mul_one, fastAlphaSeq_def, fastGammaSeq_zero,
    fastAlpha_def]
  set s := √((100 : ℝ) ^ 2 + 4 * 100 * 100)
  have hdisc : s < 250 := by dsimp only [s]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [show (4 : ℝ) * 100 / 4000 = 1 / 10 by norm_num,
    show 1 - (-100 + s) / (2 * 100) = 3 / 2 - (1 / 200) * s by ring]; linarith

end Papers.arxiv_2302_04077
end
end
