module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Bernhard Farquhar,
   Martin Fuchs, "A small remark on Bernstein's theorem", arXiv:2303.09380 (v1),
   https://arxiv.org/abs/2303.09380. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2303_09380.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2303_09380.Caccioppoli

/-!
# Bernstein-Type Rigidity under Bounded Slope and Bounded Hessian Ratio

Bernstein-type affine rigidity for entire $C^2$ solutions of splitting-type Euler–Lagrange equations
under bounded first derivatives $f_i' \in L^\infty(\mathbb{R})$ and bounded Hessian ratio
$\Theta \in L^\infty(\mathbb{R}^2)$ or $1 / \Theta \in L^\infty(\mathbb{R}^2)$, from Section 1
(lines 272–288) and Section 3 (lines 503–556) of Michael Bildhauer, Bernhard Farquhar, and Martin
Fuchs, *A small remark on Bernstein's theorem* (`arXiv:2303.09380v1`).

## Main declarations

* **Pointwise $L^\infty$ bound and Hessian ratio**: `exists_abs_le_of_continuous_of_memLp_top`,
  `hessianRatio`, `hessianRatio_def`, `hessianRatio_apply`, `hessianRatio_pos`,
  `continuous_hessianRatio`.
* **Bernstein-type affine rigidity under bounded Hessian ratio**:
  `isAffineFun_of_hessianRatio_memLp_top`.
* **Exponentially decaying curvature profile and non-vacuity witness**: `logCoshDensity`,
  `logCoshDensity_def`, `logCoshDensity_apply`, `contDiff_logCoshDensity`, `deriv_logCoshDensity`,
  `deriv_deriv_logCoshDensity`, `deriv_deriv_logCoshDensity_pos`, `memLp_top_deriv_logCoshDensity`,
  `intended_domain_witness_boundedSlope`.

## Source correspondence

* `SmallRemarkBernstein.tex`, Section 1 (lines 272–288) and
  Section 3 (lines 503–556): lines 276–288 (`hessianRatio`,
  `isAffineFun_of_hessianRatio_memLp_top`); `\label{new 2a}`, `\label{new 7}`
  (`isAffineFun_of_hessianRatio_memLp_top`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09380

open Filter InnerProductSpace MeasureTheory PaperLib Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Part 1: Pointwise `L^∞` Bound for Continuous Functions and Hessian Ratio `Θ` -/

/-- Every continuous real-valued function in `L^∞(volume)` on an open-positive measure space
admits a uniform pointwise absolute-value bound everywhere. -/
theorem exists_abs_le_of_continuous_of_memLp_top {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    [Measure.IsOpenPosMeasure (volume : Measure X)] {g : X → ℝ} (hg : Continuous g)
    (hmem : MemLp g ⊤ volume) :
    ∃ M ≥ 0, ∀ x : X, |g x| ≤ M := by
  let M : ℝ := (eLpNormEssSup g volume).toReal
  have hne : eLpNormEssSup g volume ≠ ⊤ :=
    (eLpNormEssSup_le_eLpNorm_top.trans_lt hmem.eLpNorm_lt_top).ne
  have hae : ∀ᵐ x ∂(volume : Measure X), |g x| ≤ M :=
    (ae_le_eLpNormEssSup (f := g) (μ := volume)).mono fun x hx ↦ by
      have htr := ENNReal.toReal_mono hne hx
      rwa [toReal_eNorm, Real.norm_eq_abs] at htr
  have hnull : volume {x : X | M < |g x|} = 0 := by
    simpa only [ae_iff, not_le] using hae
  refine ⟨M, ENNReal.toReal_nonneg, fun x ↦ ?_⟩
  by_contra! hlt
  exact ((isOpen_lt continuous_const hg.abs).measure_pos volume ⟨x, hlt⟩).ne' hnull

/-- Hessian ratio `Θ(x) = f₂''(∂₁ u(x)) / f₁''(∂₀ u(x))` of `u : ℝ² → ℝ` with respect to
one-dimensional variational profiles `f₁, f₂ : ℝ → ℝ`. -/
def hessianRatio (f₁ f₂ : ℝ → ℝ) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) /
    deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x)

/-- Definitional unfolding of `hessianRatio`. -/
theorem hessianRatio_def (f₁ f₂ : ℝ → ℝ) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    hessianRatio f₁ f₂ u x =
      deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) /
        deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) := by rfl

@[simp, grind =]
theorem hessianRatio_apply (f₁ f₂ : ℝ → ℝ) (u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    hessianRatio f₁ f₂ u x =
      deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) /
        deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) := by rfl

/-- Strict positivity of `hessianRatio f₁ f₂ u x` when `f₁'' > 0` and `f₂'' > 0`. -/
theorem hessianRatio_pos {f₁ f₂ : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hpos₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t) (hpos₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t)
    (x : TauCeti.CoordinateSpace 2) :
    0 < hessianRatio f₁ f₂ u x :=
  div_pos (hpos₂ _) (hpos₁ _)

private lemma contDiff_one_partialDeriv_of_two {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) : ContDiff ℝ 1 (Curvilinear.partialDeriv i u) := by
  rw [show Curvilinear.partialDeriv i u = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (∇ u) from
    funext fun x ↦ (gradient_apply_eq_partialDeriv u x i).symm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hu.gradient_right (m := 1) (by norm_num))

private lemma continuous_partialDeriv_of_one {φ : TauCeti.CoordinateSpace 2 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (k : Fin 2) : Continuous (Curvilinear.partialDeriv k φ) := by
  rw [show Curvilinear.partialDeriv k φ = (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (∇ φ) from
    funext fun x ↦ (gradient_apply_eq_partialDeriv φ x k).symm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hφ.continuous_gradient one_ne_zero)

/-- Continuity of `hessianRatio f₁ f₂ u` for `C²` functions `f₁, f₂, u` with
strictly positive second derivative `f₁'' > 0`. -/
theorem continuous_hessianRatio {f₁ f₂ : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hpos₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t) (hu : ContDiff ℝ 2 u) :
    Continuous (hessianRatio f₁ f₂ u) := by
  have hc₂ : Continuous (fun x ↦ deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x)) :=
    (hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.continuous_deriv_one.comp
      (contDiff_one_partialDeriv_of_two hu 1).continuous
  have hc₁ : Continuous (fun x ↦ deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x)) :=
    (hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.continuous_deriv_one.comp
      (contDiff_one_partialDeriv_of_two hu 0).continuous
  exact hc₂.div hc₁ fun x ↦ (hpos₁ _).ne'

/-! ### Part 2: Weak Anisotropic Divergence-Free Liouville Engine and Affine Rigidity -/

section AnisotropicLiouville

variable {a : Fin 2 → TauCeti.CoordinateSpace 2 → ℝ} {w : TauCeti.CoordinateSpace 2 → ℝ}

private lemma continuous_weightedGradSq (ha_cont : ∀ k, Continuous (a k)) (hw : ContDiff ℝ 1 w) :
    Continuous (fun x ↦ ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k w x) ^ 2) := by
  simp_rw [Fin.sum_univ_two]
  exact ((ha_cont 0).mul ((continuous_partialDeriv_of_one hw 0).pow 2)).add
    ((ha_cont 1).mul ((continuous_partialDeriv_of_one hw 1).pow 2))

private lemma continuous_cutoffCrossTerm {η : TauCeti.CoordinateSpace 2 → ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (hw : ContDiff ℝ 1 w) (hη : ContDiff ℝ 1 η) :
    Continuous (fun x ↦ ∑ k : Fin 2, 2 * a k x * η x * Curvilinear.partialDeriv k w x *
      Curvilinear.partialDeriv k η x * w x) := by
  simp_rw [Fin.sum_univ_two]
  exact ((((((continuous_const.mul (ha_cont 0)).mul hη.continuous).mul
    (continuous_partialDeriv_of_one hw 0)).mul (continuous_partialDeriv_of_one hη 0)).mul
      hw.continuous)).add
    ((((((continuous_const.mul (ha_cont 1)).mul hη.continuous).mul
      (continuous_partialDeriv_of_one hw 1)).mul (continuous_partialDeriv_of_one hη 1)).mul
        hw.continuous))

private lemma continuous_cutoffGradEnergy {η : TauCeti.CoordinateSpace 2 → ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (hw : ContDiff ℝ 1 w) (hη : ContDiff ℝ 1 η) :
    Continuous (fun x ↦ ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k η x) ^ 2 * (w x) ^ 2) := by
  simp_rw [Fin.sum_univ_two]
  exact (((ha_cont 0).mul ((continuous_partialDeriv_of_one hη 0).pow 2)).mul
    (hw.continuous.pow 2)).add
    (((ha_cont 1).mul ((continuous_partialDeriv_of_one hη 1).pow 2)).mul (hw.continuous.pow 2))

private lemma cutoff_weighted_energy_eq (ha_cont : ∀ k, Continuous (a k)) (hw : ContDiff ℝ 1 w)
    (hweak : ∀ φ : TauCeti.CoordinateSpace 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ∑ k : Fin 2,
        a k x * Curvilinear.partialDeriv k w x * Curvilinear.partialDeriv k φ x = 0)
    {R : ℝ} (hR : 0 < R) :
    ∫ x, (∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k w x) ^ 2) *
        (radialBallCutoff R x) ^ 2 =
      -∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
        ∑ k : Fin 2, 2 * a k x * radialBallCutoff R x * Curvilinear.partialDeriv k w x *
          Curvilinear.partialDeriv k (radialBallCutoff R) x * w x := by
  let η := radialBallCutoff R
  have hη_cd : ContDiff ℝ 1 η := (contDiff_radialBallCutoff R).of_le (by simp)
  have hη_cpt : HasCompactSupport η := hasCompactSupport_radialBallCutoff hR
  let φ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ (η x * η x) * w x
  have hφ_cd : ContDiff ℝ 1 φ := (hη_cd.mul hη_cd).mul hw
  have hφ_cpt : HasCompactSupport φ :=
    hη_cpt.mono fun x hx h0 ↦ hx (by dsimp only [φ]; rw [h0]; ring)
  have hpd_φ : ∀ k x, Curvilinear.partialDeriv k φ x =
      2 * η x * Curvilinear.partialDeriv k η x * w x +
        (η x) ^ 2 * Curvilinear.partialDeriv k w x := fun k x ↦ by
    have hdη : DifferentiableAt ℝ η x := hη_cd.differentiable one_ne_zero x
    have hdη2 : DifferentiableAt ℝ (fun z ↦ η z * η z) x := hdη.mul hdη
    have hdw : DifferentiableAt ℝ w x := hw.differentiable one_ne_zero x
    change Curvilinear.partialDeriv k (fun y ↦ (fun z ↦ η z * η z) y * w y) x = _
    rw [Curvilinear.partialDeriv_mul hdη2 hdw k, Curvilinear.partialDeriv_mul hdη hdη k]; ring
  let I₁ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    (∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k w x) ^ 2) * (η x) ^ 2
  let I₂ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    ∑ k : Fin 2, 2 * a k x * η x * Curvilinear.partialDeriv k w x *
      Curvilinear.partialDeriv k η x * w x
  have hI₁_int : Integrable I₁ volume :=
    ((continuous_weightedGradSq ha_cont hw).mul
      (hη_cd.continuous.pow 2)).integrable_of_hasCompactSupport
        (hη_cpt.mono fun x hx h0 ↦ hx (by change I₁ x = 0; dsimp only [I₁]; rw [h0]; ring))
  have hI₂_int : Integrable I₂ volume :=
    (continuous_cutoffCrossTerm ha_cont hw hη_cd).integrable_of_hasCompactSupport
      (hη_cpt.mono fun x hx h0 ↦ hx (by
        change I₂ x = 0; dsimp only [I₂]; rw [Fin.sum_univ_two, h0]; ring))
  have hsplit : (fun x ↦ ∑ k : Fin 2,
      a k x * Curvilinear.partialDeriv k w x * Curvilinear.partialDeriv k φ x) =
      fun x ↦ I₁ x + I₂ x := funext fun x ↦ by
    dsimp only [I₁, I₂]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hpd_φ 0 x, hpd_φ 1 x]; ring
  have hw_eq := hweak φ hφ_cd hφ_cpt
  rw [hsplit, integral_add hI₁_int hI₂_int] at hw_eq
  have hsupp_I₂ : ∀ x ∉ Metric.ball (0 : TauCeti.CoordinateSpace 2) (2 * R) \ Metric.ball 0 R,
      I₂ x = 0 := fun x hx ↦ by
    have hg0 : ∇ η x = 0 := by
      by_contra hne; exact hx (support_gradient_radialBallCutoff_subset_annulus hR hne)
    have hp0 : ∀ k, Curvilinear.partialDeriv k η x = 0 := fun k ↦ by
      rw [← gradient_apply_eq_partialDeriv, hg0]; simp
    dsimp only [I₂]; rw [Fin.sum_univ_two, hp0 0, hp0 1]; ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_I₂]
  linarith

private lemma annulus_grad_cutoff_energy_le {A W R : ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (ha_le : ∀ k x, a k x ≤ A) (hA : 0 ≤ A)
    (hw : ContDiff ℝ 1 w) (hw_le : ∀ x, |w x| ≤ W) (hR : 0 < R) :
    ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
        ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k (radialBallCutoff R) x) ^ 2 *
          (w x) ^ 2 ≤
      4 * volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * A * W ^ 2 *
        radialBallCutoffGradConst ^ 2 := by
  let η := radialBallCutoff R
  let Ann := Metric.ball (0 : TauCeti.CoordinateSpace 2) (2 * R) \ Metric.ball 0 R
  have hη_cd : ContDiff ℝ 1 η := (contDiff_radialBallCutoff R).of_le (by simp)
  let G : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k η x) ^ 2 * (w x) ^ 2
  have hAnn_sub : Ann ⊆ Metric.closedBall 0 (2 * R) :=
    Set.sdiff_subset.trans Metric.ball_subset_closedBall
  have hAnn_lt : volume Ann < ⊤ := (measure_mono hAnn_sub).trans_lt measure_closedBall_lt_top
  have hG_int : IntegrableOn G Ann volume :=
    ((continuous_cutoffGradEnergy ha_cont hw hη_cd).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set hAnn_sub
  let C : ℝ := A * W ^ 2 * (radialBallCutoffGradConst / R) ^ 2
  have hpt : ∀ x : TauCeti.CoordinateSpace 2, G x ≤ C := fun x ↦ by
    have hwx : (w x) ^ 2 ≤ W ^ 2 := by
      rw [← sq_abs (w x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_le x) 2
    have hgn : ∑ k : Fin 2, (Curvilinear.partialDeriv k η x) ^ 2 ≤
        (radialBallCutoffGradConst / R) ^ 2 := by
      have hsq : ∑ k : Fin 2, (Curvilinear.partialDeriv k η x) ^ 2 = ‖∇ η x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [gradient_apply_eq_partialDeriv]
      rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_radialBallCutoff_le hR x) 2
    have hsum : G x ≤ A * W ^ 2 * ∑ k : Fin 2, (Curvilinear.partialDeriv k η x) ^ 2 := by
      dsimp only [G]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 := mul_le_mul
        (mul_le_mul_of_nonneg_right (ha_le 0 x) (sq_nonneg (Curvilinear.partialDeriv 0 η x)))
        hwx (sq_nonneg _) (mul_nonneg hA (sq_nonneg _))
      have h1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (ha_le 1 x) (sq_nonneg (Curvilinear.partialDeriv 1 η x)))
        hwx (sq_nonneg _) (mul_nonneg hA (sq_nonneg _))
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left hgn (by positivity))
  have hint_le : ∫ x in Ann, G x ≤ ∫ _ in Ann, C :=
    integral_mono hG_int (integrableOn_const hAnn_lt.ne) hpt
  rw [setIntegral_const, smul_eq_mul] at hint_le
  have hvol_le : volume.real Ann ≤
      (2 * R) ^ 2 * volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) := by
    have hm := measureReal_mono (μ := volume) hAnn_sub measure_closedBall_lt_top.ne
    rw [Measure.addHaar_real_closedBall (volume : Measure (TauCeti.CoordinateSpace 2))
      (0 : TauCeti.CoordinateSpace 2) (by positivity), finrank_euclideanSpace,
      Fintype.card_fin] at hm
    exact hm
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine hint_le.trans ((mul_le_mul_of_nonneg_right hvol_le hC_nn).trans_eq ?_)
  dsimp only [C]; field_simp [hR.ne']; ring

private lemma integrable_weighted_grad_sq {A W : ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (ha_pos : ∀ k x, 0 < a k x) (ha_le : ∀ k x, a k x ≤ A)
    (hA : 0 ≤ A) (hw : ContDiff ℝ 1 w) (hw_le : ∀ x, |w x| ≤ W)
    (hweak : ∀ φ : TauCeti.CoordinateSpace 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ∑ k : Fin 2,
        a k x * Curvilinear.partialDeriv k w x * Curvilinear.partialDeriv k φ x = 0) :
    Integrable (fun x ↦ ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k w x) ^ 2) volume := by
  let E : TauCeti.CoordinateSpace 2 → ℝ :=
    fun x ↦ ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k w x) ^ 2
  have hE_cont := continuous_weightedGradSq ha_cont hw
  have hE_nn : ∀ x, 0 ≤ E x := fun x ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_pos k x).le (sq_nonneg _)
  let B : ℝ := 4 * volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * A * W ^ 2 *
    radialBallCutoffGradConst ^ 2
  have hball_le : ∀ R : ℝ, 0 < R → ∫ x in Metric.ball 0 R, E x ≤ 4 * B := fun R hR ↦ by
    let η := radialBallCutoff R
    let Ann := Metric.ball (0 : TauCeti.CoordinateSpace 2) (2 * R) \ Metric.ball 0 R
    have hη_cd : ContDiff ℝ 1 η := (contDiff_radialBallCutoff R).of_le (by simp)
    have hη_cpt : HasCompactSupport η := hasCompactSupport_radialBallCutoff hR
    have hid := cutoff_weighted_energy_eq ha_cont hw hweak hR
    let I₁ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ E x * (η x) ^ 2
    let I₂ : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
      ∑ k : Fin 2, 2 * a k x * η x * Curvilinear.partialDeriv k w x *
        Curvilinear.partialDeriv k η x * w x
    let G : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
      ∑ k : Fin 2, a k x * (Curvilinear.partialDeriv k η x) ^ 2 * (w x) ^ 2
    have hI₁_int : Integrable I₁ volume :=
      (hE_cont.mul (hη_cd.continuous.pow 2)).integrable_of_hasCompactSupport
        (hη_cpt.mono fun x hx h0 ↦ hx (by change I₁ x = 0; dsimp only [I₁]; rw [h0]; ring))
    have hAnn_sub : Ann ⊆ Metric.closedBall 0 (2 * R) :=
      Set.sdiff_subset.trans Metric.ball_subset_closedBall
    have hI₂_int : IntegrableOn I₂ Ann volume :=
      ((continuous_cutoffCrossTerm ha_cont hw hη_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set hAnn_sub
    have hG_int : IntegrableOn G Ann volume :=
      ((continuous_cutoffGradEnergy ha_cont hw hη_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set hAnn_sub
    have hyoung : ∀ x, -I₂ x ≤ (1 / 2) * I₁ x + 2 * G x := fun x ↦ by
      dsimp only [I₁, I₂, G, E]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hsq0 := mul_nonneg (ha_pos 0 x).le
        (sq_nonneg (η x * Curvilinear.partialDeriv 0 w x +
          2 * Curvilinear.partialDeriv 0 η x * w x))
      have hsq1 := mul_nonneg (ha_pos 1 x).le
        (sq_nonneg (η x * Curvilinear.partialDeriv 1 w x +
          2 * Curvilinear.partialDeriv 1 η x * w x))
      linarith
    have hstep1 : ∫ x, I₁ x ≤ (1 / 2) * (∫ x in Ann, I₁ x) + 2 * (∫ x in Ann, G x) := by
      have h1 : ∫ x, I₁ x = ∫ x in Ann, (-I₂) x := by
        dsimp only [Pi.neg_apply]; rw [integral_neg]; exact hid
      have h2 := integral_mono hI₂_int.neg
        ((hI₁_int.integrableOn.const_mul (1 / 2)).fun_add (hG_int.const_mul 2)) hyoung
      rw [integral_add (hI₁_int.integrableOn.const_mul _) (hG_int.const_mul _),
        integral_const_mul, integral_const_mul] at h2
      exact h1.trans_le h2
    have hAnn_le_univ : ∫ x in Ann, I₁ x ≤ ∫ x, I₁ x := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hI₁_int.integrableOn
        (Eventually.of_forall fun x ↦ mul_nonneg (hE_nn x) (sq_nonneg _))
        (Eventually.of_forall (subset_univ Ann))
    have hG_le : ∫ x in Ann, G x ≤ B := annulus_grad_cutoff_energy_le ha_cont ha_le hA hw hw_le hR
    have hball_eq : ∫ x in Metric.ball 0 R, E x = ∫ x in Metric.ball 0 R, I₁ x :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
        dsimp only [I₁, η]
        rw [radialBallCutoff_eq_one_of_mem_closedBall hR (Metric.ball_subset_closedBall hx),
          one_pow, mul_one]
    have hball_sub_univ : ∫ x in Metric.ball 0 R, I₁ x ≤ ∫ x, I₁ x := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hI₁_int.integrableOn
        (Eventually.of_forall fun x ↦ mul_nonneg (hE_nn x) (sq_nonneg _))
        (Eventually.of_forall (subset_univ _))
    linarith
  have hcov : AECover volume atTop
      (fun n : ℕ ↦ Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1)) :=
    aecover_ball (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact hcov.integrable_of_integral_bounded_of_nonneg_ae (4 * B)
    (fun n ↦ (hE_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ((n : ℝ) + 1))).mono_set Metric.ball_subset_closedBall)
    (Eventually.of_forall hE_nn)
    (Eventually.of_forall fun n ↦ hball_le ((n : ℝ) + 1) (by positivity))

private lemma ball_weighted_grad_sq_le_sqrt_compl {A W R : ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (ha_pos : ∀ k x, 0 < a k x) (ha_le : ∀ k x, a k x ≤ A)
    (hA : 0 ≤ A) (hw : ContDiff ℝ 1 w) (hw_le : ∀ x, |w x| ≤ W)
    (hweak : ∀ φ : TauCeti.CoordinateSpace 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ∑ k : Fin 2,
        a k x * Curvilinear.partialDeriv k w x * Curvilinear.partialDeriv k φ x = 0)
    (hE_int : Integrable (fun y ↦ ∑ k : Fin 2, a k y * (Curvilinear.partialDeriv k w y) ^ 2)
      volume)
    (hR : 0 < R) :
    ∫ y in Metric.ball 0 R, (∑ k : Fin 2, a k y * (Curvilinear.partialDeriv k w y) ^ 2) ≤
      2 * Real.sqrt (∫ y in (Metric.ball (0 : TauCeti.CoordinateSpace 2) R)ᶜ,
        ∑ k : Fin 2, a k y * (Curvilinear.partialDeriv k w y) ^ 2) *
        Real.sqrt (4 * volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * A * W ^ 2 *
          radialBallCutoffGradConst ^ 2) := by
  let E : TauCeti.CoordinateSpace 2 → ℝ :=
    fun y ↦ ∑ k : Fin 2, a k y * (Curvilinear.partialDeriv k w y) ^ 2
  have hE_cont := continuous_weightedGradSq ha_cont hw
  have hE_nn : ∀ y, 0 ≤ E y := fun y ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_pos k y).le (sq_nonneg _)
  let η := radialBallCutoff R
  let Ann := Metric.ball (0 : TauCeti.CoordinateSpace 2) (2 * R) \ Metric.ball 0 R
  have hη_cd : ContDiff ℝ 1 η := (contDiff_radialBallCutoff R).of_le (by simp)
  have hη_cpt : HasCompactSupport η := hasCompactSupport_radialBallCutoff hR
  have hid := cutoff_weighted_energy_eq ha_cont hw hweak hR
  let I₁ : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦ E y * (η y) ^ 2
  let I₂ : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦
    ∑ k : Fin 2, 2 * a k y * η y * Curvilinear.partialDeriv k w y *
      Curvilinear.partialDeriv k η y * w y
  let G : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦
    ∑ k : Fin 2, a k y * (Curvilinear.partialDeriv k η y) ^ 2 * (w y) ^ 2
  have hAnn_sub : Ann ⊆ Metric.closedBall 0 (2 * R) :=
    Set.sdiff_subset.trans Metric.ball_subset_closedBall
  have hI₁_cont : Continuous I₁ := hE_cont.mul (hη_cd.continuous.pow 2)
  have hI₁_nn : ∀ y, 0 ≤ I₁ y := fun y ↦ mul_nonneg (hE_nn y) (sq_nonneg _)
  have hI₁_int : Integrable I₁ volume :=
    hI₁_cont.integrable_of_hasCompactSupport
      (hη_cpt.mono fun y hy h0 ↦ hy (by change I₁ y = 0; dsimp only [I₁]; rw [h0]; ring))
  have hI₂_int : IntegrableOn I₂ Ann volume :=
    ((continuous_cutoffCrossTerm ha_cont hw hη_cd).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set hAnn_sub
  have hG_cont := continuous_cutoffGradEnergy ha_cont hw hη_cd
  have hG_nn : ∀ y, 0 ≤ G y := fun y ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (ha_pos k y).le (sq_nonneg _)) (sq_nonneg _)
  have hpt_cs : ∀ y, |I₂ y| ≤ 2 * (Real.sqrt (I₁ y) * Real.sqrt (G y)) := fun y ↦ by
    have hsq_le : (I₂ y) ^ 2 ≤ (2 : ℝ) ^ 2 * (I₁ y * G y) := by
      dsimp only [I₁, I₂, E, G]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hdiff := mul_nonneg (mul_nonneg (ha_pos 0 y).le (ha_pos 1 y).le)
        (sq_nonneg (η y * Curvilinear.partialDeriv 0 w y * Curvilinear.partialDeriv 1 η y * w y -
          η y * Curvilinear.partialDeriv 1 w y * Curvilinear.partialDeriv 0 η y * w y))
      linarith
    have hsq2 : (I₂ y) ^ 2 ≤ (2 * (Real.sqrt (I₁ y) * Real.sqrt (G y))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hI₁_nn y), Real.sq_sqrt (hG_nn y)]; exact hsq_le
    exact (sq_le_sq.mp hsq2).trans_eq (abs_of_nonneg (by positivity))
  have hA_cpt : HasCompactSupport (fun y ↦ Real.sqrt (I₁ y)) :=
    hη_cpt.mono fun y hy h0 ↦ hy (by change Real.sqrt (I₁ y) = 0; simp [I₁, h0])
  have hB_cpt : HasCompactSupport (fun y ↦ Real.sqrt (G y)) :=
    hη_cpt.gradient.mono fun y hy h0 ↦ hy <| by
      have hp0 : ∀ k, Curvilinear.partialDeriv k η y = 0 := fun k ↦ by
        rw [← gradient_apply_eq_partialDeriv, h0]; simp
      change Real.sqrt (G y) = 0; dsimp only [G]; rw [Fin.sum_univ_two, hp0 0, hp0 1]; simp
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict Ann) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (hI₁_cont.sqrt.memLp_of_hasCompactSupport hA_cpt)
    (hG_cont.sqrt.memLp_of_hasCompactSupport hB_cpt)
  rw [show (fun y ↦ Real.sqrt (I₁ y) ^ (2 : ℝ)) = I₁ from
      funext fun y ↦ (Real.rpow_two _).trans (Real.sq_sqrt (hI₁_nn y)),
    show (fun y ↦ Real.sqrt (G y) ^ (2 : ℝ)) = G from
      funext fun y ↦ (Real.rpow_two _).trans (Real.sq_sqrt (hG_nn y)),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  have hprod_int : IntegrableOn (fun y ↦ Real.sqrt (I₁ y) * Real.sqrt (G y)) Ann volume :=
    ((hI₁_cont.sqrt.mul hG_cont.sqrt).integrable_of_hasCompactSupport
      hA_cpt.mul_right).integrableOn
  have hball_le_I₁ : ∫ y in Metric.ball 0 R, E y ≤ ∫ y, I₁ y := by
    rw [show ∫ y in Metric.ball 0 R, E y = ∫ y in Metric.ball 0 R, I₁ y from
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ by
          dsimp only [I₁, η]
          rw [radialBallCutoff_eq_one_of_mem_closedBall hR (Metric.ball_subset_closedBall hy),
            one_pow, mul_one]]
    conv_rhs => rw [← setIntegral_univ]
    exact setIntegral_mono_set hI₁_int.integrableOn (Eventually.of_forall hI₁_nn)
      (Eventually.of_forall (subset_univ _))
  have hI₁_le_abs : ∫ y, I₁ y ≤ ∫ y in Ann, |I₂ y| := by
    rw [show ∫ y, I₁ y = ∫ y in Ann, -I₂ y by rw [integral_neg]; exact hid]
    exact integral_mono hI₂_int.neg hI₂_int.abs fun y ↦ neg_le_abs _
  have habs_le : ∫ y in Ann, |I₂ y| ≤ 2 * ∫ y in Ann, Real.sqrt (I₁ y) * Real.sqrt (G y) := by
    rw [← integral_const_mul]; exact integral_mono hI₂_int.abs (hprod_int.const_mul 2) hpt_cs
  have hAnn_compl : ∫ y in Ann, I₁ y ≤ ∫ y in (Metric.ball 0 R)ᶜ, E y :=
    (integral_mono hI₁_int.integrableOn hE_int.integrableOn fun y ↦
      mul_le_of_le_one_right (hE_nn y) (pow_le_one₀ (radialBallCutoff_mem_Icc R y).1
        (radialBallCutoff_mem_Icc R y).2)).trans <|
      setIntegral_mono_set hE_int.integrableOn (Eventually.of_forall hE_nn)
        (Eventually.of_forall fun _ hy ↦ hy.2)
  have hG_le := annulus_grad_cutoff_energy_le ha_cont ha_le hA hw hw_le hR
  refine hball_le_I₁.trans <| hI₁_le_abs.trans <| habs_le.trans ?_
  refine (mul_le_mul_of_nonneg_left hholder zero_le_two).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hAnn_compl)
    (Real.sqrt_le_sqrt hG_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_two

private lemma partialDeriv_eq_zero_of_weak_weighted_div_eq_zero {A W : ℝ}
    (ha_cont : ∀ k, Continuous (a k)) (ha_pos : ∀ k x, 0 < a k x) (ha_le : ∀ k x, a k x ≤ A)
    (hA : 0 ≤ A) (hw : ContDiff ℝ 1 w) (hw_le : ∀ x, |w x| ≤ W)
    (hweak : ∀ φ : TauCeti.CoordinateSpace 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ∑ k : Fin 2,
        a k x * Curvilinear.partialDeriv k w x * Curvilinear.partialDeriv k φ x = 0)
    (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 0 w x = 0 ∧ Curvilinear.partialDeriv 1 w x = 0 := by
  let E : TauCeti.CoordinateSpace 2 → ℝ :=
    fun y ↦ ∑ k : Fin 2, a k y * (Curvilinear.partialDeriv k w y) ^ 2
  have hE_cont := continuous_weightedGradSq ha_cont hw
  have hE_nn : ∀ y, 0 ≤ E y := fun y ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_pos k y).le (sq_nonneg _)
  have hE_int : Integrable E volume :=
    integrable_weighted_grad_sq ha_cont ha_pos ha_le hA hw hw_le hweak
  let B : ℝ := 4 * volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * A * W ^ 2 *
    radialBallCutoffGradConst ^ 2
  let tail : ℕ → TauCeti.CoordinateSpace 2 → ℝ :=
    fun n ↦ ((Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1))ᶜ).indicator E
  have htail_tendsto : Tendsto (fun n : ℕ ↦
      ∫ y in (Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1))ᶜ, E y) atTop (𝓝 0) := by
    have hdct := tendsto_integral_of_dominated_convergence (F := tail) E
      (fun n ↦ hE_int.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
      hE_int
      (fun n ↦ Eventually.of_forall fun y ↦ by
        dsimp only [tail]
        by_cases hy : y ∈ (Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1))ᶜ <;>
          simp [hy, abs_of_nonneg (hE_nn y), hE_nn y])
      (Eventually.of_forall fun y ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' <| by
        filter_upwards [eventually_gt_atTop ⌊‖y‖⌋₊] with n hn
        have hy_in : y ∈ Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hlt := Nat.lt_floor_add_one ‖y‖
          have hle : (⌊‖y‖⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
          linarith
        simp [tail, hy_in])
    rw [integral_zero] at hdct
    exact hdct.congr fun n ↦ integral_indicator Metric.isOpen_ball.measurableSet.compl
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦
      2 * Real.sqrt (∫ y in (Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1))ᶜ, E y) *
        Real.sqrt B) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp htail_tendsto).const_mul 2 |>.mul_const
      (Real.sqrt B)
  have hball_nonpos : ∀ r > 0, ∫ y in Metric.ball 0 r, E y ≤ 0 := fun r _ ↦ by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tendsto ?_
    filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
    have hr_le : r ≤ (n : ℝ) + 1 := by
      have hc := Nat.le_ceil r
      have hn' : (⌈r⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsub : ∫ y in Metric.ball 0 r, E y ≤ ∫ y in Metric.ball 0 ((n : ℝ) + 1), E y :=
      setIntegral_mono_set hE_int.integrableOn (Eventually.of_forall hE_nn)
        (Eventually.of_forall (Metric.ball_subset_ball hr_le))
    exact hsub.trans (ball_weighted_grad_sq_le_sqrt_compl ha_cont ha_pos ha_le hA hw hw_le hweak
      hE_int (by positivity))
  have hEx_zero : E x = 0 := by
    by_contra hne
    have hEx_pos : 0 < E x := lt_of_le_of_ne (hE_nn x) (Ne.symm hne)
    let r := ‖x‖ + 1
    have hint_pos : 0 < ∫ y in Metric.ball 0 r, E y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hE_nn)
        ((hE_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
          Metric.ball_subset_closedBall)]
      exact (hE_cont.isOpen_support.inter Metric.isOpen_ball).measure_pos volume
        ⟨x, hEx_pos.ne', by rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith⟩
    linarith [hball_nonpos r (by dsimp only [r]; positivity)]
  dsimp only [E] at hEx_zero; rw [Fin.sum_univ_two] at hEx_zero
  have ht0 := mul_nonneg (ha_pos 0 x).le (sq_nonneg (Curvilinear.partialDeriv 0 w x))
  have ht1 := mul_nonneg (ha_pos 1 x).le (sq_nonneg (Curvilinear.partialDeriv 1 w x))
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
      a 0 x * (Curvilinear.partialDeriv 0 w x) ^ 2 = 0)).resolve_left (ha_pos 0 x).ne'),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
      a 1 x * (Curvilinear.partialDeriv 1 w x) ^ 2 = 0)).resolve_left (ha_pos 1 x).ne')⟩

end AnisotropicLiouville

private lemma partialDeriv_comp_deriv_partialDeriv {f : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (i k : Fin 2) (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv k (fun y ↦ deriv f (Curvilinear.partialDeriv i u y)) x =
      deriv (deriv f) (Curvilinear.partialDeriv i u x) *
        Curvilinear.partialDeriv k (Curvilinear.partialDeriv i u) x := by
  have hc := (((hf : ContDiff ℝ (1 + 1) f).deriv'.differentiable one_ne_zero
    (Curvilinear.partialDeriv i u x)).hasDerivAt.comp_hasFDerivAt x
    (Curvilinear.differentiableAt_partialDeriv (hu.contDiffAt (x := x)) i).hasFDerivAt).fderiv
  rw [Curvilinear.partialDeriv_eq_fderiv]
  change fderiv ℝ (deriv f ∘ Curvilinear.partialDeriv i u) x _ = _
  rw [hc]; simp [Curvilinear.partialDeriv_eq_fderiv]

/-- Bernstein-type rigidity under bounded slope and bounded Hessian ratio: if `f₁, f₂ : ℝ → ℝ`
are `C²` with `f₁'' > 0`, `f₂'' > 0`, and `f₁', f₂' ∈ L^∞(ℝ)`, and `u : ℝ² → ℝ` is an entire `C²`
solution of `div(D(splittingDensity f₁ f₂)(∇ u)) = 0` whose Hessian ratio `Θ = hessianRatio f₁ f₂ u`
satisfies `Θ ∈ L^∞(ℝ²)` or `1 / Θ ∈ L^∞(ℝ²)`, then `u` is affine. -/
theorem isAffineFun_of_hessianRatio_memLp_top {f₁ f₂ : ℝ → ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hpos₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t)
    (hpos₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t)
    (hf₁' : MeasureTheory.MemLp (deriv f₁) ⊤ MeasureTheory.volume)
    (hf₂' : MeasureTheory.MemLp (deriv f₂) ⊤ MeasureTheory.volume)
    (hu : ContDiff ℝ 2 u)
    (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hΘ : MeasureTheory.MemLp (hessianRatio f₁ f₂ u) ⊤ MeasureTheory.volume ∨
      MeasureTheory.MemLp (fun x ↦ 1 / hessianRatio f₁ f₂ u x) ⊤ MeasureTheory.volume) :
    IsAffineFun u := by
  rcases hΘ with hΘ_top | hΘ_inv_top
  · obtain ⟨W, -, hW_le⟩ := exists_abs_le_of_continuous_of_memLp_top
      (hf₁.continuous_deriv (by norm_num)) hf₁'
    obtain ⟨M, -, hM_le⟩ := exists_abs_le_of_continuous_of_memLp_top
      (continuous_hessianRatio hf₁ hf₂ hpos₁ hu) hΘ_top
    let w₀ : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦ deriv f₁ (Curvilinear.partialDeriv 0 u y)
    have hw₀ : ContDiff ℝ 1 w₀ :=
      (hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.comp (contDiff_one_partialDeriv_of_two hu 0)
    let a : Fin 2 → TauCeti.CoordinateSpace 2 → ℝ := ![fun _ ↦ 1, hessianRatio f₁ f₂ u]
    have ha_cont : ∀ k, Continuous (a k) := fun k ↦ by
      fin_cases k; exacts [continuous_const, continuous_hessianRatio hf₁ hf₂ hpos₁ hu]
    have ha_pos : ∀ k x, 0 < a k x := fun k x ↦ by
      fin_cases k; exacts [zero_lt_one, hessianRatio_pos hpos₁ hpos₂ x]
    have ha_le : ∀ k x, a k x ≤ max 1 M := fun k x ↦ by
      fin_cases k
      exacts [le_max_left 1 M, (le_abs_self _).trans ((hM_le x).trans (le_max_right 1 M))]
    have hweak : ∀ φ : TauCeti.CoordinateSpace 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, ∑ k : Fin 2,
          a k x * Curvilinear.partialDeriv k w₀ x * Curvilinear.partialDeriv k φ x = 0 :=
      fun φ hφ hφ_cpt ↦ by
        rw [← integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero_univ
          hf₁ hf₂ hu hsol 0 hφ hφ_cpt]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
        rw [Fin.sum_univ_two, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
        dsimp only [a, w₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [partialDeriv_comp_deriv_partialDeriv hf₁ hu 0 0 x,
          partialDeriv_comp_deriv_partialDeriv hf₁ hu 0 1 x, hessianRatio_apply,
          gradient_apply_eq_partialDeriv u x 0, gradient_apply_eq_partialDeriv u x 1,
          gradient_apply_eq_partialDeriv (Curvilinear.partialDeriv 0 u) x 0,
          gradient_apply_eq_partialDeriv (Curvilinear.partialDeriv 0 u) x 1,
          gradient_apply_eq_partialDeriv φ x 0, gradient_apply_eq_partialDeriv φ x 1]
        have hne₁ : deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) ≠ 0 := (hpos₁ _).ne'
        field_simp [hne₁]
    refine isAffineFun_of_gradient_partialDeriv_eq_zero hf₁ hf₂ hpos₁ hpos₂ hu hsol 0 fun x ↦ ?_
    obtain ⟨h0, h1⟩ := partialDeriv_eq_zero_of_weak_weighted_div_eq_zero ha_cont ha_pos ha_le
      (le_trans zero_le_one (le_max_left 1 M)) hw₀ (fun y ↦ hW_le _) hweak x
    rw [partialDeriv_comp_deriv_partialDeriv hf₁ hu 0 0 x] at h0
    rw [partialDeriv_comp_deriv_partialDeriv hf₁ hu 0 1 x] at h1
    ext k; rw [gradient_apply_eq_partialDeriv]; fin_cases k
    · simpa using (mul_eq_zero.mp h0).resolve_left (hpos₁ _).ne'
    · simpa using (mul_eq_zero.mp h1).resolve_left (hpos₁ _).ne'
  · obtain ⟨W, -, hW_le⟩ := exists_abs_le_of_continuous_of_memLp_top
      (hf₂.continuous_deriv (by norm_num)) hf₂'
    have hcont_inv : Continuous (fun x ↦ 1 / hessianRatio f₁ f₂ u x) :=
      continuous_const.div (continuous_hessianRatio hf₁ hf₂ hpos₁ hu)
        fun x ↦ (hessianRatio_pos hpos₁ hpos₂ x).ne'
    obtain ⟨M, -, hM_le⟩ := exists_abs_le_of_continuous_of_memLp_top hcont_inv hΘ_inv_top
    let w₁ : TauCeti.CoordinateSpace 2 → ℝ := fun y ↦ deriv f₂ (Curvilinear.partialDeriv 1 u y)
    have hw₁ : ContDiff ℝ 1 w₁ :=
      (hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.comp (contDiff_one_partialDeriv_of_two hu 1)
    let a : Fin 2 → TauCeti.CoordinateSpace 2 → ℝ :=
      ![fun x ↦ 1 / hessianRatio f₁ f₂ u x, fun _ ↦ 1]
    have ha_cont : ∀ k, Continuous (a k) := fun k ↦ by
      fin_cases k; exacts [hcont_inv, continuous_const]
    have ha_pos : ∀ k x, 0 < a k x := fun k x ↦ by
      fin_cases k; exacts [div_pos zero_lt_one (hessianRatio_pos hpos₁ hpos₂ x), zero_lt_one]
    have ha_le : ∀ k x, a k x ≤ max 1 M := fun k x ↦ by
      fin_cases k
      exacts [(le_abs_self _).trans ((hM_le x).trans (le_max_right 1 M)), le_max_left 1 M]
    have hweak : ∀ φ : TauCeti.CoordinateSpace 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, ∑ k : Fin 2,
          a k x * Curvilinear.partialDeriv k w₁ x * Curvilinear.partialDeriv k φ x = 0 :=
      fun φ hφ hφ_cpt ↦ by
        rw [← integral_iteratedFDeriv_two_splittingDensity_grad_partialDeriv_eq_zero_univ
          hf₁ hf₂ hu hsol 1 hφ hφ_cpt]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
        rw [Fin.sum_univ_two, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
        dsimp only [a, w₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [partialDeriv_comp_deriv_partialDeriv hf₂ hu 1 0 x,
          partialDeriv_comp_deriv_partialDeriv hf₂ hu 1 1 x, hessianRatio_apply,
          gradient_apply_eq_partialDeriv u x 0, gradient_apply_eq_partialDeriv u x 1,
          gradient_apply_eq_partialDeriv (Curvilinear.partialDeriv 1 u) x 0,
          gradient_apply_eq_partialDeriv (Curvilinear.partialDeriv 1 u) x 1,
          gradient_apply_eq_partialDeriv φ x 0, gradient_apply_eq_partialDeriv φ x 1]
        have hne₁ : deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) ≠ 0 := (hpos₁ _).ne'
        have hne₂ : deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) ≠ 0 := (hpos₂ _).ne'
        field_simp [hne₁, hne₂]
    refine isAffineFun_of_gradient_partialDeriv_eq_zero hf₁ hf₂ hpos₁ hpos₂ hu hsol 1 fun x ↦ ?_
    obtain ⟨h0, h1⟩ := partialDeriv_eq_zero_of_weak_weighted_div_eq_zero ha_cont ha_pos ha_le
      (le_trans zero_le_one (le_max_left 1 M)) hw₁ (fun y ↦ hW_le _) hweak x
    rw [partialDeriv_comp_deriv_partialDeriv hf₂ hu 1 0 x] at h0
    rw [partialDeriv_comp_deriv_partialDeriv hf₂ hu 1 1 x] at h1
    ext k; rw [gradient_apply_eq_partialDeriv]; fin_cases k
    · simpa using (mul_eq_zero.mp h0).resolve_left (hpos₂ _).ne'
    · simpa using (mul_eq_zero.mp h1).resolve_left (hpos₂ _).ne'

/-! ### Part 3: Exponentially Decaying Curvature Profile `log (cosh t)` and Non-Vacuity Witness -/

/-- Strictly convex linear-growth profile `t ↦ log (cosh t)` whose curvature `1 / cosh(t)²` decays
exponentially rather than polynomially at infinity. -/
def logCoshDensity (t : ℝ) : ℝ := Real.log (Real.cosh t)

/-- Definitional unfolding of `logCoshDensity`. -/
theorem logCoshDensity_def (t : ℝ) : logCoshDensity t = Real.log (Real.cosh t) := by rfl

@[simp, grind =]
theorem logCoshDensity_apply (t : ℝ) : logCoshDensity t = Real.log (Real.cosh t) := by rfl

/-- Smoothness (`C^∞`) of `logCoshDensity`. -/
theorem contDiff_logCoshDensity : ContDiff ℝ ∞ logCoshDensity :=
  Real.contDiff_cosh.log fun t ↦ (Real.cosh_pos t).ne'

private lemma hasDerivAt_logCoshDensity (t : ℝ) :
    HasDerivAt logCoshDensity (Real.tanh t) t := by
  refine ((Real.hasDerivAt_log (Real.cosh_pos t).ne').comp t (Real.hasDerivAt_cosh t)).congr_deriv
    ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]

/-- First derivative `tanh t` of `logCoshDensity`. -/
theorem deriv_logCoshDensity (t : ℝ) : deriv logCoshDensity t = Real.tanh t :=
  (hasDerivAt_logCoshDensity t).deriv

/-- Second derivative `1 / cosh(t)²` of `logCoshDensity`. -/
theorem deriv_deriv_logCoshDensity (t : ℝ) :
    deriv (deriv logCoshDensity) t = 1 / Real.cosh t ^ 2 := by
  have hquot : HasDerivAt (fun s : ℝ ↦ Real.sinh s / Real.cosh s)
      ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  rw [show deriv logCoshDensity = fun s ↦ Real.sinh s / Real.cosh s from
    funext fun s ↦ (deriv_logCoshDensity s).trans (Real.tanh_eq_sinh_div_cosh s), hquot.deriv]
  congr 1
  linarith [Real.cosh_sq_sub_sinh_sq t]

/-- Strict positivity of the second derivative of `logCoshDensity`. -/
theorem deriv_deriv_logCoshDensity_pos (t : ℝ) : 0 < deriv (deriv logCoshDensity) t := by
  rw [deriv_deriv_logCoshDensity]
  exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos t))

/-- The first derivative of `logCoshDensity` belongs to `L^∞(ℝ)`. -/
theorem memLp_top_deriv_logCoshDensity : MemLp (deriv logCoshDensity) ⊤ volume := by
  have hc : Continuous (deriv logCoshDensity) :=
    (contDiff_logCoshDensity.of_le (by simp) : ContDiff ℝ 2 logCoshDensity).continuous_deriv
      (by norm_num)
  refine memLp_top_of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, deriv_logCoshDensity, Real.tanh_eq_sinh_div_cosh, abs_div,
    abs_of_pos (Real.cosh_pos t), div_le_one (Real.cosh_pos t)]
  nlinarith [sq_abs (Real.sinh t), abs_nonneg (Real.sinh t), Real.cosh_pos t,
    Real.cosh_sq_sub_sinh_sq t]

/-- Intended-domain non-vacuity witness for `isAffineFun_of_hessianRatio_memLp_top`
using `f₁ = f₂ = logCoshDensity` and the non-constant entire solution
`u = bilinearSolution 0 3 (-1) 2`. -/
theorem intended_domain_witness_boundedSlope :
    let u : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 0 3 (-1) 2
    ContDiff ℝ 2 logCoshDensity ∧
    (∀ t : ℝ, 0 < deriv (deriv logCoshDensity) t) ∧
    MemLp (deriv logCoshDensity) ⊤ volume ∧
    ContDiff ℝ 2 u ∧
    u (coordPt 1 0) ≠ u (coordPt 0 0) ∧
    IsEulerLagrangeSol (splittingDensity logCoshDensity logCoshDensity) u ∧
    MemLp (hessianRatio logCoshDensity logCoshDensity u) ⊤ volume ∧
    MemLp (fun x ↦ 1 / hessianRatio logCoshDensity logCoshDensity u x) ⊤ volume ∧
    IsAffineFun u := by
  dsimp only
  let u : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 0 3 (-1) 2
  have hf₂ : ContDiff ℝ 2 logCoshDensity := contDiff_logCoshDensity.of_le (by simp)
  have hu : ContDiff ℝ 2 u := contDiff_bilinearSolution 0 3 (-1) 2
  have hsol : IsEulerLagrangeSol (splittingDensity logCoshDensity logCoshDensity) u :=
    isEulerLagrangeSol_bilinearSolution hf₂ hf₂ 0 3 (-1) 2
  have hΘ_eq : hessianRatio logCoshDensity logCoshDensity u =
      fun _ ↦ deriv (deriv logCoshDensity) (-1) / deriv (deriv logCoshDensity) 3 :=
    funext fun x ↦ by
      rw [hessianRatio_apply, partialDeriv_bilinearSolution_zero,
        partialDeriv_bilinearSolution_one]; ring_nf
  have hΘ_top : MemLp (hessianRatio logCoshDensity logCoshDensity u) ⊤ volume := by
    rw [hΘ_eq]; exact memLp_top_const _
  have hΘ_inv_top : MemLp (fun x ↦ 1 / hessianRatio logCoshDensity logCoshDensity u x) ⊤ volume :=
    by simp_rw [hΘ_eq]; exact memLp_top_const _
  refine ⟨hf₂, deriv_deriv_logCoshDensity_pos, memLp_top_deriv_logCoshDensity, hu, ?_, hsol,
    hΘ_top, hΘ_inv_top, isAffineFun_of_hessianRatio_memLp_top hf₂ hf₂
      deriv_deriv_logCoshDensity_pos deriv_deriv_logCoshDensity_pos
      memLp_top_deriv_logCoshDensity memLp_top_deriv_logCoshDensity hu hsol (Or.inl hΘ_top)⟩
  simp [bilinearSolution_apply]

end Papers.arxiv_2303_09380

end
