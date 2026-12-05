module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00565.Algorithm
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Independence.CondExp

/-!
# Auxiliary Momentum Sequence, Joint Measurability, and Stochastic Freezing Lemmas

Develops the probabilistic infrastructure for AdaSAM (`arXiv:2303.00565v1`,
`arXiv:2303.00565`):

1. The auxiliary momentum-averaged sequence `auxSeq` (`z_t = x_t + (β₁/(1 - β₁))(x_t - x_{t-1})`
   with the corrected initial convention `x_{-1} = x₀` so `z₀ = x₀`), exact increment identities
   `auxSeq_sub_params` and `auxSeq_succ_sub`, filtration measurability `measurable_auxSeq`, and
   uniform displacement bounds.
2. Carathéodory joint measurability `stronglyMeasurable_uncurry_of_hasLipschitzGrad` of `(ξ, x) ↦
   gradF ξ x` from `TauCeti.HasLipschitzGrad` and pointwise measurability, plus uniform gradient
   and Lipschitz bounds (`abs_grad_le_of_unbiased`,
   `abs_sub_le_sqrt_card_mul_of_hasLipschitzGrad`).
3. Mini-batch unbiasedness `integral_batchGrad_eq` and `O(σ² / b)` variance reduction
   `integral_norm_batchGrad_sub_sq_le` under i.i.d. sampling.
4. Conditional-expectation and expectation freezing lemmas
   (`condExp_inner_hadamard_batchGrad_ae_eq`, `integral_inner_hadamard_batchGrad_eq`,
   `integral_norm_hadamard_batchGrad_sub_sq_le`) via
   `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`.

## Main declarations

- `Papers.arxiv_2303_00565.auxSeq`, `Papers.arxiv_2303_00565.auxSeq_sub_params`,
  `Papers.arxiv_2303_00565.auxSeq_succ_sub`, `Papers.arxiv_2303_00565.measurable_auxSeq`
- `Papers.arxiv_2303_00565.stronglyMeasurable_uncurry_of_hasLipschitzGrad`,
  `Papers.arxiv_2303_00565.abs_grad_le_of_unbiased`,
  `Papers.arxiv_2303_00565.abs_sub_le_sqrt_card_mul_of_hasLipschitzGrad`
- `Papers.arxiv_2303_00565.integral_batchGrad_eq`,
  `Papers.arxiv_2303_00565.integral_norm_batchGrad_sub_sq_le`
- `Papers.arxiv_2303_00565.condExp_inner_hadamard_batchGrad_ae_eq`,
  `Papers.arxiv_2303_00565.integral_inner_hadamard_batchGrad_eq`,
  `Papers.arxiv_2303_00565.integral_norm_hadamard_batchGrad_sub_sq_le`

## Source correspondence

- `3-method.tex`, lines 67–82 (`assumption-smooth`, `assumption-variance`, `assumption-gradient`):
  Carathéodory measurability, `abs_grad_le_of_unbiased`, `integral_batchGrad_eq`,
  `integral_norm_batchGrad_sub_sq_le`.
- `3-method.tex`, Proof Sketch (line 286) and `6-appendix.tex`, lines 56–65: `auxSeq`,
  `auxSeq_sub_params`, `auxSeq_succ_sub`.

## Formalization Notes

- `6-appendix.tex`, line 56 states `x_{-1} = 0` alongside `m_{-1} = 0`; we use the corrected
  initial convention `x_{-1} = x₀` so that `z₀ = x₀` and `x_t - x_{t-1} = -γ m_{t-1} ⊙ η_{t-1}`
  hold for all `t ≥ 0`. See `README.md#formalization-notes` and `WitnessesAndErrata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00565

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

/-! ### Auxiliary momentum-averaged sequence `z_t` -/

section AuxSeq

variable {d b : ℕ} {Ξ Ω : Type*}

/-- Auxiliary momentum-averaged iterate sequence `z_t = x_t + (β₁ / (1 - β₁))(x_t - x_{t-1})`
with boundary initialization `x_{-1} = x₀` so that `z₀ = x₀`. -/
noncomputable def auxSeq (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | t + 1, ω =>
    let xNext := (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params
    let xPrev := (adaSAMTraj cfg gradF B x₀ t ω).params
    xNext + (cfg.beta1 / (1 - cfg.beta1)) • (xNext - xPrev)

/-- Definitional unfolding of `auxSeq` at step `0`. -/
@[simp, grind =]
theorem auxSeq_zero (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    auxSeq cfg gradF B x₀ 0 ω = x₀ := rfl

/-- Definitional unfolding of `auxSeq` at step `t + 1`. -/
theorem auxSeq_succ (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    auxSeq cfg gradF B x₀ (t + 1) ω =
      (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params +
        (cfg.beta1 / (1 - cfg.beta1)) •
          ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).params -
            (adaSAMTraj cfg gradF B x₀ t ω).params) := rfl

/-- Exact displacement `z_t - x_t = -(γ β₁ / (1 - β₁)) • (m_{t-1} ⊙ η_{t-1})` for all `t`. -/
theorem auxSeq_sub_params (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    auxSeq cfg gradF B x₀ t ω - (adaSAMTraj cfg gradF B x₀ t ω).params =
      -(cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
        hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment
          (adaSAMTraj cfg gradF B x₀ t ω).effStep := by
  cases t with
  | zero =>
    simp [auxSeq_zero, adaSAMTraj_zero]
  | succ t =>
    rw [auxSeq_succ, add_sub_cancel_left, adaSAMTraj_succ, adaSAMStep_params,
      sub_sub_cancel_left, smul_neg, smul_smul, ← adaSAMTraj_succ, ← neg_smul]
    congr 1
    ring

/-- Exact telescoping step difference for all `t : ℕ` when `cfg.IsAdmissible`:
`z_{t+1} - z_t = (γ β₁ / (1 - β₁)) • m_{t-1} ⊙ (η_{t-1} - η_t) - γ • g_t ⊙ η_t`. -/
theorem auxSeq_succ_sub {cfg : AdaSAMParams} (hcfg : cfg.IsAdmissible)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω =
      (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
          hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment
            ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
              (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) -
        cfg.lr •
          hadamard
            (batchGrad gradF (B t ω)
              ((adaSAMTraj cfg gradF B x₀ t ω).params +
                samPerturb cfg.rho
                  (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)))
            (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep := by
  have h1m : 1 - cfg.beta1 ≠ 0 := hcfg.one_sub_beta1_ne_zero
  have hz_t := auxSeq_sub_params cfg gradF B x₀ t ω
  have hzt_eq : auxSeq cfg gradF B x₀ t ω =
      (adaSAMTraj cfg gradF B x₀ t ω).params -
        (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
          hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment
            (adaSAMTraj cfg gradF B x₀ t ω).effStep := by
    rw [sub_eq_add_neg, ← neg_smul, ← hz_t]
    abel
  ext j
  rw [auxSeq_succ, hzt_eq]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hadamard_apply]
  have hx : (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params j =
      (adaSAMTraj cfg gradF B x₀ t ω).params j -
        cfg.lr * ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).firstMoment j *
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) := by
    rw [adaSAMTraj_succ, adaSAMStep_params]
    simp [hadamard_apply]
  have hm : (adaSAMTraj cfg gradF B x₀ (t + 1) ω).firstMoment j =
      cfg.beta1 * (adaSAMTraj cfg gradF B x₀ t ω).firstMoment j +
        (1 - cfg.beta1) * batchGrad gradF (B t ω)
          ((adaSAMTraj cfg gradF B x₀ t ω).params +
            samPerturb cfg.rho
              (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)) j := by
    rw [adaSAMTraj_succ, adaSAMStep_firstMoment]
  rw [hx, hm]
  field_simp [h1m]
  ring

/-- `auxSeq` at time `t ≤ T` is `ℱ t`-measurable. -/
theorem measurable_auxSeq {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {T : ℕ}
    (ℱ : Filtration ℕ mΩ) (cfg : AdaSAMParams)
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    {B : ℕ → Ω → Fin b → Ξ}
    (hB : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t ≤ T, Measurable[ℱ t] (auxSeq cfg gradF B x₀ t) := by
  intro t ht
  cases t with
  | zero => exact measurable_const
  | succ t =>
    have hx_next := (measurable_adaSAMTraj ℱ cfg hgradF hB x₀ (t + 1) ht).1
    have hx_prev := ((measurable_adaSAMTraj ℱ cfg hgradF hB x₀ t
      (Nat.le_of_succ_le ht)).1).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have heq : auxSeq cfg gradF B x₀ (t + 1) = fun ω ↦
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params +
          (cfg.beta1 / (1 - cfg.beta1)) •
            ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).params -
              (adaSAMTraj cfg gradF B x₀ t ω).params) := rfl
    rw [heq]
    exact hx_next.add ((hx_next.sub hx_prev).const_smul (cfg.beta1 / (1 - cfg.beta1)))

/-- Uniform bound on `‖z_t ω - x_t ω‖` along the AdaSAM trajectory. -/
theorem norm_auxSeq_sub_params_le {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) :
    ‖auxSeq cfg gradF B x₀ t ω - (adaSAMTraj cfg gradF B x₀ t ω).params‖ ≤
      (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) * (Real.sqrt (d : ℝ) * G / cfg.eps) := by
  cases t with
  | zero =>
    rw [auxSeq_zero, adaSAMTraj_zero, AdaSAMState.init_params, sub_self, norm_zero]
    positivity [hcfg.lr_pos, hcfg.beta1_nonneg, hcfg.one_sub_beta1_pos, hcfg.eps_pos,
      hcfg.eps_pos.le.trans hεG]
  | succ t =>
    rw [auxSeq_succ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (div_nonneg hcfg.beta1_nonneg hcfg.one_sub_beta1_pos.le)]
    have hstep := norm_adaSAMTraj_params_succ_sub_le (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω
    calc (cfg.beta1 / (1 - cfg.beta1)) *
          ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).params -
            (adaSAMTraj cfg gradF B x₀ t ω).params‖
        ≤ (cfg.beta1 / (1 - cfg.beta1)) * (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) :=
          mul_le_mul_of_nonneg_left hstep (div_nonneg hcfg.beta1_nonneg hcfg.one_sub_beta1_pos.le)
      _ = (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) * (Real.sqrt (d : ℝ) * G / cfg.eps) := by ring

/-- Uniform bound on `‖z_t ω - x₀‖` along the AdaSAM trajectory. -/
theorem norm_auxSeq_sub_init_le {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) :
    ‖auxSeq cfg gradF B x₀ t ω - x₀‖ ≤
      ((t : ℝ) + cfg.beta1 / (1 - cfg.beta1)) *
        (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) := by
  have htri := norm_add_le
    (auxSeq cfg gradF B x₀ t ω - (adaSAMTraj cfg gradF B x₀ t ω).params)
    ((adaSAMTraj cfg gradF B x₀ t ω).params - x₀)
  rw [sub_add_sub_cancel] at htri
  have h1 := norm_auxSeq_sub_params_le (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω
  have h2 := norm_adaSAMTraj_params_sub_init_le (gradF := gradF) (B := B) (x₀ := x₀)
    hcfg hb hεG hG t ω
  calc ‖auxSeq cfg gradF B x₀ t ω - x₀‖
      ≤ (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) * (Real.sqrt (d : ℝ) * G / cfg.eps) +
          (t : ℝ) * (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) :=
        htri.trans (add_le_add h1 h2)
    _ = ((t : ℝ) + cfg.beta1 / (1 - cfg.beta1)) *
          (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) := by ring

end AuxSeq

/-! ### Carathéodory joint measurability and uniform gradient bounds -/

section CaratheodoryAndBounds

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Carathéodory joint measurability: if `F ξ` has `L`-Lipschitz gradient `gradF ξ` for every `ξ`
and `ξ ↦ gradF ξ x` is measurable for every `x`, then `Function.uncurry gradF` is strongly
measurable on `Ξ × EuclideanSpace ℝ (Fin d)`. -/
theorem stronglyMeasurable_uncurry_of_hasLipschitzGrad {L : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hFSmooth : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (gradF ξ))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x)) :
    StronglyMeasurable (Function.uncurry gradF) := by
  let u : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d) := fun x ξ ↦ gradF ξ x
  have hu_cont : ∀ ξ, Continuous (fun x ↦ u x ξ) := fun ξ ↦ (hFSmooth ξ).continuous_grad
  have hu_sm : ∀ x, StronglyMeasurable (u x) := fun x ↦ (hgradFMeas x).stronglyMeasurable
  have hu : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hu_cont hu_sm
  have hcomp : Function.uncurry gradF = (Function.uncurry u) ∘ Prod.swap := rfl
  rw [hcomp]
  exact hu.comp_measurable measurable_swap

/-- Bochner integrability of `ξ ↦ gradF ξ x` under a probability measure `D` when uniformly
bounded by `G`. -/
private lemma integrable_gradF {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ gradF ξ x) D :=
  Integrable.of_bound (hgradFMeas x).aestronglyMeasurable (Real.sqrt (d : ℝ) * G)
    (Filter.Eventually.of_forall fun ξ ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (hG ξ x))

/-- Unbiasedness `(∫ ξ, gradF ξ x ∂D) = grad x` together with `|gradF ξ x j| ≤ G` implies
`|grad x j| ≤ G`. -/
theorem abs_grad_le_of_unbiased {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |grad x j| ≤ G := by
  have hint := integrable_gradF (D := D) hgradFMeas hG0 hG x
  have hproj : (∫ ξ, gradF ξ x ∂D) j = ∫ ξ, gradF ξ x j ∂D := by
    let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j
    change π (∫ ξ, gradF ξ x ∂D) = ∫ ξ, π (gradF ξ x) ∂D
    exact (π.integral_comp_comm hint).symm
  rw [← hUnbiased x, hproj]
  calc |∫ ξ, gradF ξ x j ∂D|
      = ‖∫ ξ, gradF ξ x j ∂D‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ξ, ‖gradF ξ x j‖ ∂D := norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ, G ∂D := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const G) (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simpa only [Real.norm_eq_abs] using hG ξ x j
    _ = G := by simp

/-- Global Lipschitz bound `|f y - f x| ≤ √d * G * ‖y - x‖` when `f` has gradient `grad`
satisfying `|grad x j| ≤ G`. -/
theorem abs_sub_le_sqrt_card_mul_of_hasLipschitzGrad {L G : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfSmooth : TauCeti.HasLipschitzGrad L f grad) (hG0 : 0 ≤ G)
    (hG : ∀ x j, |grad x j| ≤ G) (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - f x| ≤ Real.sqrt (d : ℝ) * G * ‖y - x‖ := by
  have hdiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ f z :=
    fun z _ ↦ (hfSmooth.hasFDerivAt z).differentiableAt
  have hbound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖fderiv ℝ f z‖ ≤ Real.sqrt (d : ℝ) * G := fun z _ ↦ by
    rw [(hfSmooth.hasFDerivAt z).fderiv, innerSL_apply_norm]
    exact norm_le_sqrt_card_mul_of_abs_le hG0 (hG z)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using hmv

end CaratheodoryAndBounds

/-! ### Mini-batch unbiasedness, variance reduction, and conditional expectation freezing -/

section MiniBatchAndFreezing

variable {d b : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}

/-- Coordinatewise unbiasedness of a mini-batch gradient average `batchGrad gradF (B ·) x`
when each sample `B · ℓ` has law `D` (`0 < b`). -/
theorem integral_batchGrad_eq {D : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hb : 0 < b) {B : Ω → Fin b → Ξ} (hB_meas : ∀ ℓ, Measurable (fun ω ↦ B ω ℓ))
    (hB_law : ∀ ℓ, Measure.map (fun ω ↦ B ω ℓ) P = D)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, batchGrad gradF (B ω) x ∂P) = grad x := by
  have hterm_int : ∀ ℓ : Fin b, Integrable (fun ω ↦ gradF (B ω ℓ) x) P := fun ℓ ↦
    Integrable.of_bound ((hgradFMeas x).comp (hB_meas ℓ)).aestronglyMeasurable
      (Real.sqrt (d : ℝ) * G) (Filter.Eventually.of_forall fun ω ↦
        norm_le_sqrt_card_mul_of_abs_le hG0 (hG (B ω ℓ) x))
  have hterm_eq : ∀ ℓ : Fin b, ∫ ω, gradF (B ω ℓ) x ∂P = grad x := fun ℓ ↦ by
    have hmap : ∫ ω, gradF (B ω ℓ) x ∂P = ∫ ξ, gradF ξ x ∂(Measure.map (fun ω ↦ B ω ℓ) P) :=
      (integral_map_of_stronglyMeasurable (hB_meas ℓ)
        (hgradFMeas x).stronglyMeasurable).symm
    rw [hmap, hB_law ℓ, hUnbiased x]
  simp_rw [batchGrad_def]
  rw [integral_smul, integral_finsetSum _ fun ℓ _ ↦ hterm_int ℓ]
  have hsum : ∑ ℓ : Fin b, ∫ ω, gradF (B ω ℓ) x ∂P = (b : ℝ) • grad x := by
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm_eq ℓ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ b (grad x)).symm
  have hbpos : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [hsum, smul_smul, inv_mul_cancel₀ hbpos, one_smul]

/-- Mini-batch variance reduction for `0 < b` i.i.d. samples of law `D` with single-sample
variance bounded by `σ²` and coordinatewise gradient bound `G`:
`∫ ω, ‖batchGrad gradF (B ω) x - grad x‖² ∂P ≤ σ² / b`. -/
theorem integral_norm_batchGrad_sub_sq_le {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {G σ : ℝ} (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hb : 0 < b) {B : Ω → Fin b → Ξ} (hB_meas : ∀ ℓ, Measurable (fun ω ↦ B ω ℓ))
    (hB_iid : iIndepFun (fun ℓ ω ↦ B ω ℓ) P)
    (hB_law : ∀ ℓ, Measure.map (fun ω ↦ B ω ℓ) P = D)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖batchGrad gradF (B ω) x - grad x‖ ^ 2 ∂P ≤ σ ^ 2 / (b : ℝ) := by
  have hgrad_le : ∀ j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased x
  let Y : Fin b → Ω → EuclideanSpace ℝ (Fin d) := fun ℓ ω ↦ gradF (B ω ℓ) x - grad x
  have hY_meas : ∀ ℓ, Measurable (Y ℓ) := fun ℓ ↦
    ((hgradFMeas x).comp (hB_meas ℓ)).sub measurable_const
  have hY_bound : ∀ ℓ ω, ‖Y ℓ ω‖ ≤ 2 * (Real.sqrt (d : ℝ) * G) := fun ℓ ω ↦ by
    calc ‖gradF (B ω ℓ) x - grad x‖
        ≤ ‖gradF (B ω ℓ) x‖ + ‖grad x‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (d : ℝ) * G + Real.sqrt (d : ℝ) * G :=
          add_le_add (norm_le_sqrt_card_mul_of_abs_le hG0 (hG _ x))
            (norm_le_sqrt_card_mul_of_abs_le hG0 hgrad_le)
      _ = 2 * (Real.sqrt (d : ℝ) * G) := by ring
  have hY_int : ∀ ℓ, Integrable (Y ℓ) P := fun ℓ ↦
    Integrable.of_bound (hY_meas ℓ).aestronglyMeasurable (2 * (Real.sqrt (d : ℝ) * G))
      (Filter.Eventually.of_forall (hY_bound ℓ))
  have hY_mean : ∀ ℓ, (∫ ω, Y ℓ ω ∂P) = 0 := fun ℓ ↦ by
    have h1 : Integrable (fun ω ↦ gradF (B ω ℓ) x) P :=
      Integrable.of_bound ((hgradFMeas x).comp (hB_meas ℓ)).aestronglyMeasurable
        (Real.sqrt (d : ℝ) * G)
        (Filter.Eventually.of_forall fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (hG _ x))
    rw [integral_sub h1 (integrable_const _)]
    have hmap : ∫ ω, gradF (B ω ℓ) x ∂P = ∫ ξ, gradF ξ x ∂(Measure.map (fun ω ↦ B ω ℓ) P) :=
      (integral_map_of_stronglyMeasurable (hB_meas ℓ)
        (hgradFMeas x).stronglyMeasurable).symm
    rw [hmap, hB_law ℓ, hUnbiased x, integral_const, probReal_univ, one_smul, sub_self]
  have hY_coord_mean : ∀ ℓ (j : Fin d), ∫ ω, Y ℓ ω j ∂P = 0 := fun ℓ j ↦ by
    let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j
    have hproj : π (∫ ω, Y ℓ ω ∂P) = ∫ ω, π (Y ℓ ω) ∂P := (π.integral_comp_comm (hY_int ℓ)).symm
    calc ∫ ω, Y ℓ ω j ∂P = π (∫ ω, Y ℓ ω ∂P) := hproj.symm
      _ = π 0 := by rw [hY_mean ℓ]
      _ = 0 := map_zero π
  have hinner_int : ∀ ℓ₁ ℓ₂ : Fin b, Integrable (fun ω ↦ ⟪Y ℓ₁ ω, Y ℓ₂ ω⟫) P := fun ℓ₁ ℓ₂ ↦ by
    refine Integrable.of_bound
      (((hY_meas ℓ₁).stronglyMeasurable.inner (hY_meas ℓ₂).stronglyMeasurable).aestronglyMeasurable)
      ((2 * (Real.sqrt (d : ℝ) * G)) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    calc ‖⟪Y ℓ₁ ω, Y ℓ₂ ω⟫‖
        = |⟪Y ℓ₁ ω, Y ℓ₂ ω⟫| := Real.norm_eq_abs _
      _ ≤ ‖Y ℓ₁ ω‖ * ‖Y ℓ₂ ω‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * (Real.sqrt (d : ℝ) * G)) * (2 * (Real.sqrt (d : ℝ) * G)) :=
          mul_le_mul (hY_bound ℓ₁ ω) (hY_bound ℓ₂ ω) (norm_nonneg _)
            (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) hG0))
      _ = (2 * (Real.sqrt (d : ℝ) * G)) ^ 2 := by ring
  have hinner_offdiag : ∀ ℓ₁ ℓ₂ : Fin b, ℓ₁ ≠ ℓ₂ → ∫ ω, ⟪Y ℓ₁ ω, Y ℓ₂ ω⟫ ∂P = 0 :=
    fun ℓ₁ ℓ₂ hne ↦ by
      have hind := hB_iid.indepFun hne
      have hcoord : ∀ j : Fin d, ∫ ω, Y ℓ₁ ω j * Y ℓ₂ ω j ∂P = 0 := fun j ↦ by
        let φ : Ξ → ℝ := fun ξ ↦ (gradF ξ x - grad x) j
        have hφ_meas : Measurable φ :=
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
            ((hgradFMeas x).sub measurable_const)
        have hInd : IndepFun (fun ω ↦ Y ℓ₁ ω j) (fun ω ↦ Y ℓ₂ ω j) P :=
          hind.comp hφ_meas hφ_meas
        have hm1 : AEStronglyMeasurable (fun ω ↦ Y ℓ₁ ω j) P :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
            (hY_meas ℓ₁)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun ω ↦ Y ℓ₂ ω j) P :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
            (hY_meas ℓ₂)).aestronglyMeasurable
        have hmul : ∫ ω, Y ℓ₁ ω j * Y ℓ₂ ω j ∂P =
            (∫ ω, Y ℓ₁ ω j ∂P) * (∫ ω, Y ℓ₂ ω j ∂P) := by
          simpa using hInd.integral_mul_eq_mul_integral hm1 hm2
        rw [hmul, hY_coord_mean ℓ₁ j, hY_coord_mean ℓ₂ j, mul_zero]
      have hcoord_int : ∀ j : Fin d, Integrable (fun ω ↦ Y ℓ₁ ω j * Y ℓ₂ ω j) P := fun j ↦ by
        refine Integrable.of_bound
          ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
            (hY_meas ℓ₁)).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
                (hY_meas ℓ₂))).aestronglyMeasurable)
          ((2 * (Real.sqrt (d : ℝ) * G)) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hb1 : |Y ℓ₁ ω j| ≤ 2 * (Real.sqrt (d : ℝ) * G) :=
          (EuclideanSpace.abs_apply_le_pi_norm (Y ℓ₁ ω) j).trans
            ((EuclideanSpace.pi_norm_le_norm (Y ℓ₁ ω)).trans (hY_bound ℓ₁ ω))
        have hb2 : |Y ℓ₂ ω j| ≤ 2 * (Real.sqrt (d : ℝ) * G) :=
          (EuclideanSpace.abs_apply_le_pi_norm (Y ℓ₂ ω) j).trans
            ((EuclideanSpace.pi_norm_le_norm (Y ℓ₂ ω)).trans (hY_bound ℓ₂ ω))
        simpa only [Real.norm_eq_abs, abs_mul, sq] using
          mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
      simp_rw [inner_eq_sum_mul]
      rw [integral_finsetSum _ fun j _ ↦ hcoord_int j]
      simp [hcoord]
  have hinner_diag : ∀ ℓ : Fin b, ∫ ω, ‖Y ℓ ω‖ ^ 2 ∂P ≤ σ ^ 2 := fun ℓ ↦ by
    have hsm : StronglyMeasurable (fun ξ : Ξ ↦ ‖gradF ξ x - grad x‖ ^ 2) :=
      (((hgradFMeas x).sub measurable_const).stronglyMeasurable.norm).pow 2
    have hmap : ∫ ω, ‖Y ℓ ω‖ ^ 2 ∂P =
        ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂(Measure.map (fun ω ↦ B ω ℓ) P) :=
      (integral_map_of_stronglyMeasurable (hB_meas ℓ) hsm).symm
    rw [hmap, hB_law ℓ]
    exact hVar x
  have hdiff_eq : ∀ ω, batchGrad gradF (B ω) x - grad x = (b : ℝ)⁻¹ • ∑ ℓ : Fin b, Y ℓ ω :=
    fun ω ↦ by
      rw [batchGrad_def]
      have hconst : (b : ℝ)⁻¹ • ∑ _ℓ : Fin b, grad x = grad x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          (Nat.cast_smul_eq_nsmul ℝ b (grad x)).symm,
          smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'), one_smul]
      conv_lhs => rhs; rw [← hconst]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hsq_eq : ∀ ω, ‖batchGrad gradF (B ω) x - grad x‖ ^ 2 =
      (b : ℝ)⁻¹ ^ 2 * ∑ ℓ₁ : Fin b, ∑ ℓ₂ : Fin b, ⟪Y ℓ₁ ω, Y ℓ₂ ω⟫ := fun ω ↦ by
    rw [hdiff_eq ω, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      sum_inner]
    simp_rw [inner_sum]
    ring
  simp_rw [hsq_eq]
  rw [integral_const_mul, integral_finsetSum _ fun ℓ₁ _ ↦
    integrable_finsetSum _ fun ℓ₂ _ ↦ hinner_int ℓ₁ ℓ₂]
  have hsum_eq : ∑ ℓ₁ : Fin b, ∫ ω, ∑ ℓ₂ : Fin b, ⟪Y ℓ₁ ω, Y ℓ₂ ω⟫ ∂P =
      ∑ ℓ : Fin b, ∫ ω, ‖Y ℓ ω‖ ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
    rw [integral_finsetSum _ fun ℓ₂ _ ↦ hinner_int ℓ₁ ℓ₂,
      Finset.sum_eq_single ℓ₁ (fun ℓ₂ _ hne ↦ hinner_offdiag ℓ₁ ℓ₂ hne.symm)
        (fun hmem ↦ absurd (Finset.mem_univ ℓ₁) hmem)]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hsum_eq]
  calc (b : ℝ)⁻¹ ^ 2 * ∑ ℓ : Fin b, ∫ ω, ‖Y ℓ ω‖ ^ 2 ∂P
      ≤ (b : ℝ)⁻¹ ^ 2 * ∑ _ℓ : Fin b, σ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hinner_diag ℓ) (sq_nonneg _)
    _ = σ ^ 2 / (b : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hbpos : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        field_simp [hbpos]

/-- Conditional expectation freezing: when `X`, `A`, and `η` are `ℱ t`-measurable and bounded,
and `B_t` is independent of `ℱ t` with marginals `D`,
`P[⟪A, batchGrad gradF (B t ·) X ⊙ η⟫ | ℱ t] =ᵐ[P] ⟪A, grad X ⊙ η⟫`. -/
theorem condExp_inner_hadamard_batchGrad_ae_eq {D : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hb : 0 < b) {t : ℕ} {B : Ω → Fin b → Ξ}
    (hB_meas : ∀ ℓ, Measurable (fun ω ↦ B ω ℓ))
    (hB_indep : Indep (MeasurableSpace.pi.comap B) (ℱ t) P)
    (hB_law : ∀ ℓ, Measure.map (fun ω ↦ B ω ℓ) P = D)
    {X A η : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable[ℱ t] X) (hA : Measurable[ℱ t] A) (hη : Measurable[ℱ t] η)
    {CA Cη : ℝ} (hCA : 0 ≤ CA) (hCη : 0 ≤ Cη)
    (hA_bd : ∀ ω, ‖A ω‖ ≤ CA) (hη_bd : ∀ ω, ‖η ω‖ ≤ Cη) :
    P[(fun ω ↦ ⟪A ω, hadamard (batchGrad gradF (B ω) (X ω)) (η ω)⟫) | ℱ t] =ᵐ[P]
      fun ω ↦ ⟪A ω, hadamard (grad (X ω)) (η ω)⟫ := by
  let Z : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (X ω, A ω, η ω)
  have hZ_meas : Measurable[ℱ t] Z := hX.prodMk (hA.prodMk hη)
  have hB_pi : Measurable B := measurable_pi_iff.mpr hB_meas
  let φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (Fin b → Ξ) → ℝ :=
    fun p ↦ ⟪p.1.2.1, hadamard (batchGrad gradF p.2 p.1.1) p.1.2.2⟫
  have hgradF_prod : StronglyMeasurable
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦ batchGrad gradF p.2 p.1.1) := by
    have hterm : ∀ ℓ : Fin b, Measurable
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦ gradF (p.2 ℓ) p.1.1) := fun ℓ ↦ by
      change Measurable (Function.uncurry gradF ∘
        fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦ (p.2 ℓ, p.1.1))
      exact hgradF_uncurry.measurable.comp
        (((measurable_pi_apply ℓ).comp measurable_snd).prodMk
          (measurable_fst.comp measurable_fst))
    have hmeas : Measurable
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦ batchGrad gradF p.2 p.1.1) := by
      simp_rw [batchGrad_def]
      exact (Finset.measurable_fun_sum Finset.univ fun ℓ _ ↦ hterm ℓ).const_smul (b : ℝ)⁻¹
    exact hmeas.stronglyMeasurable
  have hφ_sm : StronglyMeasurable φ := by
    have hA_sm : StronglyMeasurable
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦ p.1.2.1) :=
      (measurable_fst.comp (measurable_snd.comp measurable_fst)).stronglyMeasurable
    have hη_sm : StronglyMeasurable
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦ p.1.2.2) :=
      (measurable_snd.comp (measurable_snd.comp measurable_fst)).stronglyMeasurable
    have hhad : StronglyMeasurable
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × (Fin b → Ξ) ↦
          hadamard (batchGrad gradF p.2 p.1.1) p.1.2.2) :=
      continuous_hadamard.comp_stronglyMeasurable (hgradF_prod.prodMk hη_sm)
    exact hA_sm.inner hhad
  have hφ_meas : Measurable (fun ω ↦ φ (Z ω, B ω)) :=
    hφ_sm.measurable.comp ((hZ_meas.mono (ℱ.le t) le_rfl).prodMk hB_pi)
  have hbg_norm : ∀ y x, ‖batchGrad gradF y x‖ ≤ Real.sqrt (d : ℝ) * G := fun y x ↦
    norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG y x)
  have hφ_int : Integrable (fun ω ↦ φ (Z ω, B ω)) P := by
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable
      (CA * (Real.sqrt (d : ℝ) * G * Cη)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hhad_norm : ‖hadamard (batchGrad gradF (B ω) (X ω)) (η ω)‖ ≤
        Real.sqrt (d : ℝ) * G * Cη := by
      have hsq : ‖hadamard (batchGrad gradF (B ω) (X ω)) (η ω)‖ ^ 2 ≤
          (Real.sqrt (d : ℝ) * G * Cη) ^ 2 := by
        calc ‖hadamard (batchGrad gradF (B ω) (X ω)) (η ω)‖ ^ 2
            ≤ ‖batchGrad gradF (B ω) (X ω)‖ ^ 2 * ‖η ω‖ ^ 2 :=
              (norm_hadamard_sq_le_norm_sq_mul_piNorm_sq _ _).trans
                (mul_le_mul_of_nonneg_left (piNorm_sq_le_norm_sq _) (sq_nonneg _))
          _ ≤ (Real.sqrt (d : ℝ) * G) ^ 2 * Cη ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbg_norm _ _) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hη_bd ω) 2) (sq_nonneg _) (sq_nonneg _)
          _ = (Real.sqrt (d : ℝ) * G * Cη) ^ 2 := by ring
      nlinarith [norm_nonneg (hadamard (batchGrad gradF (B ω) (X ω)) (η ω)),
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hG0) hCη]
    calc ‖φ (Z ω, B ω)‖
        = |⟪A ω, hadamard (batchGrad gradF (B ω) (X ω)) (η ω)⟫| := Real.norm_eq_abs _
      _ ≤ ‖A ω‖ * ‖hadamard (batchGrad gradF (B ω) (X ω)) (η ω)‖ := abs_real_inner_le_norm _ _
      _ ≤ CA * (Real.sqrt (d : ℝ) * G * Cη) :=
          mul_le_mul (hA_bd ω) hhad_norm (norm_nonneg _) hCA
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hZ_meas hB_pi hB_indep hφ_sm hφ_int
  have hint_eq : ∀ ω, ∫ y, φ (Z ω, y) ∂(P.map B) =
      ⟪A ω, hadamard (grad (X ω)) (η ω)⟫ := fun ω ↦ by
    have hsm_y : StronglyMeasurable (fun y : Fin b → Ξ ↦ φ (Z ω, y)) :=
      hφ_sm.comp_measurable (measurable_const.prodMk measurable_id)
    rw [integral_map_of_stronglyMeasurable hB_pi hsm_y]
    have hcomm : ∀ v : EuclideanSpace ℝ (Fin d),
        ⟪A ω, hadamard v (η ω)⟫ = (innerSL ℝ (hadamard (A ω) (η ω))) v := fun v ↦ by
      simp only [innerSL_apply_apply, inner_eq_sum_mul, hadamard_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hlin : ∀ ω', φ (Z ω, B ω') = (innerSL ℝ (hadamard (A ω) (η ω)))
        (batchGrad gradF (B ω') (X ω)) := fun ω' ↦ by
      dsimp only [φ, Z]
      exact hcomm (batchGrad gradF (B ω') (X ω))
    simp_rw [hlin]
    have hbg_int : Integrable (fun ω' ↦ batchGrad gradF (B ω') (X ω)) P := by
      have hterm_m : ∀ ℓ : Fin b, Measurable (fun ω' ↦ gradF (B ω' ℓ) (X ω)) :=
        fun ℓ ↦ (hgradFMeas (X ω)).comp (hB_meas ℓ)
      have hbg_m : Measurable (fun ω' ↦ batchGrad gradF (B ω') (X ω)) := by
        simp_rw [batchGrad_def]
        exact (Finset.measurable_fun_sum Finset.univ fun ℓ _ ↦ hterm_m ℓ).const_smul (b : ℝ)⁻¹
      exact Integrable.of_bound hbg_m.aestronglyMeasurable (Real.sqrt (d : ℝ) * G)
        (Filter.Eventually.of_forall fun ω' ↦ hbg_norm _ _)
    rw [(innerSL ℝ (hadamard (A ω) (η ω))).integral_comp_comm hbg_int]
    rw [integral_batchGrad_eq hgradFMeas hG0 hG hUnbiased hb hB_meas hB_law (X ω)]
    exact (hcomm (grad (X ω))).symm
  filter_upwards [hcond] with ω hω
  simpa only [hint_eq ω] using hω

/-- Full-expectation freezing identity obtained by integrating
`condExp_inner_hadamard_batchGrad_ae_eq`. -/
theorem integral_inner_hadamard_batchGrad_eq {D : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hb : 0 < b) {t : ℕ} {B : Ω → Fin b → Ξ}
    (hB_meas : ∀ ℓ, Measurable (fun ω ↦ B ω ℓ))
    (hB_indep : Indep (MeasurableSpace.pi.comap B) (ℱ t) P)
    (hB_law : ∀ ℓ, Measure.map (fun ω ↦ B ω ℓ) P = D)
    {X A η : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable[ℱ t] X) (hA : Measurable[ℱ t] A) (hη : Measurable[ℱ t] η)
    {CA Cη : ℝ} (hCA : 0 ≤ CA) (hCη : 0 ≤ Cη)
    (hA_bd : ∀ ω, ‖A ω‖ ≤ CA) (hη_bd : ∀ ω, ‖η ω‖ ≤ Cη) :
    ∫ ω, ⟪A ω, hadamard (batchGrad gradF (B ω) (X ω)) (η ω)⟫ ∂P =
      ∫ ω, ⟪A ω, hadamard (grad (X ω)) (η ω)⟫ ∂P := by
  have hcond := condExp_inner_hadamard_batchGrad_ae_eq ℱ hgradF_uncurry hgradFMeas hG0 hG
    hUnbiased hb hB_meas hB_indep hB_law hX hA hη hCA hCη hA_bd hη_bd
  rw [← integral_condExp (ℱ.le t)]
  exact integral_congr_ae hcond

/-- Conditional mini-batch variance bound at an `ℱ t`-measurable iterate `X` weighted by
`√(η ω)` with `0 ≤ η ω j ≤ ε⁻¹`:
`∫ ω, ‖(batchGrad gradF (B ω) (X ω) - grad (X ω)) ⊙ √(η ω)‖² ∂P ≤ σ² / (b * ε)`. -/
theorem integral_norm_hadamard_batchGrad_sub_sq_le {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    {L G σ eps : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G) (hε : 0 < eps)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hfSmooth : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hb : 0 < b) {t : ℕ} {B : Ω → Fin b → Ξ}
    (hB_meas : ∀ ℓ, Measurable (fun ω ↦ B ω ℓ))
    (hB_indep : Indep (MeasurableSpace.pi.comap B) (ℱ t) P)
    (hB_iid : iIndepFun (fun ℓ ω ↦ B ω ℓ) P)
    (hB_law : ∀ ℓ, Measure.map (fun ω ↦ B ω ℓ) P = D)
    {X η : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable[ℱ t] X)
    (hη_meas : Measurable η) (hη₀ : ∀ ω j, 0 ≤ η ω j) (hηε : ∀ ω j, η ω j ≤ eps⁻¹) :
    ∫ ω, ‖hadamard (batchGrad gradF (B ω) (X ω) - grad (X ω))
        (elemSqrt (η ω))‖ ^ 2 ∂P ≤
      σ ^ 2 / ((b : ℝ) * eps) := by
  have hgrad_cont : Continuous grad :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, Real.coe_toNNReal L hL]
      exact hfSmooth x y).continuous
  have hB_pi : Measurable B := measurable_pi_iff.mpr hB_meas
  let φ : EuclideanSpace ℝ (Fin d) × (Fin b → Ξ) → ℝ :=
    fun p ↦ ‖batchGrad gradF p.2 p.1 - grad p.1‖ ^ 2
  have hbg_prod : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin b → Ξ) ↦ batchGrad gradF p.2 p.1) := by
    have hterm : ∀ ℓ : Fin b, Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin b → Ξ) ↦ gradF (p.2 ℓ) p.1) := fun ℓ ↦ by
      change Measurable (Function.uncurry gradF ∘
        fun p : EuclideanSpace ℝ (Fin d) × (Fin b → Ξ) ↦ (p.2 ℓ, p.1))
      exact hgradF_uncurry.measurable.comp
        (((measurable_pi_apply ℓ).comp measurable_snd).prodMk measurable_fst)
    have hmeas : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin b → Ξ) ↦ batchGrad gradF p.2 p.1) := by
      simp_rw [batchGrad_def]
      exact (Finset.measurable_fun_sum Finset.univ fun ℓ _ ↦ hterm ℓ).const_smul (b : ℝ)⁻¹
    exact hmeas.stronglyMeasurable
  have hφ_sm : StronglyMeasurable φ :=
    ((hbg_prod.sub (hgrad_cont.measurable.comp measurable_fst).stronglyMeasurable).norm).pow 2
  have hgrad_le : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  have hbd : ∀ x y, ‖batchGrad gradF y x - grad x‖ ^ 2 ≤ (2 * (Real.sqrt (d : ℝ) * G)) ^ 2 :=
    fun x y ↦ by
      have hn : ‖batchGrad gradF y x - grad x‖ ≤ 2 * (Real.sqrt (d : ℝ) * G) := by
        calc ‖batchGrad gradF y x - grad x‖
            ≤ ‖batchGrad gradF y x‖ + ‖grad x‖ := norm_sub_le _ _
          _ ≤ Real.sqrt (d : ℝ) * G + Real.sqrt (d : ℝ) * G :=
              add_le_add (norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG y x))
                (norm_le_sqrt_card_mul_of_abs_le hG0 (hgrad_le x))
          _ = 2 * (Real.sqrt (d : ℝ) * G) := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hφ_int : Integrable (fun ω ↦ φ (X ω, B ω)) P :=
    Integrable.of_bound
      ((hφ_sm.comp_measurable ((hX.mono (ℱ.le t) le_rfl).prodMk hB_pi)).aestronglyMeasurable)
      ((2 * (Real.sqrt (d : ℝ) * G)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [φ]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hbd (X ω) (B ω))
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hX hB_pi hB_indep hφ_sm hφ_int
  have hvar_eq : ∫ ω, ‖batchGrad gradF (B ω) (X ω) - grad (X ω)‖ ^ 2 ∂P ≤ σ ^ 2 / (b : ℝ) := by
    rw [← integral_condExp (ℱ.le t), integral_congr_ae hcond]
    have hpt : ∀ ω, ∫ y, φ (X ω, y) ∂(P.map B) ≤ σ ^ 2 / (b : ℝ) := fun ω ↦ by
      have hsm_y : StronglyMeasurable (fun y : Fin b → Ξ ↦ φ (X ω, y)) :=
        hφ_sm.comp_measurable (measurable_const.prodMk measurable_id)
      rw [integral_map_of_stronglyMeasurable hB_pi hsm_y]
      exact integral_norm_batchGrad_sub_sq_le hgradFMeas hG0 hG hUnbiased hVar hb hB_meas
        hB_iid hB_law (X ω)
    have hint_rhs : Integrable (fun ω ↦ ∫ y, φ (X ω, y) ∂(P.map B)) P :=
      (integrable_condExp (μ := P) (m := ℱ t)).congr hcond
    calc ∫ ω, (∫ y, φ (X ω, y) ∂(P.map B)) ∂P
        ≤ ∫ _ω, (σ ^ 2 / (b : ℝ)) ∂P := integral_mono hint_rhs (integrable_const _) hpt
      _ = σ ^ 2 / (b : ℝ) := by simp
  have hlhs_int : Integrable (fun ω ↦
      ‖hadamard (batchGrad gradF (B ω) (X ω) - grad (X ω)) (elemSqrt (η ω))‖ ^ 2) P := by
    have hX' : Measurable X := hX.mono (ℱ.le t) le_rfl
    have hbg_meas : Measurable (fun ω ↦ batchGrad gradF (B ω) (X ω)) :=
      measurable_batchGrad_comp hgradF_uncurry hB_meas hX'
    have hm : Measurable (fun ω ↦
        ‖hadamard (batchGrad gradF (B ω) (X ω) - grad (X ω)) (elemSqrt (η ω))‖ ^ 2) :=
      ((continuous_hadamard.measurable.comp ((hbg_meas.sub (hgrad_cont.measurable.comp hX')).prodMk
        (continuous_elemSqrt.measurable.comp hη_meas))).norm).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable
      (eps⁻¹ * (2 * (Real.sqrt (d : ℝ) * G)) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hpt := (norm_hadamard_elemSqrt_sq_le (batchGrad gradF (B ω) (X ω) - grad (X ω))
      (hη₀ ω) (hηε ω)).trans (mul_le_mul_of_nonneg_left (hbd (X ω) (B ω)) (inv_nonneg.mpr hε.le))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt
  calc ∫ ω, ‖hadamard (batchGrad gradF (B ω) (X ω) - grad (X ω)) (elemSqrt (η ω))‖ ^ 2 ∂P
      ≤ ∫ ω, eps⁻¹ * ‖batchGrad gradF (B ω) (X ω) - grad (X ω)‖ ^ 2 ∂P :=
        integral_mono hlhs_int (hφ_int.const_mul eps⁻¹) fun ω ↦
          norm_hadamard_elemSqrt_sq_le _ (hη₀ ω) (hηε ω)
    _ = eps⁻¹ * ∫ ω, ‖batchGrad gradF (B ω) (X ω) - grad (X ω)‖ ^ 2 ∂P :=
        integral_const_mul _ _
    _ ≤ eps⁻¹ * (σ ^ 2 / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hvar_eq (inv_nonneg.mpr hε.le)
    _ = σ ^ 2 / ((b : ℝ) * eps) := by ring

end MiniBatchAndFreezing

end Papers.arxiv_2303_00565

end
