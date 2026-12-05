module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v1),
   https://arxiv.org/abs/2301.04935v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.Model
public import Papers.arxiv_2301_04935.Stochastic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration

/-!
# Continuity, Integrability, and One-Step Descent Bounds for Nonconvex `ProxSPS`

Supporting Moreau-envelope regularity, quadratic-growth `L¹` bounds, pointwise proximal descent,
and inductive iterate integrability for stochastic proximal Polyak step-size iterations on weakly
convex composite objectives `TauCeti.erealCompositeObj f φ` (`TauCeti.compositeObj f φ`):

* Global Lipschitzness and continuity of `VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj
  f φ) η`, continuity of the Moreau envelope and its gradient, and iterate measurability.
* Quadratic-growth `L¹` bound for weakly convex sample losses `fLoss` and inductive proof of
  second-moment, Moreau-envelope, and gradient-squared integrability together with one-step descent.

## Main declarations

* `Papers.arxiv_2301_04935.norm_proximalOp_compositeEReal_sub_le`,
  `Papers.arxiv_2301_04935.continuous_proximalOp_compositeEReal`,
  `Papers.arxiv_2301_04935.continuous_gradient_toReal_moreauYosida_compositeEReal`,
  `Papers.arxiv_2301_04935.continuous_toReal_moreauYosida_compositeEReal`,
  `Papers.arxiv_2301_04935.measurable_proximalOp_proxSPSIter`
* `Papers.arxiv_2301_04935.integral_abs_fLoss_le_add_mul_sq`,
  `Papers.arxiv_2301_04935.proxSPSNext_nonconvex_pointwise_step`,
  `Papers.arxiv_2301_04935.integrable_proxSPSIter_and_moreauEnv`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v1`: supporting Moreau regularity, integrability, and one-step descent recursion
for Section 4.3.2 (`thm:exact-nonconv-reg`) and Appendix A.3 (`sec:proof-thm-nonconv`).
Composite objectives reuse `TauCeti.erealCompositeObj` and `TauCeti.compositeObj`.

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Continuity, Lipschitzness, and measurability of the weakly convex Moreau calculus -/

section WeakMoreauContinuity

private lemma shiftMod_pos_cond' {ρ lam η : ℝ} (hcond : η * (ρ - lam) < 1) :
    0 < 1 - shiftMod ρ lam * η := by
  rw [shiftMod_def]
  rcases le_total 0 (ρ - lam) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma shiftedComposite_isProper' {E : Type*} [NormedAddCommGroup E] (κ : ℝ)
    (f : E → ℝ) {φ : E → EReal} (hφ : VariationalAnalysis.IsProperPotential φ) :
    VariationalAnalysis.IsProperPotential (shiftedComposite κ f φ) :=
  ⟨fun z ↦ by
      rw [shiftedComposite_def]
      exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hφ.ne_bot z⟩,
   let ⟨z₀, hz₀⟩ := hφ.exists_ne_top
   ⟨z₀, by rw [shiftedComposite_def]; exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩

private lemma shiftedComposite_convex' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hφ : IsPhiAssum lam φ) :
    Convex ℝ {q : E × ℝ | shiftedComposite (shiftMod ρ lam) f φ q.1 ≤ q.2} := by
  have hstr := (isStronglyConvexWith_compositeEReal hf hφ.isStronglyConvex
    hφ.isProper.ne_bot).mono (ε₁ := -shiftMod ρ lam)
    (by rw [shiftMod_def]; linarith [le_max_right (0 : ℝ) (ρ - lam)])
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hstr
  have heq :
      {q : E × ℝ | shiftedComposite (shiftMod ρ lam) f φ q.1 ≤ q.2} =
        {p : E × ℝ |
          TauCeti.erealCompositeObj f φ p.1 - (((-shiftMod ρ lam) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤
            p.2} := by
    ext ⟨z, r⟩
    have hbot : ∀ w, φ w ≠ ⊥ := hφ.isProper.ne_bot
    simp only [Set.mem_ofPred_eq, shiftedComposite_def, TauCeti.erealCompositeObj_def]
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.coe_add_top, EReal.coe_add_top, EReal.top_sub_coe]
    · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  rwa [heq]

private lemma shiftedComposite_lsc' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ lam : ℝ} {f : E → ℝ} {φ : E → EReal} (hf_cont : Continuous f) (hφ : IsPhiAssum lam φ) :
    LowerSemicontinuous (shiftedComposite κ f φ) := by
  have heq : shiftedComposite κ f φ =
      fun z ↦ ((f z + (κ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + φ z := by
    ext z; exact shiftedComposite_def κ f φ z
  rw [heq]
  exact lowerSemicontinuous_coe_add (hf_cont.add (continuous_const.mul (continuous_norm.pow 2)))
    hφ.lsc hφ.isProper.ne_bot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global Lipschitz bound for `VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η`
under `ρ`-weak convexity of `f`, `IsPhiAssum lam φ`, `0 < η`, and `η * (ρ - lam) < 1`. -/
theorem norm_proximalOp_compositeEReal_sub_le {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1)
    (x y : E) :
    ‖VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x -
        VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η y‖ ≤
      (1 - shiftMod ρ lam * (η : ℝ))⁻¹ * ‖x - y‖ := by
  set κ := shiftMod ρ lam
  have hκη : 0 < 1 - κ * (η : ℝ) := shiftMod_pos_cond' hcond
  set σ : ℝ≥0 := Real.toNNReal ((η : ℝ) / (1 - κ * (η : ℝ)))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hη) hκη)
  have hlip := VariationalAnalysis.lipschitzWith_one_proximalOp
    (shiftedComposite_isProper' κ f hφ.isProper) (shiftedComposite_convex' hf hφ)
    (shiftedComposite_lsc' hf_cont hφ) hσ
  have hdist := hlip.dist_le_mul ((1 - κ * (η : ℝ))⁻¹ • x) ((1 - κ * (η : ℝ))⁻¹ • y)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hκη.le)] at hdist
  rw [proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond x,
    proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond y]
  exact hdist

/-- Continuity of `VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η` under weak
convexity of `f` and `η * (ρ - lam) < 1`. -/
theorem continuous_proximalOp_compositeEReal {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) :
    Continuous (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η) := by
  set M : ℝ≥0 := Real.toNNReal (1 - shiftMod ρ lam * (η : ℝ))⁻¹
  have hM : (M : ℝ) = (1 - shiftMod ρ lam * (η : ℝ))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.2 (shiftMod_pos_cond' hcond).le)
  refine (LipschitzWith.of_dist_le_mul (K := M) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, hM]
  exact norm_proximalOp_compositeEReal_sub_le hf hf_cont hφ hη hcond x y

/-- Continuity of the gradient of the weakly convex composite Moreau envelope
`z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal`. -/
theorem continuous_gradient_toReal_moreauYosida_compositeEReal {ρ lam : ℝ} {f : E → ℝ}
    {φ : E → EReal} (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) :
    Continuous (gradient (fun z ↦
      (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal)) := by
  have heq :
      gradient (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) =
      fun x ↦ (η : ℝ)⁻¹ •
        (x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) :=
    funext (gradient_toReal_moreauYosida_compositeEReal hf hf_cont hφ hη hcond)
  rw [heq]
  exact continuous_const.smul
    (continuous_id.sub (continuous_proximalOp_compositeEReal hf hf_cont hφ hη hcond))

/-- Continuity of the weakly convex composite Moreau envelope
`z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal`. -/
theorem continuous_toReal_moreauYosida_compositeEReal {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) :
    Continuous (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) :=
  continuous_iff_continuousAt.2 fun x ↦
    (hasGradientAt_toReal_moreauYosida_compositeEReal
      hf hf_cont hφ hη hcond x).hasFDerivAt.continuousAt

/-- Measurability of the proximal point `ω ↦ proximalOp (TauCeti.erealCompositeObj f φ) η (x^k ω)`
along `proxSPSIter` iterates under measurable sample losses, subgradients, lower bounds, and
samples. -/
theorem measurable_proximalOp_proxSPSIter {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ lam : ℝ} {f : E → ℝ}
    {φ : E → EReal} (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1)
    {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ} {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, 0 < α k) (hfLoss : Measurable (Function.uncurry fLoss))
    (hgLoss : Measurable (Function.uncurry gLoss)) (hC : Measurable C) (x₀ : E)
    {S : ℕ → Ω → 𝒮} (hS : ∀ k : ℕ, Measurable (S k)) (k : ℕ) :
    Measurable (fun ω ↦ VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η
      (proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k)) :=
  (continuous_proximalOp_compositeEReal hf hf_cont hφ hη hcond).measurable.comp
    (measurable_proxSPSIter hφ hα hfLoss hgLoss hC x₀ hS k)

end WeakMoreauContinuity

/-! ### Quadratic-growth `L¹` bounds, pointwise descent step, and inductive integrability -/

section IntegrabilityAndRecursion

private lemma abs_f_le_add_mul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {gradF : E → E} (hf : TauCeti.HasLipschitzGrad L f gradF) (y₀ : E) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : E, |f x| ≤ A + B * ‖x - y₀‖ ^ 2 := by
  refine ⟨|f y₀| + ‖gradF y₀‖ / 2, ‖gradF y₀‖ / 2 + L / 2,
    by positivity, add_nonneg (by positivity) (div_nonneg hf.nonneg (by norm_num)), fun x ↦ ?_⟩
  have hsand := hf.abs_sub_sub_inner_le y₀ x
  have htri : |f x| ≤ |f y₀| + |⟪gradF y₀, x - y₀⟫| + (L / 2) * ‖x - y₀‖ ^ 2 := by
    have h1 : |f x - f y₀ - ⟪gradF y₀, x - y₀⟫| ≥ |f x| - |f y₀| - |⟪gradF y₀, x - y₀⟫| := by
      have ha := abs_sub_abs_le_abs_sub (f x - f y₀) ⟪gradF y₀, x - y₀⟫
      have hb := abs_sub_abs_le_abs_sub (f x) (f y₀)
      linarith
    linarith
  have hcs := abs_real_inner_le_norm (gradF y₀) (x - y₀)
  have hhalf : ‖x - y₀‖ ≤ (1 + ‖x - y₀‖ ^ 2) / 2 := by nlinarith [sq_nonneg (1 - ‖x - y₀‖)]
  nlinarith [norm_nonneg (gradF y₀)]

/-- Quadratic-growth `L¹` bound for `s ↦ |fLoss x s|` deduced from `ρ s`-weak convexity of
`fLoss · s`, `L`-smoothness of `f = E_P[fLoss · S]`, and `HasGradNoise` at `y₀`. -/
theorem integral_abs_fLoss_le_add_mul_sq {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {L β : ℝ} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ} {ρ : 𝒮 → ℝ}
    {f : E → ℝ} {gradF : E → E} (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (y₀ : E) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : E, ∫ s, |fLoss x s| ∂P ≤ A + B * ‖x - y₀‖ ^ 2 := by
  have hg₀_meas : Measurable (fun s ↦ gLoss y₀ s) :=
    hgLoss_meas.comp (measurable_const.prodMk measurable_id)
  have hdiff_int : Integrable (fun s ↦ ‖gLoss y₀ s - gradF y₀‖) P :=
    integrable_of_integrable_sq P (hg₀_meas.sub measurable_const).norm.aestronglyMeasurable
      (hnoise.2 y₀).1
  have hg₀_int : Integrable (fun s ↦ ‖gLoss y₀ s‖) P := by
    refine (hdiff_int.add (integrable_const ‖gradF y₀‖)).mono'
      hg₀_meas.norm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖gLoss y₀ s‖ = ‖(gLoss y₀ s - gradF y₀) + gradF y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖gLoss y₀ s - gradF y₀‖ + ‖gradF y₀‖ := norm_add_le _ _
  obtain ⟨Af, Bf, hAf, hBf, hf_abs⟩ := abs_f_le_add_mul_sq hf_smooth y₀
  set I₁ : ℝ := ∫ s, |fLoss y₀ s| ∂P
  set I₂ : ℝ := ∫ s, ‖gLoss y₀ s‖ ∂P
  set ρ_bar : ℝ := ∫ s, ρ s ∂P
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ ↦ norm_nonneg _
  have hρb : 0 ≤ ρ_bar := integral_nonneg hρ_nn
  refine ⟨2 * I₁ + I₂ + Af, I₂ + ρ_bar + Bf, by positivity, by positivity, fun x ↦ ?_⟩
  let low : 𝒮 → ℝ := fun s ↦
    fLoss y₀ s - ‖gLoss y₀ s‖ / 2 - ((‖gLoss y₀ s‖ + ρ s) / 2) * ‖x - y₀‖ ^ 2
  have hlow_le (s : 𝒮) : low s ≤ fLoss x s := by
    have h1 := add_inner_le_fModel (fun z ↦ fLoss z s) (gLoss y₀ s) (C s) y₀ x
    have h2 := fModel_le_of_hasFDerivAt_weaklyConvex (f := fun z ↦ fLoss z s)
      (hρ_nn s) (hC s x) (hf_wc s) (hfLoss_diff s y₀)
    have hcs := abs_real_inner_le_norm (gLoss y₀ s) (x - y₀)
    have hhalf : ‖x - y₀‖ ≤ (1 + ‖x - y₀‖ ^ 2) / 2 := by nlinarith [sq_nonneg (1 - ‖x - y₀‖)]
    have hmul : ‖gLoss y₀ s‖ * ‖x - y₀‖ ≤ ‖gLoss y₀ s‖ * ((1 + ‖x - y₀‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)
    dsimp only [low]
    linarith [neg_abs_le ⟪gLoss y₀ s, x - y₀⟫]
  have hlow_int : Integrable low P :=
    ((hfLoss_int y₀).sub (hg₀_int.div_const 2)).sub
      (((hg₀_int.add hρ_int).div_const 2).mul_const _)
  have hlow_abs_le (s : 𝒮) :
      |low s| ≤ |fLoss y₀ s| + ‖gLoss y₀ s‖ / 2 + ((‖gLoss y₀ s‖ + ρ s) / 2) * ‖x - y₀‖ ^ 2 := by
    have h_abs1 := abs_sub (fLoss y₀ s - ‖gLoss y₀ s‖ / 2)
      (((‖gLoss y₀ s‖ + ρ s) / 2) * ‖x - y₀‖ ^ 2)
    have h_abs2 := abs_sub (fLoss y₀ s) (‖gLoss y₀ s‖ / 2)
    have h_nn1 : 0 ≤ ‖gLoss y₀ s‖ / 2 := by positivity
    have h_nn2 : 0 ≤ ((‖gLoss y₀ s‖ + ρ s) / 2) * ‖x - y₀‖ ^ 2 :=
      mul_nonneg (div_nonneg (add_nonneg (norm_nonneg _) (hρ_nn s)) (by norm_num)) (sq_nonneg _)
    rw [abs_of_nonneg h_nn1] at h_abs2
    rw [abs_of_nonneg h_nn2] at h_abs1
    dsimp only [low]
    linarith
  have hmaj_int : Integrable (fun s ↦
      |fLoss y₀ s| + ‖gLoss y₀ s‖ / 2 + ((‖gLoss y₀ s‖ + ρ s) / 2) * ‖x - y₀‖ ^ 2) P :=
    (((hfLoss_int y₀).abs).add (hg₀_int.div_const 2)).add
      (((hg₀_int.add hρ_int).div_const 2).mul_const _)
  have hpt (s : 𝒮) : |fLoss x s| ≤ |low s| + (fLoss x s - low s) := by
    have hs : 0 ≤ fLoss x s - low s := sub_nonneg.2 (hlow_le s)
    calc |fLoss x s| = |low s + (fLoss x s - low s)| := by ring_nf
      _ ≤ |low s| + |fLoss x s - low s| := abs_add_le _ _
      _ = |low s| + (fLoss x s - low s) := by rw [abs_of_nonneg hs]
  have hmono1 :=
    integral_mono (hfLoss_int x).abs (hlow_int.abs.add ((hfLoss_int x).sub hlow_int)) hpt
  have hsplit1 := integral_add hlow_int.abs ((hfLoss_int x).sub hlow_int)
  have hsplit2 := integral_sub (hfLoss_int x) hlow_int
  simp only [Pi.add_apply, Pi.sub_apply] at hmono1 hsplit1 hsplit2
  have hneg_low : -∫ s, low s ∂P ≤ ∫ s, |low s| ∂P :=
    (neg_le_abs _).trans abs_integral_le_integral_abs
  have hlow_int_bound : ∫ s, |low s| ∂P ≤
      (I₁ + I₂ / 2) + ((I₂ + ρ_bar) / 2) * ‖x - y₀‖ ^ 2 := by
    have hm := integral_mono hlow_int.abs hmaj_int hlow_abs_le
    have ha1 := integral_add ((hfLoss_int y₀).abs.add (hg₀_int.div_const 2))
      (((hg₀_int.add hρ_int).div_const 2).mul_const (‖x - y₀‖ ^ 2))
    have ha2 := integral_add (hfLoss_int y₀).abs (hg₀_int.div_const 2)
    have ha3 := integral_add hg₀_int hρ_int
    simp only [Pi.add_apply] at ha1 ha2 ha3
    rw [ha1, ha2, integral_div, integral_mul_const, integral_div, ha3] at hm
    exact hm
  have hfx_le : f x ≤ Af + Bf * ‖x - y₀‖ ^ 2 := (le_abs_self _).trans (hf_abs x)
  rw [← hf_eq x] at hsplit2
  linarith

private lemma integrable_comp_of_indepFun_of_norm_le_add_mul_sq
    {Ω E 𝒮 : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮}
    [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} (hhm : Measurable h) (hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P)
    {y₀ : E} {A B : ℝ} (hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤ A + B * ‖x - y₀‖ ^ 2)
    (hX2 : Integrable (fun ω ↦ ‖X ω - y₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ h (X ω, Y ω)) μ := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_aesm_norm : AEStronglyMeasurable (fun x : E ↦ ∫ s, ‖h (x, s)‖ ∂P) (μ.map X) :=
    hhm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have hdom_meas : Measurable (fun x : E ↦ A + B * ‖x - y₀‖ ^ 2) :=
    (continuous_const.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).measurable
  have h_dom : Integrable (fun x : E ↦ A + B * ‖x - y₀‖ ^ 2) (μ.map X) :=
    (integrable_map_measure hdom_meas.aestronglyMeasurable hX.aemeasurable).2
      ((integrable_const A).add (hX2.const_mul B))
  have h_prod : Integrable h ((μ.map X).prod P) := by
    refine (integrable_prod_iff hhm.aestronglyMeasurable).2 ⟨Eventually.of_forall hh_int, ?_⟩
    exact h_dom.mono' h_aesm_norm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hh_le x)
  rw [← hmap] at h_prod
  exact (integrable_map_measure hhm.aestronglyMeasurable hφ).1 h_prod

/-- Pointwise single-step nonconvex `ProxSPS` inequality before taking expectations: avoids
requiring integrability of `φ (x^{k+1})`. -/
theorem proxSPSNext_nonconvex_pointwise_step {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam L θ ρ_bar αk ρs : ℝ} {η : ℝ≥0}
    {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ} {φ : E → EReal} {f : E → ℝ}
    {gradF : E → E} (s : 𝒮) (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc_s : NonsmoothOptimization.IsWeaklyConvex ρs (fun z ↦ fLoss z s)) (hρs : 0 ≤ ρs)
    (hfLoss_diff : ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hf_wc : NonsmoothOptimization.IsWeaklyConvex ρ_bar f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hθ : 1 < θ) (hη : 0 < η) (hcond : (η : ℝ) * (ρ_bar - lam) < 1)
    (hα_pos : 0 < αk) (hα_ub : αk ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹)) (x : E) :
    (1 + αk * lam) *
        ‖proxSPSNext fLoss gLoss C φ αk x s -
          VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x‖ ^ 2 ≤
      (1 + αk * (ρs - (η : ℝ)⁻¹)) *
          ‖x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x‖ ^ 2 +
        θ * αk ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 +
        2 * αk *
          ((fLoss (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) s -
              f (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x)) -
            (fLoss x s - f x)) := by
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hLη_pos : 0 < L + (η : ℝ)⁻¹ := add_pos_of_nonneg_of_pos hf_smooth.nonneg (inv_pos.2 hη_pos)
  set xHat : E := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
  set xNext : E := proxSPSNext fLoss gLoss C φ αk x s
  have hxHat_top : φ xHat ≠ ⊤ :=
    apply_phi_proximalOp_compositeEReal_ne_top hf_wc hf_smooth.continuous hφ hη hcond x
  have hxNext_top : φ xNext ≠ ⊤ := apply_proxSPSNext_ne_top fLoss gLoss C hφ hα_pos x s
  have hbasic := proxSPSNext_sub_sq_le_of_hasFDerivAt_weaklyConvex fLoss gLoss C hφ hα_pos x s
    hxHat_top hρs (hC s xHat) hf_wc_s (hfLoss_diff x)
  have hsmooth := hf_smooth.apply_le_add_inner_add_div_norm_sq x xNext
  have hyoung : ⟪gradF x - gLoss x s, xNext - x⟫ ≤
      (θ * αk / 2) * ‖gradF x - gLoss x s‖ ^ 2 +
        (2 * θ * αk)⁻¹ * ‖xNext - x‖ ^ 2 := by
    have hcs := real_inner_le_norm (gradF x - gLoss x s) (xNext - x)
    have hpos : 0 < θ * αk := mul_pos hθ_pos hα_pos
    set r : ℝ := Real.sqrt (θ * αk)
    have hr : r ^ 2 = θ * αk := Real.sq_sqrt hpos.le
    have hr_ne : r ≠ 0 := Real.sqrt_ne_zero'.2 hpos
    have hsq := sq_nonneg (r * ‖gradF x - gLoss x s‖ - r⁻¹ * ‖xNext - x‖)
    have hsub := sub_sq (r * ‖gradF x - gLoss x s‖) (r⁻¹ * ‖xNext - x‖)
    have h1 : (r * ‖gradF x - gLoss x s‖) ^ 2 = θ * αk * ‖gradF x - gLoss x s‖ ^ 2 := by
      rw [mul_pow, hr]
    have h2 : (r⁻¹ * ‖xNext - x‖) ^ 2 = (θ * αk)⁻¹ * ‖xNext - x‖ ^ 2 := by
      rw [mul_pow, inv_pow, hr]
    have h3 : 2 * (r * ‖gradF x - gLoss x s‖) * (r⁻¹ * ‖xNext - x‖) =
        2 * (‖gradF x - gLoss x s‖ * ‖xNext - x‖) := by
      calc 2 * (r * ‖gradF x - gLoss x s‖) * (r⁻¹ * ‖xNext - x‖)
          = 2 * (r * r⁻¹) * (‖gradF x - gLoss x s‖ * ‖xNext - x‖) := by ring
        _ = 2 * (‖gradF x - gLoss x s‖ * ‖xNext - x‖) := by rw [mul_inv_cancel₀ hr_ne, mul_one]
    have h1' : θ * αk / 2 * ‖gradF x - gLoss x s‖ ^ 2 =
        (θ * αk * ‖gradF x - gLoss x s‖ ^ 2) / 2 := by ring
    have h2' : (2 * θ * αk)⁻¹ * ‖xNext - x‖ ^ 2 = ((θ * αk)⁻¹ * ‖xNext - x‖ ^ 2) / 2 := by
      ring
    linarith
  have hinner_eq : -⟪gLoss x s, xNext - x⟫ =
      ⟪gradF x - gLoss x s, xNext - x⟫ - ⟪gradF x, xNext - x⟫ := by
    rw [inner_sub_left]; ring
  have hgrad_ineq : 2 * αk * (-⟪gLoss x s, xNext - x⟫) ≤
      2 * αk * (f x - f xNext) + θ * αk ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 +
        (θ⁻¹ + αk * L) * ‖xNext - x‖ ^ 2 := by
    have hcomb : -⟪gLoss x s, xNext - x⟫ ≤
        f x - f xNext + (θ * αk / 2) * ‖gradF x - gLoss x s‖ ^ 2 +
          ((2 * θ * αk)⁻¹ + L / 2) * ‖xNext - x‖ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 * αk by positivity)
    have hid1 : 2 * αk * ((θ * αk / 2) * ‖gradF x - gLoss x s‖ ^ 2) =
        θ * αk ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 := by ring
    have hid2 : 2 * αk * (((2 * θ * αk)⁻¹ + L / 2) * ‖xNext - x‖ ^ 2) =
        (θ⁻¹ + αk * L) * ‖xNext - x‖ ^ 2 := by
      field_simp [hα_pos.ne', hθ_pos.ne']
    linarith
  have hprox_ineq := compositeReal_proximalOp_add_le hf_wc hf_smooth.continuous hφ hη hcond
    x xNext hxNext_top
  simp only [TauCeti.compositeObj_def] at hprox_ineq
  change f xHat + (φ xHat).toReal + ‖x - xHat‖ ^ 2 / (2 * (η : ℝ)) ≤
    f xNext + (φ xNext).toReal + ‖x - xNext‖ ^ 2 / (2 * (η : ℝ)) at hprox_ineq
  rw [norm_sub_rev x xNext] at hprox_ineq
  have hprox_scaled : 2 * αk * ((f xHat + (φ xHat).toReal) - (f xNext + (φ xNext).toReal)) ≤
      αk * (η : ℝ)⁻¹ * ‖xNext - x‖ ^ 2 - αk * (η : ℝ)⁻¹ * ‖x - xHat‖ ^ 2 := by
    have h1 : (f xHat + (φ xHat).toReal) - (f xNext + (φ xNext).toReal) ≤
        (2 * (η : ℝ))⁻¹ * ‖xNext - x‖ ^ 2 - (2 * (η : ℝ))⁻¹ * ‖x - xHat‖ ^ 2 := by
      linarith [show ‖xNext - x‖ ^ 2 / (2 * (η : ℝ)) = (2 * (η : ℝ))⁻¹ * ‖xNext - x‖ ^ 2 by ring,
        show ‖x - xHat‖ ^ 2 / (2 * (η : ℝ)) = (2 * (η : ℝ))⁻¹ * ‖x - xHat‖ ^ 2 by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * αk by positivity)
    have hc1 : 2 * αk * ((2 * (η : ℝ))⁻¹ * ‖xNext - x‖ ^ 2) =
        αk * (η : ℝ)⁻¹ * ‖xNext - x‖ ^ 2 := by field_simp [hη_pos.ne']
    have hc2 : 2 * αk * ((2 * (η : ℝ))⁻¹ * ‖x - xHat‖ ^ 2) =
        αk * (η : ℝ)⁻¹ * ‖x - xHat‖ ^ 2 := by field_simp [hη_pos.ne']
    linarith
  have hdrop : (αk * L + αk * (η : ℝ)⁻¹ + θ⁻¹ - 1) * ‖xNext - x‖ ^ 2 ≤ 0 := by
    have hα_prod : αk * (L + (η : ℝ)⁻¹) ≤ 1 - θ⁻¹ := (le_div_iff₀ hLη_pos).1 hα_ub
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

private lemma sq_add_le_two_mul_sq_add {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma one_step_integrability_and_descent {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam L β θ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P - lam) < 1)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E)
    {y₀ : E} (hy₀ : φ y₀ ≠ ⊤) (k : ℕ)
    (hXk2 : Integrable (fun ω ↦
      ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k - y₀‖ ^ 2) μ) :
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun m ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) m
    Integrable (fun ω ↦ ‖xSeq (k + 1) ω - y₀‖ ^ 2) μ ∧
    Integrable (fun ω ↦ env (xSeq k ω)) μ ∧
    Integrable (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) μ ∧
    ∫ ω, env (xSeq (k + 1) ω) ∂μ - ∫ ω, env (xSeq k ω) ∂μ ≤
      -(1 - (η : ℝ) * (∫ s, ρ s ∂P - lam)) / 2 * (α k / (1 + α k * lam)) *
          ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ +
        (β * θ / (2 * (η : ℝ))) * (α k ^ 2 / (1 + α k * lam)) := by
  intro env xSeq
  set ρ_bar : ℝ := ∫ s, ρ s ∂P
  set psiInf : ℝ := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
  have hfwc : NonsmoothOptimization.IsWeaklyConvex ρ_bar f := by
    rw [show f = fun z ↦ ∫ s, fLoss z s ∂P from funext hf_eq]
    exact isWeaklyConvex_integral_of_isWeaklyConvex P hf_wc hfLoss_int hρ_int
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hprox_cont := continuous_proximalOp_compositeEReal hfwc hf_smooth.continuous hφ hη hη_cond
  have henv_cont := continuous_toReal_moreauYosida_compositeEReal hfwc hf_smooth.continuous
    hφ hη hη_cond
  let proxΨ : E → E := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η
  let xHat : ℕ → Ω → E := fun m ω ↦ proxΨ (xSeq m ω)
  have hXk_meas : Measurable (xSeq k) :=
    measurable_proxSPSIter hφ hα_pos hfLoss_meas hgLoss_meas hC_meas x₀ hS_meas k
  have hXk1_meas : Measurable (xSeq (k + 1)) :=
    measurable_proxSPSIter hφ hα_pos hfLoss_meas hgLoss_meas hC_meas x₀ hS_meas (k + 1)
  have hXhat_meas : Measurable (xHat k) := hprox_cont.measurable.comp hXk_meas
  have hXk_indep : ProbabilityTheory.IndepFun (xSeq k) (S k) μ :=
    indepFun_proxSPSIter_sample hφ hα_pos hfLoss_meas hgLoss_meas hC_meas x₀ hS_meas hS_indep k
  have hXhat_indep : ProbabilityTheory.IndepFun (xHat k) (S k) μ :=
    hXk_indep.comp hprox_cont.measurable measurable_id
  set M : ℝ := (1 - shiftMod ρ_bar lam * (η : ℝ))⁻¹
  have hXhat2 : Integrable (fun ω ↦ ‖xHat k ω - y₀‖ ^ 2) μ := by
    have hm : Measurable (fun ω ↦ ‖xHat k ω - y₀‖ ^ 2) :=
      (hXhat_meas.sub measurable_const).norm.pow_const 2
    refine ((hXk2.const_mul (2 * M ^ 2)).add
        (integrable_const (2 * ‖proxΨ y₀ - y₀‖ ^ 2))).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hlip := norm_proximalOp_compositeEReal_sub_le hfwc hf_smooth.continuous hφ hη hη_cond
      (xSeq k ω) y₀
    have htri : ‖xHat k ω - y₀‖ ≤ M * ‖xSeq k ω - y₀‖ + ‖proxΨ y₀ - y₀‖ :=
      calc ‖xHat k ω - y₀‖ = ‖(proxΨ (xSeq k ω) - proxΨ y₀) + (proxΨ y₀ - y₀)‖ := by
              rw [sub_add_sub_cancel]
        _ ≤ ‖proxΨ (xSeq k ω) - proxΨ y₀‖ + ‖proxΨ y₀ - y₀‖ := norm_add_le _ _
        _ ≤ M * ‖xSeq k ω - y₀‖ + ‖proxΨ y₀ - y₀‖ := by linarith
    calc ‖xHat k ω - y₀‖ ^ 2 ≤ 2 * (M * ‖xSeq k ω - y₀‖) ^ 2 + 2 * ‖proxΨ y₀ - y₀‖ ^ 2 :=
          sq_add_le_two_mul_sq_add (norm_nonneg _) htri
      _ = 2 * M ^ 2 * ‖xSeq k ω - y₀‖ ^ 2 + 2 * ‖proxΨ y₀ - y₀‖ ^ 2 := by ring
  have hGap2 : Integrable (fun ω ↦ ‖xSeq k ω - xHat k ω‖ ^ 2) μ := by
    have hm : Measurable (fun ω ↦ ‖xSeq k ω - xHat k ω‖ ^ 2) :=
      (hXk_meas.sub hXhat_meas).norm.pow_const 2
    refine ((hXk2.const_mul 2).add (hXhat2.const_mul 2)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖xSeq k ω - xHat k ω‖ ≤ ‖xSeq k ω - y₀‖ + ‖xHat k ω - y₀‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (xSeq k ω - y₀) (xHat k ω - y₀)
    exact sq_add_le_two_mul_sq_add (norm_nonneg _) htri
  have hGrad2 : Integrable (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) μ := by
    have heq : (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) =
        fun ω ↦ (η : ℝ)⁻¹ ^ 2 * ‖xSeq k ω - xHat k ω‖ ^ 2 := by
      ext ω
      have hn := norm_sub_proximalOp_compositeEReal_eq hfwc hf_smooth.continuous hφ hη hη_cond
        (xSeq k ω)
      have hne : ‖gradient env (xSeq k ω)‖ = (η : ℝ)⁻¹ * ‖xSeq k ω - xHat k ω‖ := by
        dsimp only [env, proxΨ, xHat] at hn ⊢
        rw [hn, ← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
      rw [hne, mul_pow]
    rw [heq]
    exact hGap2.const_mul _
  have hEnv_int_of_sq {X : Ω → E} (hXm : Measurable X)
      (hXsq : Integrable (fun ω ↦ ‖X ω - y₀‖ ^ 2) μ) :
      Integrable (fun ω ↦ env (X ω)) μ := by
    have hm : Measurable (fun ω ↦ env (X ω)) := henv_cont.measurable.comp hXm
    refine ((integrable_const (|psiInf| + |TauCeti.compositeObj f φ y₀|)).add
        (hXsq.const_mul (2 * (η : ℝ))⁻¹)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
    have hlb := le_toReal_moreauYosida_compositeEReal hfwc hf_smooth.continuous hφ hη hη_cond
      (fun w hw ↦ csInf_le hψ_bdd ⟨w, hw, rfl⟩) (X ω)
    have hub := toReal_moreauYosida_compositeEReal_le hfwc hf_smooth.continuous hφ hη hη_cond
      (X ω) y₀ hy₀
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    have hdiv : ‖X ω - y₀‖ ^ 2 / (2 * (η : ℝ)) = (2 * (η : ℝ))⁻¹ * ‖X ω - y₀‖ ^ 2 := by ring
    have hnn : 0 ≤ (2 * (η : ℝ))⁻¹ * ‖X ω - y₀‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le psiInf, abs_nonneg (TauCeti.compositeObj f φ y₀)]
    · linarith [le_abs_self (TauCeti.compositeObj f φ y₀), abs_nonneg psiInf]
  have hEnv_k : Integrable (fun ω ↦ env (xSeq k ω)) μ := hEnv_int_of_sq hXk_meas hXk2
  have hNoise_k := integrable_and_integral_gradNoise_le_of_indepFun hXk_meas (hS_law k) hXk_indep
    hgLoss_meas hf_smooth.continuous_grad.measurable hnoise
  have hNoise_int : Integrable (fun ω ↦ ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2) μ := by
    simpa only [norm_sub_rev] using hNoise_k.1
  have hNoise_le : ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ ≤ β := by
    simpa only [norm_sub_rev] using hNoise_k.2
  obtain ⟨AL, BL, _, _, hL1⟩ := integral_abs_fLoss_le_add_mul_sq hC hf_wc hρ_nn hρ_int
    hfLoss_diff hfLoss_int hf_eq hf_smooth hnoise hgLoss_meas y₀
  have hfLoss_k_int : Integrable (fun ω ↦ fLoss (xSeq k ω) (S k ω)) μ :=
    integrable_comp_of_indepFun_of_norm_le_add_mul_sq hXk_meas (hS_law k) hXk_indep hfLoss_meas
      (fun x ↦ hfLoss_int x)
      (fun x ↦ by simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hL1 x) hXk2
  have hfLoss_hat_int : Integrable (fun ω ↦ fLoss (xHat k ω) (S k ω)) μ :=
    integrable_comp_of_indepFun_of_norm_le_add_mul_sq hXhat_meas (hS_law k) hXhat_indep
      hfLoss_meas (fun x ↦ hfLoss_int x)
      (fun x ↦ by simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hL1 x)
      hXhat2
  have hfLoss_k_eq : ∫ ω, fLoss (xSeq k ω) (S k ω) ∂μ = ∫ ω, f (xSeq k ω) ∂μ :=
    integral_eq_of_indepFun_eq_const hXk_meas (hS_law k) hXk_indep hfLoss_meas hfLoss_k_int
      (fun x ↦ (hf_eq x).symm)
  have hfLoss_hat_eq : ∫ ω, fLoss (xHat k ω) (S k ω) ∂μ = ∫ ω, f (xHat k ω) ∂μ :=
    integral_eq_of_indepFun_eq_const hXhat_meas (hS_law k) hXhat_indep hfLoss_meas hfLoss_hat_int
      (fun x ↦ (hf_eq x).symm)
  obtain ⟨Af, Bf, _, _, hf_abs⟩ := abs_f_le_add_mul_sq hf_smooth y₀
  have hf_k_int : Integrable (fun ω ↦ f (xSeq k ω)) μ :=
    ((integrable_const Af).add (hXk2.const_mul Bf)).mono'
      (hf_smooth.continuous.measurable.comp hXk_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]; exact hf_abs (xSeq k ω))
  have hf_hat_int : Integrable (fun ω ↦ f (xHat k ω)) μ :=
    ((integrable_const Af).add (hXhat2.const_mul Bf)).mono'
      (hf_smooth.continuous.measurable.comp hXhat_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]; exact hf_abs (xHat k ω))
  set ρ_m : 𝒮 → ℝ := hρ_int.aestronglyMeasurable.mk ρ
  have hρ_sm : StronglyMeasurable ρ_m := hρ_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hρ_ae : ρ =ᵐ[P] ρ_m := hρ_int.aestronglyMeasurable.ae_eq_mk
  have hρ_m_Sk_int : Integrable (fun ω ↦ ρ_m (S k ω)) μ :=
    (hS_law k).integrable_fun_comp (hρ_int.congr hρ_ae)
  have hgap_meas : Measurable (fun x : E ↦ ‖x - proxΨ x‖ ^ 2) :=
    ((continuous_id.sub hprox_cont).norm.pow 2).measurable
  have hIndep_ρ : ProbabilityTheory.IndepFun (fun ω ↦ ρ_m (S k ω))
      (fun ω ↦ ‖xSeq k ω - xHat k ω‖ ^ 2) μ :=
    hXk_indep.symm.comp hρ_sm.measurable hgap_meas
  have hρ_prod_ae : (fun ω ↦ ρ (S k ω) * ‖xSeq k ω - xHat k ω‖ ^ 2) =ᵐ[μ]
      (fun ω ↦ ρ_m (S k ω) * ‖xSeq k ω - xHat k ω‖ ^ 2) :=
    (((hS_law k).measurePreserving (hS_meas k)).quasiMeasurePreserving.ae_eq_comp hρ_ae).mul
      EventuallyEq.rfl
  have hρ_prod_int : Integrable (fun ω ↦ ρ (S k ω) * ‖xSeq k ω - xHat k ω‖ ^ 2) μ :=
    (hIndep_ρ.integrable_mul hρ_m_Sk_int hGap2).congr hρ_prod_ae.symm
  have hρ_prod_eq : ∫ ω, ρ (S k ω) * ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ =
      ρ_bar * ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ := by
    have hlaw : ∫ ω, ρ_m (S k ω) ∂μ = ∫ s, ρ_m s ∂P :=
      (hS_law k).integral_comp hρ_sm.aestronglyMeasurable
    rw [integral_congr_ae hρ_prod_ae,
      hIndep_ρ.integral_fun_mul_eq_mul_integral hρ_m_Sk_int.aestronglyMeasurable
        hGap2.aestronglyMeasurable,
      hlaw, integral_congr_ae hρ_ae.symm]
  let R : Ω → ℝ := fun ω ↦
    (1 - α k * (η : ℝ)⁻¹) * ‖xSeq k ω - xHat k ω‖ ^ 2 +
      α k * (ρ (S k ω) * ‖xSeq k ω - xHat k ω‖ ^ 2) +
      θ * α k ^ 2 * ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 +
      2 * α k * ((fLoss (xHat k ω) (S k ω) - f (xHat k ω)) -
        (fLoss (xSeq k ω) (S k ω) - f (xSeq k ω)))
  have hR_int : Integrable R μ :=
    (((hGap2.const_mul (1 - α k * (η : ℝ)⁻¹)).add (hρ_prod_int.const_mul (α k))).add
      (hNoise_int.const_mul (θ * α k ^ 2))).add
      (((hfLoss_hat_int.sub hf_hat_int).sub (hfLoss_k_int.sub hf_k_int)).const_mul (2 * α k))
  have hpt_step (ω : Ω) :
      (1 + α k * lam) * ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2 ≤ R ω := by
    have hstep := proxSPSNext_nonconvex_pointwise_step (S k ω) hφ hC (hf_wc (S k ω))
      (hρ_nn (S k ω)) (hfLoss_diff (S k ω)) hfwc hf_smooth hθ hη hη_cond (hα_pos k) (hα_ub k)
      (xSeq k ω)
    have hnext_eq : proxSPSNext fLoss gLoss C φ (α k) (xSeq k ω) (S k ω) = xSeq (k + 1) ω := by
      dsimp only [xSeq]; rw [proxSPSIter_succ]
    rw [hnext_eq] at hstep
    dsimp only [R, xHat, proxΨ] at hstep ⊢
    linarith
  have hlam_pos : 0 < 1 + α k * lam := by linarith [mul_nonneg (hα_pos k).le hφ.nonneg]
  have hNextHat_scaled_int :
      Integrable (fun ω ↦ (1 + α k * lam) * ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2) μ := by
    have hm : Measurable (fun ω ↦ (1 + α k * lam) * ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2) :=
      measurable_const.mul ((hXk1_meas.sub hXhat_meas).norm.pow_const 2)
    refine hR_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hlam_pos.le (sq_nonneg _))]
    exact hpt_step ω
  have hNextHat2 : Integrable (fun ω ↦ ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2) μ := by
    have heq : (fun ω ↦ ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2) =
        fun ω ↦ (1 + α k * lam)⁻¹ * ((1 + α k * lam) * ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2) := by
      ext ω; field_simp [hlam_pos.ne']
    rw [heq]
    exact hNextHat_scaled_int.const_mul _
  have hXk1_2 : Integrable (fun ω ↦ ‖xSeq (k + 1) ω - y₀‖ ^ 2) μ := by
    have hm : Measurable (fun ω ↦ ‖xSeq (k + 1) ω - y₀‖ ^ 2) :=
      (hXk1_meas.sub measurable_const).norm.pow_const 2
    refine ((hNextHat2.const_mul 2).add (hXhat2.const_mul 2)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖xSeq (k + 1) ω - y₀‖ ≤ ‖xSeq (k + 1) ω - xHat k ω‖ + ‖xHat k ω - y₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (xSeq (k + 1) ω - xHat k ω) (xHat k ω - y₀)
    exact sq_add_le_two_mul_sq_add (norm_nonneg _) htri
  refine ⟨hXk1_2, hEnv_k, hGrad2, ?_⟩
  have hR_int_val : ∫ ω, R ω ∂μ ≤
      (1 + α k * (ρ_bar - (η : ℝ)⁻¹)) * ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ +
        θ * α k ^ 2 * β := by
    have ha1 := integral_add
      (((hGap2.const_mul (1 - α k * (η : ℝ)⁻¹)).add (hρ_prod_int.const_mul (α k))).add
        (hNoise_int.const_mul (θ * α k ^ 2)))
      (((hfLoss_hat_int.sub hf_hat_int).sub (hfLoss_k_int.sub hf_k_int)).const_mul (2 * α k))
    have ha2 := integral_add
      ((hGap2.const_mul (1 - α k * (η : ℝ)⁻¹)).add (hρ_prod_int.const_mul (α k)))
      (hNoise_int.const_mul (θ * α k ^ 2))
    have ha3 := integral_add
      (hGap2.const_mul (1 - α k * (η : ℝ)⁻¹)) (hρ_prod_int.const_mul (α k))
    have hs1 := integral_sub hfLoss_hat_int hf_hat_int
    have hs2 := integral_sub hfLoss_k_int hf_k_int
    have hs12 := integral_sub (hfLoss_hat_int.sub hf_hat_int) (hfLoss_k_int.sub hf_k_int)
    simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3 hs1 hs2 hs12
    have h4 : ∫ ω, ((fLoss (xHat k ω) (S k ω) - f (xHat k ω)) -
        (fLoss (xSeq k ω) (S k ω) - f (xSeq k ω))) ∂μ = 0 := by
      rw [hs12, hs1, hs2, hfLoss_hat_eq, hfLoss_k_eq, sub_self, sub_self, sub_zero]
    have hR_eq : ∫ ω, R ω ∂μ =
        (1 - α k * (η : ℝ)⁻¹) * ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ +
          α k * ∫ ω, ρ (S k ω) * ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ +
          θ * α k ^ 2 * ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ +
          2 * α k * ∫ ω, ((fLoss (xHat k ω) (S k ω) - f (xHat k ω)) -
            (fLoss (xSeq k ω) (S k ω) - f (xSeq k ω))) ∂μ := by
      dsimp only [R]
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul]
    rw [hR_eq, hρ_prod_eq, h4, mul_zero, add_zero]
    have hθ_nn : 0 ≤ θ * α k ^ 2 := mul_nonneg (lt_trans zero_lt_one hθ).le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hNoise_le hθ_nn]
  have hrec_gap : (1 + α k * lam) * ∫ ω, ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2 ∂μ ≤
      (1 + α k * (ρ_bar - (η : ℝ)⁻¹)) * ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ +
        θ * α k ^ 2 * β := by
    have hm := integral_mono hNextHat_scaled_int hR_int hpt_step
    rw [integral_const_mul] at hm
    exact hm.trans hR_int_val
  have henv_pt (ω : Ω) : env (xSeq (k + 1) ω) - env (xSeq k ω) ≤
      (2 * (η : ℝ))⁻¹ * (‖xSeq (k + 1) ω - xHat k ω‖ ^ 2 - ‖xSeq k ω - xHat k ω‖ ^ 2) := by
    have hle := toReal_moreauYosida_compositeEReal_le hfwc hf_smooth.continuous hφ hη hη_cond
      (xSeq (k + 1) ω) (xHat k ω)
      (apply_phi_proximalOp_compositeEReal_ne_top hfwc hf_smooth.continuous hφ hη hη_cond
        (xSeq k ω))
    have heq := toReal_moreauYosida_compositeEReal_eq hfwc hf_smooth.continuous hφ hη hη_cond
      (xSeq k ω)
    dsimp only [env, xHat, proxΨ] at hle heq ⊢
    linarith [show ‖xSeq (k + 1) ω - proxΨ (xSeq k ω)‖ ^ 2 / (2 * (η : ℝ)) =
        (2 * (η : ℝ))⁻¹ * ‖xSeq (k + 1) ω - proxΨ (xSeq k ω)‖ ^ 2 by ring,
      show ‖xSeq k ω - proxΨ (xSeq k ω)‖ ^ 2 / (2 * (η : ℝ)) =
        (2 * (η : ℝ))⁻¹ * ‖xSeq k ω - proxΨ (xSeq k ω)‖ ^ 2 by ring]
  have hEnv_k1 : Integrable (fun ω ↦ env (xSeq (k + 1) ω)) μ := hEnv_int_of_sq hXk1_meas hXk1_2
  have henv_int := integral_mono (hEnv_k1.sub hEnv_k)
    ((hNextHat2.sub hGap2).const_mul (2 * (η : ℝ))⁻¹) henv_pt
  simp only [Pi.sub_apply] at henv_int
  have hsubE := integral_sub hEnv_k1 hEnv_k
  have hsubN := integral_sub hNextHat2 hGap2
  rw [hsubE, integral_const_mul, hsubN] at henv_int
  have hgrad_gap : ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ =
      (η : ℝ) ^ 2 * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := by
    have heq : (fun ω ↦ ‖xSeq k ω - xHat k ω‖ ^ 2) =
        fun ω ↦ (η : ℝ) ^ 2 * ‖gradient env (xSeq k ω)‖ ^ 2 := by
      ext ω
      have hn := norm_sub_proximalOp_compositeEReal_eq hfwc hf_smooth.continuous hφ hη hη_cond
        (xSeq k ω)
      dsimp only [env, xHat, proxΨ] at hn ⊢
      rw [hn, mul_pow]
    rw [heq, integral_const_mul]
  have hdiff_gap : ∫ ω, ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2 ∂μ -
      ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ ≤
      (α k * (ρ_bar - (η : ℝ)⁻¹ - lam) / (1 + α k * lam)) *
          ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ +
        (θ * α k ^ 2 * β) / (1 + α k * lam) := by
    have hdiv := div_le_div_of_nonneg_right hrec_gap hlam_pos.le
    rw [mul_div_cancel_left₀ _ hlam_pos.ne'] at hdiv
    calc ∫ ω, ‖xSeq (k + 1) ω - xHat k ω‖ ^ 2 ∂μ - ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ
        ≤ ((1 + α k * (ρ_bar - (η : ℝ)⁻¹)) * ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ +
            θ * α k ^ 2 * β) / (1 + α k * lam) - ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ :=
          sub_le_sub_right hdiv _
      _ = (α k * (ρ_bar - (η : ℝ)⁻¹ - lam) / (1 + α k * lam)) *
            ∫ ω, ‖xSeq k ω - xHat k ω‖ ^ 2 ∂μ + (θ * α k ^ 2 * β) / (1 + α k * lam) := by
          field_simp [hlam_pos.ne']; ring
  have hscaled := mul_le_mul_of_nonneg_left hdiff_gap (show 0 ≤ (2 * (η : ℝ))⁻¹ by positivity)
  have hid_grad : (2 * (η : ℝ))⁻¹ * ((α k * (ρ_bar - (η : ℝ)⁻¹ - lam) / (1 + α k * lam)) *
      ((η : ℝ) ^ 2 * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ)) =
      -(1 - (η : ℝ) * (ρ_bar - lam)) / 2 * (α k / (1 + α k * lam)) *
        ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := by
    field_simp [hη_pos.ne', hlam_pos.ne']; ring
  have hid_noise : (2 * (η : ℝ))⁻¹ * ((θ * α k ^ 2 * β) / (1 + α k * lam)) =
      (β * θ / (2 * (η : ℝ))) * (α k ^ 2 / (1 + α k * lam)) := by
    field_simp [hη_pos.ne', hlam_pos.ne']
  rw [hgrad_gap] at henv_int hscaled
  rw [mul_add, hid_grad, hid_noise] at hscaled
  linarith [henv_int, hscaled]

/-- **Inductive integrability and one-step descent recursion** for all iterates `k : ℕ`:
for any `y₀` in the effective domain of `φ`, `‖xSeq k · - y₀‖ ^ 2`, `env (xSeq k ·)`, and
`‖gradient env (xSeq k ·)‖ ^ 2` are `μ`-integrable for every `k : ℕ`, and the Moreau envelope
satisfies the exact one-step descent inequality. -/
theorem integrable_proxSPSIter_and_moreauEnv {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam L β θ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P - lam) < 1)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E)
    {y₀ : E} (hy₀ : φ y₀ ≠ ⊤) (k : ℕ) :
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun m ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) m
    Integrable (fun ω ↦ ‖xSeq k ω - y₀‖ ^ 2) μ ∧
    Integrable (fun ω ↦ env (xSeq k ω)) μ ∧
    Integrable (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) μ ∧
    ∫ ω, env (xSeq (k + 1) ω) ∂μ - ∫ ω, env (xSeq k ω) ∂μ ≤
      -(1 - (η : ℝ) * (∫ s, ρ s ∂P - lam)) / 2 * (α k / (1 + α k * lam)) *
          ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ +
        (β * θ / (2 * (η : ℝ))) * (α k ^ 2 / (1 + α k * lam)) := by
  have hstep := fun m hm ↦ one_step_integrability_and_descent hφ hC hf_wc hρ_nn hρ_int hfLoss_diff
    hfLoss_int hf_eq hf_smooth hnoise hψ_bdd hθ hη hη_cond hα_pos hα_ub hS_meas hS_law
    hS_indep hfLoss_meas hgLoss_meas hC_meas x₀ hy₀ m hm
  have hsq_all : ∀ m : ℕ, Integrable (fun ω ↦
      ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) m - y₀‖ ^ 2) μ := by
    intro m
    induction m with
    | zero => simp only [proxSPSIter_zero]; exact integrable_const _
    | succ m ih => exact (hstep m ih).1
  obtain ⟨_, henv, hgrad, hdesc⟩ := hstep k (hsq_all k)
  exact ⟨hsq_all k, henv, hgrad, hdesc⟩

end IntegrabilityAndRecursion
end

end Papers.arxiv_2301_04935

end
