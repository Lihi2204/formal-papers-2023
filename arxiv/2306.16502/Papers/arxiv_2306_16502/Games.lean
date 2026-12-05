module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2306_16502.Defs

import PaperLib.Probability.MarkovProcess.WeightedErgodicity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Papers.arxiv_2306_16502.Convergence
import Papers.arxiv_2306_16502.ConvergenceSGDA
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Min-Max Convex-Concave Games, Merit-Gap Bounds, and Duality-Gap Errata

Stationary anchor-gap `O(γ)` bounds for SGDA and double step-size SEG, restricted merit-gap
bounds (`thm:minmax`, `thm:app-minmax`), game value convergence (`eq:game_value_bound`), and
duality-gap errata (`Appendix/App-convexconcave.tex:37,44`), formalized under standard Lean
axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16502
open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped BigOperators Topology
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Stationary Integrability and Anchor-Gap O(γ) Bounds -/
section StationaryAnchorGap
variable {d : ℕ}

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two a (-b)

private lemma norm_sub_sq_tri {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  simpa [sub_add_sub_cancel] using norm_add_sq_le_two (x - y) (y - z)

private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ ∧ ∫ x, (f x + g x) ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ :=
  ⟨hf.add hg, integral_add hf hg⟩
private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ ∧ ∫ x, (f x - g x) ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ :=
  ⟨hf.sub hg, integral_sub hf hg⟩
private lemma int_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ) {f : α → ℝ}
    (hf : Integrable f μ) :
    Integrable (fun x ↦ c * f x) μ ∧ ∫ x, c * f x ∂μ = c * ∫ x, f x ∂μ :=
  ⟨hf.const_mul c, integral_const_mul c f⟩

private lemma invariant_integral_sub_nonneg {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} {π : Measure α}
    (hπ : κ.Invariant π) {g Φ : α → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable g π) (hΦ_int : Integrable Φ π)
    (hpt : ∀ x, ∫ y, g y ∂(κ x) ≤ g x + Φ x) : 0 ≤ ∫ x, Φ x ∂π := by
  have hgb : Integrable g (π.bind κ) := hπ.def.symm ▸ hg_int
  have hker :=
    ((Measure.integrable_bind_iff κ.measurable hgb.aestronglyMeasurable).mp hgb).2.congr
      (Eventually.of_forall fun x ↦ integral_congr_ae
        (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hg_nn y)))
  have heq : ∫ y, g y ∂π = ∫ x, ∫ y, g y ∂(κ x) ∂π := by
    conv_lhs => rw [← hπ.def]
    exact Measure.integral_bind κ.measurable.aemeasurable hgb
  have hle := integral_mono hker (int_add hg_int hΦ_int).1 hpt
  rw [← heq, (int_add hg_int hΦ_int).2] at hle; linarith

private lemma integral_sub_smul_proj_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    {sigma : ℝ} (hmean : Integrable id μ ∧ ∫ u, u ∂μ = 0)
    (hvar : Integrable (fun u ↦ ‖u‖ ^ 2) μ ∧ ∫ u, ‖u‖ ^ 2 ∂μ ≤ sigma ^ 2)
    (x_c x v : Euc d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u, ‖P (x - t • (v + u) - x_c)‖ ^ 2 ∂μ ≤ ‖P (x - x_c)‖ ^ 2 -
      2 * t * inner ℝ (P v) (P (x - x_c)) + t ^ 2 * (‖P v‖ ^ 2 + sigma ^ 2) := by
  let a : E := P (x - x_c) - t • P v
  have hPu : Integrable (fun u ↦ P u) μ := P.integrable_comp hmean.1
  have hP0 : ∫ u, P u ∂μ = 0 := by
    change ∫ u, P (id u) ∂μ = 0
    rw [P.integral_comp_comm hmean.1, show ∫ u, id u ∂μ = 0 from hmean.2, map_zero]
  have hiz : ∫ u, inner ℝ a (P u) ∂μ = 0 := by rw [integral_inner hPu a, hP0, inner_zero_right]
  have hsq : Integrable (fun u ↦ ‖P u‖ ^ 2) μ := hvar.1.mono'
    (P.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) (hP u) 2)
  have h1 := int_sub (integrable_const (μ := μ) (‖a‖ ^ 2)) (int_mul (2 * t) (hPu.const_inner a)).1
  have h2 := int_add h1.1 (int_mul (t ^ 2) hsq).1
  have heq : (fun u ↦ ‖P (x - t • (v + u) - x_c)‖ ^ 2) =
      fun u ↦ (‖a‖ ^ 2 - 2 * t * inner ℝ a (P u)) + t ^ 2 * ‖P u‖ ^ 2 := funext fun u ↦ by
    rw [show P (x - t • (v + u) - x_c) = a - t • P u by simp [a]; module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have ha_sq : ‖a‖ ^ 2 =
      ‖P (x - x_c)‖ ^ 2 - 2 * t * inner ℝ (P v) (P (x - x_c)) + t ^ 2 * ‖P v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht,
      mul_pow, real_inner_comm]; ring
  have hsq_le : ∫ u, ‖P u‖ ^ 2 ∂μ ≤ sigma ^ 2 :=
    (integral_mono hsq hvar.1 fun u ↦ pow_le_pow_left₀ (norm_nonneg _) (hP u) 2).trans hvar.2
  rw [heq, h2.2, h1.2, (int_mul (2 * t) (hPu.const_inner a)).2, (int_mul (t ^ 2) hsq).2,
    integral_const, smul_eq_mul, probReal_univ, one_mul, hiz, mul_zero, sub_zero, ha_sq]
  nlinarith [mul_le_mul_of_nonneg_left hsq_le (sq_nonneg t)]

private lemma norm_V_sq_le_linearGrowth {V : Euc d → Euc d} {xStar : Euc d} {L : ℝ}
    (hlg : HasLinearGrowth V L) (x : Euc d) :
    ‖V x‖ ^ 2 ≤ 2 * L ^ 2 * ((1 + ‖xStar‖) ^ 2 + ‖x - xStar‖ ^ 2) := by
  have hx : 1 + ‖x‖ ≤ 1 + ‖xStar‖ + ‖x - xStar‖ := by
    have := norm_add_le xStar (x - xStar); rw [add_sub_cancel] at this; linarith
  have h := pow_le_pow_left₀ (norm_nonneg _)
    ((hlg.bound x).trans (mul_le_mul_of_nonneg_left hx hlg.pos.le)) 2
  nlinarith [sq_nonneg ((1 + ‖xStar‖) - ‖x - xStar‖), sq_nonneg L]

private lemma proj_integrability_setup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {V : Euc d → Euc d} (hV : Measurable V)
    (xStar x_c : Euc d) {π : Measure (Euc d)} [IsProbabilityMeasure π]
    (hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π) (hV_int : Integrable (fun x ↦ ‖V x‖ ^ 2) π) :
    Integrable (fun x ↦ ‖x - x_c‖ ^ 2) π ∧ Integrable (fun x ↦ ‖P (x - x_c)‖ ^ 2) π ∧
      Integrable (fun x ↦ inner ℝ (P (V x)) (P (x - x_c))) π := by
  have hxc : Integrable (fun x ↦ ‖x - x_c‖ ^ 2) π :=
    (int_add (int_mul 2 hdiff).1 (integrable_const (2 * ‖xStar - x_c‖ ^ 2))).1.mono'
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_tri x xStar x_c)
  have hg : Integrable (fun x ↦ ‖P (x - x_c)‖ ^ 2) π := hxc.mono'
    ((P.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using
        pow_le_pow_left₀ (norm_nonneg _) (hP (x - x_c)) 2)
  refine ⟨hxc, hg, ((hV_int.add hxc).const_mul (1 / 2)).mono'
    ((P.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable).inner
      (P.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)⟩
  have := abs_real_inner_le_norm (P (V x)) (P (x - x_c))
  have := mul_le_mul (hP (V x)) (hP (x - x_c)) (norm_nonneg _) (norm_nonneg _)
  simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (‖V x‖ - ‖x - x_c‖)]

private lemma integrable_sq_norm_sub_of_linearGrowth {V : Euc d → Euc d} {xStar : Euc d} {L : ℝ}
    (hV : Measurable V) (hlg : HasLinearGrowth V L) {π : Measure (Euc d)} [IsProbabilityMeasure π]
    (hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π) :
    Integrable (fun x ↦ ‖V x‖ ^ 2) π ∧ Integrable (fun x ↦ inner ℝ (V x) (x - xStar)) π := by
  have hV_int : Integrable (fun x ↦ ‖V x‖ ^ 2) π :=
    ((int_mul (2 * L ^ 2) (int_add (integrable_const ((1 + ‖xStar‖) ^ 2)) hdiff).1).1).mono'
      (hV.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using norm_V_sq_le_linearGrowth hlg x)
  exact ⟨hV_int, (proj_integrability_setup (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    hV xStar xStar hdiff hV_int).2.2⟩

private lemma lyapunov_drift_integrable {κ : Kernel (Euc d) (Euc d)} [IsMarkovKernel κ]
    {xStar : Euc d}
    (hd : ∃ c₁ ∈ Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x, Integrable (lyapunovEnergy xStar) (κ x) ∧
      ∫ y, lyapunovEnergy xStar y ∂(κ x) ≤ c₁ * lyapunovEnergy xStar x + c₂)
    {π : Measure (Euc d)} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π := by
  obtain ⟨_, hc₁, _, hc₂, h⟩ := hd
  have hl := (integrable_and_integral_le_of_drift_invariant (measurable_lyapunovEnergy xStar)
    (fun x ↦ (lyapunovEnergy_pos xStar x).le) hc₁.2 hc₂.le h hπ).1
  rw [show (fun x ↦ ‖x - xStar‖ ^ 2) = fun x ↦ lyapunovEnergy xStar x - 1 from
    funext fun x ↦ by rw [lyapunovEnergy_apply]; ring]
  exact hl.sub (integrable_const 1)

/-- Invariant probability measures of `sgdaKernel` integrate `‖x - xStar‖ ^ 2`, `‖V x‖ ^ 2`,
and `inner ℝ (V x) (x - xStar)`. -/
theorem sgda_invariant_integrable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} (hV : Measurable V)
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧ Integrable (fun x ↦ ‖V x‖ ^ 2) π ∧
      Integrable (fun x ↦ inner ℝ (V x) (x - xStar)) π := by
  obtain ⟨_, _⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  have hd := lyapunov_drift_integrable
    (sgdaKernel_energy_quasi_descent hV hwqsm hlg hνU hgamma_pos hgamma_lt) hπ
  exact ⟨hd, integrable_sq_norm_sub_of_linearGrowth hV hlg hd⟩

private lemma sgda_stationary_proj_gap_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {V : Euc d → Euc d} {xStar : Euc d}
    (x_c : Euc d) {mu lam L sigma gamma : ℝ} {νU : Kernel (Euc d) (Euc d)} (hV : Measurable V)
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (P (V x)) (P (x - x_c))) π ∧
      ∫ x, inner ℝ (P (V x)) (P (x - x_c)) ∂π ≤ (gamma / 2) * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2) := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  obtain ⟨hdiff, hV_int, _⟩ := sgda_invariant_integrable hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  obtain ⟨_, hg_int, hinn⟩ := proj_integrability_setup P hP hV xStar x_c hdiff hV_int
  have hgc : Continuous (fun x ↦ ‖P (x - x_c)‖ ^ 2) :=
    (P.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2
  have hpt : ∀ x, ∫ y, ‖P (y - x_c)‖ ^ 2 ∂(sgdaKernel V gamma νU x) ≤ ‖P (x - x_c)‖ ^ 2 +
      (-(2 * gamma) * inner ℝ (P (V x)) (P (x - x_c)) +
        gamma ^ 2 * (‖V x‖ ^ 2 + sigma ^ 2)) := fun x ↦ by
    have hm : Measurable (sgdaStep V gamma x) :=
      (measurable_uncurry_sgdaStep hV gamma).comp ((measurable_const (a := x)).prodMk measurable_id)
    rw [sgdaKernel_apply hV gamma νU x, integral_map hm.aemeasurable hgc.aestronglyMeasurable]
    have hs := integral_sub_smul_proj_sq_le P hP (hmean x) (hvar x) x_c x (V x) hgamma_pos.le
    simp only [sgdaStep_apply]
    nlinarith [hs, sq_nonneg gamma, pow_le_pow_left₀ (norm_nonneg _) (hP (V x)) 2]
  have h1 := int_mul (-(2 * gamma)) hinn
  have h2 := int_mul (gamma ^ 2) (int_add hV_int (integrable_const (μ := π) (sigma ^ 2))).1
  have hΦ := int_add h1.1 h2.1
  have hnn := invariant_integral_sub_nonneg hπ (fun _ ↦ sq_nonneg _) hg_int hΦ.1 hpt
  rw [hΦ.2, h1.2, h2.2, integral_add hV_int (integrable_const _), integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hnn
  have hsc : (2 * gamma) * ∫ x, inner ℝ (P (V x)) (P (x - x_c)) ∂π ≤
      (2 * gamma) * ((gamma / 2) * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2)) := by
    nlinarith [show (2 * gamma) * ((gamma / 2) * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2)) =
      gamma ^ 2 * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2) by ring]
  exact ⟨hinn, le_of_mul_le_mul_left hsc (by positivity)⟩

private lemma integral_norm_V_sq_le_linearGrowth {V : Euc d → Euc d} {xStar : Euc d} {L : ℝ}
    (hlg : HasLinearGrowth V L) {π : Measure (Euc d)} [IsProbabilityMeasure π]
    (hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π) (hV_int : Integrable (fun x ↦ ‖V x‖ ^ 2) π) :
    ∫ x, ‖V x‖ ^ 2 ∂π ≤
      (3 / 2 : ℝ) * L ^ 2 * ∫ x, ‖x - xStar‖ ^ 2 ∂π + 3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 := by
  have hdom := int_add (int_mul ((3 / 2 : ℝ) * L ^ 2) hdiff).1
    (integrable_const (μ := π) (3 * L ^ 2 * (1 + ‖xStar‖) ^ 2))
  have hle := integral_mono hV_int hdom.1 fun x ↦ by
    have hx : ‖x‖ ≤ ‖xStar‖ + ‖x - xStar‖ := by simpa using norm_add_le xStar (x - xStar)
    have hV := pow_le_pow_left₀ (norm_nonneg _) ((hlg.bound x).trans (mul_le_mul_of_nonneg_left
      (by linarith : 1 + ‖x‖ ≤ (1 + ‖xStar‖) + ‖x - xStar‖) hlg.pos.le)) 2
    nlinarith [sq_nonneg (L * ‖x - xStar‖ - 2 * (L * (1 + ‖xStar‖)))]
  rwa [hdom.2, (int_mul _ hdiff).2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hle

/-- Stationary second-moment bound around `xStar` for SGDA invariant probability measures over the
full step-size range `0 < gamma < mu / L ^ 2`. -/
theorem sgda_stationary_norm_sub_sq_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} (hV : Measurable V)
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] (hπ : (sgdaKernel V gamma νU).Invariant π) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ 4 * lam / mu + 6 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2 / L ^ 2 := by
  have hL := hlg.pos; have hmu := hwqsm.mu_pos
  obtain ⟨hdiff, hV_int, hinn⟩ :=
    sgda_invariant_integrable hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hgap := (sgda_stationary_proj_gap_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    xStar hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ).2
  simp only [ContinuousLinearMap.id_apply] at hgap
  have h1 := int_sub (int_mul mu hdiff).1 (integrable_const (μ := π) lam)
  have hw := integral_mono h1.1 hinn hwqsm.bound
  rw [h1.2, (int_mul mu hdiff).2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hw
  have hV_sq := integral_norm_V_sq_le_linearGrowth hlg hdiff hV_int
  have hgL : gamma * L ^ 2 ≤ mu := by linarith [(lt_div_iff₀ (sq_pos_of_pos hL)).mp hgamma_lt]
  have hI0 : 0 ≤ ∫ x, ‖x - xStar‖ ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ zero_lt_two (by positivity)).mpr
    (by linarith) : gamma / 2 ≤ mu / (2 * L ^ 2))
    (by positivity : 0 ≤ 3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + sigma ^ 2)
  have hmul : (mu / 4) * (4 * lam / mu + 6 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2 / L ^ 2) =
      lam + (mu / (2 * L ^ 2)) * (3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + sigma ^ 2) := by
    field_simp [hmu.ne', hL.ne']; ring
  exact le_of_mul_le_mul_left (by rw [hmul]; nlinarith [hgamma_pos]) (by positivity)

private lemma sgda_stationary_proj_gap_const_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {V : Euc d → Euc d} {xStar : Euc d}
    (x_c : Euc d) {mu lam L sigma gamma : ℝ} {νU : Kernel (Euc d) (Euc d)} (hV : Measurable V)
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (P (V x)) (P (x - x_c))) π ∧
      ∫ x, inner ℝ (P (V x)) (P (x - x_c)) ∂π ≤
        (3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * gamma := by
  have hmu := hwqsm.mu_pos; have hL := hlg.pos
  obtain ⟨hdiff, hV_int, _⟩ :=
    sgda_invariant_integrable hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  obtain ⟨hinn, hgap⟩ :=
    sgda_stationary_proj_gap_le P hP x_c hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hnorm := sgda_stationary_norm_sub_sq_le hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hV_sq := integral_norm_V_sq_le_linearGrowth hlg hdiff hV_int
  let C : ℝ := 3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2
  have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (3 / 2 : ℝ) * L ^ 2)
  have heq : (3 / 2 : ℝ) * L ^ 2 * (4 * lam / mu + 6 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2 / L ^ 2) +
      3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + sigma ^ 2 = 2 * C := by
    dsimp [C]; field_simp [hmu.ne', hL.ne']; ring
  exact ⟨hinn, hgap.trans ((mul_le_mul_of_nonneg_left (by linarith :
    ∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2 ≤ 2 * C) (by positivity : 0 ≤ gamma / 2)).trans_eq (by ring))⟩

/-- Stationary anchor-gap `O(γ)` bound for SGDA over `0 < gamma < mu / L ^ 2` and `lam ≥ 0`. -/
theorem sgda_stationary_anchor_gap_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} (hV : Measurable V)
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] (hπ : (sgdaKernel V gamma νU).Invariant π) :
    ∫ x, inner ℝ (V x) (x - xStar) ∂π ≤
      (3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * gamma := by
  simpa using (sgda_stationary_proj_gap_const_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    xStar hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ).2

/-- Stationary shifted-center gap `O(γ)` bound for SGDA over `0 < gamma < mu / L ^ 2`. -/
theorem sgda_stationary_shift_gap_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (x_c : EuclideanSpace ℝ (Fin d))
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (V x) (x - x_c)) π ∧
      ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤
        (3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * gamma := by
  simpa using sgda_stationary_proj_gap_const_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    x_c hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ

private lemma seg_step_condition_ineq_local {mu ell gamma : ℝ} (hmu : 0 < mu) (hell : 0 < ell)
    (hgamma : 0 < gamma) (hle : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) :
    3 * ell ^ 2 * gamma ^ 2 ≤ 1 ∧ 0 ≤ 1 - 2 * mu * gamma - 3 * ell ^ 2 * gamma ^ 2 := by
  have hsum : (2 * mu + Real.sqrt 3 * ell) * gamma ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hle
  have hu1 : Real.sqrt 3 * ell * gamma ≤ 1 := by nlinarith
  have hu_sq : (Real.sqrt 3 * ell * gamma) ^ 2 ≤ Real.sqrt 3 * ell * gamma := by
    nlinarith [show 0 ≤ Real.sqrt 3 * ell * gamma by positivity]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hu_sq; exact ⟨by linarith, by nlinarith⟩

private lemma segStep_norm_sub_sq_le_local {V : Euc d → Euc d} {xStar : Euc d}
    {mu lam ell alpha gamma : ℝ} (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : 0 < gamma)
    (hle : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) (x u₁ u₂ : Euc d) :
    ‖segStep V alpha gamma x u₁ u₂ - xStar‖ ^ 2 ≤
      (1 - alpha * (1 - alpha) * gamma * mu) * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma +
        3 * alpha * gamma ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) -
        2 * alpha * gamma * inner ℝ u₂ (segHalfStep V gamma x u₁ - xStar) := by
  let v := V x + u₁; let xH := segHalfStep V gamma x u₁; let g := V xH + u₂
  have hinn : inner ℝ g (x - xStar) = inner ℝ (V xH) (xH - xStar) + gamma * inner ℝ g v +
      inner ℝ u₂ (xH - xStar) := by
    rw [show x - xStar = (xH - xStar) + gamma • v by simp only [xH, segHalfStep_apply, v]; abel,
      inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_add_left]; ring
  obtain ⟨_, hcond⟩ := seg_step_condition_ineq_local hwqsm.mu_pos hlip.pos hgamma hle
  have hgv : ‖g - v‖ ^ 2 ≤ 3 * (ell ^ 2 * gamma ^ 2 * ‖v‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    have hnx : ‖xH - x‖ = gamma * ‖v‖ := by
      rw [show xH - x = -(gamma • v) by simp only [xH, segHalfStep_apply, v]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hgamma.le]
    have h := pow_le_pow_left₀ (norm_nonneg _) ((hlip.bound x xH).trans_eq (by rw [hnx])) 2
    have h3 := fact_norm_add_three_sq (V xH - V x) (-u₁) u₂; rw [norm_neg] at h3
    rw [show g - v = (V xH - V x) + (-u₁) + u₂ by dsimp [g, v]; abel]; nlinarith
  have haux : gamma ^ 2 * ‖g‖ ^ 2 ≤ 2 * gamma * inner ℝ g (x - xStar) + 2 * lam * gamma -
      2 * gamma * inner ℝ u₂ (xH - xStar) + 3 * gamma ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    have hb : -2 * gamma * inner ℝ (V xH) (xH - xStar) ≤ 2 * lam * gamma := by
      nlinarith [hwqsm.bound xH, hgamma,
        mul_nonneg (mul_nonneg hwqsm.mu_pos.le hgamma.le) (sq_nonneg ‖xH - xStar‖)]
    have hc : gamma ^ 2 * ‖g‖ ^ 2 - 2 * gamma * inner ℝ g (x - xStar) =
        -2 * gamma * inner ℝ (V xH) (xH - xStar) - 2 * gamma * inner ℝ u₂ (xH - xStar) +
          gamma ^ 2 * (‖g - v‖ ^ 2 - ‖v‖ ^ 2) := by
      rw [hinn]; linear_combination -gamma ^ 2 * (norm_sub_sq_real g v)
    nlinarith [sq_nonneg gamma, mul_nonneg (sq_nonneg gamma) (sq_nonneg ‖v‖)]
  have hdrift : -(gamma * inner ℝ g (x - xStar)) ≤ -(mu * gamma / 2) * ‖x - xStar‖ ^ 2 +
      lam * gamma - gamma * inner ℝ u₂ (xH - xStar) +
      (3 * gamma ^ 2 / 2) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    have hlb : ‖x - xStar‖ ^ 2 / 2 - gamma ^ 2 * ‖v‖ ^ 2 ≤ ‖xH - xStar‖ ^ 2 := by
      have h1 := norm_sub_sq_real (x - xStar) (gamma • v)
      have h2 := norm_sub_sq_real (x - xStar) ((2 * gamma) • v)
      rw [real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * gamma), mul_pow] at h2
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma.le, mul_pow] at h1
      rw [show xH - xStar = (x - xStar) - gamma • v by simp only [xH, segHalfStep_apply, v]; abel]
      linarith [sq_nonneg ‖(x - xStar) - (2 * gamma) • v‖]
    have hb : -gamma * inner ℝ (V xH) (xH - xStar) ≤
        -(mu * gamma / 2) * ‖x - xStar‖ ^ 2 + mu * gamma ^ 3 * ‖v‖ ^ 2 + lam * gamma := by
      nlinarith [hwqsm.bound xH, hgamma, mul_nonneg hwqsm.mu_pos.le hgamma.le]
    have hc : -(gamma * inner ℝ g (x - xStar)) = -gamma * inner ℝ (V xH) (xH - xStar) -
        gamma * inner ℝ u₂ (xH - xStar) -
        (gamma ^ 2 / 2) * (‖g‖ ^ 2 + ‖v‖ ^ 2 - ‖g - v‖ ^ 2) := by
      rw [hinn]; linear_combination -(gamma ^ 2 / 2) * (norm_sub_sq_real g v)
    nlinarith [sq_nonneg gamma, sq_nonneg ‖g‖,
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg gamma) zero_le_two) hcond) (sq_nonneg ‖v‖)]
  have hfull := norm_sub_sq_real (x - xStar) ((alpha * gamma) • g)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (mul_pos halpha0 hgamma).le, mul_pow,
    ← show segStep V alpha gamma x u₁ u₂ - xStar = (x - xStar) - (alpha * gamma) • g by
      simp only [segStep_apply, g, xH]; abel, real_inner_comm] at hfull
  linarith [mul_le_mul_of_nonneg_left haux (sq_nonneg alpha),
    mul_le_mul_of_nonneg_left hdrift
      (mul_nonneg (mul_nonneg zero_le_two halpha0.le) (sub_nonneg.mpr halpha1.le))]

/-- Invariant probability measures of `segKernel` integrate `‖x - xStar‖ ^ 2`, `‖V x‖ ^ 2`,
and `inner ℝ (V x) (x - xStar)`. -/
theorem seg_invariant_integrable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hπ : (segKernel V alpha gamma νU).Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧ Integrable (fun x ↦ ‖V x‖ ^ 2) π ∧
      Integrable (fun x ↦ inner ℝ (V x) (x - xStar)) π := by
  obtain ⟨_, _⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  have hd := lyapunov_drift_integrable
    (segKernel_energy_quasi_descent hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt) hπ
  exact ⟨hd, integrable_sq_norm_sub_of_linearGrowth hlip.measurable hlip.hasLinearGrowth hd⟩

private lemma seg_stationary_proj_sq_bind_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {V : Euc d → Euc d} {xStar : Euc d}
    (x_c : Euc d) {mu lam ell alpha gamma sigma : ℝ} {νU : Kernel (Euc d) (Euc d)}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (Euc d)) [IsProbabilityMeasure π] (hπ : (segKernel V alpha gamma νU).Invariant π)
    {Φ : Euc d → ℝ} (c₀ cΨ : ℝ) (hΦ_int : Integrable Φ π) (hcΨ : 0 ≤ cΨ)
    (hinner : ∀ x u₁,
        Integrable (fun u₂ ↦ ‖P (segStep V alpha gamma x u₁ u₂ - x_c)‖ ^ 2)
          (νU (segHalfStep V gamma x u₁)) →
        ∫ u₂, ‖P (segStep V alpha gamma x u₁ u₂ - x_c)‖ ^ 2 ∂(νU (segHalfStep V gamma x u₁)) ≤
          ‖P (x - x_c)‖ ^ 2 + Φ x + c₀ + cΨ * ‖u₁‖ ^ 2) :
    0 ≤ ∫ x, Φ x ∂π + c₀ + cΨ * sigma ^ 2 := by
  obtain ⟨_, _, _, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU; have hV := hlip.measurable
  obtain ⟨_, _, _, _, hdrift⟩ :=
    segKernel_energy_quasi_descent hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt
  obtain ⟨hdiff, hV_int, _⟩ :=
    seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt π hπ
  obtain ⟨_, hg_int, _⟩ := proj_integrability_setup P hP hV xStar x_c hdiff hV_int
  let g : Euc d → ℝ := fun y ↦ ‖P (y - x_c)‖ ^ 2
  have hgc : Continuous g := (P.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2
  have htri := measurable_segStep_triple hV alpha gamma
  have hpt : ∀ x, ∫ y, g y ∂(segKernel V alpha gamma νU x) ≤
      g x + (Φ x + (c₀ + cΨ * sigma ^ 2)) := fun x ↦ by
    let κ₁ : Kernel (Euc d) (Euc d) :=
      ((Kernel.id ×ₖ νU.comap (fun p ↦ segHalfStep V gamma p.1 p.2)
          (measurable_uncurry_segHalfStep hV gamma)).map
        (fun q ↦ segStep V alpha gamma q.1.1 q.1.2 q.2)).comap (Prod.mk x) measurable_prodMk_left
    have hκ₁ : ∀ u₁, κ₁ u₁ = (νU (segHalfStep V gamma x u₁)).map (segStep V alpha gamma x u₁) :=
      fun u₁ ↦ by
        simp only [κ₁, Kernel.comap_apply, Kernel.map_apply _ htri, Kernel.prod_apply,
          Kernel.id_apply]
        rw [Measure.dirac_prod, Measure.map_map htri measurable_prodMk_left]; rfl
    have hbind : segKernel V alpha gamma νU x = (νU x).bind κ₁ :=
      (segKernel_apply hV alpha gamma νU x).trans
        (Measure.bind_congr_right (Eventually.of_forall fun u₁ ↦ (hκ₁ u₁).symm))
    have hint_g : Integrable g (segKernel V alpha gamma νU x) := by
      refine ((hdrift x).1.const_mul (2 + 2 * ‖xStar - x_c‖ ^ 2)).mono'
        hgc.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), lyapunovEnergy_apply]
      have := (pow_le_pow_left₀ (norm_nonneg _) (hP (y - x_c)) 2).trans
        (norm_sub_sq_tri y xStar x_c)
      nlinarith [sq_nonneg ‖y - xStar‖, sq_nonneg ‖xStar - x_c‖]
    have hiff := (Measure.integrable_bind_iff κ₁.measurable hgc.aestronglyMeasurable).mp
      (hbind ▸ hint_g)
    have hm₂ : ∀ u₁, Measurable (segStep V alpha gamma x u₁) := fun u₁ ↦
      htri.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    have hmap_int : ∀ u₁, Integrable (fun u₂ ↦ g (segStep V alpha gamma x u₁ u₂))
        (νU (segHalfStep V gamma x u₁)) := fun u₁ ↦ by
      let xH := segHalfStep V gamma x u₁
      let a : E := P (x - x_c) - (alpha * gamma) • P (V xH)
      refine (int_add (integrable_const (2 * ‖a‖ ^ 2))
        (int_mul (2 * (alpha * gamma) ^ 2) (hvar xH).1).1).1.mono'
        (hgc.measurable.comp (hm₂ u₁)).aestronglyMeasurable (Eventually.of_forall fun u₂ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖P (segStep V alpha gamma x u₁ u₂ - x_c)‖ ^ 2 ≤ _
      rw [show P (segStep V alpha gamma x u₁ u₂ - x_c) = a - (alpha * gamma) • P u₂ by
        simp only [segStep_apply, a, xH, map_sub, map_add, map_smul]; module]
      have hns := norm_sub_sq_le_two a ((alpha * gamma) • P u₂)
      have hsp : ‖(alpha * gamma) • P u₂‖ ^ 2 ≤ (alpha * gamma) ^ 2 * ‖u₂‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos halpha0 hgamma_pos).le, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP u₂) 2) (sq_nonneg _)
      linarith
    have houter := hiff.2.congr (Eventually.of_forall fun u₁ ↦ integral_congr_ae
      (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (sq_nonneg _)))
    have hdom := int_add (integrable_const (μ := νU x) (g x + Φ x + c₀)) (int_mul cΨ (hvar x).1).1
    have hmono := integral_mono houter hdom.1 fun u₁ ↦ by
      rw [hκ₁ u₁, integral_map (hm₂ u₁).aemeasurable hgc.aestronglyMeasurable]
      exact hinner x u₁ (hmap_int u₁)
    rw [hdom.2, (int_mul cΨ (hvar x).1).2, integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hmono
    rw [hbind, Measure.integral_bind κ₁.measurable.aemeasurable (hbind ▸ hint_g)]
    exact hmono.trans (by nlinarith [mul_le_mul_of_nonneg_left (hvar x).2 hcΨ])
  have hΦc := int_add hΦ_int (integrable_const (μ := π) (c₀ + cΨ * sigma ^ 2))
  have hnn := invariant_integral_sub_nonneg hπ (fun _ ↦ sq_nonneg _) hg_int hΦc.1 hpt
  rw [hΦc.2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hnn; linarith

/-- Stationary second-moment bound around `xStar` for SEG invariant probability measures. -/
theorem seg_stationary_norm_sub_sq_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hπ : (segKernel V alpha gamma νU).Invariant π) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ (2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu) := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  obtain ⟨hdiff, _⟩ :=
    seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt π hπ
  let k : ℝ := alpha * (1 - alpha) * gamma * mu
  have hbind := seg_stationary_proj_sq_bind_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    xStar hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt π hπ
    (2 * alpha * lam * gamma + 3 * alpha * gamma ^ 2 * sigma ^ 2) (3 * alpha * gamma ^ 2)
    (int_mul (-k) hdiff).1 (by positivity) fun x u₁ hmap ↦ by
      let xH := segHalfStep V gamma x u₁
      have hu : Integrable (fun u₂ ↦ u₂) (νU xH) := (hmean xH).1
      have hiz : ∫ u₂, inner ℝ u₂ (xH - xStar) ∂(νU xH) = 0 := by
        rw [show (fun u₂ ↦ inner ℝ u₂ (xH - xStar)) = fun u₂ ↦ inner ℝ (xH - xStar) u₂ from
          funext fun u₂ ↦ real_inner_comm _ _, integral_inner hu _, (hmean xH).2,
          inner_zero_right]
      let B₀ := (1 - k) * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma +
        3 * alpha * gamma ^ 2 * ‖u₁‖ ^ 2
      have ha := int_add (integrable_const (μ := νU xH) B₀)
        (int_mul (3 * alpha * gamma ^ 2) (hvar xH).1).1
      have hb := int_mul (2 * alpha * gamma) (hu.inner_const (xH - xStar))
      have hc := int_sub ha.1 hb.1
      have hle := integral_mono hmap hc.1 fun u₂ ↦ by
        simp only [ContinuousLinearMap.id_apply, B₀, k, xH]
        linarith [segStep_norm_sub_sq_le_local hwqsm hlip halpha0 halpha1 hgamma_pos
          hgamma_lt.le x u₁ u₂]
      rw [hc.2, ha.2, hb.2, (int_mul _ (hvar xH).1).2, integral_const, smul_eq_mul,
        probReal_univ, one_mul, hiz, mul_zero, sub_zero] at hle
      have := mul_le_mul_of_nonneg_left (hvar xH).2 (by positivity : 0 ≤ 3 * alpha * gamma ^ 2)
      simp only [ContinuousLinearMap.id_apply]; dsimp [B₀, k] at hle ⊢; linarith
  rw [(int_mul (-k) hdiff).2] at hbind
  have hmu := hwqsm.mu_pos; have hell := hlip.pos
  have h2gm : 2 * gamma * mu ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * mu + Real.sqrt 3 * ell)).mp hgamma_lt.le
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hell.le) hgamma_pos.le]
  have h6 : 6 * gamma ≤ 3 / mu := (le_div_iff₀ hmu).mpr (by linarith)
  have h6g : 6 * gamma * sigma ^ 2 ≤ 3 * sigma ^ 2 / mu :=
    (mul_le_mul_of_nonneg_right h6 (sq_nonneg sigma)).trans_eq (by ring)
  have hsc : (alpha * gamma) * ((1 - alpha) * mu * ∫ x, ‖x - xStar‖ ^ 2 ∂π) ≤
      (alpha * gamma) * (2 * lam + 6 * gamma * sigma ^ 2) := by dsimp [k] at hbind; linarith
  exact (le_div_iff₀ (mul_pos (sub_pos.mpr halpha1) hmu)).mpr
    (by linarith [le_of_mul_le_mul_left hsc (mul_pos halpha0 hgamma_pos)])

private lemma seg_lip_quad_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {V : Euc d → Euc d} {ell gamma : ℝ}
    (hlip : IsLipschitzOp V ell) (hgamma : 0 < gamma) (h3 : 3 * ell ^ 2 * gamma ^ 2 ≤ 1)
    (x u₁ x_c : Euc d) :
    let xH := segHalfStep V gamma x u₁;
    -inner ℝ (P (V xH) - P (V x)) (P (x - x_c)) ≤
        ell * gamma * (‖V x‖ ^ 2 + ‖u₁‖ ^ 2 + ‖x - x_c‖ ^ 2 / 2) ∧
      ‖P (V xH)‖ ^ 2 ≤ 4 * ‖V x‖ ^ 2 + 2 * ‖u₁‖ ^ 2 := by
  intro xH
  have hnx : ‖xH - x‖ = gamma * ‖V x + u₁‖ := by
    rw [show xH - x = -(gamma • (V x + u₁)) by simp only [xH, segHalfStep_apply]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hgamma.le]
  have hlip_h : ‖V xH - V x‖ ≤ ell * gamma * ‖V x + u₁‖ :=
    (hlip.bound x xH).trans_eq (by rw [hnx, mul_assoc])
  have h4 : (‖V x‖ + ‖u₁‖) * ‖x - x_c‖ ≤ ‖V x‖ ^ 2 + ‖u₁‖ ^ 2 + ‖x - x_c‖ ^ 2 / 2 := by
    nlinarith only [sq_nonneg (‖V x‖ - ‖x - x_c‖ / 2), sq_nonneg (‖u₁‖ - ‖x - x_c‖ / 2)]
  have herr1 : -inner ℝ (P (V xH) - P (V x)) (P (x - x_c)) ≤ ‖V xH - V x‖ * ‖x - x_c‖ := by
    rw [← map_sub]
    exact (neg_le.mp (neg_le_of_abs_le (abs_real_inner_le_norm _ _))).trans
      (mul_le_mul (hP _) (hP _) (norm_nonneg _) (norm_nonneg _))
  have hsum1 := norm_add_sq_le_two (V x) (V xH - V x); rw [add_sub_cancel] at hsum1
  have hdiff_sq : ‖V xH - V x‖ ^ 2 ≤ ell ^ 2 * gamma ^ 2 * ‖V x + u₁‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hlip_h 2).trans_eq (by ring)
  have hsum2 := norm_add_sq_le_two (V x) u₁
  have h3_1 : 3 * (ell ^ 2 * gamma ^ 2 * ‖V x + u₁‖ ^ 2) ≤ ‖V x + u₁‖ ^ 2 := by
    nlinarith only [h3, sq_nonneg ‖V x + u₁‖]
  refine ⟨?_, by linarith only [pow_le_pow_left₀ (norm_nonneg _) (hP (V xH)) 2,
    hsum1, hdiff_sq, hsum2, h3_1, sq_nonneg ‖V x + u₁‖]⟩
  linarith only [herr1, mul_le_mul_of_nonneg_right (hlip_h.trans (mul_le_mul_of_nonneg_left
    (norm_add_le _ _) (mul_nonneg hlip.pos.le hgamma.le))) (norm_nonneg (x - x_c)),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hlip.pos.le hgamma.le)]

private lemma seg_stationary_proj_gap_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Euc d →L[ℝ] E) (hP : ∀ w, ‖P w‖ ≤ ‖w‖) {V : Euc d → Euc d} {xStar : Euc d}
    (x_c : Euc d) {mu lam ell sigma alpha gamma : ℝ} {νU : Kernel (Euc d) (Euc d)}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (Euc d)) [IsProbabilityMeasure π] (hπ : (segKernel V alpha gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (P (V x)) (P (x - x_c))) π ∧
      ∫ x, inner ℝ (P (V x)) (P (x - x_c)) ∂π ≤
        ((ell ^ 3 + 2 * ell ^ 2 + ell) * ((2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)) +
          ell * ‖xStar - x_c‖ ^ 2 + (ell + 3 / 2) * sigma ^ 2) * gamma := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  obtain ⟨hdiff, hV_int, _⟩ :=
    seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt π hπ
  obtain ⟨hxc, _, hinn⟩ := proj_integrability_setup P hP hlip.measurable xStar x_c hdiff hV_int
  obtain ⟨h3_le, _⟩ := seg_step_condition_ineq_local hwqsm.mu_pos hlip.pos hgamma_pos hgamma_lt.le
  let C_e := 2 * alpha * gamma ^ 2 * ell; let C_a := alpha ^ 2 * gamma ^ 2
  have h1 := int_add (int_mul (C_e + 4 * C_a) hV_int).1 (int_mul (C_e / 2) hxc).1
  have hΦ := int_sub h1.1 (int_mul (2 * alpha * gamma) hinn).1
  have hbind := seg_stationary_proj_sq_bind_le P hP x_c hwqsm hlip hνU halpha0 halpha1 hgamma_pos
    hgamma_lt π hπ (C_a * sigma ^ 2) (C_e + 2 * C_a) hΦ.1
    (by have := hlip.pos; positivity) fun x u₁ _ ↦ by
      let xH := segHalfStep V gamma x u₁
      have hnoise := integral_sub_smul_proj_sq_le P hP (hmean xH) (hvar xH) x_c x (V xH)
        (mul_pos halpha0 hgamma_pos).le
      obtain ⟨herr, hPV_sq⟩ := seg_lip_quad_bounds P hP hlip hgamma_pos h3_le x u₁ x_c
      have hs : inner ℝ (P (V xH)) (P (x - x_c)) =
          inner ℝ (P (V x)) (P (x - x_c)) + inner ℝ (P (V xH) - P (V x)) (P (x - x_c)) := by
        rw [← inner_add_left, add_sub_cancel]
      have hseg : ∀ u₂, segStep V alpha gamma x u₁ u₂ = x - (alpha * gamma) • (V xH + u₂) :=
        fun u₂ ↦ segStep_apply V alpha gamma x u₁ u₂
      simp_rw [hseg]; rw [hs] at hnoise; dsimp [C_e, C_a, xH] at *
      linarith only [hnoise, mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * alpha * gamma),
        mul_le_mul_of_nonneg_left hPV_sq (by positivity : 0 ≤ alpha ^ 2 * gamma ^ 2)]
  rw [hΦ.2, h1.2, (int_mul (C_e + 4 * C_a) hV_int).2, (int_mul (C_e / 2) hxc).2,
    (int_mul (2 * alpha * gamma) hinn).2] at hbind
  let M₂ := (2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)
  have hnorm := seg_stationary_norm_sub_sq_le hwqsm hlip hνU halpha0 halpha1
    hgamma_pos hgamma_lt π hπ
  have hV_sq : ∫ x, ‖V x‖ ^ 2 ∂π ≤ ell ^ 2 * M₂ := by
    have h0 : V xStar = 0 := mem_viSolutions_iff.mp hwqsm.mem_viSolutions
    have hm := int_mul (ell ^ 2) hdiff
    have hle := integral_mono hV_int hm.1 fun x ↦ by
      have := pow_le_pow_left₀ (norm_nonneg _) (by simpa [h0] using hlip.bound xStar x) 2
      linarith
    rw [hm.2] at hle; exact hle.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg ell))
  have hxc_sq : ∫ x, ‖x - x_c‖ ^ 2 ∂π ≤ 2 * M₂ + 2 * ‖xStar - x_c‖ ^ 2 := by
    have hm := int_add (int_mul 2 hdiff).1 (integrable_const (μ := π) (2 * ‖xStar - x_c‖ ^ 2))
    have hle := integral_mono hxc hm.1 fun x ↦ norm_sub_sq_tri x xStar x_c
    rw [hm.2, (int_mul 2 hdiff).2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
    linarith only [hle, hnorm]
  have hsc : (2 * alpha * gamma) * ∫ x, inner ℝ (P (V x)) (P (x - x_c)) ∂π ≤
      (2 * alpha * gamma) * (gamma * (ell * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2 +
        (1 / 2) * ∫ x, ‖x - x_c‖ ^ 2 ∂π) + (alpha / 2) * (4 * ∫ x, ‖V x‖ ^ 2 ∂π +
        3 * sigma ^ 2))) := by
    dsimp [C_e, C_a] at hbind; linarith
  have hdiv := le_of_mul_le_mul_left hsc (by positivity)
  have hV0 : 0 ≤ ∫ x, ‖V x‖ ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
  have ht1 := mul_le_mul_of_nonneg_left (by linarith only [hV_sq, hxc_sq] :
    ∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2 + (1 / 2) * ∫ x, ‖x - x_c‖ ^ 2 ∂π ≤
      ell ^ 2 * M₂ + sigma ^ 2 + M₂ + ‖xStar - x_c‖ ^ 2) hlip.pos.le
  have ht2 : (alpha / 2) * (4 * ∫ x, ‖V x‖ ^ 2 ∂π + 3 * sigma ^ 2) ≤
      (1 / 2) * (4 * ell ^ 2 * M₂ + 3 * sigma ^ 2) :=
    mul_le_mul (by linarith only [halpha1]) (by linarith only [hV_sq]) (by positivity) (by norm_num)
  exact ⟨hinn, hdiv.trans (by nlinarith only [hdiv, ht1, ht2, hgamma_pos.le])⟩

/-- Stationary anchor-gap `O(γ)` bound for SEG valid for all `lam ≥ 0`. -/
theorem seg_stationary_anchor_gap_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hπ : (segKernel V alpha gamma νU).Invariant π) :
    ∫ x, inner ℝ (V x) (x - xStar) ∂π ≤
      ((ell ^ 3 + 2 * ell ^ 2 + ell) * ((2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)) +
        (ell + 3 / 2) * sigma ^ 2) * gamma := by
  simpa using (seg_stationary_proj_gap_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    xStar hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt π hπ).2

/-- Stationary shifted-center gap `O(γ)` bound for SEG at arbitrary `x_c` and all `lam ≥ 0`. -/
theorem seg_stationary_shift_gap_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (x_c : EuclideanSpace ℝ (Fin d))
    {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hπ : (segKernel V alpha gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (V x) (x - x_c)) π ∧
      ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤
        ((ell ^ 3 + 2 * ell ^ 2 + ell) * ((2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)) +
          ell * ‖xStar - x_c‖ ^ 2 + (ell + 3 / 2) * sigma ^ 2) * gamma := by
  simpa using seg_stationary_proj_gap_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    x_c hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt π hπ

end StationaryAnchorGap

/-! ### 2. Full Restricted Merit-Gap Bounds (`thm:minmax` / `thm:app-minmax`) -/
section MeritGapBounds
variable {d : ℕ}

/-- Under global operator monotonicity, solution nonemptiness, and upper boundedness of the
merit-gap family, `0 ≤ meritGap V x`. -/
theorem meritGap_nonneg {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmono : IsMonotoneOp V) (hne : (viSolutions V).Nonempty)
    (x : EuclideanSpace ℝ (Fin d))
    (hbdd : BddAbove ((fun xStar ↦ inner ℝ (V x) (x - xStar)) '' viSolutions V)) :
    0 ≤ meritGap V x := by
  rw [meritGap_apply]
  obtain ⟨x₀, hx₀⟩ := hne
  have hm := (isMonotoneOp_iff.mp hmono) x x₀
  rw [mem_viSolutions_iff.mp hx₀, sub_zero] at hm
  exact hm.trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)

/-- For every Borel measurable operator `V`, `meritGap V` is Borel measurable. -/
theorem meritGap_measurable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) : Measurable (meritGap V) := by
  by_cases hne : (viSolutions V).Nonempty
  · obtain ⟨D, hDc, hDsub, hDdense⟩ :=
      TopologicalSpace.exists_countable_dense_subset (viSolutions V)
    have hDe : D.Nonempty := by
      by_contra h0; rw [Set.not_nonempty_iff_eq_empty.mp h0, closure_empty] at hDdense
      exact hne.ne_empty (Set.subset_empty_iff.mp hDdense)
    have heq : meritGap V = fun x ↦ sSup ((fun y ↦ inner ℝ (V x) (x - y)) '' D) := by
      ext x; rw [meritGap_apply]; let g : Euc d → ℝ := fun y ↦ inner ℝ (V x) (x - y)
      have hgc : Continuous g :=
        Continuous.inner (𝕜 := ℝ) continuous_const (continuous_const.sub continuous_id)
      have him := (Set.image_mono hDdense).trans (image_closure_subset_closure_image hgc)
      have hbi : BddAbove (g '' viSolutions V) ↔ BddAbove (g '' D) :=
        ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun _ ⟨y, hy, hr⟩ ↦ hM ⟨y, hDsub hy, hr⟩⟩,
         fun ⟨M, hM⟩ ↦ ⟨M, fun _ hr ↦
           (isClosed_Iic.closure_subset_iff.mpr fun _ s ↦ hM s) (him hr)⟩⟩
      by_cases hb : BddAbove (g '' D)
      · exact le_antisymm (csSup_le (hne.image g) fun _ hr ↦
          (isClosed_Iic.closure_subset_iff.mpr fun _ s ↦ le_csSup hb s) (him hr))
          (csSup_le (hDe.image g) fun _ ⟨y, hy, hr⟩ ↦
            hr ▸ le_csSup (hbi.mpr hb) ⟨y, hDsub hy, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove (fun h ↦ hb (hbi.mp h)), Real.sSup_of_not_bddAbove hb]
    rw [heq]; exact Measurable.sSup hDc fun y _ ↦
      continuous_inner.measurable.comp (hV.prodMk (measurable_id.sub measurable_const))
  · rw [show meritGap V = fun _ ↦ 0 from funext fun x ↦ by
      simp [meritGap_apply, Set.not_nonempty_iff_eq_empty.mp hne]]; exact measurable_const

/-- Under `IsWQSM V xStar mu lam`, `meritGap` is bounded above by `inner + ‖V x‖ * √(lam / mu)`. -/
theorem meritGap_le_add_norm_mul {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (hwqsm : IsWQSM V xStar mu lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun x₁ ↦ inner ℝ (V x) (x - x₁)) '' viSolutions V) ∧
      meritGap V x ≤ inner ℝ (V x) (x - xStar) + ‖V x‖ * Real.sqrt (lam / mu) := by
  have hpt : ∀ x₁ ∈ viSolutions V,
      inner ℝ (V x) (x - x₁) ≤ inner ℝ (V x) (x - xStar) + ‖V x‖ * Real.sqrt (lam / mu) := by
    intro x₁ hx₁; have hs := hwqsm.viSolutions_subset_closedBall hx₁
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hs
    rw [show inner ℝ (V x) (x - x₁) = inner ℝ (V x) (x - xStar) + inner ℝ (V x) (xStar - x₁) by
      rw [← inner_add_right]; congr 1; abel]
    linarith [real_inner_le_norm (V x) (xStar - x₁),
      mul_le_mul_of_nonneg_left hs (norm_nonneg (V x))]
  have hb : BddAbove ((fun x₁ ↦ inner ℝ (V x) (x - x₁)) '' viSolutions V) :=
    ⟨_, by rintro _ ⟨x₁, hx₁, rfl⟩; exact hpt x₁ hx₁⟩
  refine ⟨hb, ?_⟩; rw [meritGap_apply]
  exact csSup_le (Set.Nonempty.image _ ⟨xStar, hwqsm.mem_viSolutions⟩)
    fun _ ⟨x₁, hx₁, r⟩ ↦ r ▸ hpt x₁ hx₁

/-- Under global operator monotonicity and `IsWQSM V xStar mu lam`, `0 ≤ meritGap V x`. -/
theorem meritGap_nonneg_of_isWQSM {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ}
    (hmono : IsMonotoneOp V) (hwqsm : IsWQSM V xStar mu lam)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ meritGap V x :=
  meritGap_nonneg hmono ⟨xStar, hwqsm.mem_viSolutions⟩ x (meritGap_le_add_norm_mul hwqsm x).1

/-- When `lam = 0`, `IsWQSM V xStar mu 0` forces `meritGap V x = inner ℝ (V x) (x - xStar)`. -/
theorem meritGap_eq_inner_of_lam_zero {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu : ℝ} (hwqsm : IsWQSM V xStar mu 0)
    (x : EuclideanSpace ℝ (Fin d)) : meritGap V x = inner ℝ (V x) (x - xStar) := by
  rw [meritGap_apply, hwqsm.viSolutions_eq_singleton_of_lam_zero, Set.image_singleton,
    csSup_singleton]

/-- Under `IsWQSM`, square-integrability of `‖x - xStar‖` and `‖V x‖` implies
`Integrable (meritGap V) π`. -/
theorem meritGap_integrable_of_isWQSM {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (hV : Measurable V)
    (hwqsm : IsWQSM V xStar mu lam) {π : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure π] (hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π)
    (hV_int : Integrable (fun x ↦ ‖V x‖ ^ 2) π) : Integrable (meritGap V) π := by
  let R₀ := Real.sqrt (lam / mu)
  refine (((hV_int.add hdiff).div_const 2).add
      ((((integrable_const 1).add hV_int).div_const 2).const_mul R₀)).mono'
    (meritGap_measurable hV).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hb, hup⟩ := meritGap_le_add_norm_mul hwqsm x
  have hlo : inner ℝ (V x) (x - xStar) ≤ meritGap V x := by
    rw [meritGap_apply]; exact le_csSup hb ⟨xStar, hwqsm.mem_viSolutions, rfl⟩
  have habs : |meritGap V x| ≤ |inner ℝ (V x) (x - xStar)| + ‖V x‖ * R₀ := abs_le.mpr
    ⟨by linarith [neg_abs_le (inner ℝ (V x) (x - xStar))],
     by linarith [le_abs_self (inner ℝ (V x) (x - xStar))]⟩
  have hcs := abs_real_inner_le_norm (V x) (x - xStar)
  have hRm := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖V x‖ - 1)] :
    ‖V x‖ ≤ (1 + ‖V x‖ ^ 2) / 2) (Real.sqrt_nonneg (lam / mu))
  simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (‖V x‖ - ‖x - xStar‖)]

/-- `thm:minmax` for SGDA in the unique-solution regime `lam = 0`. -/
theorem thm_minmax_sgda_lam_zero {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu L sigma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu 0) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < mu / L ^ 2 →
      ∀ (π : Measure (EuclideanSpace ℝ (Fin d))), [IsProbabilityMeasure π] →
        (sgdaKernel V gamma νU).Invariant π →
        Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  refine ⟨6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2, by positivity,
    fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, _⟩ := sgda_invariant_integrable hV hwqsm hlg hνU hgp hgl π hπ
  refine ⟨meritGap_integrable_of_isWQSM hV hwqsm hdiff hV_int, ?_⟩
  rw [show meritGap V = fun x ↦ inner ℝ (V x) (x - xStar) from
    funext (meritGap_eq_inner_of_lam_zero hwqsm)]
  simpa using sgda_stationary_anchor_gap_le hV hwqsm hlg hνU hgp hgl π hπ

/-- `thm:minmax` for double step-size SEG in the unique-solution regime `lam = 0`. -/
theorem thm_minmax_seg_lam_zero {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu ell sigma alpha : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < 1 / (2 * mu + Real.sqrt 3 * ell) →
      ∀ (π : Measure (EuclideanSpace ℝ (Fin d))), [IsProbabilityMeasure π] →
        (segKernel V alpha gamma νU).Invariant π →
        Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  have hmu := hwqsm.mu_pos; have hell := hlip.pos; have ha1 := sub_pos.mpr halpha1
  let C := (ell ^ 3 + 2 * ell ^ 2 + ell) * ((3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)) +
    (ell + 3 / 2) * sigma ^ 2
  refine ⟨C, by dsimp [C]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, _⟩ := seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  refine ⟨meritGap_integrable_of_isWQSM hlip.measurable hwqsm hdiff hV_int, ?_⟩
  rw [show meritGap V = fun x ↦ inner ℝ (V x) (x - xStar) from
    funext (meritGap_eq_inner_of_lam_zero hwqsm)]
  simpa [C] using seg_stationary_anchor_gap_le hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ

/-- Monotonicity with `Metric.closedBall x_c r ⊆ viSolutions V` yields
`r * ‖V x‖ ≤ inner ℝ (V x) (x - x_c)`. -/
theorem monotoneOp_closedBall_norm_le_inner
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x_c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hmono : IsMonotoneOp V) (hr : 0 < r)
    (hball : Metric.closedBall x_c r ⊆ viSolutions V) (x : EuclideanSpace ℝ (Fin d)) :
    r * ‖V x‖ ≤ inner ℝ (V x) (x - x_c) := by
  by_cases hV0 : V x = 0
  · simp [hV0]
  · let z := x_c + (r / ‖V x‖) • V x; have hn := norm_pos_iff.mpr hV0
    have hz : z ∈ Metric.closedBall x_c r := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show z - x_c = (r / ‖V x‖) • V x by simp only [z]; abel,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [div_mul_cancel₀ r hn.ne']
    have hm := (isMonotoneOp_iff.mp hmono) x z
    rw [mem_viSolutions_iff.mp (hball hz), sub_zero,
      show x - z = (x - x_c) - (r / ‖V x‖) • V x by simp only [z]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hm
    have : (r / ‖V x‖) * ‖V x‖ ^ 2 = r * ‖V x‖ := by field_simp [hn.ne']
    linarith

private lemma meritGap_integral_le_of_closedBall {V : Euc d → Euc d} {xStar x_c : Euc d}
    {mu lam r B : ℝ} (hwqsm : IsWQSM V xStar mu lam) (hmono : IsMonotoneOp V) (hr : 0 < r)
    (hball : Metric.closedBall x_c r ⊆ viSolutions V) {π : Measure (Euc d)}
    (hm_int : Integrable (meritGap V) π) (hinn : Integrable (fun x ↦ inner ℝ (V x) (x - x_c)) π)
    (hgap : ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤ B) :
    ∫ x, meritGap V x ∂π ≤ (1 + 2 * Real.sqrt (lam / mu) / r) * B := by
  let K := 1 + 2 * Real.sqrt (lam / mu) / r; have hK : 0 ≤ K := by dsimp [K]; positivity
  have hxc_mem := hball (Metric.mem_closedBall_self hr.le)
  have hpw : ∀ x, meritGap V x ≤ K * inner ℝ (V x) (x - x_c) := fun x ↦ by
    have hnb := monotoneOp_closedBall_norm_le_inner hmono hr hball x
    rw [meritGap_apply]; refine csSup_le (Set.Nonempty.image _ ⟨x_c, hxc_mem⟩) ?_
    rintro _ ⟨x₁, hx₁, rfl⟩
    have hxc_d := hwqsm.viSolutions_subset_closedBall hxc_mem
    have hx₁_d := hwqsm.viSolutions_subset_closedBall hx₁
    rw [Metric.mem_closedBall, dist_eq_norm] at hxc_d hx₁_d
    rw [norm_sub_rev x₁ xStar] at hx₁_d
    have htri : ‖x_c - x₁‖ ≤ 2 * Real.sqrt (lam / mu) := by
      have := norm_add_le (x_c - xStar) (xStar - x₁); rw [sub_add_sub_cancel] at this; linarith
    have hsp : inner ℝ (V x) (x - x₁) = inner ℝ (V x) (x - x_c) + inner ℝ (V x) (x_c - x₁) := by
      rw [← inner_add_right]; congr 1; abel
    have hcs := (real_inner_le_norm (V x) (x_c - x₁)).trans
      (mul_le_mul_of_nonneg_left htri (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hnb
      (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (lam / mu))) hr.le)
    have : (2 * Real.sqrt (lam / mu) / r) * (r * ‖V x‖) =
        ‖V x‖ * (2 * Real.sqrt (lam / mu)) := by field_simp [hr.ne']
    dsimp [K]; linarith
  exact (integral_mono hm_int (hinn.const_mul K) hpw).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hgap hK)

/-- `thm:minmax` for SGDA when `V` is monotone and `viSolutions V` contains `closedBall x_c r`. -/
theorem thm_minmax_sgda_closedBall {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x_c : EuclideanSpace ℝ (Fin d)} {mu lam L sigma r : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hmono : IsMonotoneOp V)
    (hr : 0 < r) (hball : Metric.closedBall x_c r ⊆ viSolutions V) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < mu / L ^ 2 →
      ∀ (π : Measure (EuclideanSpace ℝ (Fin d))), [IsProbabilityMeasure π] →
        (sgdaKernel V gamma νU).Invariant π →
        Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  have hmu := hwqsm.mu_pos; have hlam := hwqsm.lam_nonneg
  let K := 1 + 2 * Real.sqrt (lam / mu) / r
  let C₀ := 3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2
  refine ⟨K * C₀, by dsimp [K, C₀]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, _⟩ := sgda_invariant_integrable hV hwqsm hlg hνU hgp hgl π hπ
  have hm_int := meritGap_integrable_of_isWQSM hV hwqsm hdiff hV_int
  obtain ⟨hinn, hgap⟩ := sgda_stationary_proj_gap_const_le (ContinuousLinearMap.id ℝ _)
    (fun _ ↦ le_rfl) x_c hV hwqsm hlg hνU hgp hgl π hπ
  simp only [ContinuousLinearMap.id_apply] at hinn hgap
  exact ⟨hm_int, (meritGap_integral_le_of_closedBall hwqsm hmono hr hball hm_int hinn hgap
    ).trans_eq (by dsimp [K, C₀]; ring)⟩

/-- `thm:minmax` for SEG when `V` is monotone and `viSolutions V` contains `closedBall x_c r`. -/
theorem thm_minmax_seg_closedBall {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x_c : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha r : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hmono : IsMonotoneOp V)
    (hr : 0 < r) (hball : Metric.closedBall x_c r ⊆ viSolutions V)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < 1 / (2 * mu + Real.sqrt 3 * ell) →
      ∀ (π : Measure (EuclideanSpace ℝ (Fin d))), [IsProbabilityMeasure π] →
        (segKernel V alpha gamma νU).Invariant π →
        Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  have hmu := hwqsm.mu_pos; have hlam := hwqsm.lam_nonneg; have hell := hlip.pos
  have ha1 := sub_pos.mpr halpha1; let K := 1 + 2 * Real.sqrt (lam / mu) / r
  let C₀ := (ell ^ 3 + 2 * ell ^ 2 + ell) * ((2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)) +
    ell * (lam / mu) + (ell + 3 / 2) * sigma ^ 2
  have hxc : ‖xStar - x_c‖ ^ 2 ≤ lam / mu := by
    simpa [norm_sub_rev] using
      hwqsm.norm_sub_sq_le_of_mem_viSolutions (hball (Metric.mem_closedBall_self hr.le))
  refine ⟨K * C₀, by dsimp [K, C₀]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, _⟩ := seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  have hm_int := meritGap_integrable_of_isWQSM hlip.measurable hwqsm hdiff hV_int
  obtain ⟨hinn, hgap⟩ := seg_stationary_proj_gap_le (ContinuousLinearMap.id ℝ _) (fun _ ↦ le_rfl)
    x_c hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  simp only [ContinuousLinearMap.id_apply] at hinn hgap
  have hgap' : ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤ C₀ * gamma :=
    hgap.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C₀]; linarith [mul_le_mul_of_nonneg_left hxc hell.le]) hgp.le)
  exact ⟨hm_int, (meritGap_integral_le_of_closedBall hwqsm hmono hr hball hm_int hinn hgap'
    ).trans_eq (by dsimp [K]; ring)⟩

end MeritGapBounds

/-! ### 3. Convex-Concave Game Value Convergence (`eq:game_value_bound`) -/
section GameValueBounds
variable {d₁ d₂ : ℕ}

private def prodProj₁ (d₁ d₂ : ℕ) : Euc (d₁ + d₂) →L[ℝ] Euc d₁ :=
  (WithLp.fstL 2 ℝ (Euc d₁) (Euc d₂)).comp ((prodEuclidEquiv d₁ d₂).symm : _ →L[ℝ] _)
private def prodProj₂ (d₁ d₂ : ℕ) : Euc (d₁ + d₂) →L[ℝ] Euc d₂ :=
  (WithLp.sndL 2 ℝ (Euc d₁) (Euc d₂)).comp ((prodEuclidEquiv d₁ d₂).symm : _ →L[ℝ] _)

private lemma prodProj_eq (u : Euc d₁) (v : Euc d₂) :
    prodProj₁ d₁ d₂ (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (u, v))) = u ∧
      prodProj₂ d₁ d₂ (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (u, v))) = v := by
  simp [prodProj₁, prodProj₂]

private lemma prodEuclidEquiv_prodProj (z : Euc (d₁ + d₂)) :
    prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (prodProj₁ d₁ d₂ z, prodProj₂ d₁ d₂ z)) = z := by
  have : WithLp.toLp 2 (prodProj₁ d₁ d₂ z, prodProj₂ d₁ d₂ z) = (prodEuclidEquiv d₁ d₂).symm z :=
    (WithLp.ofLp_injective 2) (Prod.ext rfl rfl)
  rw [this, (prodEuclidEquiv d₁ d₂).apply_symm_apply]

private lemma norm_prodProj_le (z : Euc (d₁ + d₂)) :
    ‖prodProj₁ d₁ d₂ z‖ ≤ ‖z‖ ∧ ‖prodProj₂ d₁ d₂ z‖ ≤ ‖z‖ := by
  have h := norm_sq_prodEuclidEquiv (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z)
  rw [prodEuclidEquiv_prodProj] at h
  exact ⟨by nlinarith [sq_nonneg ‖prodProj₂ d₁ d₂ z‖, norm_nonneg (prodProj₁ d₁ d₂ z),
      norm_nonneg z],
    by nlinarith [sq_nonneg ‖prodProj₁ d₁ d₂ z‖, norm_nonneg (prodProj₂ d₁ d₂ z), norm_nonneg z]⟩

private lemma saddleOperator_proj (f : Euc d₁ → Euc d₂ → ℝ) (z : Euc (d₁ + d₂)) :
    prodProj₁ d₁ d₂ (saddleOperator f z) =
        gradient (fun u ↦ f u (prodProj₂ d₁ d₂ z)) (prodProj₁ d₁ d₂ z) ∧
      prodProj₂ d₁ d₂ (saddleOperator f z) =
        -gradient (fun v ↦ f (prodProj₁ d₁ d₂ z) v) (prodProj₂ d₁ d₂ z) := by
  have h := saddleOperator_prodEuclidEquiv f (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z)
  rw [prodEuclidEquiv_prodProj] at h
  exact ⟨by simpa [prodProj₁] using congrArg (prodProj₁ d₁ d₂) h,
    by simpa [prodProj₂] using congrArg (prodProj₂ d₁ d₂) h⟩

private lemma wqsm_quad_nonneg {mu A t : ℝ} (hmu : 0 < mu) :
    0 ≤ mu * t ^ 2 - A * t + A ^ 2 / (4 * mu) := by
  have : 4 * mu * (mu * t ^ 2 - A * t + A ^ 2 / (4 * mu)) = (2 * mu * t - A) ^ 2 := by
    field_simp [hmu.ne']; ring
  nlinarith [sq_nonneg (2 * mu * t - A)]

private lemma bddBelow_slice_of_isWQSM_saddleOperator {f : Euc d₁ → Euc d₂ → ℝ}
    {θStar : Euc d₁} {φStar : Euc d₂} {mu lam : ℝ}
    (hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ))
    (hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ))
    (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hwqsm : IsWQSM (saddleOperator f)
      (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) mu lam)
    (φ₀ : Euc d₂) : BddBelow ((fun θ ↦ f θ φ₀) '' Set.univ) := by
  let φ₁ := (2 : ℝ) • φ₀ - φStar; let A := ‖gradient (fun w ↦ f w φ₁) θStar‖
  refine ⟨f θStar φ₁ - lam - A ^ 2 / (4 * mu), ?_⟩; rintro _ ⟨θ, -, rfl⟩
  let θ_m := (1 / 2 : ℝ) • (θ + θStar)
  have h1 : inner ℝ (gradient (fun u ↦ f u φ₀) θ_m) (θ_m - θStar) ≤ f θ φ₀ - f θ_m φ₀ := by
    simpa only [show θ - θ_m = θ_m - θStar by dsimp [θ_m]; module] using
      convexOn_univ_inner_gradient_le (hconv φ₀) (hdiff₁ θ_m φ₀) θ
  have h2 : inner ℝ (-gradient (fun v ↦ f θ_m v) φ₀) (φ₀ - φStar) ≤ f θ_m φ₀ - f θ_m φ₁ := by
    have := concaveOn_univ_sub_le_inner_gradient (hconc θ_m) (hdiff₂ θ_m φ₀) φ₁
    rw [show φ₁ - φ₀ = φ₀ - φStar by dsimp [φ₁]; module] at this; rw [inner_neg_left]; linarith
  have h3 : f θStar φ₁ - A * ‖θ_m - θStar‖ ≤ f θ_m φ₁ := by
    have := convexOn_univ_inner_gradient_le (hconv φ₁) (hdiff₁ θStar φ₁) θ_m
    linarith [neg_le_of_abs_le
      (abs_real_inner_le_norm (gradient (fun u ↦ f u φ₁) θStar) (θ_m - θStar))]
  let z := prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θ_m, φ₀)); have hb := hwqsm.bound z
  rw [show z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar)) =
    prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θ_m - θStar, φ₀ - φStar)) by rw [← map_sub]; rfl,
    norm_sq_prodEuclidEquiv] at hb
  dsimp [z] at hb; rw [saddleOperator_prodEuclidEquiv, inner_prodEuclidEquiv] at hb
  nlinarith only [hb, h1, h2, h3, wqsm_quad_nonneg (t := ‖θ_m - θStar‖) (A := A) hwqsm.mu_pos,
    mul_nonneg hwqsm.mu_pos.le (sq_nonneg ‖φ₀ - φStar‖)]

private lemma bddAbove_slice_of_isWQSM_saddleOperator {f : Euc d₁ → Euc d₂ → ℝ}
    {θStar : Euc d₁} {φStar : Euc d₂} {mu lam : ℝ}
    (hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ))
    (hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ))
    (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hwqsm : IsWQSM (saddleOperator f)
      (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) mu lam)
    (θ₀ : Euc d₁) : BddAbove ((fun φ ↦ f θ₀ φ) '' Set.univ) := by
  let θ₁ := (2 : ℝ) • θ₀ - θStar; let A := ‖gradient (fun v ↦ f θ₁ v) φStar‖
  refine ⟨f θ₁ φStar + lam + A ^ 2 / (4 * mu), ?_⟩; rintro _ ⟨φ, -, rfl⟩
  let φ_m := (1 / 2 : ℝ) • (φ + φStar)
  have h1 : inner ℝ (gradient (fun u ↦ f u φ_m) θ₀) (θ₀ - θStar) ≤ f θ₁ φ_m - f θ₀ φ_m := by
    simpa only [show θ₁ - θ₀ = θ₀ - θStar by dsimp [θ₁]; module] using
      convexOn_univ_inner_gradient_le (hconv φ_m) (hdiff₁ θ₀ φ_m) θ₁
  have h2 : inner ℝ (-gradient (fun v ↦ f θ₀ v) φ_m) (φ_m - φStar) ≤ f θ₀ φ_m - f θ₀ φ := by
    have := concaveOn_univ_sub_le_inner_gradient (hconc θ₀) (hdiff₂ θ₀ φ_m) φ
    rw [show φ - φ_m = φ_m - φStar by dsimp [φ_m]; module] at this; rw [inner_neg_left]; linarith
  have h3 : f θ₁ φ_m ≤ f θ₁ φStar + A * ‖φ_m - φStar‖ := by
    have := concaveOn_univ_sub_le_inner_gradient (hconc θ₁) (hdiff₂ θ₁ φStar) φ_m
    linarith [(le_abs_self _).trans
      (abs_real_inner_le_norm (gradient (fun v ↦ f θ₁ v) φStar) (φ_m - φStar))]
  let z := prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θ₀, φ_m)); have hb := hwqsm.bound z
  rw [show z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar)) =
    prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θ₀ - θStar, φ_m - φStar)) by rw [← map_sub]; rfl,
    norm_sq_prodEuclidEquiv] at hb
  dsimp [z] at hb; rw [saddleOperator_prodEuclidEquiv, inner_prodEuclidEquiv] at hb
  nlinarith only [hb, h1, h2, h3, wqsm_quad_nonneg (t := ‖φ_m - φStar‖) (A := A) hwqsm.mu_pos,
    mul_nonneg hwqsm.mu_pos.le (sq_nonneg ‖θ₀ - θStar‖)]

/-- Under `IsWQSM (saddleOperator f) (θStar, φStar) mu lam`, `(θStar, φStar)` is a global
saddle point whose payoff equals both the maximin and minimax game values. -/
theorem saddleOperator_isWQSM_game_value
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d₁)} {φStar : EuclideanSpace ℝ (Fin d₂)} {mu lam : ℝ}
    (hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ))
    (hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ))
    (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hwqsm : IsWQSM (saddleOperator f)
      (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) mu lam) :
    IsSaddlePointOn Set.univ Set.univ f θStar φStar ∧
      GameTheory.maximinValue Set.univ Set.univ f = f θStar φStar ∧
      f θStar φStar = GameTheory.minimaxValue Set.univ Set.univ f := by
  have hsad := (mem_viSolutions_saddleOperator_iff_isSaddlePointOn hconv hconc
    (hdiff₁ θStar φStar) (hdiff₂ θStar φStar)).mp hwqsm.mem_viSolutions
  exact ⟨hsad,
    GameTheory.maximinValue_eq_of_isSaddlePointOn (Set.mem_univ _) (Set.mem_univ _) hsad
      fun φ _ ↦ bddBelow_slice_of_isWQSM_saddleOperator hconv hconc hdiff₁ hdiff₂ hwqsm φ,
    (GameTheory.minimaxValue_eq_of_isSaddlePointOn (Set.mem_univ _) (Set.mem_univ _) hsad
      fun θ _ ↦ bddAbove_slice_of_isWQSM_saddleOperator hconv hconc hdiff₁ hdiff₂ hwqsm θ).symm⟩

private lemma continuous_uncurry_of_hasLinearGrowth_saddleOperator {f : Euc d₁ → Euc d₂ → ℝ}
    {L : ℝ} (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hlg : HasLinearGrowth (saddleOperator f) L) : Continuous (Function.uncurry f) := by
  rw [continuous_iff_continuousAt]; rintro ⟨θ₀, φ₀⟩
  let M := L * (1 + (‖θ₀‖ + 1) + (‖φ₀‖ + 1))
  have hnp : ∀ (u : Euc d₁) (v : Euc d₂),
      ‖prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (u, v))‖ ≤ ‖u‖ + ‖v‖ := fun u v ↦ by
    nlinarith [norm_sq_prodEuclidEquiv u v,
      norm_nonneg (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (u, v))), norm_nonneg u, norm_nonneg v]
  have hnb : ∀ (d' : ℕ) {x₀ x : Euc d'}, x ∈ Metric.ball x₀ 1 → ‖x‖ ≤ ‖x₀‖ + 1 :=
    fun d' {x₀ x} hx ↦ by
      have := Metric.mem_ball.mp hx; rw [dist_eq_norm] at this
      have := norm_add_le x₀ (x - x₀); rw [add_sub_cancel] at this; linarith
  have hev : ∀ᶠ p : Euc d₁ × Euc d₂ in 𝓝 (θ₀, φ₀),
      ‖Function.uncurry f p - f θ₀ φ₀‖ ≤ M * (‖p.1 - θ₀‖ + ‖p.2 - φ₀‖) := by
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds θ₀ one_pos)
      (Metric.ball_mem_nhds φ₀ one_pos)] with ⟨θ, φ⟩ ⟨hθ, hφ⟩
    have hb1 : ∀ u ∈ Metric.ball θ₀ 1, ‖fderiv ℝ (fun w ↦ f w φ₀) u‖ ≤ M := fun u hu ↦ by
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]
      have hp : gradient (fun w ↦ f w φ₀) u = prodProj₁ d₁ d₂
          (saddleOperator f (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (u, φ₀)))) := by
        simp [saddleOperator_prodEuclidEquiv, prodProj₁]
      exact hp ▸ (norm_prodProj_le _).1.trans ((hlg.bound _).trans (mul_le_mul_of_nonneg_left
        (by linarith [hnp u φ₀, hnb d₁ hu, norm_nonneg φ₀]) hlg.pos.le))
    have hb2 : ∀ v ∈ Metric.ball φ₀ 1, ‖fderiv ℝ (fun w ↦ f θ w) v‖ ≤ M := fun v hv ↦ by
      rw [← TauCeti.norm_gradient_eq_norm_fderiv, ← norm_neg]
      have hp : -gradient (fun w ↦ f θ w) v = prodProj₂ d₁ d₂
          (saddleOperator f (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θ, v)))) := by
        simp [saddleOperator_prodEuclidEquiv, prodProj₂]
      exact hp ▸ (norm_prodProj_le _).2.trans ((hlg.bound _).trans (mul_le_mul_of_nonneg_left
        (by linarith [hnp θ v, hnb d₁ hθ, hnb d₂ hv]) hlg.pos.le))
    have hm1 := (convex_ball θ₀ 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hdiff₁ u φ₀) hb1 (Metric.mem_ball_self zero_lt_one) hθ
    have hm2 := (convex_ball φ₀ 1).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ ↦ hdiff₂ θ v) hb2 (Metric.mem_ball_self zero_lt_one) hφ
    rw [Real.norm_eq_abs] at hm1 hm2 ⊢; dsimp only [Function.uncurry] at hm1 hm2 ⊢
    exact (abs_sub_le _ (f θ φ₀) _).trans (by linarith)
  have hc : Continuous (fun p : Euc d₁ × Euc d₂ ↦ M * (‖p.1 - θ₀‖ + ‖p.2 - φ₀‖)) :=
    continuous_const.mul ((continuous_fst.sub continuous_const).norm.add
      (continuous_snd.sub continuous_const).norm)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hev (by simpa using hc.tendsto (θ₀, φ₀)))

private lemma measurable_saddleOperator_of_continuous {f : Euc d₁ → Euc d₂ → ℝ}
    (hcont : Continuous (Function.uncurry f)) : Measurable (saddleOperator f) := by
  have hm₁ := measurable_fderiv_with_param ℝ (f := fun φ θ ↦ f θ φ) (hcont.comp continuous_swap)
  have hm₂ := measurable_fderiv_with_param ℝ (f := f) hcont
  have hg₁ := (InnerProductSpace.toDual ℝ (Euc d₁)).symm.continuous.measurable.comp
    (hm₁.comp ((prodProj₂ d₁ d₂).continuous.measurable.prodMk
      (prodProj₁ d₁ d₂).continuous.measurable))
  have hg₂ := ((InnerProductSpace.toDual ℝ (Euc d₂)).symm.continuous.measurable.comp
    (hm₂.comp ((prodProj₁ d₁ d₂).continuous.measurable.prodMk
      (prodProj₂ d₁ d₂).continuous.measurable))).neg
  have heq : saddleOperator f = fun z ↦ prodEuclidEquiv d₁ d₂ (WithLp.toLp 2
      (gradient (fun u ↦ f u (prodProj₂ d₁ d₂ z)) (prodProj₁ d₁ d₂ z),
        -gradient (fun v ↦ f (prodProj₁ d₁ d₂ z) v) (prodProj₂ d₁ d₂ z))) := funext fun z ↦ by
    conv_lhs => rw [← prodEuclidEquiv_prodProj z, saddleOperator_prodEuclidEquiv]
  rw [heq]; exact (prodEuclidEquiv d₁ d₂).continuous.measurable.comp
    ((WithLp.prod_continuous_toLp (p := 2) (α := Euc d₁) (β := Euc d₂)).measurable.comp
      (hg₁.prodMk hg₂))

private lemma game_value_bound_of_block_gaps {f : Euc d₁ → Euc d₂ → ℝ}
    {θStar : Euc d₁} {φStar : Euc d₂} {B : ℝ}
    (hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ))
    (hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ))
    (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hsad : IsSaddlePointOn Set.univ Set.univ f θStar φStar)
    (hcont : Continuous (Function.uncurry f))
    {π : Measure (Euc (d₁ + d₂))} [IsProbabilityMeasure π]
    (hdiff : Integrable (fun z ↦ ‖z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))‖ ^ 2) π)
    (hV_int : Integrable (fun z ↦ ‖saddleOperator f z‖ ^ 2) π)
    (hg₁ : Integrable (fun z ↦ inner ℝ (prodProj₁ d₁ d₂ (saddleOperator f z))
      (prodProj₁ d₁ d₂ (z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))))) π ∧
      ∫ z, inner ℝ (prodProj₁ d₁ d₂ (saddleOperator f z))
        (prodProj₁ d₁ d₂ (z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar)))) ∂π ≤ B)
    (hg₂ : Integrable (fun z ↦ inner ℝ (prodProj₂ d₁ d₂ (saddleOperator f z))
      (prodProj₂ d₁ d₂ (z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))))) π ∧
      ∫ z, inner ℝ (prodProj₂ d₁ d₂ (saddleOperator f z))
        (prodProj₂ d₁ d₂ (z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar)))) ∂π ≤ B) :
    Integrable
        (fun z ↦ f ((prodEuclidEquiv d₁ d₂).symm z).fst ((prodEuclidEquiv d₁ d₂).symm z).snd) π ∧
      |∫ z, f ((prodEuclidEquiv d₁ d₂).symm z).fst ((prodEuclidEquiv d₁ d₂).symm z).snd ∂π -
        f θStar φStar| ≤ B := by
  change Integrable (fun z ↦ f (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z)) π ∧
    |∫ z, f (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z) ∂π - f θStar φStar| ≤ B
  let xStar := prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))
  have hp1 : ∀ z, prodProj₁ d₁ d₂ (z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) =
      prodProj₁ d₁ d₂ z - θStar := fun z ↦ by rw [map_sub, (prodProj_eq θStar φStar).1]
  have hp2 : ∀ z, prodProj₂ d₁ d₂ (z - prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) =
      prodProj₂ d₁ d₂ z - φStar := fun z ↦ by rw [map_sub, (prodProj_eq θStar φStar).2]
  have hpw : ∀ z, let θ := prodProj₁ d₁ d₂ z; let φ := prodProj₂ d₁ d₂ z
      f θ φ - f θStar φStar ≤ inner ℝ (prodProj₁ d₁ d₂ (saddleOperator f z)) (θ - θStar) ∧
        f θStar φStar - f θ φ ≤ inner ℝ (prodProj₂ d₁ d₂ (saddleOperator f z)) (φ - φStar) ∧
        |f θ φ - f θStar φStar| ≤ ‖saddleOperator f z‖ * ‖z - xStar‖ := fun z ↦ by
    intro θ φ; obtain ⟨hs1, hs2⟩ := saddleOperator_proj f z
    have h1 : f θ φ - f θStar φStar ≤
        inner ℝ (prodProj₁ d₁ d₂ (saddleOperator f z)) (θ - θStar) := by
      have hc := convexOn_univ_inner_gradient_le (hconv φ) (hdiff₁ θ φ) θStar
      rw [show θStar - θ = -(θ - θStar) by abel, inner_neg_right] at hc
      have := hsad θStar (Set.mem_univ _) φ (Set.mem_univ _); rw [hs1]; linarith
    have h2 : f θStar φStar - f θ φ ≤
        inner ℝ (prodProj₂ d₁ d₂ (saddleOperator f z)) (φ - φStar) := by
      have hc := concaveOn_univ_sub_le_inner_gradient (hconc θ) (hdiff₂ θ φ) φStar
      rw [show φStar - φ = -(φ - φStar) by abel, inner_neg_right, ← inner_neg_left] at hc
      have := hsad θ (Set.mem_univ _) φStar (Set.mem_univ _); rw [hs2]; linarith
    have hb1 : inner ℝ (prodProj₁ d₁ d₂ (saddleOperator f z)) (θ - θStar) ≤
        ‖saddleOperator f z‖ * ‖z - xStar‖ := by
      rw [← hp1 z]; exact (real_inner_le_norm _ _).trans
        (mul_le_mul (norm_prodProj_le _).1 (norm_prodProj_le _).1 (norm_nonneg _) (norm_nonneg _))
    have hb2 : inner ℝ (prodProj₂ d₁ d₂ (saddleOperator f z)) (φ - φStar) ≤
        ‖saddleOperator f z‖ * ‖z - xStar‖ := by
      rw [← hp2 z]; exact (real_inner_le_norm _ _).trans
        (mul_le_mul (norm_prodProj_le _).2 (norm_prodProj_le _).2 (norm_nonneg _) (norm_nonneg _))
    exact ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hf_cont : Continuous (fun z ↦ f (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z)) :=
    hcont.comp ((prodProj₁ d₁ d₂).continuous.prodMk (prodProj₂ d₁ d₂).continuous)
  have hf_int : Integrable (fun z ↦ f (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z)) π := by
    refine ((integrable_const |f θStar φStar|).add ((hV_int.add hdiff).div_const 2)).mono'
      hf_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have hbd := (hpw z).2.2
    have h1 := abs_add_le
      (f (prodProj₁ d₁ d₂ z) (prodProj₂ d₁ d₂ z) - f θStar φStar) (f θStar φStar)
    rw [sub_add_cancel] at h1; simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖saddleOperator f z‖ - ‖z - xStar‖)]
  obtain ⟨hinn₁, hgap₁⟩ := hg₁; obtain ⟨hinn₂, hgap₂⟩ := hg₂
  simp_rw [hp1] at hinn₁ hgap₁; simp_rw [hp2] at hinn₂ hgap₂
  have h1 := int_sub hf_int (integrable_const (μ := π) (f θStar φStar))
  have h2 := int_sub (integrable_const (μ := π) (f θStar φStar)) hf_int
  have hup := integral_mono h1.1 hinn₁ fun z ↦ (hpw z).1
  have hlo := integral_mono h2.1 hinn₂ fun z ↦ (hpw z).2.1
  rw [h1.2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hup
  rw [h2.2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hlo
  exact ⟨hf_int, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- `eq:game_value_bound` for SGDA: expected payoff converges within `O(γ)` of `val*`,
for all `lam ≥ 0`. -/
theorem eq_game_value_bound_sgda {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d₁)} {φStar : EuclideanSpace ℝ (Fin d₂)} {mu lam L sigma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin (d₁ + d₂))) (EuclideanSpace ℝ (Fin (d₁ + d₂)))}
    (hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ))
    (hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ))
    (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hwqsm : IsWQSM (saddleOperator f)
      (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) mu lam)
    (hlg : HasLinearGrowth (saddleOperator f) L) (hνU : IsZeroMeanBoundedVarNoise νU sigma) :
    GameTheory.maximinValue Set.univ Set.univ f = f θStar φStar ∧
      f θStar φStar = GameTheory.minimaxValue Set.univ Set.univ f ∧
      ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < mu / L ^ 2 →
        ∀ (π : Measure (EuclideanSpace ℝ (Fin (d₁ + d₂)))), [IsProbabilityMeasure π] →
          (sgdaKernel (saddleOperator f) gamma νU).Invariant π →
          Integrable (fun z ↦
            f ((prodEuclidEquiv d₁ d₂).symm z).fst ((prodEuclidEquiv d₁ d₂).symm z).snd) π ∧
          |∫ z, f ((prodEuclidEquiv d₁ d₂).symm z).fst ((prodEuclidEquiv d₁ d₂).symm z).snd ∂π -
            f θStar φStar| ≤ C * gamma := by
  let xStar := prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))
  obtain ⟨hsad, hmax, hmin⟩ := saddleOperator_isWQSM_game_value hconv hconc hdiff₁ hdiff₂ hwqsm
  have hcont := continuous_uncurry_of_hasLinearGrowth_saddleOperator hdiff₁ hdiff₂ hlg
  have hV := measurable_saddleOperator_of_continuous hcont
  have hmu := hwqsm.mu_pos; have hlam := hwqsm.lam_nonneg
  let C := 3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2
  refine ⟨hmax, hmin, C, by dsimp [C]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, _⟩ := sgda_invariant_integrable hV hwqsm hlg hνU hgp hgl π hπ
  exact game_value_bound_of_block_gaps hconv hconc hdiff₁ hdiff₂ hsad hcont hdiff hV_int
    (sgda_stationary_proj_gap_const_le (prodProj₁ d₁ d₂)
      (fun z ↦ (norm_prodProj_le z).1) xStar hV hwqsm hlg hνU hgp hgl π hπ)
    (sgda_stationary_proj_gap_const_le (prodProj₂ d₁ d₂)
      (fun z ↦ (norm_prodProj_le z).2) xStar hV hwqsm hlg hνU hgp hgl π hπ)

/-- `eq:game_value_bound` for SEG: expected payoff converges within `O(γ)` of `val*`,
for all `lam ≥ 0`. -/
theorem eq_game_value_bound_seg {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d₁)} {φStar : EuclideanSpace ℝ (Fin d₂)}
    {mu lam ell sigma alpha : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin (d₁ + d₂))) (EuclideanSpace ℝ (Fin (d₁ + d₂)))}
    (hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ))
    (hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ))
    (hdiff₁ : ∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ)
    (hdiff₂ : ∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ)
    (hwqsm : IsWQSM (saddleOperator f)
      (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))) mu lam)
    (hlip : IsLipschitzOp (saddleOperator f) ell) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    GameTheory.maximinValue Set.univ Set.univ f = f θStar φStar ∧
      f θStar φStar = GameTheory.minimaxValue Set.univ Set.univ f ∧
      ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < 1 / (2 * mu + Real.sqrt 3 * ell) →
        ∀ (π : Measure (EuclideanSpace ℝ (Fin (d₁ + d₂)))), [IsProbabilityMeasure π] →
          (segKernel (saddleOperator f) alpha gamma νU).Invariant π →
          Integrable (fun z ↦
            f ((prodEuclidEquiv d₁ d₂).symm z).fst ((prodEuclidEquiv d₁ d₂).symm z).snd) π ∧
          |∫ z, f ((prodEuclidEquiv d₁ d₂).symm z).fst ((prodEuclidEquiv d₁ d₂).symm z).snd ∂π -
            f θStar φStar| ≤ C * gamma := by
  let xStar := prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (θStar, φStar))
  obtain ⟨hsad, hmax, hmin⟩ := saddleOperator_isWQSM_game_value hconv hconc hdiff₁ hdiff₂ hwqsm
  have hcont :=
    continuous_uncurry_of_hasLinearGrowth_saddleOperator hdiff₁ hdiff₂ hlip.hasLinearGrowth
  have hmu := hwqsm.mu_pos; have hlam := hwqsm.lam_nonneg
  have hell := hlip.pos; have ha1 := sub_pos.mpr halpha1
  let C := (ell ^ 3 + 2 * ell ^ 2 + ell) * ((2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)) +
    (ell + 3 / 2) * sigma ^ 2
  refine ⟨hmax, hmin, C, by dsimp [C]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, _⟩ := seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  have hg₁ := seg_stationary_proj_gap_le (prodProj₁ d₁ d₂)
    (fun z ↦ (norm_prodProj_le z).1) xStar hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  have hg₂ := seg_stationary_proj_gap_le (prodProj₂ d₁ d₂)
    (fun z ↦ (norm_prodProj_le z).2) xStar hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  have hx0 : ‖xStar - xStar‖ ^ 2 = 0 := by simp
  rw [hx0, mul_zero, add_zero] at hg₁ hg₂
  exact game_value_bound_of_block_gaps hconv hconc hdiff₁ hdiff₂ hsad hcont hdiff hV_int hg₁ hg₂

end GameValueBounds

/-! ### 4. Duality-Gap vs Merit-Gap Erratum Counterexamples -/
section DualityGapErrata

private lemma euclid1_norm_sq (x : Euc 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]
private lemma euclid1_inner (x y : Euc 1) : inner ℝ x y = x 0 * y 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma norm_sq_sub_prodEuclid (a b c d : Euc 1) :
    ‖prodEuclidEquiv 1 1 (WithLp.toLp 2 (a, b)) -
        prodEuclidEquiv 1 1 (WithLp.toLp 2 (c, d))‖ ^ 2 =
      (a 0 - c 0) ^ 2 + (b 0 - d 0) ^ 2 := by
  have h : WithLp.toLp 2 (a, b) - WithLp.toLp 2 (c, d) = WithLp.toLp 2 (a - c, b - d) := rfl
  rw [← map_sub, h, norm_sq_prodEuclidEquiv, euclid1_norm_sq, euclid1_norm_sq]
  simp only [PiLp.sub_apply]

private lemma hasGradientAt_c_inner_left (c : ℝ) (φ θ : Euc 1) :
    HasGradientAt (fun u ↦ c * inner ℝ u φ) (c • φ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id θ).inner ℝ (hasFDerivAt_const φ θ)).const_mul c).congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

private lemma hasGradientAt_c_inner_right (c : ℝ) (θ φ : Euc 1) :
    HasGradientAt (fun v ↦ c * inner ℝ θ v) (c • θ) φ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_const θ φ).inner ℝ (hasFDerivAt_id φ)).const_mul c).congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma quad_convex_1d (c₁ c₂ : ℝ) (u v : Euc 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (1 / 2 : ℝ) * (a * u 0 + b * v 0) ^ 2 + c₁ * (a * u 0 + b * v 0) + c₂ ≤
      a * ((1 / 2 : ℝ) * (u 0) ^ 2 + c₁ * u 0 + c₂) +
        b * ((1 / 2 : ℝ) * (v 0) ^ 2 + c₁ * v 0 + c₂) := by
  have h1 : a ^ 2 = a - a * b := by linear_combination a * hab
  have h2 : b ^ 2 = b - a * b := by linear_combination b * hab
  have h3 : (a + b) * c₂ = c₂ := by rw [hab, one_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (u 0 - v 0)]

/-- Counterexample refuting `dualityGap f θ φ ≤ meritGap (saddleOperator f) (θ, φ)`
(`Appendix/App-convexconcave.tex:44-53`) for a `1`-strongly convex-concave quadratic payoff. -/
theorem erratum_dualityGap_gt_meritGap :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ₀ θStar : EuclideanSpace ℝ (Fin 1)) (φ₀ φStar : EuclideanSpace ℝ (Fin 1)) (mu ell L : ℝ),
      (∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ)) ∧
      (∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ)) ∧
      (∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ) ∧
      (∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ) ∧
      IsWQSM (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (θStar, φStar))) mu 0 ∧
      IsLipschitzOp (saddleOperator f) ell ∧ HasLinearGrowth (saddleOperator f) L ∧
      IsMonotoneOp (saddleOperator f) ∧ dualityGap f θ₀ φ₀ = 5 / 2 ∧
      meritGap (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ₀, φ₀))) = 1 ∧
      meritGap (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ₀, φ₀))) <
        dualityGap f θ₀ φ₀ := by
  let f : Euc 1 → Euc 1 → ℝ :=
    fun θ φ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2 - (1 / 2 : ℝ) * ‖φ‖ ^ 2 + 2 * inner ℝ θ φ
  let e₀ : Euc 1 := EuclideanSpace.single 0 1; have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hf_eq : ∀ θ φ, f θ φ = (1 / 2 : ℝ) * (θ 0) ^ 2 - (1 / 2 : ℝ) * (φ 0) ^ 2 +
      2 * (θ 0 * φ 0) := fun θ φ ↦ by simp only [f, euclid1_norm_sq, euclid1_inner]
  have hgrad₁ : ∀ θ φ, HasGradientAt (fun u ↦ f u φ) (θ + (2 : ℝ) • φ) θ := fun θ φ ↦ by
    have hq := (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (-((1 / 2 : ℝ) * ‖φ‖ ^ 2)) θ).add
      (hasGradientAt_c_inner_left 2 φ θ)
    rw [hasGradientAt_iff_hasFDerivAt]
    exact HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.congr_fderiv hq (by rw [← map_add, one_smul]))
      (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply, f]; ring)
  have hgrad₂ : ∀ θ φ, HasGradientAt (fun v ↦ f θ v) (-φ + (2 : ℝ) • θ) φ := fun θ φ ↦ by
    have hq := (TauCeti.hasGradientAt_mul_norm_sq_add (-1 : ℝ) ((1 / 2 : ℝ) * ‖θ‖ ^ 2) φ).add
      (hasGradientAt_c_inner_right 2 θ φ)
    rw [hasGradientAt_iff_hasFDerivAt]
    exact HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.congr_fderiv hq (by rw [← map_add, neg_one_smul]))
      (Eventually.of_forall fun v ↦ by simp only [Pi.add_apply, f]; ring)
  have hV_eq : ∀ θ φ, saddleOperator f (prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ, φ))) =
      prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ + (2 : ℝ) • φ, φ - (2 : ℝ) • θ)) := fun θ φ ↦ by
    rw [saddleOperator_prodEuclidEquiv, (hgrad₁ θ φ).gradient, (hgrad₂ θ φ).gradient]
    congr 2; exact Prod.ext rfl (by simp only [neg_add, neg_neg, sub_eq_add_neg, add_comm])
  have hwqsm : IsWQSM (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (0, 0))) 1 0 := by
    rw [isWQSM_iff]; refine ⟨by rw [mem_viSolutions_iff, hV_eq 0 0]; simp, one_pos, le_rfl, ?_⟩
    intro z
    obtain ⟨⟨θ, φ⟩, rfl⟩ : ∃ p : Euc 1 × Euc 1, prodEuclidEquiv 1 1 (WithLp.toLp 2 p) = z :=
      ⟨((prodEuclidEquiv 1 1).symm z).ofLp, (prodEuclidEquiv 1 1).apply_symm_apply z⟩
    rw [show prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ, φ)) -
        prodEuclidEquiv 1 1 (WithLp.toLp 2 ((0 : Euc 1), (0 : Euc 1))) =
        prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ, φ)) by
      rw [show WithLp.toLp 2 ((0 : Euc 1), (0 : Euc 1)) = 0 from rfl, map_zero, sub_zero],
      hV_eq, inner_prodEuclidEquiv, norm_sq_prodEuclidEquiv, euclid1_inner, euclid1_inner,
      euclid1_norm_sq, euclid1_norm_sq]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hlip : IsLipschitzOp (saddleOperator f) 3 := by
    rw [isLipschitzOp_iff]; refine ⟨by norm_num, fun z w ↦ ?_⟩
    rw [← prodEuclidEquiv_prodProj z, ← prodEuclidEquiv_prodProj w, hV_eq, hV_eq,
      ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_sub_prodEuclid,
      norm_sq_sub_prodEuclid]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg ((prodProj₁ 1 1 w) 0 - (prodProj₁ 1 1 z) 0),
      sq_nonneg ((prodProj₂ 1 1 w) 0 - (prodProj₂ 1 1 z) 0)]
  have hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ) := fun φ ↦
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, hf_eq]
      linarith [quad_convex_1d (2 * φ 0) (-((1 / 2 : ℝ) * (φ 0) ^ 2)) u v ha hb hab]⟩
  have hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ) := fun θ ↦
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, hf_eq]
      linarith [quad_convex_1d (-2 * θ 0) (-((1 / 2 : ℝ) * (θ 0) ^ 2)) u v ha hb hab]⟩
  have hlg : HasLinearGrowth (saddleOperator f) 3 := by
    have hV0 : saddleOperator f 0 = 0 := by
      rw [show (0 : Euc (1 + 1)) = prodEuclidEquiv 1 1 (WithLp.toLp 2 (0, 0)) from
        (map_zero _).symm, hV_eq 0 0]; simp
    simpa [hV0] using hlip.hasLinearGrowth
  have hdual : dualityGap f e₀ 0 = 5 / 2 := by
    rw [dualityGap_apply]
    have hbφ : ∀ φ', f e₀ φ' ≤ 5 / 2 := fun φ' ↦ by
      rw [hf_eq, he₀]; simp only; nlinarith [sq_nonneg (φ' 0 - 2)]
    have hsup : sSup ((fun φ' ↦ f e₀ φ') '' Set.univ) = 5 / 2 := le_antisymm
      (csSup_le (Set.Nonempty.image _ Set.univ_nonempty) (by rintro _ ⟨φ', -, rfl⟩; exact hbφ φ'))
      (le_csSup ⟨5 / 2, by rintro _ ⟨φ', -, rfl⟩; exact hbφ φ'⟩
        ⟨(2 : ℝ) • e₀, Set.mem_univ _, by dsimp only; rw [hf_eq, he₀]; simp [he₀]; norm_num⟩)
    have hinf : sInf ((fun θ' ↦ f θ' 0) '' Set.univ) = 0 := le_antisymm
      (csInf_le ⟨0, by
        rintro _ ⟨θ', -, rfl⟩; dsimp only; rw [hf_eq]
        simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (θ' 0)]⟩
        ⟨0, Set.mem_univ _, by dsimp only; rw [hf_eq]; simp only [PiLp.zero_apply]; norm_num⟩)
      (le_csInf (Set.Nonempty.image _ Set.univ_nonempty)
        (by
          rintro _ ⟨θ', -, rfl⟩; dsimp only; rw [hf_eq]
          simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (θ' 0)]))
    rw [hsup, hinf]; norm_num
  have hmerit : meritGap (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (e₀, 0))) = 1 := by
    rw [meritGap_eq_inner_of_lam_zero hwqsm, ← map_sub, hV_eq e₀ 0, inner_prodEuclidEquiv,
      euclid1_inner, euclid1_inner]; simp [he₀]
  exact ⟨f, e₀, 0, 0, 0, 1, 3, 3, hconv, hconc, fun θ φ ↦ (hgrad₁ θ φ).differentiableAt,
    fun θ φ ↦ (hgrad₂ θ φ).differentiableAt, hwqsm, hlip, hlg,
    isMonotoneOp_saddleOperator hconv hconc (fun θ φ ↦ (hgrad₁ θ φ).differentiableAt)
      (fun θ φ ↦ (hgrad₂ θ φ).differentiableAt), hdual, hmerit, by linarith⟩

/-- Counterexample refuting boundedness of `dualityGap` under `dualityGap ≤ meritGap` for
`inner ℝ θ φ`. -/
theorem erratum_dualityGap_unbounded :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ₀ θStar : EuclideanSpace ℝ (Fin 1)) (φ₀ φStar : EuclideanSpace ℝ (Fin 1)),
      (∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ)) ∧
      (∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ)) ∧
      (∀ θ φ, DifferentiableAt ℝ (fun u ↦ f u φ) θ) ∧
      (∀ θ φ, DifferentiableAt ℝ (fun v ↦ f θ v) φ) ∧
      IsSaddlePointOn Set.univ Set.univ f θStar φStar ∧
      IsLipschitzOp (saddleOperator f) 1 ∧ IsMonotoneOp (saddleOperator f) ∧
      ¬ BddAbove ((fun φ' ↦ f θ₀ φ') '' Set.univ) ∧
      meritGap (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ₀, φ₀))) = 0 := by
  let f : Euc 1 → Euc 1 → ℝ := fun θ φ ↦ inner ℝ θ φ
  let e₀ : Euc 1 := EuclideanSpace.single 0 1; have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hgrad₁ : ∀ θ φ, HasGradientAt (fun u ↦ f u φ) φ θ := fun θ φ ↦ by
    simpa [f] using hasGradientAt_c_inner_left 1 φ θ
  have hgrad₂ : ∀ θ φ, HasGradientAt (fun v ↦ f θ v) θ φ := fun θ φ ↦ by
    simpa [f] using hasGradientAt_c_inner_right 1 θ φ
  have hV_eq : ∀ θ φ, saddleOperator f (prodEuclidEquiv 1 1 (WithLp.toLp 2 (θ, φ))) =
      prodEuclidEquiv 1 1 (WithLp.toLp 2 (φ, -θ)) := fun θ φ ↦ by
    rw [saddleOperator_prodEuclidEquiv, (hgrad₁ θ φ).gradient, (hgrad₂ θ φ).gradient]
  have hconv : ∀ φ, ConvexOn ℝ Set.univ (fun θ ↦ f θ φ) := fun φ ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, smul_eq_mul, inner_add_left, real_inner_smul_left, le_refl]⟩
  have hconc : ∀ θ, ConcaveOn ℝ Set.univ (fun φ ↦ f θ φ) := fun θ ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, smul_eq_mul, inner_add_right, real_inner_smul_right, le_refl]⟩
  have hlip : IsLipschitzOp (saddleOperator f) 1 := by
    rw [isLipschitzOp_iff]; refine ⟨one_pos, fun z w ↦ ?_⟩
    rw [← prodEuclidEquiv_prodProj z, ← prodEuclidEquiv_prodProj w, hV_eq, hV_eq,
      one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_prodEuclid,
      norm_sq_sub_prodEuclid]
    simp only [PiLp.neg_apply]; ring_nf; rfl
  have hsol_zero : viSolutions (saddleOperator f) = {0} := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨⟨θ, φ⟩, rfl⟩ : ∃ p : Euc 1 × Euc 1, prodEuclidEquiv 1 1 (WithLp.toLp 2 p) = z :=
        ⟨((prodEuclidEquiv 1 1).symm z).ofLp, (prodEuclidEquiv 1 1).apply_symm_apply z⟩
      rw [mem_viSolutions_iff, hV_eq] at hz
      have hp := Prod.ext_iff.mp ((WithLp.ofLp_eq_zero (p := 2)).mpr
        ((prodEuclidEquiv 1 1).injective (hz.trans (map_zero _).symm)))
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at hp; rw [hp.1, hp.2]; exact map_zero _
    · rw [Set.mem_singleton_iff.mp hz, mem_viSolutions_iff,
        show (0 : Euc (1 + 1)) = prodEuclidEquiv 1 1 (WithLp.toLp 2 (0, 0)) from
          (map_zero _).symm, hV_eq, neg_zero]
  have hunbdd : ¬ BddAbove ((fun φ' ↦ f e₀ φ') '' Set.univ) := by
    rintro ⟨M, hM⟩; have := hM ⟨(M + 1) • e₀, Set.mem_univ _, rfl⟩
    dsimp only [f] at this; rw [euclid1_inner] at this
    simp only [PiLp.smul_apply, smul_eq_mul, he₀, one_mul, mul_one] at this; linarith
  have hmerit : meritGap (saddleOperator f) (prodEuclidEquiv 1 1 (WithLp.toLp 2 (e₀, 0))) = 0 := by
    rw [meritGap_apply, hsol_zero, Set.image_singleton, csSup_singleton, sub_zero, hV_eq,
      inner_prodEuclidEquiv, inner_zero_left, inner_neg_left, inner_zero_right, neg_zero, add_zero]
  exact ⟨f, e₀, 0, 0, 0, hconv, hconc, fun θ φ ↦ (hgrad₁ θ φ).differentiableAt,
    fun θ φ ↦ (hgrad₂ θ φ).differentiableAt, fun u _ v _ ↦ by simp [f], hlip,
    isMonotoneOp_saddleOperator hconv hconc (fun θ φ ↦ (hgrad₁ θ φ).differentiableAt)
      (fun θ φ ↦ (hgrad₂ θ φ).differentiableAt), hunbdd, hmerit⟩

end DualityGapErrata
end Papers.arxiv_2306_16502
