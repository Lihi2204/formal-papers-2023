module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.BarrierSDE
public import Papers.arxiv_2312_17131.Verification.BrownianPoissonModel
public import Papers.arxiv_2312_17131.Verification.VerificationItoHelpers

import Papers.arxiv_2312_17131.Verification.BarrierSDEHelpers
import Papers.arxiv_2312_17131.Verification.FeedbackLipschitz
import Papers.arxiv_2312_17131.Verification.PoissonCompensator
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Stopping

/-!
# Verification Theorem and Debt-Liability Reparametrization

This module establishes the discounted stopped jump-diffusion Itô expectation identity
(`\eqref{ver3}`--`\eqref{er1}`), Remark 1 (debt-liability reparametrization), and Theorem 2.2
(`\eqref{ver0}`, optimality of the periodic-classical barrier strategy) of Kelbert and
Moreno-Franco (`arXiv:2312.17131v2`), under standard Lean axioms.

## Main declarations

* `discounted_ito_expectation_stopped_contDiff`, `discounted_ito_expectation_stopped_eps`:
  discounted stopped jump-diffusion Itô identities.
* `hjbOperator_debt_reparam`, `isHjbSolution_debt_reparam`, `isControlledSurplus_debt_reparam`,
  `isAdmissibleStrategy_debt_reparam`: Remark 1 reparametrization (`\eta = \mu - \hat{\delta}`).
* `ver5_ineq`, `expectedNpv_le_of_isHjbSolution`, `valueFunction_le_of_isHjbSolution`,
  `ver5_barrier_eq`, `expectedNpv_barrier_eq_of_isHjbSolution`: verification inequalities and
  barrier-strategy equality.
* `ver0`, `ver0_ambientNullAugmentation`, `ver0_on_canonicalSetup`: Theorem 2.2 (`\eqref{ver0}`).

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Remark 1 and Theorem 2.2 / Subsection `\ref{S2.1}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

/-! ### 1. Discounted Stopped Jump-Diffusion Itô Identities -/

section StoppedIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isFiniteMeasure_nnvolume_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc a b)) :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

private lemma exp_neg_le_exp_abs (δ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Real.exp (-δ * (s : ℝ)) ≤ Real.exp (|δ| * (t : ℝ)) :=
  Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg, abs_of_nonneg s.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (abs_nonneg δ)

private lemma integrableOn_of_bdd_nnvolume {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ s, |f s| ≤ C) (a b : ℝ≥0) : IntegrableOn f (Set.Ioc a b) nnvolume :=
  have := isFiniteMeasure_nnvolume_Ioc a b
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun s ↦ Real.norm_eq_abs _ ▸ hfb s)

private lemma integrableOn_sq_of_bdd {ℱ : Filtration ℝ≥0 mΩ} {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyPredictable ℱ θ) (hθ_bd : ∀ s ω, |θ s ω| ≤ 1) (ω : Ω) (a b : ℝ≥0) :
    IntegrableOn (fun s ↦ (θ s ω) ^ 2) (Set.Ioc a b) nnvolume :=
  integrableOn_of_bdd_nnvolume (((hθ.mono ℱ.predictable_le_prod).comp_measurable
    (measurable_id.prodMk measurable_const)).measurable.pow_const 2) (fun s ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hθ_bd s ω)) a b

private lemma measurableSet_le_stoppingTime {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (r : ℝ≥0) :
    MeasurableSet[ℱ r] {ω | (r : WithTop ℝ≥0) ≤ τ ω} := by
  rw [show {ω | (r : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (r : WithTop ℝ≥0)}ᶜ by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]]
  exact (measurableSet_lt_filtration hτ _).compl

private lemma integral_Ioc_sub_left {a b : ℝ≥0} (hab : a ≤ b) {f : ℝ≥0 → ℝ}
    (hf : ∀ r₁ r₂ : ℝ≥0, IntegrableOn f (Set.Ioc r₁ r₂) nnvolume) :
    (∫ s in Set.Ioc 0 b, f s ∂nnvolume) - (∫ s in Set.Ioc 0 a, f s ∂nnvolume) =
      ∫ s in Set.Ioc a b, f s ∂nnvolume := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hab,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hf 0 a) (hf a b),
    add_sub_cancel_left]

private lemma measurable_Ioc_cell {ℱ : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyPredictable ℱ F) {C : ℝ} (hFb : ∀ s ω, |F s ω| ≤ C)
    {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) :
    Measurable fun ω ↦ ∫ s in Set.Ioc r₁ r₂, F s ω ∂nnvolume := by
  have heq (ω : Ω) := integral_Ioc_sub_left hr (f := fun s ↦ F s ω) fun a b ↦
    integrableOn_of_bdd_nnvolume ((hF.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk measurable_const)).measurable (fun s ↦ hFb s ω) a b
  have had := (isStronglyPredictable_integral_Ioc hF).isStronglyProgressive.stronglyAdapted.adapted
  simp_rw [← heq]
  exact ((had r₂).mono (ℱ.le r₂) le_rfl).sub ((had r₁).mono (ℱ.le r₁) le_rfl)

private lemma isStronglyPredictable_ite_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ((ℱ.ambientNullAugmentation P).rightCont) τ)
    {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyPredictable ((ℱ.ambientNullAugmentation P).rightCont) F) :
    IsStronglyPredictable ((ℱ.ambientNullAugmentation P).rightCont)
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then F s ω else 0) := by
  rw [show (fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then F s ω else 0) =
      fun (s : ℝ≥0) (ω : Ω) ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) * F s ω by
    ext s ω; split_ifs <;> simp]
  let : MeasurableSpace (ℝ≥0 × Ω) := ((ℱ.ambientNullAugmentation P).rightCont).predictable
  exact (isStronglyPredictable_ite_le hτ).mul hF

private lemma integral_Ioc_stopPt_sq_eq {τ : Ω → WithTop ℝ≥0} {s₁ s₂ : ℝ≥0} (h12 : s₁ ≤ s₂)
    {u uτ : ℝ≥0 → Ω → ℝ} (huτ : ∀ s ω, uτ s ω = if (s : WithTop ℝ≥0) ≤ τ ω then u s ω else 0)
    (ω : Ω) :
    ∫ s in Set.Ioc s₁ s₂, (uτ s ω) ^ 2 ∂nnvolume =
      ∫ s in Set.Ioc (stopPt s₁ τ ω) (stopPt s₂ τ ω), (u s ω) ^ 2 ∂nnvolume := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    show (fun s ↦ (uτ s ω) ^ 2) = fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (u s ω) ^ 2
      else 0 by ext s; rw [huτ]; split_ifs <;> simp]
  exact congrArg (integral nnvolume) (indicator_Ioc_stopPt_cell_eq h12 (fun s ω ↦ (u s ω) ^ 2) ω)

private lemma measurable_eval_of_pred {ℱ : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyPredictable ℱ F) (ω : Ω) : Measurable fun s ↦ F s ω :=
  ((hF.mono ℱ.predictable_le_prod).comp_measurable
    (measurable_id.prodMk measurable_const)).measurable

private lemma isStronglyPredictable_cleanSurplusLeft {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_ad : Adapted ℋ ν) (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) :
    IsStronglyPredictable ((ℋ.ambientNullAugmentation P).rightCont)
      (cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc) :=
  StronglyAdapted.isStronglyPredictable_of_isLeftContinuous (fun s ↦ (adapted_cleanSurplusLeft hγ
    hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc s).stronglyMeasurable)
    (leftContinuous_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc)

private lemma noJump_cell_bound {Ke σ Cg CR errMod η_g p C_inv η μ Δt ΔD ΔI ΔX c2 c4 err_k : ℝ}
    (hKe_nn : 0 ≤ Ke) (hCR_nn : 0 ≤ CR) (hCg_nn : 0 ≤ Cg) (herrMod_nn : 0 ≤ errMod)
    (hp_pos : 0 < p) (hη_pos : 0 < η_g) (hCinv : C_inv = (4 * |σ| / η_g) ^ 2)
    (hm_η : (|η| + |μ|) * Δt ≤ η_g / 4) (hΔD_bd : |ΔD| ≤ (|η| + |μ|) * Δt)
    (hΔX_eq : ΔX = ΔD + σ * ΔI)
    (hce : |err_k| ≤ CR * (Δt ^ 2 + Δt * |ΔI|) +
      Ke * σ ^ 2 * (if |ΔX| ≤ η_g / 2 then errMod else 2 * Cg) * ΔI ^ 2)
    (hc2 : c2 = Ke * σ ^ 2 * errMod + CR / (2 * p)) (hc4 : Ke * σ ^ 2 * (2 * Cg * C_inv) ≤ c4) :
    |err_k| ≤ CR * (Δt ^ 2 + (1 / 2) * p * Δt ^ 2) + c2 * ΔI ^ 2 + c4 * ΔI ^ 4 := by
  have hamgm : Δt * |ΔI| ≤ (1 / 2) * p * Δt ^ 2 + (1 / (2 * p)) * ΔI ^ 2 := by
    have hmul : 2 * p * (Δt * |ΔI|) ≤ p ^ 2 * Δt ^ 2 + ΔI ^ 2 := by
      nlinarith [sq_nonneg (p * Δt - |ΔI|), sq_abs ΔI]
    calc Δt * |ΔI| = (2 * p * (Δt * |ΔI|)) / (2 * p) := by field_simp
      _ ≤ (p ^ 2 * Δt ^ 2 + ΔI ^ 2) / (2 * p) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = (1 / 2) * p * Δt ^ 2 + (1 / (2 * p)) * ΔI ^ 2 := by field_simp
  have hosc_bd : (if |ΔX| ≤ η_g / 2 then errMod else 2 * Cg) * ΔI ^ 2 ≤
      errMod * ΔI ^ 2 + 2 * Cg * C_inv * ΔI ^ 4 := by
    by_cases hsm : |ΔX| ≤ η_g / 2
    · rw [ite_eq_left hsm]; have hCinv_nn : 0 ≤ C_inv := hCinv ▸ sq_nonneg _
      linarith only [show 0 ≤ 2 * Cg * C_inv * ΔI ^ 4 by positivity]
    · rw [ite_eq_right hsm]
      have htri : |ΔX| ≤ (|η| + |μ|) * Δt + |σ| * |ΔI| :=
        hΔX_eq ▸ (abs_add_le _ _).trans (add_le_add hΔD_bd (by rw [abs_mul]))
      have hdiv : 1 ≤ (4 * |σ| / η_g) * |ΔI| := by
        rw [div_mul_eq_mul_div, one_le_div hη_pos]; linarith only [not_le.mp hsm, htri, hm_η]
      have h1_le : 1 ≤ C_inv * ΔI ^ 2 := by
        simpa only [one_pow, mul_pow, sq_abs, hCinv] using pow_le_pow_left₀ zero_le_one hdiv 2
      have hle2 : 2 * Cg * ΔI ^ 2 ≤ 2 * Cg * C_inv * ΔI ^ 4 := by
        nlinarith [show 0 ≤ 2 * Cg * ΔI ^ 2 by positivity]
      linarith only [hle2, show 0 ≤ errMod * ΔI ^ 2 by positivity]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hamgm (Δt ^ 2)) hCR_nn
  have h2 := mul_le_mul_of_nonneg_left hosc_bd (show 0 ≤ Ke * σ ^ 2 by positivity)
  rw [← mul_assoc (Ke * σ ^ 2)] at h2
  have h3 : Ke * σ ^ 2 * (2 * Cg * C_inv * ΔI ^ 4) ≤ c4 * ΔI ^ 4 := by
    rw [← mul_assoc (Ke * σ ^ 2)]; exact mul_le_mul_of_nonneg_right hc4 (by positivity)
  have h4 : CR * (Δt ^ 2 + ((1 / 2) * p * Δt ^ 2 + 1 / (2 * p) * ΔI ^ 2)) + Ke * σ ^ 2 *
      (errMod * ΔI ^ 2 + 2 * Cg * C_inv * ΔI ^ 4) = CR * (Δt ^ 2 + (1 / 2) * p * Δt ^ 2) +
      c2 * ΔI ^ 2 + Ke * σ ^ 2 * (2 * Cg * C_inv * ΔI ^ 4) := by rw [hc2]; ring
  linarith only [hce, h1, h2, h3, h4]

private lemma jump_cell_bound {C_hjb Ke Cg σ p C_inv Δt t1 t2 ck dk ΔM cN c4 : ℝ}
    (hKe_nn : 0 ≤ Ke) (hCg_nn : 0 ≤ Cg) (hp_pos : 0 < p) (hCinv_nn : 0 ≤ C_inv)
    (ht1 : |t1| ≤ C_hjb * Δt) (ht2 : |t2| ≤ (1 / 2) * Ke * Cg * σ ^ 2 * Δt)
    (hck : |ck| ≤ Ke * Cg * |σ|) (hdk : |dk| ≤ (1 / 2) * Ke * Cg * σ ^ 2)
    (hcN : cN = (C_hjb + (1 / 2) * Ke * Cg * σ ^ 2) * Δt +
      (Ke * Cg * |σ| + (1 / 2) * Ke * Cg * σ ^ 2) * p⁻¹)
    (hc4 : c4 = Ke * Cg * |σ| * p ^ 3 + (1 / 2) * Ke * Cg * σ ^ 2 * p +
      Ke * σ ^ 2 * (2 * Cg) * C_inv) :
    |(t1 + t2) + (-ck * ΔM + -dk * ΔM ^ 2)| ≤ cN + c4 * ΔM ^ 4 := by
  have hL : |-ck * ΔM| ≤ Ke * Cg * |σ| * (p⁻¹ + p ^ 3 * ΔM ^ 4) := by
    rw [abs_mul, abs_neg]
    have h4 := abs_mul_ite_le_pow4 True (x := ΔM) (r := p⁻¹) (inv_pos.mpr hp_pos)
    simp only [ite_true, inv_pow, div_inv_eq_mul] at h4
    exact (mul_le_mul hck h4 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hQ : |-dk * ΔM ^ 2| ≤ (1 / 2) * Ke * Cg * σ ^ 2 * (p⁻¹ + p * ΔM ^ 4) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ΔM)]
    have h4 := sq_mul_ite_le_pow4 True (x := ΔM) (r := p⁻¹) (inv_pos.mpr hp_pos)
    simp only [ite_true, div_inv_eq_mul] at h4
    exact (mul_le_mul hdk h4 (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    ((abs_add_le _ _).trans (add_le_add hL hQ)))
  have hlin : C_hjb * Δt + (1 / 2) * Ke * Cg * σ ^ 2 * Δt + (Ke * Cg * |σ| * (p⁻¹ + p ^ 3 *
      ΔM ^ 4) + (1 / 2) * Ke * Cg * σ ^ 2 * (p⁻¹ + p * ΔM ^ 4)) ≤ cN + c4 * ΔM ^ 4 := by
    rw [hcN, hc4]; nlinarith [show 0 ≤ Ke * σ ^ 2 * (2 * Cg) * C_inv * ΔM ^ 4 by positivity]
  linarith only [htri, hlin]

private def clampIcc (lo hi y : ℝ) : ℝ := max lo (min hi y)
private lemma clampIcc_mem {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) : clampIcc lo hi y ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
private lemma clampIcc_eq {lo hi y : ℝ} (hy : y ∈ Set.Icc lo hi) : clampIcc lo hi y = y := by
  simp only [clampIcc, min_eq_right hy.2, max_eq_right hy.1]
private lemma continuous_clampIcc (lo hi : ℝ) : Continuous (clampIcc lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

private def dyadicGrid (t : ℝ≥0) (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
private lemma dyadicGrid_mono (t : ℝ≥0) (m : ℕ) : Monotone (dyadicGrid t m) := fun _ _ hjk ↦
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg)
    (by positivity)
private lemma dyadicGrid_last (t : ℝ≥0) (m : ℕ) : dyadicGrid t m (2 ^ m) = t :=
  mul_div_cancel_left₀ t (by positivity)
private lemma dyadicGrid_step (t : ℝ≥0) (m k : ℕ) :
    (dyadicGrid t m (k + 1) : ℝ) - dyadicGrid t m k = (t : ℝ) / (2 : ℝ) ^ m := by
  simp only [dyadicGrid]; push_cast; ring
private lemma tendsto_dyadic_step (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_const_nhds (x :=
    (t : ℝ))).mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

private lemma stopPt_sub_le_dyadicGrid {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (m k : ℕ) (ω : Ω) :
    (stopPt (dyadicGrid t m (k + 1)) τ ω : ℝ) - stopPt (dyadicGrid t m k) τ ω ≤
      (t : ℝ) / (2 : ℝ) ^ m := by
  rw [← dyadicGrid_step t m k]; have hmono := dyadicGrid_mono t m (Nat.le_succ k)
  rcases le_total (dyadicGrid t m (k + 1) : WithTop ℝ≥0) (τ ω) with h1 | h1
  · rw [stopPt_eq_self_iff.mpr h1, stopPt_eq_self_iff.mpr ((WithTop.coe_le_coe.mpr hmono).trans h1)]
  · rcases le_total (dyadicGrid t m k : WithTop ℝ≥0) (τ ω) with h0 | h0
    · rw [stopPt_eq_self_iff.mpr h0]; linarith only [NNReal.coe_le_coe.mpr (stopPt_le_left
        (s := dyadicGrid t m (k + 1)) (τ := τ) (ω := ω))]
    · rw [show stopPt (dyadicGrid t m (k + 1)) τ ω = stopPt (dyadicGrid t m k) τ ω by
          rw [← WithTop.coe_eq_coe, coe_stopPt, coe_stopPt, min_eq_right h1, min_eq_right h0],
        sub_self]; exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmono)

private def dyadicAk (δ σ μ η lo hi : ℝ) (g : ℝ → ℝ) (u Xc : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (m k : ℕ) (ω : Ω) : ℝ :=
  let ak := stopPt (dyadicGrid t m k) τ ω; let bk := stopPt (dyadicGrid t m (k + 1)) τ ω
  Real.exp (-δ * (ak : ℝ)) * (-δ * g (clampIcc lo hi (Xc ak ω))) * ((bk : ℝ) - ak) +
  Real.exp (-δ * (ak : ℝ)) * deriv g (clampIcc lo hi (Xc ak ω)) *
    (∫ s in Set.Ioc ak bk, (η - (1 - u s ω) * μ) ∂nnvolume) + (1 / 2) *
  Real.exp (-δ * (ak : ℝ)) * deriv (deriv g) (clampIcc lo hi (Xc ak ω)) * σ ^ 2 *
    (∫ s in Set.Ioc ak bk, (u s ω) ^ 2 ∂nnvolume)

private lemma tendsto_dyadic_drift_sum {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (δ σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_ad : Adapted ℋ ν) (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ((ℋ.ambientNullAugmentation P).rightCont) τ)
    {lo hi : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {Cg : ℝ} (hCg_nn : 0 ≤ Cg) (t : ℝ≥0)
    (hhjb_abs : ∀ {r : ℝ≥0}, r ≤ t → ∀ {uv y : ℝ}, uv ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc lo hi →
      |Real.exp (-δ * (r : ℝ)) * hjbOperator δ σ μ η g uv y| ≤
        Real.exp (|δ| * (t : ℝ)) * ((1 / 2) * σ ^ 2 * Cg + (|η| + |μ|) * Cg + |δ| * Cg))
    (hlo_hi : lo ≤ hi) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    let XcL := cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    let C_hjb := Real.exp (|δ| * (t : ℝ)) * ((1 / 2) * σ ^ 2 * Cg + (|η| + |μ|) * Cg + |δ| * Cg)
    (∀ m k, k ∈ Finset.range (2 ^ m) → ∀ ω, |dyadicAk δ σ μ η lo hi g u Xc τ t m k ω| ≤
      C_hjb * ((stopPt (dyadicGrid t m (k + 1)) τ ω : ℝ) - stopPt (dyadicGrid t m k) τ ω)) ∧
    (∀ m, Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
      dyadicAk δ σ μ η lo hi g u Xc τ t m k ω) P) ∧
    Tendsto (fun m ↦ ∫ ω, (∑ k ∈ Finset.range (2 ^ m),
        dyadicAk δ σ μ η lo hi g u Xc τ t m k ω) ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (min s t : ℝ)) *
        hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (XcL s ω)) ∂nnvolume ∂P)) := by
  intro Xc XcL C_hjb
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ℋ'' := (ℋ.ambientNullAugmentation P).rightCont
  have hg_d1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have hg_c0 := hg.continuous; have hg_c1 := hg_d1.continuous
  have hg_c2 := hg_d1.continuous_deriv le_rfl
  let a (m k : ℕ) (ω : Ω) := stopPt (dyadicGrid t m k) τ ω
  let b (m k : ℕ) (ω : Ω) := stopPt (dyadicGrid t m (k + 1)) τ ω
  let uτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then u s ω else 0
  let driftτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then η - (1 - u s ω) * μ else 0
  have huτ_pred := isStronglyPredictable_ite_zero hτ
    (hu_pred.mono (predictable_mono (filtration_le_rightCont_null ℋ P)))
  have huτ_bdd (s : ℝ≥0) (ω : Ω) : |uτ s ω| ≤ 1 := by
    dsimp only [uτ]; split_ifs
    exacts [abs_le_one_of_mem_Icc (hu_mem s ω), by rw [abs_zero]; exact zero_le_one]
  have hdriftτ_pred : IsStronglyPredictable ℋ'' driftτ := isStronglyPredictable_ite_zero hτ <| by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℋ''.predictable
    exact stronglyMeasurable_const.sub ((stronglyMeasurable_const.sub (hu_pred.mono
      (predictable_mono (filtration_le_rightCont_null ℋ P)))).mul stronglyMeasurable_const)
  have hQint_cell (m k : ℕ) (ω : Ω) :
      ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2 ∂nnvolume =
        ∫ s in Set.Ioc (a m k ω) (b m k ω), (u s ω) ^ 2 ∂nnvolume :=
    integral_Ioc_stopPt_sq_eq (dyadicGrid_mono t m (Nat.le_succ k)) (fun _ _ ↦ rfl) ω
  have hdrift_cell (m k : ℕ) (ω : Ω) :
      ∫ s in Set.Ioc (a m k ω) (b m k ω), (η - (1 - u s ω) * μ) ∂nnvolume =
        ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), driftτ s ω ∂nnvolume := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    exact (congrArg (integral nnvolume) (indicator_Ioc_stopPt_cell_eq
      (dyadicGrid_mono t m (Nat.le_succ k)) (fun s ω ↦ η - (1 - u s ω) * μ) ω)).symm
  have hhjb_meas_ω (ω : Ω) (r : ℝ≥0) (y : ℝ) :
      Measurable fun s ↦ Real.exp (-δ * (r : ℝ)) * hjbOperator δ σ μ η g (u s ω) y := by
    have hu_m := measurable_eval_of_pred hu_pred ω; simp only [hjbOperator_def]
    exact measurable_const.mul ((((measurable_const.mul ((measurable_const.mul hu_m).pow_const
      2)).mul measurable_const).add ((measurable_const.sub ((measurable_const.sub hu_m).mul
      measurable_const)).mul measurable_const)).sub measurable_const)
  have hA_int_rew (m k : ℕ) (ω : Ω) : dyadicAk δ σ μ η lo hi g u Xc τ t m k ω =
      ∫ s in Set.Ioc (a m k ω) (b m k ω), Real.exp (-δ * (a m k ω : ℝ)) *
        hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (Xc (a m k ω) ω)) ∂nnvolume := by
    have := isFiniteMeasure_nnvolume_Ioc (a m k ω) (b m k ω)
    let ea := Real.exp (-δ * (a m k ω : ℝ)); let ya := clampIcc lo hi (Xc (a m k ω) ω)
    have hi_u2 := (integrableOn_sq_of_bdd hu_pred (fun _ _ ↦ abs_le_one_of_mem_Icc (hu_mem _ _))
      ω (a m k ω) (b m k ω)).const_mul ((1 / 2) * ea * deriv (deriv g) ya * σ ^ 2)
    have hi_dr := ((integrableOn_drift hu_pred hu_mem η μ ω (b m k ω)).mono_set
      (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a m k ω))).const_mul (ea * deriv g ya)
    have h_c : IntegrableOn (fun _ ↦ ea * (-δ * g ya)) (Set.Ioc (a m k ω) (b m k ω)) nnvolume :=
      integrableOn_const measure_Ioc_lt_top.ne
    have h_c_dr : IntegrableOn (fun s ↦ ea * (-δ * g ya) +
        ea * deriv g ya * (η - (1 - u s ω) * μ)) (Set.Ioc (a m k ω) (b m k ω)) nnvolume :=
      h_c.add hi_dr
    have heq : (∫ s in Set.Ioc (a m k ω) (b m k ω),
          ea * hjbOperator δ σ μ η g (u s ω) ya ∂nnvolume) =
        ∫ s in Set.Ioc (a m k ω) (b m k ω), (ea * (-δ * g ya) +
          ea * deriv g ya * (η - (1 - u s ω) * μ)) +
          (1 / 2) * ea * deriv (deriv g) ya * σ ^ 2 * (u s ω) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp only [hjbOperator_def]; ring
    rw [heq, integral_add h_c_dr hi_u2, integral_add h_c hi_dr, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (stopPt_mono (dyadicGrid_mono t m (Nat.le_succ k))),
      mul_comm ((b m k ω : ℝ) - a m k ω), integral_const_mul, integral_const_mul]
    dsimp only [dyadicAk, a, b, ea, ya]
  have hAk_bd (m k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) (ω : Ω) :
      |dyadicAk δ σ μ η lo hi g u Xc τ t m k ω| ≤ C_hjb * ((b m k ω : ℝ) - a m k ω) := by
    rw [hA_int_rew m k ω]; have := isFiniteMeasure_nnvolume_Ioc (a m k ω) (b m k ω)
    have ha_le : a m k ω ≤ t := stopPt_le_left.trans ((dyadicGrid_mono t m
      (Nat.le_of_lt (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m))
    have hint : IntegrableOn (fun s ↦ |Real.exp (-δ * (a m k ω : ℝ)) *
        hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (Xc (a m k ω) ω))|)
        (Set.Ioc (a m k ω) (b m k ω)) nnvolume :=
      integrableOn_of_bdd_nnvolume (continuous_abs.measurable.comp
        (hhjb_meas_ω ω (a m k ω) (clampIcc lo hi (Xc (a m k ω) ω)))) (fun s ↦ by
          rw [Function.comp_apply, abs_abs]
          exact hhjb_abs ha_le (hu_mem s ω) (clampIcc_mem hlo_hi _)) (a m k ω) (b m k ω)
    have hle := integral_mono hint (integrableOn_const (C := C_hjb) measure_Ioc_lt_top.ne)
      fun s ↦ hhjb_abs ha_le (hu_mem s ω) (clampIcc_mem hlo_hi _)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (stopPt_mono (dyadicGrid_mono t m (Nat.le_succ k))),
      mul_comm ((b m k ω : ℝ) - a m k ω) C_hjb] at hle
    exact (Real.norm_eq_abs _).symm ▸ (norm_integral_le_integral_norm _).trans
      (by simpa only [Real.norm_eq_abs] using hle)
  let A (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m), dyadicAk δ σ μ η lo hi g u Xc τ t m k ω
  have hA_meas (m : ℕ) : Measurable (A m) := Finset.measurable_sum _ fun k _ ↦ by
    have ha_m : Measurable fun ω ↦ (a m k ω : ℝ) := (measurable_stopPt hτ _).mono (ℋ''.le _) le_rfl
    have hb_m : Measurable fun ω ↦ (b m k ω : ℝ) := (measurable_stopPt hτ _).mono (ℋ''.le _) le_rfl
    have hXa_m : Measurable fun ω ↦ clampIcc lo hi (Xc (a m k ω) ω) :=
      (continuous_clampIcc lo hi).measurable.comp
        (measurable_cleanSurplus_stopPt hγ hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc hτ _)
    have h_dr_m : Measurable fun ω ↦ ∫ s in Set.Ioc (a m k ω) (b m k ω),
        (η - (1 - u s ω) * μ) ∂nnvolume := by
      simp_rw [hdrift_cell]; exact measurable_Ioc_cell hdriftτ_pred (fun s ω ↦ by
        dsimp only [driftτ]; split_ifs
        exacts [abs_drift_le (hu_mem s ω), by rw [abs_zero]; positivity])
        (dyadicGrid_mono t m (Nat.le_succ k))
    have h_q_m : Measurable fun ω ↦ ∫ s in Set.Ioc (a m k ω) (b m k ω), (u s ω) ^ 2 ∂nnvolume := by
      simp_rw [← hQint_cell]; exact measurable_Ioc_cell
        (by let : MeasurableSpace (ℝ≥0 × Ω) := ℋ''.predictable; exact huτ_pred.pow 2)
        (fun s ω ↦ by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                      exact pow_le_one₀ (abs_nonneg _) (huτ_bdd s ω))
        (dyadicGrid_mono t m (Nat.le_succ k))
    have he_m : Measurable fun ω ↦ Real.exp (-δ * (a m k ω : ℝ)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul ha_m)
    change Measurable fun ω ↦ dyadicAk δ σ μ η lo hi g u Xc τ t m k ω
    dsimp only [dyadicAk]
    exact (((he_m.mul (measurable_const.mul (hg_c0.measurable.comp hXa_m))).mul
      (hb_m.sub ha_m)).add ((he_m.mul (hg_c1.measurable.comp hXa_m)).mul h_dr_m)).add
      ((((measurable_const.mul he_m).mul (hg_c2.measurable.comp hXa_m)).mul
        measurable_const).mul h_q_m)
  have hA_bd (m : ℕ) (ω : Ω) : ‖A m ω‖ ≤ C_hjb * (t : ℝ) := by
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k hk ↦ hAk_bd m k hk ω).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (stopPt (dyadicGrid t m k) τ ω : ℝ))
      (2 ^ m), dyadicGrid_last t m, show dyadicGrid t m 0 = 0 by simp [dyadicGrid],
      show stopPt 0 τ ω = 0 from le_antisymm stopPt_le_left zero_le, NNReal.coe_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr stopPt_le_left) (by positivity)
  have hA_int (m : ℕ) : Integrable (A m) P :=
    Integrable.of_bound (hA_meas m).aestronglyMeasurable (C_hjb * (t : ℝ)) (.of_forall (hA_bd m))
  refine ⟨hAk_bd, hA_int, tendsto_integral_of_dominated_convergence (fun _ ↦ C_hjb * (t : ℝ))
    (fun m ↦ (hA_meas m).aestronglyMeasurable) (integrable_const _) (fun m ↦ .of_forall (hA_bd m))
    ?_⟩
  filter_upwards [ae_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc] with ω hω
  have := isFiniteMeasure_nnvolume_Ioc 0 (stopPt t τ ω)
  let stepA (m : ℕ) (s : ℝ≥0) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
    (Set.Ioc (a m k ω) (b m k ω)).indicator (fun s ↦ Real.exp (-δ * (a m k ω : ℝ)) *
      hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (Xc (a m k ω) ω))) s
  have hA_eq (m : ℕ) : A m ω = ∫ s in Set.Ioc 0 (stopPt t τ ω), stepA m s ∂nnvolume := by
    rw [integral_finsetSum _ fun k hk ↦ integrableOn_of_bdd_nnvolume
      (Measurable.indicator (hhjb_meas_ω ω _ _) measurableSet_Ioc) (fun s ↦ by
        by_cases hs : s ∈ Set.Ioc (a m k ω) (b m k ω)
        · rw [Set.indicator_of_mem hs]; exact hhjb_abs (stopPt_le_left.trans ((dyadicGrid_mono t m
            (Nat.le_of_lt (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m)))
            (hu_mem s ω) (clampIcc_mem hlo_hi _)
        · rw [Set.indicator_of_notMem hs, abs_zero]; positivity) 0 (stopPt t τ ω)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hA_int_rew m k ω, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
      (Set.Ioc_subset_Ioc zero_le (stopPt_mono ((dyadicGrid_mono t m (Nat.succ_le_of_lt
        (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m))))]
  have hstep_val {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 (stopPt t τ ω)) (m : ℕ) :
      ∃ k₀ ∈ Finset.range (2 ^ m), dyadicGrid t m k₀ < s ∧ s ≤ dyadicGrid t m (k₀ + 1) ∧
        stepA m s = Real.exp (-δ * (dyadicGrid t m k₀ : ℝ)) *
          hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (Xc (dyadicGrid t m k₀) ω)) := by
    obtain ⟨k₀, ⟨hk₀_r, hk₀_m⟩, hk₀_u⟩ :=
      exists_unique_dyadic_cell ⟨hs.1, hs.2.trans stopPt_le_left⟩ m
    have ha_k₀ : a m k₀ ω = dyadicGrid t m k₀ := stopPt_eq_self_iff.mpr
      ((WithTop.coe_le_coe.mpr (hk₀_m.1.le.trans hs.2)).trans coe_stopPt_le_right)
    have hb_k₀ : s ≤ b m k₀ ω := by
      dsimp only [b]; rw [stopPt_eq_min_stopPt ((dyadicGrid_mono t m (Nat.succ_le_of_lt
        (Finset.mem_range.mp hk₀_r))).trans_eq (dyadicGrid_last t m))]; exact le_min hk₀_m.2 hs.2
    refine ⟨k₀, hk₀_r, hk₀_m.1, hk₀_m.2, ?_⟩; dsimp only [stepA]
    rw [Finset.sum_eq_single k₀ (fun k hk hne ↦ Set.indicator_of_notMem (fun hm ↦
      hne (hk₀_u k ⟨hk, Ioc_stopPt_subset (dyadicGrid_mono t m (Nat.le_succ k)) hm⟩)) _)
      (fun hc ↦ absurd hk₀_r hc), Set.indicator_of_mem (show s ∈ Set.Ioc (a m k₀ ω) (b m k₀ ω)
      from ⟨ha_k₀ ▸ hk₀_m.1, hb_k₀⟩) _, ha_k₀]
  change Tendsto (fun m ↦ A m ω) atTop _; simp_rw [hA_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_hjb) (fun m ↦
    (Finset.measurable_sum _ fun k _ ↦ Measurable.indicator (hhjb_meas_ω ω _ _)
      measurableSet_Ioc).aestronglyMeasurable) (integrable_const _) (fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨k₀, hk₀_r, _, _, hstep_eq⟩ := hstep_val hs m
    rw [hstep_eq, Real.norm_eq_abs]; exact hhjb_abs ((dyadicGrid_mono t m (Nat.le_of_lt
      (Finset.mem_range.mp hk₀_r))).trans_eq (dyadicGrid_last t m)) (hu_mem s ω)
      (clampIcc_mem hlo_hi _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  let k₀ (m : ℕ) : ℕ := (hstep_val hs m).choose; have hk₀ (m : ℕ) := (hstep_val hs m).choose_spec
  have hleft_tend : Tendsto (fun m ↦ dyadicGrid t m (k₀ m)) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (Metric.tendsto_nhds.mpr fun ε hε ↦
      ((tendsto_dyadic_step t).eventually (Iio_mem_nhds hε)).mono fun m hm ↦ by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
          (hk₀ m).2.1.le))]
        exact (sub_le_sub_right (NNReal.coe_le_coe.mpr (hk₀ m).2.2.1) _).trans_lt
          (by rwa [← dyadicGrid_step t m (k₀ m)] at hm)), .of_forall fun m ↦ (hk₀ m).2.1⟩
  have hgood := isGoodPoissonPath_of_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc hω
  have hX_tend : Tendsto (fun m ↦ Xc (dyadicGrid t m (k₀ m)) ω) atTop (𝓝 (XcL s ω)) := by
    dsimp only [XcL]; rw [cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem
      hν_lc hω]
    exact (hgood.tendsto_surplus_nhdsLT (continuous_Xc hu_pred hu_mem x η μ σ
      (continuous_cleanIto hγ hSetup hu_pred hu_mem hν_lc ω) ω).continuousWithinAt fun q _ ↦ by
        rw [cleanSurplus_eq_of_notMem_cleanNull hγ hSetup σ μ η x hu_pred hu_mem hν_lc hω q,
          cleanContinuousSurplus_apply]).comp hleft_tend
  have hexp_tend : Tendsto (fun m ↦ Real.exp (-δ * (dyadicGrid t m (k₀ m) : ℝ))) atTop
      (𝓝 (Real.exp (-δ * (min s t : ℝ)))) := by
    rw [min_eq_left (NNReal.coe_le_coe.mpr (hs.2.trans stopPt_le_left))]
    exact (Real.continuous_exp.comp (continuous_const.mul
      NNReal.continuous_coe)).continuousAt.tendsto.comp
      (tendsto_nhds_of_tendsto_nhdsWithin hleft_tend)
  have hhjb_c : Continuous fun y ↦ hjbOperator δ σ μ η g (u s ω) y := by
    simp only [hjbOperator_def]; exact ((continuous_const.mul hg_c2).add (continuous_const.mul
      hg_c1)).sub (continuous_const.mul hg_c0)
  rw [show (fun m ↦ stepA m s) = fun m ↦ Real.exp (-δ * (dyadicGrid t m (k₀ m) : ℝ)) *
      hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (Xc (dyadicGrid t m (k₀ m)) ω)) from
    funext fun m ↦ (hk₀ m).2.2.2]
  exact hexp_tend.mul ((hhjb_c.comp (continuous_clampIcc lo hi)).continuousAt.tendsto.comp hX_tend)

private lemma dyadic_noJump_cell {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (δ σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    {τ : Ω → WithTop ℝ≥0} {lo hi : ℝ} {g : ℝ → ℝ} (t : ℝ≥0)
    {Cg η_g errMod CR p c2 c4 : ℝ} (hCg_nn : 0 ≤ Cg) (hCR_nn : 0 ≤ CR) (herrMod_nn : 0 ≤ errMod)
    (hp_pos : 0 < p) (hη_pos : 0 < η_g) {m k : ℕ}
    (hm_η : (|η| + |μ|) * ((t : ℝ) / (2 : ℝ) ^ m) ≤ η_g / 4) (hk : k ∈ Finset.range (2 ^ m))
    {uτ : ℝ≥0 → Ω → ℝ} (huτ_eq : ∀ s ω, uτ s ω = if (s : WithTop ℝ≥0) ≤ τ ω then u s ω else 0)
    {M : ℝ≥0 → Ω → ℝ} {ω : Ω} (hω_null : ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc)
    (hω_M : ∀ s : ℝ≥0, M s ω = cleanIto hγ hSetup hu_pred hu_mem hν_lc (stopPt s τ ω) ω)
    (hω_bd : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω ∈ Set.Icc lo hi)
    (hcell : ∀ {a b Δt ΔD ΔI X_a X_b : ℝ}, 0 ≤ a → a ≤ b → b ≤ (t : ℝ) → b - a ≤ Δt → 0 ≤ Δt →
      |ΔD| ≤ (|η| + |μ|) * Δt → X_b - X_a = ΔD + σ * ΔI →
      X_a ∈ Set.Icc lo hi → X_b ∈ Set.Icc lo hi →
      |(Real.exp (-δ * b) * g X_b - Real.exp (-δ * a) * g X_a) -
        (Real.exp (-δ * a) * (-δ * g X_a) * (b - a) + Real.exp (-δ * a) * deriv g X_a * ΔD +
          Real.exp (-δ * a) * deriv g X_a * σ * ΔI +
          (1 / 2) * Real.exp (-δ * a) * deriv (deriv g) X_a * σ ^ 2 * ΔI ^ 2)| ≤
        CR * (Δt ^ 2 + Δt * |ΔI|) +
          Real.exp (|δ| * (t : ℝ)) * σ ^ 2 * (if |X_b - X_a| ≤ η_g / 2 then errMod else 2 * Cg) *
            ΔI ^ 2)
    (hc2 : c2 = Real.exp (|δ| * (t : ℝ)) * σ ^ 2 * errMod + CR / (2 * p))
    (hc4 : Real.exp (|δ| * (t : ℝ)) * σ ^ 2 * (2 * Cg * (4 * |σ| / η_g) ^ 2) ≤ c4)
    (hJ : (Nγ ω) (Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1))) = 0) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    let a := stopPt (dyadicGrid t m k) τ ω; let b := stopPt (dyadicGrid t m (k + 1)) τ ω
    let ΔM := M (dyadicGrid t m (k + 1)) ω - M (dyadicGrid t m k) ω
    let Δt := (t : ℝ) / (2 : ℝ) ^ m
    let c := if (dyadicGrid t m k : WithTop ℝ≥0) ≤ τ ω then Real.exp (-δ * (dyadicGrid t m k : ℝ)) *
      deriv g (clampIcc lo hi (Xc (dyadicGrid t m k) ω)) * σ else 0
    let d := if (dyadicGrid t m k : WithTop ℝ≥0) ≤ τ ω then (1 / 2) *
      Real.exp (-δ * (dyadicGrid t m k : ℝ)) *
      deriv (deriv g) (clampIcc lo hi (Xc (dyadicGrid t m k) ω)) * σ ^ 2 else 0
    |(Real.exp (-δ * (b : ℝ)) * g (Xc b ω) - Real.exp (-δ * (a : ℝ)) * g (Xc a ω)) -
      dyadicAk δ σ μ η lo hi g u Xc τ t m k ω - c * ΔM -
      (d * ΔM ^ 2 - d * ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2
        ∂nnvolume)| ≤ CR * (Δt ^ 2 + (1 / 2) * p * Δt ^ 2) + c2 * ΔM ^ 2 + c4 * ΔM ^ 4 := by
  intro Xc a b ΔM Δt c d; have hstep_le := dyadicGrid_mono t m (Nat.le_succ k)
  have hXa := hω_bd a coe_stopPt_le_right; have hXb := hω_bd b coe_stopPt_le_right
  have hQint := integral_Ioc_stopPt_sq_eq hstep_le huτ_eq ω
  have hcd : c * ΔM = Real.exp (-δ * (a : ℝ)) * deriv g (Xc a ω) * σ * ΔM ∧
      d * ΔM ^ 2 = (1 / 2) * Real.exp (-δ * (a : ℝ)) * deriv (deriv g) (Xc a ω) * σ ^ 2 * ΔM ^ 2 ∧
      d * ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2 ∂nnvolume =
        (1 / 2) * Real.exp (-δ * (a : ℝ)) * deriv (deriv g) (Xc a ω) * σ ^ 2 *
          ∫ s in Set.Ioc a b, (u s ω) ^ 2 ∂nnvolume := by
    rw [hQint]; dsimp only [c, d, Xc]; by_cases hτk : (dyadicGrid t m k : WithTop ℝ≥0) ≤ τ ω
    · dsimp only [a, b, Xc] at hXa ⊢
      have ha_eq : stopPt (dyadicGrid t m k) τ ω = dyadicGrid t m k := stopPt_eq_self_iff.mpr hτk
      rw [ha_eq] at hXa; simp only [ite_eq_left hτk, ha_eq, clampIcc_eq hXa]
      exact ⟨trivial, trivial, trivial⟩
    · have hab_eq : a = b := stopPt_eq_of_τ_lt (not_le.mp hτk) hstep_le
      rw [ite_eq_right hτk, ite_eq_right hτk, show ΔM = 0 by simp [ΔM, hω_M, a, b, hab_eq], hab_eq]
      simp
  have hdiv_eq : dividendProcess Nγ ν b ω = dividendProcess Nγ ν a ω := by
    rw [dividendProcess_def, dividendProcess_def]
    exact (Measure.restrict_congr_set (ae_eq_set.2 ⟨by
      rw [show Set.Iic b \ Set.Iic a = Set.Ioc a b by ext s; simp [Set.mem_Ioc]]
      exact le_antisymm ((measure_mono (Ioc_stopPt_subset hstep_le)).trans_eq hJ) zero_le,
      by rw [Set.sdiff_eq_empty.mpr (Set.Iic_subset_Iic.mpr (stopPt_mono hstep_le)),
        measure_empty]⟩)).symm ▸ rfl
  have hba_le : (b : ℝ) - a ≤ Δt := stopPt_sub_le_dyadicGrid t m k ω
  have hΔD_bd : |∫ s in Set.Ioc a b, (η - (1 - u s ω) * μ) ∂nnvolume| ≤ (|η| + |μ|) * Δt := by
    have := isFiniteMeasure_nnvolume_Ioc a b
    have hle := integral_mono ((integrableOn_drift hu_pred hu_mem η μ ω b).mono_set
      (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a))).norm (integrableOn_const
      (C := |η| + |μ|) measure_Ioc_lt_top.ne) fun s ↦ Real.norm_eq_abs _ ▸ abs_drift_le (hu_mem s ω)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (stopPt_mono hstep_le), mul_comm ((b : ℝ) - a) (|η| + |μ|)] at hle
    exact ((Real.norm_eq_abs _).symm ▸ (norm_integral_le_integral_norm _).trans hle).trans
      (mul_le_mul_of_nonneg_left hba_le (by positivity))
  have hX_diff : Xc b ω - Xc a ω =
      (∫ s in Set.Ioc a b, (η - (1 - u s ω) * μ) ∂nnvolume) + σ * ΔM := by
    have hXc_r (r : ℝ≥0) : Xc r ω = x + (∫ s in Set.Ioc 0 r, (η - (1 - u s ω) * μ) ∂nnvolume) +
        σ * cleanIto hγ hSetup hu_pred hu_mem hν_lc r ω - dividendProcess Nγ ν r ω := by
      dsimp only [Xc]; rw [cleanSurplus_eq_of_notMem_cleanNull hγ hSetup σ μ η x hu_pred hu_mem
        hν_lc hω_null r, cleanContinuousSurplus_apply]
    have hI_diff := integral_Ioc_sub_left (stopPt_mono hstep_le (τ := τ) (ω := ω)) fun r₁ r₂ ↦
      (integrableOn_drift hu_pred hu_mem η μ ω r₂).mono_set
        (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ r₁))
    have hΔM_eq : ΔM = cleanIto hγ hSetup hu_pred hu_mem hν_lc b ω -
        cleanIto hγ hSetup hu_pred hu_mem hν_lc a ω := by dsimp only [ΔM, a, b]; rw [hω_M, hω_M]
    rw [hXc_r b, hXc_r a, hdiv_eq, hΔM_eq]; linarith only [hI_diff]
  rw [show (Real.exp (-δ * (b : ℝ)) * g (Xc b ω) - Real.exp (-δ * (a : ℝ)) * g (Xc a ω)) -
      dyadicAk δ σ μ η lo hi g u Xc τ t m k ω - c * ΔM -
      (d * ΔM ^ 2 - d * ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2
        ∂nnvolume) = (Real.exp (-δ * (b : ℝ)) * g (Xc b ω) - Real.exp (-δ * (a : ℝ)) * g (Xc a ω)) -
      (Real.exp (-δ * (a : ℝ)) * (-δ * g (Xc a ω)) * ((b : ℝ) - a) + Real.exp (-δ * (a : ℝ)) *
        deriv g (Xc a ω) * (∫ s in Set.Ioc a b, (η - (1 - u s ω) * μ) ∂nnvolume) +
       Real.exp (-δ * (a : ℝ)) * deriv g (Xc a ω) * σ * ΔM + (1 / 2) *
        Real.exp (-δ * (a : ℝ)) * deriv (deriv g) (Xc a ω) * σ ^ 2 * ΔM ^ 2) by
    rw [hcd.1, hcd.2.1, hcd.2.2]; dsimp only [dyadicAk, a, b]; rw [clampIcc_eq hXa]; ring]
  exact noJump_cell_bound (Real.exp_pos _).le hCR_nn hCg_nn herrMod_nn hp_pos hη_pos rfl hm_η
    hΔD_bd hX_diff (hcell a.coe_nonneg (NNReal.coe_le_coe.mpr (stopPt_mono hstep_le))
    (NNReal.coe_le_coe.mpr (stopPt_le_left.trans ((dyadicGrid_mono t m (Nat.succ_le_of_lt
      (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m)))) hba_le
    (by dsimp [Δt]; positivity) hΔD_bd hX_diff hXa hXb) hc2 hc4

/-- Discounted stopped jump-diffusion It\^o expectation identity for a globally `C^2` function `g`
on an interval `[lo, hi]` containing `cleanSurplus`, `surplusLeftLimit`, and post-dividend surplus
up to `t \wedge \tau`. -/
theorem discounted_ito_expectation_stopped_contDiff {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (δ σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_ad : Adapted ℋ ν) (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ((ℋ.ambientNullAugmentation P).rightCont) τ)
    {lo hi : ℝ} (hx_mem : x ∈ Set.Icc lo hi)
    (hbounds : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω ∈ Set.Icc lo hi ∧
      surplusLeftLimit Nγ (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν s ω ∈
        Set.Icc lo hi ∧
      surplusLeftLimit Nγ (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν s ω - ν s ω ∈
        Set.Icc lo hi)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ≥0) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    Integrable (fun ω ↦ Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω)) P ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η g (u s ω) (surplusLeftLimit Nγ Xc ν s ω) +
          (γ : ℝ) * (g (surplusLeftLimit Nγ Xc ν s ω - ν s ω) -
            g (surplusLeftLimit Nγ Xc ν s ω))) ∂nnvolume) P ∧
      (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω) ∂P) - g x =
        ∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
          (hjbOperator δ σ μ η g (u s ω) (surplusLeftLimit Nγ Xc ν s ω) +
            (γ : ℝ) * (g (surplusLeftLimit Nγ Xc ν s ω - ν s ω) -
              g (surplusLeftLimit Nγ Xc ν s ω))) ∂nnvolume ∂P := by
  classical
  intro Xc
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ℋ'' := (ℋ.ambientNullAugmentation P).rightCont
  let hSetup'' := hSetup.ambientNullAugmentation.rightCont; let hW'' := hSetup''.isFilteredBrownian
  let XcL := cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc
  let Ke : ℝ := Real.exp (|δ| * (t : ℝ)); have hlo_hi : lo ≤ hi := hx_mem.1.trans hx_mem.2
  have hg_d1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have hg_c0 := hg.continuous; have hg_c1 := hg_d1.continuous
  have hg_c2 := hg_d1.continuous_deriv le_rfl
  obtain ⟨Cg, hCg_nn, hg_bd, hhjb_abs⟩ := contDiff_two_hjb_bounds hg δ σ μ η lo hi t
  let C_hjb := Ke * ((1 / 2) * σ ^ 2 * Cg + (|η| + |μ|) * Cg + |δ| * Cg)
  let uτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then u s ω else 0
  have huτ_pred := isStronglyPredictable_ite_zero hτ
    (hu_pred.mono (predictable_mono (filtration_le_rightCont_null ℋ P)))
  have huτ_mem (s : ℝ≥0) (ω : Ω) : uτ s ω ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [uτ]; split_ifs; exacts [hu_mem s ω, ⟨le_rfl, zero_le_one⟩]
  have huτ_bdd (s : ℝ≥0) (ω : Ω) : |uτ s ω| ≤ 1 := abs_le_one_of_mem_Icc (huτ_mem s ω)
  have huτ_bi := brownianIntegrable_of_mem_Icc P huτ_pred huτ_mem
  let M := hW''.itoIntegral uτ
  have hM_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      M s ω = cleanIto hγ hSetup hu_pred hu_mem hν_lc (stopPt s τ ω) ω := by
    filter_upwards [hW''.stoppedProcess_itoIntegral_indist hSetup.ae_continuous_W
      (brownianIntegrable_rightCont_of_mem_Icc hSetup hu_pred hu_mem) hτ,
      cleanIto_indist hγ hSetup hu_pred hu_mem hν_lc] with ω hst hci s
    dsimp only [M, uτ]; rw [← hst s]; rcases le_total (s : WithTop ℝ≥0) (τ ω) with hle | hge
    · rw [stoppedProcess_eq_of_le hle, stopPt_eq_self_iff.mpr hle, hci s]
    · have hτ_eq : τ ω = (stopPt s τ ω : WithTop ℝ≥0) := by rw [coe_stopPt, min_eq_right hge]
      rw [stoppedProcess_eq_of_ge hge, hτ_eq,
        show WithTop.untopA (stopPt s τ ω : WithTop ℝ≥0) = stopPt s τ ω from rfl, hci]
  have hgood_ae := (ae_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc).and (hM_ae.and hbounds)
  have hterm_int :
      Integrable (fun ω ↦ Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω)) P :=
    Integrable.of_bound (((Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_stopPt hτ t).mono (ℋ''.le t) le_rfl))).mul (hg_c0.measurable.comp
      (measurable_cleanSurplus_stopPt hγ hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc hτ
        t))).aestronglyMeasurable) (Ke * Cg) (hgood_ae.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (exp_neg_le_exp_abs δ stopPt_le_left) (hg_bd _ (hω.2.2 (stopPt t τ ω)
        coe_stopPt_le_right).1).1 (abs_nonneg _) (Real.exp_pos _).le)
  let eMin (s : ℝ≥0) : ℝ := Real.exp (-δ * (min s t : ℝ))
  have heMin_c : Continuous eMin := Real.continuous_exp.comp
    (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  let Hj (s : ℝ≥0) (ω : Ω) : ℝ :=
    eMin s * (g (clampIcc lo hi (XcL s ω - ν s ω)) - g (clampIcc lo hi (XcL s ω)))
  have hcc_m := (hg_c0.comp (continuous_clampIcc lo hi)).measurable
  have hcc_c (y : ℝ) := (hg_c0.comp (continuous_clampIcc lo hi)).continuousAt (x := y)
  have hHj_ad : Adapted ℋ'' Hj := fun s ↦ measurable_const.mul ((hcc_m.comp
    ((adapted_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc s).sub
      ((hν_ad s).mono (filtration_le_rightCont_null ℋ P s) le_rfl))).sub (hcc_m.comp
    (adapted_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc s)))
  have hHj_lc (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun r ↦ Hj r ω) (Set.Iio s) s :=
    heMin_c.continuousWithinAt.mul (((hcc_c _).comp_continuousWithinAt
      ((leftContinuous_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc ω s).sub
        (hν_lc ω s))).sub ((hcc_c _).comp_continuousWithinAt
      (leftContinuous_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc ω s)))
  have hHj_pred := StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
    (fun s ↦ (hHj_ad s).stronglyMeasurable) hHj_lc
  have hHj_bd (s : ℝ≥0) (ω : Ω) : |Hj s ω| ≤ Ke * (2 * Cg) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (exp_neg_le_exp_abs δ (min_le_right s t)) ((abs_sub _ _).trans (by
      linarith only [(hg_bd _ (clampIcc_mem hlo_hi (XcL s ω - ν s ω))).1,
        (hg_bd _ (clampIcc_mem hlo_hi (XcL s ω))).1])) (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨hJ_N_int, hJ_L_int, hJ_comp⟩ :=
    poisson_compensator_stopped_eq hγ hSetup hτ hHj_ad (.of_forall hHj_lc) ⟨Ke * (2 * Cg), hHj_bd⟩ t
  let Hhjb (s : ℝ≥0) (ω : Ω) : ℝ :=
    eMin s * hjbOperator δ σ μ η g (u s ω) (clampIcc lo hi (XcL s ω))
  have hXcL_pred := isStronglyPredictable_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem
    hν_ad hν_lc
  have hHhjb_pred : IsStronglyPredictable ℋ'' Hhjb := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℋ''.predictable
    have heM_p : IsStronglyPredictable ℋ'' (fun s _ ↦ eMin s) :=
      StronglyAdapted.isStronglyPredictable_of_isLeftContinuous (fun _ ↦ stronglyMeasurable_const)
        fun _ _ ↦ heMin_c.continuousWithinAt
    have hu_p := hu_pred.mono (predictable_mono (filtration_le_rightCont_null ℋ P))
    have hcomp (f : ℝ → ℝ) (hf : Continuous f) :
        StronglyMeasurable fun p : ℝ≥0 × Ω ↦ f (clampIcc lo hi (XcL p.1 p.2)) :=
      (hf.comp (continuous_clampIcc lo hi)).comp_stronglyMeasurable hXcL_pred
    simp only [Hhjb, hjbOperator_def]
    exact heM_p.mul ((((stronglyMeasurable_const.mul ((stronglyMeasurable_const.mul hu_p).pow
      2)).mul (hcomp _ hg_c2)).add ((stronglyMeasurable_const.sub ((stronglyMeasurable_const.sub
      hu_p).mul stronglyMeasurable_const)).mul (hcomp _ hg_c1))).sub (stronglyMeasurable_const.mul
      (hcomp _ hg_c0)))
  have hHhjb_bd (s : ℝ≥0) (ω : Ω) : |Hhjb s ω| ≤ C_hjb :=
    hhjb_abs (min_le_right s t) (hu_mem s ω) (clampIcc_mem hlo_hi _)
  have hHjb_int := integrable_Ioc_stopPt_of_bdd (P := P) hτ hHhjb_pred (by positivity) hHhjb_bd t
  have hRHS_ae : (fun ω ↦ (∫ s in Set.Ioc 0 (stopPt t τ ω), Hhjb s ω ∂nnvolume) +
      (γ : ℝ) * (∫ s in Set.Ioc 0 (stopPt t τ ω), Hj s ω ∂nnvolume)) =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η g (u s ω) (surplusLeftLimit Nγ Xc ν s ω) + (γ : ℝ) *
          (g (surplusLeftLimit Nγ Xc ν s ω - ν s ω) - g (surplusLeftLimit Nγ Xc ν s ω)))
        ∂nnvolume := by
    filter_upwards [hgood_ae] with ω hω
    have h1_int := integrableOn_of_bdd_nnvolume (measurable_eval_of_pred hHhjb_pred ω)
      (fun s ↦ hHhjb_bd s ω) 0 (stopPt t τ ω)
    have h2_int := (integrableOn_of_bdd_nnvolume (measurable_eval_of_pred hHj_pred ω)
      (fun s ↦ hHj_bd s ω) 0 (stopPt t τ ω)).const_mul (γ : ℝ)
    rw [← integral_const_mul, ← integral_add h1_int h2_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hbd := hω.2.2 s ((WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right)
    simp only [Hhjb, Hj, eMin, XcL, Xc, min_eq_left (NNReal.coe_le_coe.mpr (hs.2.trans
      stopPt_le_left)), cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem
      hν_lc hω.1, clampIcc_eq hbd.2.1, clampIcc_eq hbd.2.2]; ring
  have hRHS_int := (hHjb_int.add (hJ_L_int.const_mul (γ : ℝ))).congr hRHS_ae
  refine ⟨hterm_int, hRHS_int, ?_⟩
  rw [← integral_congr_ae hRHS_ae, integral_add hHjb_int (hJ_L_int.const_mul (γ : ℝ)),
    integral_const_mul]
  let Δt (m : ℕ) : ℝ := (t : ℝ) / (2 : ℝ) ^ m; have hΔ_lim := tendsto_dyadic_step t
  let a (m k : ℕ) (ω : Ω) := stopPt (dyadicGrid t m k) τ ω
  let b (m k : ℕ) (ω : Ω) := stopPt (dyadicGrid t m (k + 1)) τ ω
  let ΔM (m k : ℕ) (ω : Ω) := M (dyadicGrid t m (k + 1)) ω - M (dyadicGrid t m k) ω
  let noJ (m k : ℕ) (ω : Ω) := (Nγ ω) (Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1))) = 0
  let φ (s : ℝ≥0) (y : ℝ) := Real.exp (-δ * (s : ℝ)) * g y
  let c (m k : ℕ) (ω : Ω) := if (dyadicGrid t m k : WithTop ℝ≥0) ≤ τ ω then
    Real.exp (-δ * (dyadicGrid t m k : ℝ)) * deriv g (clampIcc lo hi (Xc (dyadicGrid t m k) ω)) * σ
    else 0
  let d (m k : ℕ) (ω : Ω) := if (dyadicGrid t m k : WithTop ℝ≥0) ≤ τ ω then (1 / 2) *
    Real.exp (-δ * (dyadicGrid t m k : ℝ)) *
      deriv (deriv g) (clampIcc lo hi (Xc (dyadicGrid t m k) ω)) * σ ^ 2 else 0
  let A (m : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (2 ^ m), dyadicAk δ σ μ η lo hi g u Xc τ t m k ω
  let L (m : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (2 ^ m), c m k ω * ΔM m k ω
  let Q (m : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (2 ^ m), d m k ω * (ΔM m k ω) ^ 2
  let Qint (m : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (2 ^ m),
    d m k ω * ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2 ∂nnvolume
  let J (m : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (2 ^ m),
    if ¬ noJ m k ω then φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω) else 0
  obtain ⟨hAk_bd, hA_int, hA_lim⟩ := tendsto_dyadic_drift_sum hγ hSetup δ σ μ η x hu_pred hu_mem
    hν_ad hν_lc hτ hg hCg_nn t hhjb_abs hlo_hi
  obtain ⟨hN_lp2, hN_exp⟩ := memLp_poisson_Ioc_two hSetup t
  have hφ_m (r : ℝ≥0) : Measurable fun ω ↦
      Real.exp (-δ * (stopPt r τ ω : ℝ)) * g (Xc (stopPt r τ ω) ω) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_stopPt hτ r).mono
      (ℋ''.le r) le_rfl))).mul (hg_c0.measurable.comp
        (measurable_cleanSurplus_stopPt hγ hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc hτ r))
  have hJ_meas (m : ℕ) : Measurable (J m) := Finset.measurable_sum _ fun k _ ↦ Measurable.ite
    (((Measure.measurable_coe measurableSet_Ioc).comp hSetup.isPoisson.measurable)
      (measurableSet_singleton 0)).compl ((hφ_m _).sub (hφ_m _)) measurable_const
  have hJ_bd (m : ℕ) : ∀ᵐ ω ∂P, ‖J m ω‖ ≤ (2 * Ke * Cg) * (Nγ ω).real (Set.Ioc 0 t) :=
    hgood_ae.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          |if ¬ noJ m k ω then φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)
            else 0| ≤ (2 * Ke * Cg) * (if ¬ noJ m k ω then (1 : ℝ) else 0) := by
        by_cases hJ : noJ m k ω
        · rw [ite_eq_right (not_not.mpr hJ), ite_eq_right (not_not.mpr hJ), mul_zero, abs_zero]
        · rw [ite_eq_left hJ, ite_eq_left hJ, mul_one]
          have hφ_bd {r : ℝ≥0} (hr : r ≤ t) :
              |φ (stopPt r τ ω) (Xc (stopPt r τ ω) ω)| ≤ Ke * Cg := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (exp_neg_le_exp_abs δ (stopPt_le_left.trans hr))
              (hg_bd _ (hω.2.2 _ coe_stopPt_le_right).1).1 (abs_nonneg _) (Real.exp_pos _).le
          have h1 := hφ_bd ((dyadicGrid_mono t m (Nat.succ_le_of_lt
            (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m))
          have h2 := hφ_bd ((dyadicGrid_mono t m (Nat.le_of_lt
            (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m))
          dsimp only [a, b]; exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      exact (Finset.sum_le_sum hterm).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_jump_indicators_le_real
          (isGoodPoissonPath_of_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc hω.1) t m)
          (by positivity))
  have hJ_int (m : ℕ) : Integrable (J m) P :=
    ((hN_lp2.integrable one_le_two).const_mul _).mono' (hJ_meas m).aestronglyMeasurable (hJ_bd m)
  have hJ_lim : Tendsto (fun m ↦ ∫ ω, J m ω ∂P) atTop
      (𝓝 ((γ : ℝ) * ∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Hj s ω ∂nnvolume ∂P)) := by
    rw [← hJ_comp]; refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (2 * Ke * Cg) * (Nγ ω).real (Set.Ioc 0 t)) (fun m ↦ (hJ_meas m).aestronglyMeasurable)
      ((hN_lp2.integrable one_le_two).const_mul _) hJ_bd ?_
    filter_upwards [hgood_ae] with ω hω
    have hEq : (∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
        (g (surplusLeftLimit Nγ Xc ν s ω - ν s ω) - g (surplusLeftLimit Nγ Xc ν s ω)) ∂(Nγ ω)) =
        ∫ s in Set.Ioc 0 (stopPt t τ ω), Hj s ω ∂(Nγ ω) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hbd := hω.2.2 s ((WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right)
        simp only [Hj, eMin, XcL, Xc, min_eq_left (NNReal.coe_le_coe.mpr (hs.2.trans
          stopPt_le_left)), cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem
          hν_lc hω.1, clampIcc_eq hbd.2.1, clampIcc_eq hbd.2.2]
    rw [← hEq]; exact tendsto_dyadic_jump_sum (isGoodPoissonPath_of_notMem_cleanNull hγ hSetup
      hu_pred hu_mem hν_lc hω.1) (continuous_Xc hu_pred hu_mem x η μ σ (continuous_cleanIto hγ
      hSetup hu_pred hu_mem hν_lc ω) ω) (fun s ↦ by rw [cleanSurplus_eq_of_notMem_cleanNull hγ
      hSetup σ μ η x hu_pred hu_mem hν_lc hω.1 s, cleanContinuousSurplus_apply])
      (isRightContinuous_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc ω) hg_c0 δ t τ
  have hc_bd (m k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) (ω : Ω) : |c m k ω| ≤ Ke * Cg * |σ| := by
    dsimp only [c]; split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (exp_neg_le_exp_abs δ ((dyadicGrid_mono t m
        (Nat.le_of_lt (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m)))
        (hg_bd _ (clampIcc_mem hlo_hi _)).2.1 (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg σ)
    · rw [abs_zero]; positivity
  have hd_bd (m k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) (ω : Ω) :
      |d m k ω| ≤ (1 / 2) * Ke * Cg * σ ^ 2 := by
    dsimp only [d]; split_ifs
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg σ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (exp_neg_le_exp_abs δ ((dyadicGrid_mono t m
          (Nat.le_of_lt (Finset.mem_range.mp hk))).trans_eq (dyadicGrid_last t m))) (by norm_num))
        (hg_bd _ (clampIcc_mem hlo_hi _)).2.2 (abs_nonneg _) (by positivity)) (sq_nonneg σ)
    · rw [abs_zero]; positivity
  have hL_zero (m : ℕ) : Integrable (L m) P ∧ ∫ ω, L m ω ∂P = 0 := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) := integral_mul_itoIntegral_sub_eq_zero hW''
      hSetup.ae_continuous_W huτ_bi (dyadicGrid_mono t m (Nat.le_succ k)) (a := c m k)
      (Measurable.ite (measurableSet_le_stoppingTime hτ _) ((measurable_const.mul (((hg_c1.comp
        (continuous_clampIcc lo hi)).measurable).comp (adapted_cleanSurplus hγ hSetup σ μ η x
        hu_pred hu_mem hν_lc hν_ad _))).mul measurable_const) measurable_const)
      (by positivity) (hc_bd m k hk)
    exact ⟨integrable_finsetSum _ fun k hk ↦ (hterm k hk).1, (integral_finsetSum _ fun k hk ↦
      (hterm k hk).1).trans (Finset.sum_eq_zero fun k hk ↦ (hterm k hk).2)⟩
  have hQ_eq (m : ℕ) : Integrable (Q m) P ∧ Integrable (Qint m) P ∧
      ∫ ω, Q m ω ∂P = ∫ ω, Qint m ω ∂P := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) := integral_mul_itoIntegral_sub_sq_eq hW''
      hSetup.ae_continuous_W huτ_bi (dyadicGrid_mono t m (Nat.le_succ k)) (d := d m k)
      (Measurable.ite (measurableSet_le_stoppingTime hτ _) (((measurable_const.mul
        measurable_const).mul (((hg_c2.comp (continuous_clampIcc lo hi)).measurable).comp
        (adapted_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc hν_ad _))).mul
        measurable_const) measurable_const) (by positivity) (hd_bd m k hk)
    exact ⟨integrable_finsetSum _ fun k hk ↦ (hterm k hk).1, integrable_finsetSum _ fun k hk ↦
      (hterm k hk).2.1, (integral_finsetSum _ fun k hk ↦ (hterm k hk).1).trans
      ((Finset.sum_congr rfl fun k hk ↦ (hterm k hk).2.2).trans (integral_finsetSum _ fun k hk ↦
        (hterm k hk).2.1).symm)⟩
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (abs_nonneg _)))
  rw [zero_add]
  let errMod : ℝ := ε / (2 * (1 + Ke * σ ^ 2 * (t : ℝ)))
  have herrMod_pos : 0 < errMod := div_pos hε (by positivity)
  obtain ⟨η_g, hη_pos, hη_mod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc lo hi) hg_c2.continuousOn)
    errMod herrMod_pos
  obtain ⟨CR, hCR_nn, hcell⟩ := ito_noJump_cell_error hg hCg_nn hg_bd (η_g := η_g / 2)
    (fun y z hy hz hdist ↦ (hη_mod y hy z hz (by
      rw [Real.dist_eq]; exact hdist.trans_lt (half_lt_self hη_pos))).le) herrMod_pos.le δ σ η μ t
  let p (m : ℕ) : ℝ := (2 : ℝ) ^ (m / 8)
  have hp_pos (m : ℕ) : 0 < p m := by dsimp [p]; positivity
  have h2inv : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hp_inv_lim : Tendsto (fun m ↦ (p m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨8 * N, fun m hm ↦ by omega⟩))
  have hp3_lim : Tendsto (fun m ↦ (p m) ^ 3 / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    squeeze_zero (g := fun m : ℕ ↦ ((2 : ℝ) ^ (m / 2))⁻¹) (fun _ ↦ by positivity) (fun m ↦ by
      have hpow : (p m) ^ 3 * (2 : ℝ) ^ (m / 2) ≤ (2 : ℝ) ^ m := by
        dsimp [p]; rw [← pow_mul, mul_comm (m / 8) 3, ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith only [hpow]) (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
          (tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun m hm ↦ by omega⟩)))
  have hp1_lim : Tendsto (fun m ↦ p m / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun m ↦ div_le_div_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ one_le_two) (by norm_num)) (by positivity)) hp3_lim
  let C_inv : ℝ := (4 * |σ| / η_g) ^ 2
  let cN (m : ℕ) := (C_hjb + (1 / 2) * Ke * Cg * σ ^ 2) * Δt m +
    (Ke * Cg * |σ| + (1 / 2) * Ke * Cg * σ ^ 2) * (p m)⁻¹
  let c0 (m : ℕ) := CR * (t : ℝ) ^ 2 / (2 : ℝ) ^ m + CR * ((1 / 2) * (t : ℝ) ^ 2 * (p m / 2 ^ m))
  let c2 (m : ℕ) := Ke * σ ^ 2 * errMod + CR / (2 * p m)
  let c4 (m : ℕ) := Ke * Cg * |σ| * (p m) ^ 3 + (1 / 2) * Ke * Cg * σ ^ 2 * p m +
    Ke * σ ^ 2 * (2 * Cg) * C_inv
  let tail (m : ℕ) := cN m * ((γ : ℝ) * (t : ℝ)) + c0 m + CR / (2 * p m) * (t : ℝ) +
    c4 m * (36 * (t : ℝ) ^ 2 / (2 : ℝ) ^ m)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hcN : Tendsto cN atTop (𝓝 0) := by
      simpa [cN] using (tendsto_const_nhds.mul hΔ_lim).add (tendsto_const_nhds.mul hp_inv_lim)
    have hc0 : Tendsto c0 atTop (𝓝 0) := by
      simpa [c0, div_eq_mul_inv] using ((tendsto_const_nhds (x := CR * (t : ℝ) ^ 2)).mul
        h2inv).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hp1_lim))
    have hc2t : Tendsto (fun m ↦ CR / (2 * p m) * (t : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (tendsto_const_nhds (x := CR * (t : ℝ) * (2 : ℝ)⁻¹)).mul hp_inv_lim
    have hc4t : Tendsto (fun m ↦ c4 m * (36 * (t : ℝ) ^ 2 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have hrew (m : ℕ) : c4 m * (36 * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) =
          (Ke * Cg * |σ| * ((p m) ^ 3 / (2 : ℝ) ^ m) + (1 / 2) * Ke * Cg * σ ^ 2 * (p m / 2 ^ m) +
            Ke * σ ^ 2 * (2 * Cg) * C_inv * ((2 : ℝ) ^ m)⁻¹) * (36 * (t : ℝ) ^ 2) := by
        dsimp [c4]; ring
      simp_rw [hrew]; simpa using (((tendsto_const_nhds.mul hp3_lim).add (tendsto_const_nhds.mul
        hp1_lim)).add (tendsto_const_nhds.mul h2inv)).mul tendsto_const_nhds
    simpa [tail] using (((hcN.mul tendsto_const_nhds).add hc0).add hc2t).add hc4t
  have hmain_bound : ∀ᶠ m in atTop,
      |(∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω) ∂P) - g x -
        (∫ ω, A m ω ∂P) - (∫ ω, J m ω ∂P)| ≤ Ke * σ ^ 2 * errMod * (t : ℝ) + tail m := by
    have hev_η : ∀ᶠ m in atTop, (|η| + |μ|) * Δt m ≤ η_g / 4 :=
      ((by simpa using (tendsto_const_nhds (x := |η| + |μ|)).mul hΔ_lim :
        Tendsto (fun m ↦ (|η| + |μ|) * Δt m) atTop (𝓝 0)).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < η_g / 4))).mono fun _ h ↦ h.le
    filter_upwards [hev_η] with m hm_η
    obtain ⟨hS2_int, hS2_le, hS4_int, hS4_le⟩ :=
      integral_sum_sq_and_pow4_itoIntegral_le hW'' hSetup.ae_continuous_W huτ_bi huτ_bdd t m
    let err (ω : Ω) : ℝ :=
      (φ (stopPt t τ ω) (Xc (stopPt t τ ω) ω) - g x) - A m ω - J m ω - L m ω - (Q m ω - Qint m ω)
    have herr_int : Integrable err P := ((((hterm_int.sub (integrable_const (g x))).sub
      (hA_int m)).sub (hJ_int m)).sub (hL_zero m).1).sub ((hQ_eq m).1.sub (hQ_eq m).2.1)
    have hi1 : Integrable (fun ω ↦ φ (stopPt t τ ω) (Xc (stopPt t τ ω) ω) - g x) P :=
      hterm_int.sub (integrable_const (μ := P) (g x))
    have hi2 : Integrable (fun ω ↦ φ (stopPt t τ ω) (Xc (stopPt t τ ω) ω) - g x - A m ω) P :=
      hi1.sub (hA_int m)
    have hi3 : Integrable (fun ω ↦ φ (stopPt t τ ω) (Xc (stopPt t τ ω) ω) - g x - A m ω -
        J m ω) P := hi2.sub (hJ_int m)
    have hi4 : Integrable (fun ω ↦ φ (stopPt t τ ω) (Xc (stopPt t τ ω) ω) - g x - A m ω -
        J m ω - L m ω) P := hi3.sub (hL_zero m).1
    have hiq : Integrable (fun ω ↦ Q m ω - Qint m ω) P := (hQ_eq m).1.sub (hQ_eq m).2.1
    have herr_eq : (∫ ω, err ω ∂P) = (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) *
        g (Xc (stopPt t τ ω) ω) ∂P) - g x - (∫ ω, A m ω ∂P) - (∫ ω, J m ω ∂P) := by
      simp only [err]
      rw [integral_sub hi4 hiq, integral_sub hi3 (hL_zero m).1, integral_sub hi2 (hJ_int m),
        integral_sub hi1 (hA_int m), integral_sub hterm_int (integrable_const (g x)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, (hL_zero m).2, sub_zero,
        integral_sub (hQ_eq m).1 (hQ_eq m).2.1, (hQ_eq m).2.2, sub_self, sub_zero]
    let bound (ω : Ω) : ℝ := cN m * (Nγ ω).real (Set.Ioc 0 t) + c0 m +
      c2 m * (∑ k ∈ Finset.range (2 ^ m), (ΔM m k ω) ^ 2) +
      c4 m * (∑ k ∈ Finset.range (2 ^ m), (ΔM m k ω) ^ 4)
    have hbound_int : Integrable bound P := ((((hN_lp2.integrable one_le_two).const_mul (cN m)).add
      (integrable_const (c0 m))).add (hS2_int.const_mul (c2 m))).add (hS4_int.const_mul (c4 m))
    have herr_le : ∀ᵐ ω ∂P, |err ω| ≤ bound ω := hgood_ae.mono fun ω hω ↦ by
      have hgood := isGoodPoissonPath_of_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc hω.1
      have htel : φ (stopPt t τ ω) (Xc (stopPt t τ ω) ω) - g x = ∑ k ∈ Finset.range (2 ^ m),
          (φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)) := by
        rw [Finset.sum_range_sub (fun k ↦ φ (stopPt (dyadicGrid t m k) τ ω)
            (Xc (stopPt (dyadicGrid t m k) τ ω) ω)) (2 ^ m), dyadicGrid_last t m,
          show dyadicGrid t m 0 = 0 by simp [dyadicGrid],
          show stopPt 0 τ ω = 0 from le_antisymm stopPt_le_left zero_le]
        simp [φ, Xc, cleanSurplus_zero]
      rw [show err ω = ∑ k ∈ Finset.range (2 ^ m),
          ((φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)) -
            dyadicAk δ σ μ η lo hi g u Xc τ t m k ω -
            (if ¬ noJ m k ω then φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)
              else 0) - c m k ω * ΔM m k ω - (d m k ω * (ΔM m k ω) ^ 2 - d m k ω *
              ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2
                ∂nnvolume)) by simp only [err, htel, A, J, L, Q, Qint, ← Finset.sum_sub_distrib]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcell_pt (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          |(φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)) -
            dyadicAk δ σ μ η lo hi g u Xc τ t m k ω -
            (if ¬ noJ m k ω then φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)
              else 0) - c m k ω * ΔM m k ω - (d m k ω * (ΔM m k ω) ^ 2 - d m k ω *
              ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2
                ∂nnvolume)| ≤ (if ¬ noJ m k ω then (1 : ℝ) else 0) * cN m +
            CR * ((Δt m) ^ 2 + (1 / 2) * p m * (Δt m) ^ 2) +
            c2 m * (ΔM m k ω) ^ 2 + c4 m * (ΔM m k ω) ^ 4 := by
        have h1_cN : 0 ≤ cN m := by dsimp [cN]; positivity
        have h2_c0 : 0 ≤ CR * ((Δt m) ^ 2 + (1 / 2) * p m * (Δt m) ^ 2) := by positivity
        have h3_c2 : 0 ≤ c2 m * (ΔM m k ω) ^ 2 := by dsimp [c2]; positivity
        by_cases hJ : noJ m k ω
        · rw [ite_eq_right (not_not.mpr hJ), ite_eq_right (not_not.mpr hJ), sub_zero, zero_mul,
            zero_add]
          refine (dyadic_noJump_cell hγ hSetup δ σ μ η x hu_pred hu_mem hν_lc t hCg_nn hCR_nn
            herrMod_pos.le (hp_pos m) hη_pos hm_η hk (fun _ _ ↦ rfl) hω.1 hω.2.1
            (fun s hs ↦ (hω.2.2 s hs).1) hcell (c2 := c2 m) (c4 := c4 m) rfl (by
              rw [← mul_assoc]; dsimp only [Ke, C_inv, c4]
              linarith only [show 0 ≤ Real.exp (|δ| * (t : ℝ)) * Cg * |σ| * (p m) ^ 3 +
                (1 / 2) * Real.exp (|δ| * (t : ℝ)) * Cg * σ ^ 2 * p m by positivity]) hJ).trans
            (by linarith only [h1_cN])
        · rw [ite_eq_left hJ, ite_eq_left hJ, one_mul, show (φ (b m k ω) (Xc (b m k ω) ω) -
              φ (a m k ω) (Xc (a m k ω) ω)) - dyadicAk δ σ μ η lo hi g u Xc τ t m k ω -
              (φ (b m k ω) (Xc (b m k ω) ω) - φ (a m k ω) (Xc (a m k ω) ω)) - c m k ω * ΔM m k ω -
              (d m k ω * (ΔM m k ω) ^ 2 - d m k ω * ∫ s in Set.Ioc (dyadicGrid t m k)
                (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2 ∂nnvolume) =
              ((-dyadicAk δ σ μ η lo hi g u Xc τ t m k ω) + d m k ω * ∫ s in Set.Ioc
                (dyadicGrid t m k) (dyadicGrid t m (k + 1)), (uτ s ω) ^ 2 ∂nnvolume) +
              ((-c m k ω * ΔM m k ω) + (-d m k ω * (ΔM m k ω) ^ 2)) by ring]
          have hA_j : |-dyadicAk δ σ μ η lo hi g u Xc τ t m k ω| ≤ C_hjb * Δt m := by
            rw [abs_neg]; exact (hAk_bd m k hk ω).trans (mul_le_mul_of_nonneg_left
              (stopPt_sub_le_dyadicGrid t m k ω) (by positivity))
          have hQint_j : |d m k ω * ∫ s in Set.Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1)),
              (uτ s ω) ^ 2 ∂nnvolume| ≤ (1 / 2) * Ke * Cg * σ ^ 2 * Δt m := by
            have := isFiniteMeasure_nnvolume_Ioc (dyadicGrid t m k) (dyadicGrid t m (k + 1))
            have hle := integral_mono (integrableOn_sq_of_bdd huτ_pred huτ_bdd ω (dyadicGrid t m k)
              (dyadicGrid t m (k + 1))) (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
              fun s ↦ (sq_abs (uτ s ω)).symm ▸ pow_le_one₀ (abs_nonneg _) (huτ_bdd s ω)
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub (dyadicGrid_mono t m (Nat.le_succ k)),
              dyadicGrid_step t m k] at hle
            rw [abs_mul, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
            exact mul_le_mul (hd_bd m k hk ω) hle (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
              sq_nonneg _) (by positivity)
          refine (jump_cell_bound (Real.exp_pos _).le hCg_nn (hp_pos m)
            (sq_nonneg (4 * |σ| / η_g)) hA_j hQint_j (hc_bd m k hk ω) (hd_bd m k hk ω)
            (cN := cN m) (c4 := c4 m) rfl rfl).trans ?_; linarith only [h2_c0, h3_c2]
      refine (Finset.sum_le_sum hcell_pt).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hconst_eq : ((2 ^ m : ℕ) : ℝ) * (CR * ((Δt m) ^ 2 + (1 / 2) * p m * (Δt m) ^ 2)) =
          c0 m := by dsimp [c0, Δt]; push_cast; field_simp
      rw [mul_assoc ((2 ^ m : ℕ) : ℝ), hconst_eq]
      have hj_le : (∑ k ∈ Finset.range (2 ^ m), if ¬ noJ m k ω then (1 : ℝ) else 0) ≤
          (Nγ ω).real (Set.Ioc 0 t) := by
        dsimp only [noJ]; simp only [← ne_eq]
        convert sum_jump_indicators_le_real hgood t m using 2; rfl
      dsimp only [bound]; rw [mul_comm _ (cN m)]
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hj_le
        (by dsimp [cN]; positivity)) le_rfl) le_rfl) le_rfl
    rw [← herr_eq]; refine ((abs_integral_le_integral_abs).trans
      (integral_mono_ae herr_int.abs hbound_int herr_le)).trans ?_
    have hi1 : Integrable (fun ω ↦ cN m * (Nγ ω).real (Set.Ioc 0 t)) P :=
      (hN_lp2.integrable one_le_two).const_mul (cN m)
    have hi2 : Integrable (fun _ : Ω ↦ c0 m) P := integrable_const (μ := P) (c0 m)
    have hi3 : Integrable (fun ω ↦ c2 m * ∑ k ∈ Finset.range (2 ^ m), (ΔM m k ω) ^ 2) P :=
      hS2_int.const_mul (c2 m)
    have hi4 : Integrable (fun ω ↦ c4 m * ∑ k ∈ Finset.range (2 ^ m), (ΔM m k ω) ^ 4) P :=
      hS4_int.const_mul (c4 m)
    have hi12 : Integrable (fun ω ↦ cN m * (Nγ ω).real (Set.Ioc 0 t) + c0 m) P := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ cN m * (Nγ ω).real (Set.Ioc 0 t) + c0 m +
        c2 m * ∑ k ∈ Finset.range (2 ^ m), (ΔM m k ω) ^ 2) P := hi12.add hi3
    dsimp only [bound]
    rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hN_exp]
    have h1 := mul_le_mul_of_nonneg_left hS2_le (show 0 ≤ c2 m by dsimp [c2]; positivity)
    have h2 := mul_le_mul_of_nonneg_left hS4_le (show 0 ≤ c4 m by dsimp [c4]; positivity)
    dsimp only [M, ΔM, dyadicGrid, c2, tail] at h1 h2 ⊢; linarith only [h1, h2]
  have hlim_lhs : Tendsto (fun m ↦ |(∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) *
      g (Xc (stopPt t τ ω) ω) ∂P) - g x - (∫ ω, A m ω ∂P) - (∫ ω, J m ω ∂P)|) atTop
      (𝓝 |(∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω) ∂P) - g x -
        ((∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Hhjb s ω ∂nnvolume ∂P) +
          (γ : ℝ) * (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Hj s ω ∂nnvolume ∂P))|) := by
    simp_rw [sub_sub (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω) ∂P - g x)]
    exact (tendsto_const_nhds.sub (hA_lim.add hJ_lim)).abs
  have hlim_rhs : Tendsto (fun m ↦ Ke * σ ^ 2 * errMod * (t : ℝ) + tail m) atTop
      (𝓝 (Ke * σ ^ 2 * errMod * (t : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail_lim
  refine (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hmain_bound).trans ?_
  have h1 : Ke * σ ^ 2 * (t : ℝ) ≤ 2 * (1 + Ke * σ ^ 2 * (t : ℝ)) := by
    linarith only [show 0 ≤ Ke * σ ^ 2 * (t : ℝ) by positivity]
  calc Ke * σ ^ 2 * errMod * (t : ℝ)
      = ε * ((Ke * σ ^ 2 * (t : ℝ)) / (2 * (1 + Ke * σ ^ 2 * (t : ℝ)))) := by dsimp [errMod]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr h1) hε.le
    _ = ε := mul_one ε

/-- Discounted stopped jump-diffusion It\^o identity for `v(\cdot + \varepsilon)` with
`\varepsilon > 0` on `[0, b]`, adding the discounted dividend payout term on both sides
(`\eqref{ver5}`). -/
theorem discounted_ito_expectation_stopped_eps {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (δ σ μ η x : ℝ) {u ν X : ℝ≥0 → Ω → ℝ}
    (hCS : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X)
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_ad : Adapted ℋ ν) (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    (hν_nn : ∀ t ω, 0 ≤ ν t ω)
    (hν_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ ruinTime X ω → ν t ω ≤ surplusLeftLimit Nγ X ν t ω)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    let τ := hittingAfter Xc (Set.Icc a b)ᶜ 0
    Integrable (fun ω ↦ Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω + ε)) P ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω),
        Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω)) P ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε) +
          (γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε) -
            v (surplusLeftLimit Nγ Xc ν s ω + ε))) ∂nnvolume) P ∧
      (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω + ε) ∂P) +
        (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) -
        v (x + ε) =
        ∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
          (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε) +
            (γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε) -
              v (surplusLeftLimit Nγ Xc ν s ω + ε))) ∂nnvolume ∂P := by
  classical
  intro Xc τ
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ℋ'' := (ℋ.ambientNullAugmentation P).rightCont
  have hτ : IsStoppingTime ℋ'' τ :=
    isStoppingTime_hittingAfter_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc hν_ad a b
  have hvε_c2 : ContDiffOn ℝ 2 (fun y : ℝ ↦ v (y + ε)) (Set.Ioi (-ε)) :=
    hv_c2.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy ↦ by
      simp only [Set.mem_Ioi] at hy ⊢; linarith only [hy]
  obtain ⟨W, g, hW_open, hKbW, _, hg_c2, hg_eq⟩ :=
    exists_contDiff_two_eq_on_open_nhds_of_isCompact isOpen_Ioi isCompact_Icc
      (fun y (hy : y ∈ Set.Icc 0 b) ↦ by simp only [Set.mem_Ioi]; linarith only [hy.1, hε]) hvε_c2
  have hg_d1 {y : ℝ} (hy : y ∈ Set.Icc 0 b) : deriv g y = deriv v (y + ε) := by
    have hfeq : g =ᶠ[𝓝 y] fun z ↦ v (z + ε) :=
      Filter.eventually_of_mem (hW_open.mem_nhds (hKbW hy)) fun z hz ↦ hg_eq z hz
    rw [hfeq.deriv_eq, deriv_comp_add_const]
  have hg_d2 {y : ℝ} (hy : y ∈ Set.Icc 0 b) : deriv (deriv g) y = deriv (deriv v) (y + ε) := by
    have hev : deriv g =ᶠ[𝓝 y] fun z ↦ deriv v (z + ε) :=
      Filter.eventually_of_mem (hW_open.mem_nhds (hKbW hy)) fun z hz ↦ by
        have hfeq : g =ᶠ[𝓝 z] fun w ↦ v (w + ε) :=
          Filter.eventually_of_mem (hW_open.mem_nhds hz) fun w hw ↦ hg_eq w hw
        rw [hfeq.deriv_eq, deriv_comp_add_const]
    rw [hev.deriv_eq, deriv_comp_add_const]
  have hbounds : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → Xc s ω ∈ Set.Icc 0 b ∧
      surplusLeftLimit Nγ Xc ν s ω ∈ Set.Icc 0 b ∧
      surplusLeftLimit Nγ Xc ν s ω - ν s ω ∈ Set.Icc 0 b := by
    filter_upwards [cleanSurplus_bounds_up_to_exit hγ hSetup σ μ η x hu_pred hu_mem hν_lc hCS
      hν_nn hν_le ha hax hxb, cleanSurplus_ae_eq hγ hSetup σ μ η x hu_pred hu_mem hν_lc hCS,
      hν_le] with ω hbd hX_eq hν_le_ω s hs
    have hs_ruin : (s : WithTop ℝ≥0) ≤ ruinTime X ω :=
      (show ruinTime Xc ω = ruinTime X ω by simp only [Xc, ruinTime_def, hX_eq]) ▸ hs.trans
        (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hu_pred hu_mem hν_lc ha ω)
    have hν_bd : ν s ω ≤ surplusLeftLimit Nγ Xc ν s ω := by
      simpa [Xc, surplusLeftLimit_def, hX_eq s] using hν_le_ω s hs_ruin
    exact ⟨(hbd s hs).1, ⟨ha.trans (hbd s hs).2.1, (hbd s hs).2.2⟩,
      ⟨sub_nonneg.mpr hν_bd, (sub_le_self _ (hν_nn s ω)).trans (hbd s hs).2.2⟩⟩
  obtain ⟨hg_term, hg_rhs, hg_id⟩ := discounted_ito_expectation_stopped_contDiff hγ hSetup δ σ μ η x
    hu_pred hu_mem hν_ad hν_lc hτ ⟨ha.trans hax, hxb⟩ hbounds hg_c2 t
  let XcL := cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc
  let Hdiv (s : ℝ≥0) (ω : Ω) : ℝ :=
    Real.exp (-δ * (min s t : ℝ)) * min (max 0 (min b (XcL s ω))) (max 0 (ν s ω))
  have hHdiv_ad : Adapted ℋ'' Hdiv := fun s ↦ measurable_const.mul ((measurable_const.max
    (measurable_const.min (adapted_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_ad hν_lc
      s))).min (measurable_const.max ((hν_ad s).mono (filtration_le_rightCont_null ℋ P s) le_rfl)))
  have hHdiv_lc (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun r ↦ Hdiv r ω) (Set.Iio s) s :=
    (Real.continuous_exp.comp (continuous_const.mul (NNReal.continuous_coe.comp
      (continuous_id.min continuous_const)))).continuousWithinAt.mul ((continuousWithinAt_const.max
        (continuousWithinAt_const.min (leftContinuous_cleanSurplusLeft hγ hSetup σ μ η x hu_pred
          hu_mem hν_lc ω s))).min (continuousWithinAt_const.max (hν_lc ω s)))
  have hHdiv_pred := StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
    (fun s ↦ (hHdiv_ad s).stronglyMeasurable) hHdiv_lc
  have hHdiv_bd : ∃ C : ℝ, ∀ s ω, |Hdiv s ω| ≤ C := ⟨Real.exp (|δ| * (t : ℝ)) * max 0 b,
    fun s ω ↦ by
      have hnn : 0 ≤ min (max 0 (min b (XcL s ω))) (max 0 (ν s ω)) :=
        le_min (le_max_left _ _) (le_max_left _ _)
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnn]
      exact mul_le_mul (exp_neg_le_exp_abs δ (min_le_right s t)) ((min_le_left _ _).trans
        (max_le (le_max_left _ _) ((min_le_left _ _).trans (le_max_right _ _)))) hnn
        (Real.exp_pos _).le⟩
  obtain ⟨hdiv_N, hdiv_L, hdiv_comp⟩ :=
    poisson_compensator_stopped_eq hγ hSetup hτ hHdiv_ad (.of_forall hHdiv_lc) hHdiv_bd t
  have hdiv_eq_ae : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 (stopPt t τ ω),
      Hdiv s ω = Real.exp (-δ * (s : ℝ)) * ν s ω := by
    filter_upwards [ae_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc, hbounds] with ω hω hbd s hs
    have hbd_s := hbd s ((WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right)
    dsimp only [Xc] at hbd_s
    have hν_le_s : ν s ω ≤ surplusLeftLimit Nγ
        (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν s ω := by
      linarith only [hbd_s.2.2.1]
    simp only [Hdiv, XcL, min_eq_left (NNReal.coe_le_coe.mpr (hs.2.trans stopPt_le_left)),
      cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem hν_lc hω,
      min_eq_right hbd_s.2.1.2, max_eq_right hbd_s.2.1.1, max_eq_right (hν_nn s ω),
      min_eq_right hν_le_s]
  have hterm_ae : (fun ω ↦ Real.exp (-δ * (stopPt t τ ω : ℝ)) * g (Xc (stopPt t τ ω) ω)) =ᵐ[P]
      fun ω ↦ Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω + ε) :=
    hbounds.mono fun ω hbd ↦ by dsimp only; rw [hg_eq _ (hKbW (hbd _ coe_stopPt_le_right).1)]
  have hdiv_N_ae : (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), Hdiv s ω ∂(Nγ ω)) =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) :=
    hdiv_eq_ae.mono fun _ h ↦ setIntegral_congr_fun measurableSet_Ioc h
  obtain ⟨Cg, _, hg_bd, hhjb_abs⟩ := contDiff_two_hjb_bounds hg_c2 δ σ μ η 0 b t
  have hg_d1c : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg_c2).2.2
  have hXcL_pred := isStronglyPredictable_cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem
    hν_ad hν_lc
  have hν_pred := StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
    (fun s ↦ (hν_ad s).stronglyMeasurable) hν_lc
  have hrhs_ae : (fun ω ↦ (∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η g (u s ω) (surplusLeftLimit Nγ Xc ν s ω) + (γ : ℝ) *
          (g (surplusLeftLimit Nγ Xc ν s ω - ν s ω) - g (surplusLeftLimit Nγ Xc ν s ω)))
        ∂nnvolume) + (γ : ℝ) * (∫ s in Set.Ioc 0 (stopPt t τ ω), Hdiv s ω ∂nnvolume)) =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε) + (γ : ℝ) *
          (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε) -
            v (surplusLeftLimit Nγ Xc ν s ω + ε))) ∂nnvolume := by
    filter_upwards [ae_notMem_cleanNull hγ hSetup hu_pred hu_mem hν_lc, hbounds, hdiv_eq_ae]
      with ω hω hbd hdiv_s
    have := isFiniteMeasure_nnvolume_Ioc 0 (stopPt t τ ω)
    have hXcL_eq (s : ℝ≥0) : surplusLeftLimit Nγ Xc ν s ω = XcL s ω :=
      (cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem hν_lc hω).symm
    have hu_m := measurable_eval_of_pred hu_pred ω; have hν_m := measurable_eval_of_pred hν_pred ω
    have hXL_m : Measurable fun s : ℝ≥0 ↦ surplusLeftLimit Nγ Xc ν s ω := by
      simp_rw [hXcL_eq]; exact measurable_eval_of_pred hXcL_pred ω
    have h1_int : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η g (u s ω) (surplusLeftLimit Nγ Xc ν s ω) + (γ : ℝ) *
          (g (surplusLeftLimit Nγ Xc ν s ω - ν s ω) - g (surplusLeftLimit Nγ Xc ν s ω))))
        (Set.Ioc 0 (stopPt t τ ω)) nnvolume := by
      refine Integrable.of_bound ?_ (Real.exp (|δ| * (t : ℝ)) * ((1 / 2) * σ ^ 2 * Cg +
          (|η| + |μ|) * Cg + |δ| * Cg) + Real.exp (|δ| * (t : ℝ)) * ((γ : ℝ) * (2 * Cg))) ?_
      · simp only [hjbOperator_def]
        exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
          NNReal.continuous_coe.measurable)).mul (((((measurable_const.mul ((measurable_const.mul
          hu_m).pow_const 2)).mul ((hg_d1c.continuous_deriv le_rfl).measurable.comp hXL_m)).add
          ((measurable_const.sub ((measurable_const.sub hu_m).mul measurable_const)).mul
          (hg_d1c.continuous.measurable.comp hXL_m))).sub (measurable_const.mul
          (hg_c2.continuous.measurable.comp hXL_m))).add (measurable_const.mul
          ((hg_c2.continuous.measurable.comp (hXL_m.sub hν_m)).sub
          (hg_c2.continuous.measurable.comp hXL_m))))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hb := hbd s ((WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right)
        rw [Real.norm_eq_abs, mul_add]; refine (abs_add_le _ _).trans (add_le_add (hhjb_abs
          (hs.2.trans stopPt_le_left) (hu_mem s ω) hb.2.1) ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg γ.coe_nonneg]
        exact mul_le_mul (exp_neg_le_exp_abs δ (hs.2.trans stopPt_le_left))
          (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
            linarith only [(hg_bd _ hb.2.2).1, (hg_bd _ hb.2.1).1])) γ.coe_nonneg)
          (by positivity) (Real.exp_pos _).le
    obtain ⟨Cdiv, hCdiv⟩ := hHdiv_bd
    have h2_int := (integrableOn_of_bdd_nnvolume (measurable_eval_of_pred hHdiv_pred ω)
      (fun s ↦ hCdiv s ω) 0 (stopPt t τ ω)).const_mul (γ : ℝ)
    rw [← integral_const_mul, ← integral_add h1_int h2_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hb := hbd s ((WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right)
    rw [hdiv_s s hs]; simp only [hjbOperator_def, hg_eq _ (hKbW hb.2.1), hg_eq _ (hKbW hb.2.2),
      hg_d1 hb.2.1, hg_d2 hb.2.1]; ring
  refine ⟨hg_term.congr hterm_ae, hdiv_N.congr hdiv_N_ae,
    (hg_rhs.add (hdiv_L.const_mul (γ : ℝ))).congr hrhs_ae, ?_⟩
  rw [← integral_congr_ae hterm_ae, ← integral_congr_ae hdiv_N_ae, ← integral_congr_ae hrhs_ae,
    integral_add hg_rhs (hdiv_L.const_mul (γ : ℝ)), integral_const_mul, ← hdiv_comp,
    ← hg_eq x (hKbW ⟨ha.trans hax, hxb⟩)]
  linarith only [hg_id]

end StoppedIto

/-! ### 2. Remark 1: Debt-Liability Reparametrization -/

section DebtReparam

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Remark 1 (operator form)**: setting `\eta = \mu - \hat{\delta}` rewrites the infinitesimal
generator `\mathcal{L}^u v(x)` in the debt-liability form with drift `u \mu - \hat{\delta}`. -/
theorem hjbOperator_debt_reparam (δ σ μ δHat : ℝ) (v : ℝ → ℝ) (u x : ℝ) :
    hjbOperator δ σ μ (μ - δHat) v u x =
      (1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (u * μ - δHat) * deriv v x - δ * v x := by
  rw [hjbOperator_def]; ring

/-- **Remark 1 (HJB form)**: `isHjbSolution` under `\eta = \mu - \hat{\delta}` is equivalent to
the debt-liability variational equation (`0 < \hat{\delta} < \mu` corresponds to the non-cheap
regime `0 < \eta < \mu`). -/
theorem isHjbSolution_debt_reparam (δ σ μ δHat γ : ℝ) (v : ℝ → ℝ) :
    isHjbSolution δ σ μ (μ - δHat) γ v ↔
      v 0 = 0 ∧ ∀ x > 0,
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ Set.Icc (0 : ℝ) x,
          (1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (u * μ - δHat) * deriv v x - δ * v x +
            γ * (ξ + v (x - ξ) - v x) ≤ 0) ∧
        (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ ξ ∈ Set.Icc (0 : ℝ) x,
          (1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (u * μ - δHat) * deriv v x - δ * v x +
            γ * (ξ + v (x - ξ) - v x) = 0) := by
  simp only [isHjbSolution_def, hjbOperator_debt_reparam]

/-- **Remark 1 (controlled surplus SDE)**: under `\eta = \mu - \hat{\delta}`, the drift
integrand `\eta - (1 - u_s) \mu` equals `u_s \mu - \hat{\delta}`. -/
theorem isControlledSurplus_debt_reparam {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {P : Measure Ω} (σ μ δHat x : ℝ) (u ν X : ℝ≥0 → Ω → ℝ) :
    IsControlledSurplus ℋ W Nγ P σ μ (μ - δHat) x u ν X ↔
      ∃ (hW : IsFilteredPreBrownianReal ℋ W P), Adapted ℋ X ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          X t ω = x + (∫ s in Set.Ioc 0 t, (u s ω * μ - δHat) ∂nnvolume) +
            σ * hW.localItoIntegral u t ω - dividendProcess Nγ ν t ω := by
  have hdrift (ω : Ω) : (fun s ↦ (μ - δHat) - (1 - u s ω) * μ) = fun s ↦ u s ω * μ - δHat := by
    ext s; ring
  constructor <;> rintro ⟨hW, had, hae⟩ <;>
    exact ⟨hW, had, hae.mono fun ω hω t ↦ by simpa only [hdrift ω] using hω t⟩

/-- **Remark 1 (admissible strategies)**: an admissible strategy for `\eta = \mu - \hat{\delta}`
is equivalently an admissible strategy for the debt-liability drift `u_s \mu - \hat{\delta}`. -/
theorem isAdmissibleStrategy_debt_reparam {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {P : Measure Ω} (σ μ δHat x : ℝ) (u ν X : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleStrategy ℋ W Nγ P σ μ (μ - δHat) x u ν X ↔
      IsStronglyPredictable ℋ u ∧ (∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1) ∧ Adapted ℋ ν ∧
        (∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) ∧ (∀ t ω, 0 ≤ ν t ω) ∧
        (∃ (hW : IsFilteredPreBrownianReal ℋ W P), Adapted ℋ X ∧
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
            X t ω = x + (∫ s in Set.Ioc 0 t, (u s ω * μ - δHat) ∂nnvolume) +
              σ * hW.localItoIntegral u t ω - dividendProcess Nγ ν t ω) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          (t : WithTop ℝ≥0) ≤ ruinTime X ω → ν t ω ≤ surplusLeftLimit Nγ X ν t ω) := by
  rw [isAdmissibleStrategy_iff, isControlledSurplus_debt_reparam]

end DebtReparam

end Papers.arxiv_2312_17131

end
