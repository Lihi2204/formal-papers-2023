module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.BarrierSDE
public import Papers.arxiv_2312_17131.Verification.BrownianPoissonModel
public import Papers.arxiv_2312_17131.Verification.VerificationTheorem

import Papers.arxiv_2312_17131.Verification.BarrierSDEHelpers
import Papers.arxiv_2312_17131.Verification.PoissonCompensator
import Papers.arxiv_2312_17131.Verification.VerificationItoHelpers
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Stopping

/-!
# Verification Theorem (Theorem 2.3 / `\eqref{ver0}`)

This module completes the proof of Theorem 2.3 (`\eqref{ver0}`) of Kelbert, Moreno-Franco, and
Pogorelov (`arXiv:2312.17131v1`), under standard Lean axioms, building on the stopped jump-diffusion
Itô identity in `VerificationTheorem.lean` and the strong existence of the periodic-classical
barrier strategy in `BarrierSDE.lean`.

## Main declarations

* `ver5_ineq`: supermartingale inequality (`\eqref{ver5}`) for any admissible strategy.
* `expectedNpv_le_of_isHjbSolution`, `valueFunction_le_of_isHjbSolution`: upper bound
  `V^\pi(x) \le v(x)` for every admissible strategy `\pi` and `V(x) \le v(x)` (`\eqref{ver6}`).
* `ver5_barrier_eq`: stopped martingale equality for the periodic-classical barrier strategy.
* `expectedNpv_barrier_eq_of_isHjbSolution`: exact equality `V^{b_\gamma}(x) = v(x)`.
* `ver0`, `ver0_ambientNullAugmentation`, `ver0_on_canonicalSetup`: Theorem 2.3 (`\eqref{ver0}`).

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Theorem 2.3 (`\label{ver0}`,
  lines 322--375).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_17131

open MeasureTheory ProbabilityTheory Filter Topology NNReal TauCeti TauCeti.Probability
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### 1. Supermartingale Inequality (`\eqref{ver5}`) and Upper Bound (`\eqref{ver6}`) -/

section UpperBound

/-- **Verification inequality (`\eqref{ver5}`)**: for any admissible strategy and any HJB solution
`v`, the `\varepsilon`-shifted stopped discounted expectation satisfies
`\mathbb{E}[e^{-\delta(t \wedge \tau)} v(X_{t \wedge \tau} + \varepsilon)] +
\mathbb{E}[\int_{(0, t \wedge \tau]} e^{-\delta s} \nu_s \, dN^\gamma_s] \le v(x + \varepsilon)`. -/
theorem ver5_ineq {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0}
    {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {δ σ μ η x : ℝ} {u ν X : ℝ≥0 → Ω → ℝ}
    (hAdm : IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν
    let τ := hittingAfter Xc (Set.Icc a b)ᶜ 0
    (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω + ε) ∂P) +
      (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) ≤
      v (x + ε) := by
  intro Xc τ
  obtain ⟨_, _, _, hid⟩ := discounted_ito_expectation_stopped_eps hγ hSetup δ σ μ η x
    hAdm.controlledSurplus hAdm.stronglyPredictable_u hAdm.u_mem_Icc hAdm.adapted_ν
    hAdm.leftContinuous_ν hAdm.nonneg_ν hAdm.ae_ν_le_surplusLeftLimit ha hax hxb hv_c2 hε t
  have hnonpos : ∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) *
      (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε) +
        (γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε) -
          v (surplusLeftLimit Nγ Xc ν s ω + ε))) ∂TauCeti.nnvolume ∂P ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [cleanSurplus_bounds_up_to_exit hγ hSetup σ μ η x hAdm.stronglyPredictable_u
      hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.controlledSurplus hAdm.nonneg_ν
      hAdm.ae_ν_le_surplusLeftLimit ha hax hxb,
      cleanSurplus_ae_eq hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
        hAdm.leftContinuous_ν hAdm.controlledSurplus,
      hAdm.ae_ν_le_surplusLeftLimit] with ω hbd hX_eq hν_le
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hs_le : (s : WithTop ℝ≥0) ≤ τ ω :=
      (WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right
    have hy_mem := (hbd s hs_le).2
    have hy_pos : 0 < surplusLeftLimit Nγ Xc ν s ω + ε := by linarith [hy_mem.1, ha, hε]
    have hs_ruin : (s : WithTop ℝ≥0) ≤ ruinTime X ω :=
      (show ruinTime Xc ω = ruinTime X ω by simp only [Xc, ruinTime_def, hX_eq]) ▸ hs_le.trans
        (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hAdm.stronglyPredictable_u
          hAdm.u_mem_Icc hAdm.leftContinuous_ν ha ω)
    have hν_bd : ν s ω ≤ surplusLeftLimit Nγ Xc ν s ω := by
      simpa [Xc, surplusLeftLimit_def, hX_eq s] using hν_le s hs_ruin
    have hξ_mem : ν s ω ∈ Set.Icc (0 : ℝ) (surplusLeftLimit Nγ Xc ν s ω + ε) :=
      ⟨hAdm.nonneg_ν s ω, by linarith⟩
    have hhjb := ((isHjbSolution_def δ σ μ η (γ : ℝ) v).mp hv_hjb).2
      (surplusLeftLimit Nγ Xc ν s ω + ε) hy_pos |>.1 (u s ω) (hAdm.u_mem_Icc s ω) (ν s ω) hξ_mem
    have hsub : surplusLeftLimit Nγ Xc ν s ω + ε - ν s ω =
        surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε := by ring
    rw [hsub] at hhjb
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hhjb
  linarith

private lemma hittingAfter_Icc_zero_mono {Xc : ℝ≥0 → Ω → ℝ} {b₁ b₂ : ℝ} (h12 : b₁ ≤ b₂) (ω : Ω) :
    hittingAfter Xc (Set.Icc 0 b₁)ᶜ 0 ω ≤ hittingAfter Xc (Set.Icc 0 b₂)ᶜ 0 ω :=
  hittingAfter_anti Xc 0 (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc_right h12)) ω

private lemma mem_Ioc_stopPt_eventually_of_le_ruinTime {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {σ μ η x : ℝ} (hx : 0 ≤ x)
    {u ν X : ℝ≥0 → Ω → ℝ} (hAdm : IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ ruinTime X ω →
      ∃ m : ℕ, s ∈ Set.Ioc 0 (stopPt (m : ℝ≥0)
        (hittingAfter Xc (Set.Icc 0 (max x (m : ℝ)))ᶜ 0) ω) := by
  intro Xc
  filter_upwards [ae_notMem_cleanNull hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν,
    cleanSurplus_ae_eq hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν hAdm.controlledSurplus,
    cleanSurplus_le_cleanContinuousSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u
      hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.nonneg_ν] with ω hω hX_eq hle_cont s hs_pos hs_ruin
  have hcont : Continuous (fun r : ℝ≥0 ↦
      cleanContinuousSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
        hAdm.leftContinuous_ν r ω) := by
    have hIto := continuous_cleanIto hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν ω
    have hcXc := continuous_Xc hAdm.stronglyPredictable_u hAdm.u_mem_Icc x η μ σ hIto ω
    exact hcXc.congr fun r ↦ by
      rw [cleanContinuousSurplus_apply]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).bddAbove_image hcont.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt (max (s : ℝ) M)
  have hsm : s ≤ (m : ℝ≥0) := by
    exact_mod_cast (le_max_left (s : ℝ) M).trans hm.le
  have hruin_eq : ruinTime Xc ω = ruinTime X ω := by simp only [Xc, ruinTime_def, hX_eq]
  have hs_le_τ : (s : WithTop ℝ≥0) ≤ hittingAfter Xc (Set.Icc 0 (max x (m : ℝ)))ᶜ 0 ω := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, ⟨_, hrs⟩, hr_out⟩ := hittingAfter_lt_iff.mp hlt
    have hr_le : Xc r ω ≤ max x (m : ℝ) := by
      have h1 : Xc r ω ≤ M := (hle_cont r).trans (hM ⟨r, ⟨bot_le, hrs.le⟩, rfl⟩)
      exact h1.trans (((le_max_right (s : ℝ) M).trans hm.le).trans (le_max_right x _))
    have hr_nn : 0 ≤ Xc r ω := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with h0 | hr_pos
      · dsimp only [Xc]; rwa [← h0, cleanSurplus_zero hγ hSetup σ μ η x hAdm.stronglyPredictable_u
          hAdm.u_mem_Icc hAdm.leftContinuous_ν ω]
      · exact nonneg_of_lt_ruinTime hr_pos
          (hruin_eq ▸ (WithTop.coe_lt_coe.mpr hrs).trans_le hs_ruin)
    exact hr_out ⟨hr_nn, hr_le⟩
  refine ⟨m, hs_pos, ?_⟩
  rw [← WithTop.coe_le_coe, coe_stopPt]
  exact le_min (WithTop.coe_le_coe.mpr hsm) hs_le_τ

private lemma expectedNpv_le_aux {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {δ σ μ η x : ℝ} (hx : 0 ≤ x)
    {u ν X : ℝ≥0 → Ω → ℝ} (hAdm : IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0) :
    Integrable (fun ω ↦ ∫ t in {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ ruinTime X ω},
        Real.exp (-δ * (t : ℝ)) * ν t ω ∂(Nγ ω)) P ∧
      expectedNpv δ Nγ ν X P ≤ v x ∧
      ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ≥0 ↦ Real.exp (-δ * (t : ℝ)) * ν t ω)
        {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ ruinTime X ω} (Nγ ω) := by
  have hv_nn : ∀ y ≥ 0, 0 ≤ v y :=
    (nonneg_and_linear_growth_of_concave ((isHjbSolution_def _ _ _ _ _ _).mp hv_hjb).1
      hv_c2 hv_cont hv_mono hv_conc2).1
  let Xc := cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
    hAdm.leftContinuous_ν
  let S (ω : Ω) : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ ruinTime X ω}
  let g (ω : Ω) (t : ℝ≥0) : ℝ := Real.exp (-δ * (t : ℝ)) * ν t ω
  let F (ω : Ω) : ℝ := ∫ t in S ω, g ω t ∂(Nγ ω)
  let G (ω : Ω) : ℝ≥0∞ := ∫⁻ t in S ω, ENNReal.ofReal (g ω t) ∂(Nγ ω)
  let τ (m : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter Xc (Set.Icc 0 (max x (m : ℝ)))ᶜ 0
  let Fm (m : ℕ) (ω : Ω) : ℝ := ∫ t in Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω), g ω t ∂(Nγ ω)
  have hFm_int (m : ℕ) : Integrable (Fm m) P :=
    (discounted_ito_expectation_stopped_eps hγ hSetup δ σ μ η x hAdm.controlledSurplus
      hAdm.stronglyPredictable_u hAdm.u_mem_Icc hAdm.adapted_ν hAdm.leftContinuous_ν hAdm.nonneg_ν
      hAdm.ae_ν_le_surplusLeftLimit le_rfl hx (le_max_left x (m : ℝ)) hv_c2 zero_lt_one
      (m : ℝ≥0)).2.1
  have hFm_nn (m : ℕ) (ω : Ω) : 0 ≤ Fm m ω :=
    integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hAdm.nonneg_ν t ω)
  have hstop_mono : ∀ ω, Monotone fun m : ℕ ↦ stopPt (m : ℝ≥0) (τ m) ω := by
    intro ω m₁ m₂ h12
    rw [← WithTop.coe_le_coe, coe_stopPt, coe_stopPt]
    exact min_le_min (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr h12))
      (hittingAfter_Icc_zero_mono (max_le_max_left x (Nat.cast_le.mpr h12)) ω)
  have hν_meas (ω : Ω) : Measurable (fun t : ℝ≥0 ↦ ν t ω) :=
    ((StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun s ↦ (hAdm.adapted_ν s).stronglyMeasurable) hAdm.leftContinuous_ν).mono
      ℋ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
  have hg_meas (ω : Ω) : Measurable (g ω) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul NNReal.continuous_coe.measurable)).mul (hν_meas ω)
  have hFm_lint_ae : ∀ᵐ ω ∂P, ∀ m : ℕ,
      ENNReal.ofReal (Fm m ω) =
        ∫⁻ t in Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω), ENNReal.ofReal (g ω t) ∂(Nγ ω) := by
    filter_upwards [ae_notMem_cleanNull hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν] with ω hω m
    have hgood := isGoodPoissonPath_of_notMem_cleanNull hγ hSetup hAdm.stronglyPredictable_u
      hAdm.u_mem_Icc hAdm.leftContinuous_ν hω
    have hint_Ioc : IntegrableOn (g ω) (Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω)) (Nγ ω) := by
      have hsub : Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω) ⊆ Set.Iic (stopPt (m : ℝ≥0) (τ m) ω) :=
        Set.Ioc_subset_Iic_self
      exact (hgood.integrableOn_Iic (f := g ω) (stopPt (m : ℝ≥0) (τ m) ω)).mono_set hsub
    exact ofReal_integral_eq_lintegral_ofReal hint_Ioc
      (.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (hAdm.nonneg_ν t ω))
  have hFm_tend_G : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ENNReal.ofReal (Fm m ω)) atTop (𝓝 (G ω)) := by
    filter_upwards [hFm_lint_ae,
      cleanSurplus_ae_eq hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
        hAdm.leftContinuous_ν hAdm.controlledSurplus,
      mem_Ioc_stopPt_eventually_of_le_ruinTime hγ hSetup hx hAdm] with ω hlint hX_eq hev
    have hruin_eq : ruinTime Xc ω = ruinTime X ω := by simp only [Xc, ruinTime_def, hX_eq]
    have hunion : (⋃ m : ℕ, Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω)) = S ω := by
      ext s; simp only [Set.mem_iUnion, Set.mem_Ioc, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨m, hs0, hsm⟩ ↦ ⟨hs0, ?_⟩, fun ⟨hs0, hs_ruin⟩ ↦ hev s hs0 hs_ruin⟩
      exact hruin_eq ▸ ((WithTop.coe_le_coe.mpr hsm).trans coe_stopPt_le_right).trans
        (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hAdm.stronglyPredictable_u
          hAdm.u_mem_Icc hAdm.leftContinuous_ν le_rfl ω)
    have hS_meas : MeasurableSet (S ω) :=
      hunion ▸ MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
    have hmono_set : Monotone fun m : ℕ ↦ Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω) :=
      fun _ _ h12 ↦ Set.Ioc_subset_Ioc_right (hstop_mono ω h12)
    have hlim : Tendsto (fun m : ℕ ↦
        ∫⁻ t in Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω), ENNReal.ofReal (g ω t) ∂(Nγ ω))
        atTop (𝓝 (G ω)) := by
      dsimp only [G]
      simp_rw [← lintegral_indicator measurableSet_Ioc]
      rw [← lintegral_indicator hS_meas]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun m ↦ ((hg_meas ω).ennreal_ofReal.indicator measurableSet_Ioc).aemeasurable)
        (.of_forall fun t m₁ m₂ h12 ↦ Set.indicator_le_indicator_of_subset (hmono_set h12)
          (fun _ ↦ bot_le) t) (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ S ω
      · have hmem : ∃ m₀ : ℕ, t ∈ Set.Ioc 0 (stopPt (m₀ : ℝ≥0) (τ m₀) ω) := by
          simpa only [← hunion, Set.mem_iUnion] using ht
        obtain ⟨m₀, hm₀⟩ := hmem
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m₀] with m hm
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmono_set hm hm₀)]
      · have hnot : ∀ m : ℕ, t ∉ Set.Ioc 0 (stopPt (m : ℝ≥0) (τ m) ω) := fun m hm ↦
          ht (hunion ▸ Set.mem_iUnion.mpr ⟨m, hm⟩)
        exact tendsto_const_nhds.congr fun m ↦ by
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (hnot m)]
    exact hlim.congr fun m ↦ (hlint m).symm
  have hFm_mono : ∀ᵐ ω ∂P, Monotone fun m : ℕ ↦ ENNReal.ofReal (Fm m ω) := by
    filter_upwards [hFm_lint_ae] with ω hlint m₁ m₂ h12
    dsimp only
    rw [hlint m₁, hlint m₂]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (hstop_mono ω h12))
  have hG_le : ∀ {ε : ℝ}, 0 < ε → ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal (v (x + ε)) := by
    intro ε hε
    have hbound (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (Fm m ω) ∂P ≤ ENNReal.ofReal (v (x + ε)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hFm_int m) (.of_forall (hFm_nn m))]
      apply ENNReal.ofReal_le_ofReal
      have hineq := ver5_ineq hγ hSetup hAdm le_rfl hx (le_max_left x (m : ℝ)) hv_hjb hv_c2 hε m
      have hterm_nn : 0 ≤ ∫ ω, Real.exp (-δ * (stopPt (m : ℝ≥0) (τ m) ω : ℝ)) *
          v (Xc (stopPt (m : ℝ≥0) (τ m) ω) ω + ε) ∂P := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [cleanSurplus_bounds_up_to_exit hγ hSetup σ μ η x hAdm.stronglyPredictable_u
          hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.controlledSurplus hAdm.nonneg_ν
          hAdm.ae_ν_le_surplusLeftLimit le_rfl hx (le_max_left x (m : ℝ))] with ω hbd
        have hxc_nn := (hbd (stopPt (m : ℝ≥0) (τ m) ω) coe_stopPt_le_right).1.1
        exact mul_nonneg (Real.exp_pos _).le (hv_nn _ (by linarith))
      linarith
    have hlim := lintegral_tendsto_of_tendsto_of_monotone
      (fun m ↦ (hFm_int m).aemeasurable.ennreal_ofReal) hFm_mono hFm_tend_G
    exact le_of_tendsto hlim (.of_forall hbound)
  have hG_lt_top : ∫⁻ ω, G ω ∂P < ⊤ := (hG_le zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hFG_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (F ω) = G ω ∧ F ω = (G ω).toReal ∧
      IntegrableOn (g ω) (S ω) (Nγ ω) := by
    filter_upwards [ae_lt_top' (aemeasurable_of_tendsto_metrizable_ae atTop
        (fun m ↦ (hFm_int m).aemeasurable.ennreal_ofReal) hFm_tend_G) hG_lt_top.ne] with ω hG_fin
    have hint_S : IntegrableOn (g ω) (S ω) (Nγ ω) := by
      refine ⟨(hg_meas ω).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
        (hAdm.nonneg_ν t ω))]
      exact hG_fin
    have h1 : ENNReal.ofReal (F ω) = G ω :=
      ofReal_integral_eq_lintegral_ofReal hint_S
        (.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (hAdm.nonneg_ν t ω))
    exact ⟨h1, by rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun t ↦
      mul_nonneg (Real.exp_pos _).le (hAdm.nonneg_ν t ω))], hint_S⟩
  have hF_aem : AEMeasurable F P := by
    have hG_aem : AEMeasurable G P :=
      aemeasurable_of_tendsto_metrizable_ae atTop
        (fun m ↦ (hFm_int m).aemeasurable.ennreal_ofReal) hFm_tend_G
    exact hG_aem.ennreal_toReal.congr (hFG_ae.mono fun _ h ↦ h.2.1.symm)
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦
    integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hAdm.nonneg_ν t ω)
  have hF_int : Integrable F P := by
    refine ⟨hF_aem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF_nn),
      lintegral_congr_ae (hFG_ae.mono fun _ h ↦ h.1)]
    exact hG_lt_top
  refine ⟨hF_int, ?_, hFG_ae.mono fun _ h ↦ h.2.2⟩
  have hNpv_le_eps : ∀ {ε : ℝ}, 0 < ε → expectedNpv δ Nγ ν X P ≤ v (x + ε) := by
    intro ε hε
    rw [expectedNpv_def]
    have h1 : ENNReal.ofReal (∫ ω, F ω ∂P) ≤ ENNReal.ofReal (v (x + ε)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn),
        lintegral_congr_ae (hFG_ae.mono fun _ h ↦ h.1)]
      exact hG_le hε
    exact (ENNReal.ofReal_le_ofReal_iff (hv_nn _ (by linarith))).mp h1
  have hv_tend : Tendsto (fun n : ℕ ↦ v (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (v x)) := by
    have harg : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦
        add_nonneg hx (by positivity)⟩
      have h0 : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h0
    exact (hv_cont x hx).tendsto.comp harg
  exact ge_of_tendsto' hv_tend fun n ↦ hNpv_le_eps (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))

/-- **Verification upper bound (`\eqref{ver6}`)**: for every admissible strategy `\pi = (u, \nu, X)`
with initial surplus `x \ge 0` and any `C^2` concave monotone HJB solution `v`, the discounted
dividend payout is `P`-integrable and `V^\pi(x) \le v(x)`. -/
theorem expectedNpv_le_of_isHjbSolution {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {δ σ μ η x : ℝ} (hx : 0 ≤ x)
    {u ν X : ℝ≥0 → Ω → ℝ} (hAdm : IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0) :
    Integrable (fun ω ↦ ∫ t in {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ ruinTime X ω},
        Real.exp (-δ * (t : ℝ)) * ν t ω ∂(Nγ ω)) P ∧
      expectedNpv δ Nγ ν X P ≤ v x :=
  let h := expectedNpv_le_aux hγ hSetup hx hAdm hv_hjb hv_c2 hv_cont hv_mono hv_conc2
  ⟨h.1, h.2.1⟩

/-- **Value function upper bound (`\eqref{ver6}`)**: `V(x) \le v(x)` for every `x \ge 0`. -/
theorem valueFunction_le_of_isHjbSolution {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {δ σ μ η x : ℝ} (hx : 0 ≤ x)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0) :
    valueFunction ℋ W Nγ P δ σ μ η x ≤ v x := by
  rw [valueFunction_def]
  obtain ⟨u₀, ν₀, X₀, hAdm₀⟩ := exists_isAdmissibleStrategy hSetup σ μ η hx
  refine csSup_le ⟨expectedNpv δ Nγ ν₀ X₀ P, u₀, ν₀, X₀, hAdm₀, rfl⟩ ?_
  rintro _ ⟨u, ν, X, hAdm, rfl⟩
  exact (expectedNpv_le_of_isHjbSolution hγ hSetup hx hAdm hv_hjb hv_c2 hv_cont hv_mono hv_conc2).2

end UpperBound

/-! ### 2. Barrier-Strategy Martingale Equality and Theorem 2.3 (`\eqref{ver0}`) -/

section BarrierEquality

private lemma hjb_barrier_zero {δ σ μ η γ : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    (hγ : 0 < γ) {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η γ v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0)
    (hv_ratio : AntitoneOn (fun y ↦ deriv v y / deriv (deriv v) y) (Set.Ioi 0))
    (hxγ_ne : {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty)
    (hbγ_ne : {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty) {y : ℝ} (hy : 0 < y) :
    let xγ := maxRetentionThreshold σ μ v
    let bγ := dividendBarrierThreshold v
    let uStar := optimalRetentionFeedback σ μ v xγ y
    let νStar := max (y - bγ) 0
    hjbOperator δ σ μ η v uStar y + γ * (νStar + v (y - νStar) - v y) = 0 := by
  intro xγ bγ uStar νStar
  have hμ : 0 < μ := hη.trans_le hημ
  have hgen := max_generator_eq (δ := δ) (η := η) hσ hμ hv_c2 hv_mono hv_conc2 hv_ratio hxγ_ne hy
  have hdiv_max := max_dividend_payout_eq hv_c2 hv_cont hv_conc2 hbγ_ne hy
  have hdiv : νStar + v (y - νStar) - v y =
      if bγ < y then y - bγ + v bγ - v y else 0 := by
    dsimp only [νStar]
    split_ifs with hlt
    · rw [max_eq_left (sub_nonneg.mpr hlt.le), sub_sub_cancel]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt)), sub_zero, zero_add, sub_self]
  have hνStar_mem : νStar ∈ Set.Icc (0 : ℝ) y := by
    have hbγ_nn : 0 ≤ bγ := dividendBarrierThreshold_nonneg hbγ_ne
    exact ⟨le_max_right _ _, max_le (by linarith) hy.le⟩
  obtain ⟨hle, u₀, hu₀, ξ₀, hξ₀, heq0⟩ := ((isHjbSolution_def δ σ μ η γ v).mp hv_hjb).2 y hy
  have hle_zero := hle uStar hgen.2.1 νStar hνStar_mem
  have hge_zero : 0 ≤ hjbOperator δ σ μ η v uStar y + γ * (νStar + v (y - νStar) - v y) := by
    have hu_le : hjbOperator δ σ μ η v u₀ y ≤ hjbOperator δ σ μ η v uStar y :=
      hgen.2.2 ▸ hgen.1 u₀ hu₀
    have hξ_le : ξ₀ + v (y - ξ₀) - v y ≤ νStar + v (y - νStar) - v y :=
      hdiv ▸ hdiv_max.1 ξ₀ hξ₀
    nlinarith
  linarith

/-- **Stopped martingale equality for a periodic barrier strategy**: for `0 < a \le x \le b`,
passing `\varepsilon \downarrow 0` in `discounted_ito_expectation_stopped_eps` yields
`\mathbb{E}[e^{-\delta(t \wedge \tau_{a,b})} v(X_{t \wedge \tau_{a,b}})] +
\mathbb{E}[\int_{(0, t \wedge \tau_{a,b}]} e^{-\delta s} \nu_s \, dN^\gamma_s] = v(x)`. -/
theorem ver5_barrier_eq {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0}
    {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {δ σ μ η x : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0)
    (hv_ratio : AntitoneOn (fun y ↦ deriv v y / deriv (deriv v) y) (Set.Ioi 0))
    (hxγ_ne : {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty)
    (hbγ_ne : {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty)
    {u ν X : ℝ≥0 → Ω → ℝ}
    (hBar : IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v
      (maxRetentionThreshold σ μ v) (dividendBarrierThreshold v) u ν X)
    {a b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (t : ℝ≥0) :
    let hAdm := hBar.isAdmissible
    let Xc := cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
      hAdm.leftContinuous_ν
    let τ := hittingAfter Xc (Set.Icc a b)ᶜ 0
    (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω) ∂P) +
      (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) =
      v x := by
  intro hAdm Xc τ
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε_pos (j : ℕ) : 0 < ε j := by positivity
  have hε_le1 (j : ℕ) : ε j ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp0 : IsCompact (Set.Icc (0 : ℝ) (b + 1)) := isCompact_Icc
  have hcompA : IsCompact (Set.Icc a (b + 1)) := isCompact_Icc
  have hv_cont0 : ContinuousOn v (Set.Icc 0 (b + 1)) :=
    hv_cont.mono fun y hy ↦ hy.1
  have hv_d1c : ContinuousOn (deriv v) (Set.Icc a (b + 1)) :=
    ((hv_c2.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn (by decide)).congr fun y hy ↦
      (derivWithin_of_isOpen isOpen_Ioi hy).symm).mono fun y hy ↦ ha.trans_le hy.1
  have hv_d2c : ContinuousOn (deriv (deriv v)) (Set.Icc a (b + 1)) := by
    have h1 : ContDiffOn ℝ 1 (deriv v) (Set.Ioi 0) :=
      ((contDiffOn_succ_iff_derivWithin (n := 1) isOpen_Ioi.uniqueDiffOn).mp hv_c2).2.2.congr
        fun y hy ↦ (derivWithin_of_isOpen isOpen_Ioi hy).symm
    exact ((h1.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr fun y hy ↦
      (derivWithin_of_isOpen isOpen_Ioi hy).symm).mono fun y hy ↦ ha.trans_le hy.1
  obtain ⟨M0, hM0⟩ := hcomp0.exists_bound_of_continuousOn hv_cont0
  obtain ⟨M1, hM1⟩ := hcompA.exists_bound_of_continuousOn hv_d1c
  obtain ⟨M2, hM2⟩ := hcompA.exists_bound_of_continuousOn hv_d2c
  let Cterm : ℝ := Real.exp (|δ| * (t : ℝ)) * max M0 0
  let Crhs : ℝ := (t : ℝ) * (Real.exp (|δ| * (t : ℝ)) *
    ((1 / 2) * σ ^ 2 * max M2 0 + (|η| + |μ|) * max M1 0 + |δ| * max M0 0 +
      (γ : ℝ) * (max b 0 + 2 * max M0 0)))
  have hexp_le : ∀ {s : ℝ≥0}, s ≤ t → Real.exp (-δ * (s : ℝ)) ≤ Real.exp (|δ| * (t : ℝ)) :=
    fun {s} hs ↦ Real.exp_le_exp.mpr (by
      have h1 : -δ * (s : ℝ) ≤ |δ| * (s : ℝ) := by
        nlinarith [neg_le_abs δ, NNReal.coe_nonneg s]
      exact h1.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (abs_nonneg δ)))
  have hbd_ae := cleanSurplus_bounds_up_to_exit hγ hSetup σ μ η x hAdm.stronglyPredictable_u
    hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.controlledSurplus hAdm.nonneg_ν
    hAdm.ae_ν_le_surplusLeftLimit ha.le hax hxb
  have hident (j : ℕ) := discounted_ito_expectation_stopped_eps hγ hSetup δ σ μ η x
    hAdm.controlledSurplus hAdm.stronglyPredictable_u hAdm.u_mem_Icc hAdm.adapted_ν
    hAdm.leftContinuous_ν hAdm.nonneg_ν hAdm.ae_ν_le_surplusLeftLimit ha.le hax hxb hv_c2
    (hε_pos j) t
  -- 1. Terminal term converges as ε_j → 0
  have hterm_tend : Tendsto (fun j ↦ ∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) *
      v (Xc (stopPt t τ ω) ω + ε j) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cterm)
      (fun j ↦ (hident j).1.aestronglyMeasurable) (integrable_const Cterm) ?_ ?_
    · intro j
      filter_upwards [hbd_ae] with ω hbd
      have hmem := (hbd (stopPt t τ ω) coe_stopPt_le_right).1
      have hmem' : Xc (stopPt t τ ω) ω + ε j ∈ Set.Icc 0 (b + 1) :=
        ⟨by linarith [hmem.1, hε_pos j], by linarith [hmem.2, hε_le1 j]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hexp_le stopPt_le_left)
        (le_trans (show _ ≤ M0 by simpa only [Real.norm_eq_abs] using hM0 _ hmem')
          (le_max_left _ _))
        (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [hbd_ae] with ω hbd
      have hmem := (hbd (stopPt t τ ω) coe_stopPt_le_right).1
      refine tendsto_const_nhds.mul ((hv_cont _ hmem.1).tendsto.comp ?_)
      exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hε_tend,
        .of_forall fun j ↦ show (0 : ℝ) ≤ _ by linarith [hmem.1, hε_pos j]⟩
  -- 2. RHS HJB residual converges to 0 as ε_j → 0
  have hrhs_tend : Tendsto (fun j ↦ ∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω),
      Real.exp (-δ * (s : ℝ)) *
        (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
          (γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j) -
            v (surplusLeftLimit Nγ Xc ν s ω + ε j))) ∂TauCeti.nnvolume ∂P) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Crhs)
      (fun j ↦ (hident j).2.2.1.aestronglyMeasurable) (integrable_const Crhs) ?_ ?_
    · intro j
      filter_upwards [hbd_ae,
        cleanSurplus_ae_eq hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
          hAdm.leftContinuous_ν hAdm.controlledSurplus,
        hAdm.ae_ν_le_surplusLeftLimit] with ω hbd hX_eq hν_le
      have hbd_pt : ∀ s ∈ Set.Ioc 0 (stopPt t τ ω),
          ‖Real.exp (-δ * (s : ℝ)) *
            (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
              (γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j) -
                v (surplusLeftLimit Nγ Xc ν s ω + ε j)))‖ ≤
            Real.exp (|δ| * (t : ℝ)) *
              ((1 / 2) * σ ^ 2 * max M2 0 + (|η| + |μ|) * max M1 0 + |δ| * max M0 0 +
                (γ : ℝ) * (max b 0 + 2 * max M0 0)) := by
        intro s hs
        have hs_le : (s : WithTop ℝ≥0) ≤ τ ω :=
          (WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right
        have hy := (hbd s hs_le).2
        have hs_ruin : (s : WithTop ℝ≥0) ≤ ruinTime X ω :=
          (show ruinTime Xc ω = ruinTime X ω by simp only [Xc, ruinTime_def, hX_eq]) ▸ hs_le.trans
            (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hAdm.stronglyPredictable_u
              hAdm.u_mem_Icc hAdm.leftContinuous_ν ha.le ω)
        have hν_bd : ν s ω ≤ surplusLeftLimit Nγ Xc ν s ω := by
          simpa [Xc, surplusLeftLimit_def, hX_eq s] using hν_le s hs_ruin
        have hyA : surplusLeftLimit Nγ Xc ν s ω + ε j ∈ Set.Icc a (b + 1) :=
          ⟨by linarith [hy.1, hε_pos j], by linarith [hy.2, hε_le1 j]⟩
        have hy0 : surplusLeftLimit Nγ Xc ν s ω + ε j ∈ Set.Icc 0 (b + 1) :=
          ⟨ha.le.trans hyA.1, hyA.2⟩
        have hysub0 : surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j ∈ Set.Icc 0 (b + 1) :=
          ⟨by linarith [hν_bd, hε_pos j], by linarith [hy.2, hAdm.nonneg_ν s ω, hε_le1 j]⟩
        have h0 : |v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ max M0 0 :=
          le_trans (show _ ≤ M0 by simpa only [Real.norm_eq_abs] using hM0 _ hy0) (le_max_left _ _)
        have h0' : |v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j)| ≤ max M0 0 :=
          le_trans (show _ ≤ M0 by simpa only [Real.norm_eq_abs] using hM0 _ hysub0)
            (le_max_left _ _)
        have h1 : |deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ max M1 0 :=
          le_trans (show _ ≤ M1 by simpa only [Real.norm_eq_abs] using hM1 _ hyA) (le_max_left _ _)
        have h2 : |deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ max M2 0 :=
          le_trans (show _ ≤ M2 by simpa only [Real.norm_eq_abs] using hM2 _ hyA) (le_max_left _ _)
        have hu_abs : |u s ω| ≤ 1 := abs_le_one_of_mem_Icc (hAdm.u_mem_Icc s ω)
        have hdrift := abs_drift_le (η := η) (μ := μ) (hAdm.u_mem_Icc s ω)
        have hL_le : |hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤
            (1 / 2) * σ ^ 2 * max M2 0 + (|η| + |μ|) * max M1 0 + |δ| * max M0 0 := by
          rw [hjbOperator_def]
          have hsq : |(1 / 2) * (σ * u s ω) ^ 2 *
              deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤
              (1 / 2) * σ ^ 2 * max M2 0 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg _), mul_pow]
            have hu2 : (u s ω) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [hu_abs, abs_nonneg (u s ω)]
            calc (1 / 2) * (σ ^ 2 * (u s ω) ^ 2) *
                  |deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)|
              _ ≤ (1 / 2) * (σ ^ 2 * 1) * max M2 0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hu2 (sq_nonneg σ)) (by positivity))
                  h2 (abs_nonneg _) (by positivity)
              _ = (1 / 2) * σ ^ 2 * max M2 0 := by ring
          have hd_le : |(η - (1 - u s ω) * μ) *
              deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ (|η| + |μ|) * max M1 0 := by
            rw [abs_mul]; exact mul_le_mul hdrift h1 (abs_nonneg _) (by positivity)
          have hv_le : |δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ |δ| * max M0 0 := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg δ)
          calc |((1 / 2) * (σ * u s ω) ^ 2 * deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
                (η - (1 - u s ω) * μ) * deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)) -
                δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)|
            _ ≤ |(1 / 2) * (σ * u s ω) ^ 2 * deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
                (η - (1 - u s ω) * μ) * deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| +
                |δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)| := abs_sub _ _
            _ ≤ |(1 / 2) * (σ * u s ω) ^ 2 *
                  deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)| +
                |(η - (1 - u s ω) * μ) * deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| +
                |δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)| :=
              add_le_add (abs_add_le _ _) le_rfl
            _ ≤ _ := by linarith
        have hν_abs : |ν s ω| ≤ max b 0 := by
          rw [abs_of_nonneg (hAdm.nonneg_ν s ω)]
          exact (hν_bd.trans hy.2).trans (le_max_left b 0)
        have hJ_le : |(γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j) -
            v (surplusLeftLimit Nγ Xc ν s ω + ε j))| ≤ (γ : ℝ) * (max b 0 + 2 * max M0 0) := by
          rw [abs_mul, abs_of_nonneg γ.coe_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ γ.coe_nonneg
          have htri := abs_sub (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j))
            (v (surplusLeftLimit Nγ Xc ν s ω + ε j))
          have htri2 := abs_add_le (ν s ω) (v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j))
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (hexp_le (hs.2.trans stopPt_le_left))
          ((abs_add_le _ _).trans (add_le_add hL_le hJ_le)) (abs_nonneg _) (Real.exp_pos _).le
      refine (norm_setIntegral_le_of_norm_le_const ?_ hbd_pt).trans ?_
      · rw [TauCeti.nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_lt_top
      · rw [Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]
        dsimp only [Crhs]
        refine mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr stopPt_le_left) ?_
        have : 0 ≤ max M0 0 := le_max_right _ _
        have : 0 ≤ max M1 0 := le_max_right _ _
        have : 0 ≤ max M2 0 := le_max_right _ _
        have : 0 ≤ max b 0 := le_max_right _ _
        positivity
    · filter_upwards [hbd_ae,
        ae_notMem_cleanNull hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
          hAdm.leftContinuous_ν,
        cleanSurplus_ae_eq hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
          hAdm.leftContinuous_ν hAdm.controlledSurplus,
        hAdm.ae_ν_le_surplusLeftLimit, hBar.ae_u_eq,
        hBar.ae_ν_eq] with ω hbd hω hX_eq hν_le hu_eq hν_eq
      have hzero_s : (0 : ℝ) = ∫ _ in Set.Ioc 0 (stopPt t τ ω), (0 : ℝ) ∂TauCeti.nnvolume := by
        simp
      rw [hzero_s]
      let Kbound : ℝ := Real.exp (|δ| * (t : ℝ)) *
        ((1 / 2) * σ ^ 2 * max M2 0 + (|η| + |μ|) * max M1 0 + |δ| * max M0 0 +
          (γ : ℝ) * (max b 0 + 2 * max M0 0))
      have hmem_Ioc : ∀ s ∈ Set.Ioc 0 (stopPt t τ ω),
          surplusLeftLimit Nγ Xc ν s ω ∈ Set.Icc a b ∧
            ν s ω ≤ surplusLeftLimit Nγ Xc ν s ω := fun s hs ↦ by
        have hs_le : (s : WithTop ℝ≥0) ≤ τ ω :=
          (WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right
        have hs_ruin : (s : WithTop ℝ≥0) ≤ ruinTime X ω :=
          (show ruinTime Xc ω = ruinTime X ω by simp only [Xc, ruinTime_def, hX_eq]) ▸ hs_le.trans
            (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hAdm.stronglyPredictable_u
              hAdm.u_mem_Icc hAdm.leftContinuous_ν ha.le ω)
        exact ⟨(hbd s hs_le).2, by
          simpa [Xc, surplusLeftLimit_def, hX_eq s] using hν_le s hs_ruin⟩
      have hmeas_Ioc : ∀ j, AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (-δ * (s : ℝ)) *
          (hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
            (γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j) -
              v (surplusLeftLimit Nγ Xc ν s ω + ε j))))
          (TauCeti.nnvolume.restrict (Set.Ioc 0 (stopPt t τ ω))) := by
        intro j
        have hu_m : Measurable (fun s : ℝ≥0 ↦ u s ω) :=
          (hAdm.stronglyPredictable_u.mono ℋ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)
        have hν_m : Measurable (fun s : ℝ≥0 ↦ ν s ω) :=
          ((StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
            (fun s ↦ (hAdm.adapted_ν s).stronglyMeasurable) hAdm.leftContinuous_ν).mono
            ℋ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
        have hXL_m : Measurable fun s : ℝ≥0 ↦ surplusLeftLimit Nγ Xc ν s ω := by
          have heq : (fun s : ℝ≥0 ↦ surplusLeftLimit Nγ Xc ν s ω) =
              fun s : ℝ≥0 ↦ cleanSurplusLeft hγ hSetup σ μ η x hAdm.stronglyPredictable_u
                hAdm.u_mem_Icc hAdm.leftContinuous_ν s ω :=
            funext fun s ↦ (cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x
              hAdm.stronglyPredictable_u hAdm.u_mem_Icc hAdm.leftContinuous_ν hω).symm
          rw [heq]
          exact ((StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
            (fun s ↦ (adapted_cleanSurplusLeft hγ hSetup σ μ η x hAdm.stronglyPredictable_u
              hAdm.u_mem_Icc hAdm.adapted_ν hAdm.leftContinuous_ν s).stronglyMeasurable)
            (leftContinuous_cleanSurplusLeft hγ hSetup σ μ η x hAdm.stronglyPredictable_u
              hAdm.u_mem_Icc hAdm.leftContinuous_ν)).mono
            (Filtration.predictable_le_prod _)).measurable.comp
              (measurable_id.prodMk measurable_const)
        let clamp (lo hi y : ℝ) : ℝ := max lo (min hi y)
        have hclamp_cont (lo hi : ℝ) : Continuous (clamp lo hi) :=
          continuous_const.max (continuous_const.min continuous_id)
        have hclamp_eq {lo hi y : ℝ} (hy : y ∈ Set.Icc lo hi) : clamp lo hi y = y := by
          simp only [clamp, min_eq_right hy.2, max_eq_right hy.1]
        have hab1 : a ≤ b + 1 := by linarith
        have h0b1 : (0 : ℝ) ≤ b + 1 := by linarith
        have hv0_c : Continuous (fun y ↦ v (clamp 0 (b + 1) y)) :=
          hv_cont0.comp_continuous (hclamp_cont 0 (b + 1)) fun y ↦
            ⟨le_max_left _ _, max_le h0b1 (min_le_left _ _)⟩
        have hv1_c : Continuous (fun y ↦ deriv v (clamp a (b + 1) y)) :=
          hv_d1c.comp_continuous (hclamp_cont a (b + 1)) fun y ↦
            ⟨le_max_left _ _, max_le hab1 (min_le_left _ _)⟩
        have hv2_c : Continuous (fun y ↦ deriv (deriv v) (clamp a (b + 1) y)) :=
          hv_d2c.comp_continuous (hclamp_cont a (b + 1)) fun y ↦
            ⟨le_max_left _ _, max_le hab1 (min_le_left _ _)⟩
        have hm_surrog : Measurable fun s : ℝ≥0 ↦ Real.exp (-δ * (s : ℝ)) *
            (((1 / 2) * (σ * u s ω) ^ 2 *
                deriv (deriv v) (clamp a (b + 1) (surplusLeftLimit Nγ Xc ν s ω + ε j)) +
              (η - (1 - u s ω) * μ) *
                deriv v (clamp a (b + 1) (surplusLeftLimit Nγ Xc ν s ω + ε j)) -
              δ * v (clamp 0 (b + 1) (surplusLeftLimit Nγ Xc ν s ω + ε j))) +
            (γ : ℝ) * (ν s ω +
              v (clamp 0 (b + 1) (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j)) -
              v (clamp 0 (b + 1) (surplusLeftLimit Nγ Xc ν s ω + ε j)))) := by
          have hexp_m : Measurable fun s : ℝ≥0 ↦ Real.exp (-δ * (s : ℝ)) :=
            Real.continuous_exp.measurable.comp
              (measurable_const.mul NNReal.continuous_coe.measurable)
          have harg1 : Measurable fun s : ℝ≥0 ↦ surplusLeftLimit Nγ Xc ν s ω + ε j :=
            hXL_m.add measurable_const
          have harg2 : Measurable fun s : ℝ≥0 ↦ surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j :=
            (hXL_m.sub hν_m).add measurable_const
          exact hexp_m.mul (((((measurable_const.mul ((measurable_const.mul hu_m).pow_const 2)).mul
            (hv2_c.measurable.comp harg1)).add (((measurable_const.sub
              ((measurable_const.sub hu_m).mul measurable_const)).mul
                (hv1_c.measurable.comp harg1)))).sub (measurable_const.mul
              (hv0_c.measurable.comp harg1))).add (measurable_const.mul
            ((hν_m.add (hv0_c.measurable.comp harg2)).sub (hv0_c.measurable.comp harg1))))
        refine hm_surrog.aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
        obtain ⟨hy, hν_bd⟩ := hmem_Ioc s hs
        have hyA : surplusLeftLimit Nγ Xc ν s ω + ε j ∈ Set.Icc a (b + 1) :=
          ⟨by linarith [hy.1, hε_pos j], by linarith [hy.2, hε_le1 j]⟩
        have hy0 : surplusLeftLimit Nγ Xc ν s ω + ε j ∈ Set.Icc 0 (b + 1) :=
          ⟨ha.le.trans hyA.1, hyA.2⟩
        have hysub0 : surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j ∈ Set.Icc 0 (b + 1) :=
          ⟨by linarith [hν_bd, hε_pos j], by linarith [hy.2, hAdm.nonneg_ν s ω, hε_le1 j]⟩
        simp only [hjbOperator_def, hclamp_eq hyA, hclamp_eq hy0, hclamp_eq hysub0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Kbound) hmeas_Ioc
        (integrableOn_const (by rw [TauCeti.nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_lt_top.ne))
        ?_ ?_
      · intro j
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        obtain ⟨hy, hν_bd⟩ := hmem_Ioc s hs
        have hyA : surplusLeftLimit Nγ Xc ν s ω + ε j ∈ Set.Icc a (b + 1) :=
          ⟨by linarith [hy.1, hε_pos j], by linarith [hy.2, hε_le1 j]⟩
        have hy0 : surplusLeftLimit Nγ Xc ν s ω + ε j ∈ Set.Icc 0 (b + 1) :=
          ⟨ha.le.trans hyA.1, hyA.2⟩
        have hysub0 : surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j ∈ Set.Icc 0 (b + 1) :=
          ⟨by linarith [hν_bd, hε_pos j], by linarith [hy.2, hAdm.nonneg_ν s ω, hε_le1 j]⟩
        have h0 : |v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ max M0 0 :=
          le_trans (show _ ≤ M0 by simpa only [Real.norm_eq_abs] using hM0 _ hy0) (le_max_left _ _)
        have h0' : |v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j)| ≤ max M0 0 :=
          le_trans (show _ ≤ M0 by simpa only [Real.norm_eq_abs] using hM0 _ hysub0)
            (le_max_left _ _)
        have h1 : |deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ max M1 0 :=
          le_trans (show _ ≤ M1 by simpa only [Real.norm_eq_abs] using hM1 _ hyA) (le_max_left _ _)
        have h2 : |deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ max M2 0 :=
          le_trans (show _ ≤ M2 by simpa only [Real.norm_eq_abs] using hM2 _ hyA) (le_max_left _ _)
        have hu_abs : |u s ω| ≤ 1 := abs_le_one_of_mem_Icc (hAdm.u_mem_Icc s ω)
        have hdrift := abs_drift_le (η := η) (μ := μ) (hAdm.u_mem_Icc s ω)
        have hL_le : |hjbOperator δ σ μ η v (u s ω) (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤
            (1 / 2) * σ ^ 2 * max M2 0 + (|η| + |μ|) * max M1 0 + |δ| * max M0 0 := by
          rw [hjbOperator_def]
          have hsq : |(1 / 2) * (σ * u s ω) ^ 2 *
              deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤
              (1 / 2) * σ ^ 2 * max M2 0 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg _), mul_pow]
            have hu2 : (u s ω) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [hu_abs, abs_nonneg (u s ω)]
            calc (1 / 2) * (σ ^ 2 * (u s ω) ^ 2) *
                  |deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)|
              _ ≤ (1 / 2) * (σ ^ 2 * 1) * max M2 0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hu2 (sq_nonneg σ)) (by positivity))
                  h2 (abs_nonneg _) (by positivity)
              _ = (1 / 2) * σ ^ 2 * max M2 0 := by ring
          have hd_le : |(η - (1 - u s ω) * μ) *
              deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ (|η| + |μ|) * max M1 0 := by
            rw [abs_mul]; exact mul_le_mul hdrift h1 (abs_nonneg _) (by positivity)
          have hv_le : |δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)| ≤ |δ| * max M0 0 := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg δ)
          calc |((1 / 2) * (σ * u s ω) ^ 2 * deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
                (η - (1 - u s ω) * μ) * deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)) -
                δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)|
            _ ≤ |(1 / 2) * (σ * u s ω) ^ 2 * deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j) +
                (η - (1 - u s ω) * μ) * deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| +
                |δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)| := abs_sub _ _
            _ ≤ |(1 / 2) * (σ * u s ω) ^ 2 *
                  deriv (deriv v) (surplusLeftLimit Nγ Xc ν s ω + ε j)| +
                |(η - (1 - u s ω) * μ) * deriv v (surplusLeftLimit Nγ Xc ν s ω + ε j)| +
                |δ * v (surplusLeftLimit Nγ Xc ν s ω + ε j)| :=
              add_le_add (abs_add_le _ _) le_rfl
            _ ≤ _ := by linarith
        have hν_abs : |ν s ω| ≤ max b 0 := by
          rw [abs_of_nonneg (hAdm.nonneg_ν s ω)]
          exact (hν_bd.trans hy.2).trans (le_max_left b 0)
        have hJ_le : |(γ : ℝ) * (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j) -
            v (surplusLeftLimit Nγ Xc ν s ω + ε j))| ≤ (γ : ℝ) * (max b 0 + 2 * max M0 0) := by
          rw [abs_mul, abs_of_nonneg γ.coe_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ γ.coe_nonneg
          have htri := abs_sub (ν s ω + v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j))
            (v (surplusLeftLimit Nγ Xc ν s ω + ε j))
          have htri2 := abs_add_le (ν s ω) (v (surplusLeftLimit Nγ Xc ν s ω - ν s ω + ε j))
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hexp_le (hs.2.trans stopPt_le_left))
          ((abs_add_le _ _).trans (add_le_add hL_le hJ_le)) (abs_nonneg _) (Real.exp_pos _).le
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        obtain ⟨hy, hν_bd⟩ := hmem_Ioc s hs
        set y := surplusLeftLimit Nγ Xc ν s ω
        have hy_pos : 0 < y := ha.trans_le hy.1
        have hy_X : surplusLeftLimit Nγ X ν s ω = y := by
          dsimp only [y, Xc]; rw [surplusLeftLimit_def, surplusLeftLimit_def, hX_eq s]
        have hu_star : u s ω = optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) y := by
          rw [← hy_X]; exact hu_eq s (hy_X.symm ▸ hy_pos)
        have hν_star : ν s ω = max (y - dividendBarrierThreshold v) 0 := by
          rw [← hy_X]; exact hν_eq s
        have harg : Tendsto (fun j ↦ y + ε j) atTop (𝓝 y) := by
          simpa using tendsto_const_nhds.add hε_tend
        have hv_y : Tendsto (fun j ↦ v (y + ε j)) atTop (𝓝 (v y)) :=
          (hv_cont.continuousAt (Ici_mem_nhds hy_pos)).tendsto.comp harg
        have hd1_y : Tendsto (fun j ↦ deriv v (y + ε j)) atTop (𝓝 (deriv v y)) :=
          (((hv_c2.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn (by decide)).congr
            fun z hz ↦ (derivWithin_of_isOpen isOpen_Ioi hz).symm).continuousAt
              (isOpen_Ioi.mem_nhds hy_pos)).tendsto.comp harg
        have hd2_y : Tendsto (fun j ↦ deriv (deriv v) (y + ε j)) atTop
            (𝓝 (deriv (deriv v) y)) := by
          have h1 : ContDiffOn ℝ 1 (deriv v) (Set.Ioi 0) :=
            ((contDiffOn_succ_iff_derivWithin (n := 1) isOpen_Ioi.uniqueDiffOn).mp hv_c2).2.2.congr
              fun z hz ↦ (derivWithin_of_isOpen isOpen_Ioi hz).symm
          exact (((h1.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr
            fun z hz ↦ (derivWithin_of_isOpen isOpen_Ioi hz).symm).continuousAt
              (isOpen_Ioi.mem_nhds hy_pos)).tendsto.comp harg
        have hv_sub : Tendsto (fun j ↦ v (y - ν s ω + ε j)) atTop (𝓝 (v (y - ν s ω))) := by
          refine (hv_cont _ (sub_nonneg.mpr hν_bd)).tendsto.comp ?_
          exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hε_tend,
            .of_forall fun j ↦ show (0 : ℝ) ≤ _ by linarith [hν_bd, hε_pos j]⟩
        have hL_tend : Tendsto (fun j ↦ hjbOperator δ σ μ η v (u s ω) (y + ε j)) atTop
            (𝓝 (hjbOperator δ σ μ η v (u s ω) y)) := by
          simp_rw [hjbOperator_def]
          exact ((tendsto_const_nhds.mul hd2_y).add (tendsto_const_nhds.mul hd1_y)).sub
            (tendsto_const_nhds.mul hv_y)
        have hJ_tend : Tendsto (fun j ↦ (γ : ℝ) * (ν s ω + v (y - ν s ω + ε j) - v (y + ε j)))
            atTop (𝓝 ((γ : ℝ) * (ν s ω + v (y - ν s ω) - v y))) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.add hv_sub).sub hv_y)
        have hzero_y : hjbOperator δ σ μ η v (u s ω) y +
            (γ : ℝ) * (ν s ω + v (y - ν s ω) - v y) = 0 := by
          rw [hu_star, hν_star]
          exact hjb_barrier_zero hσ hη hημ (NNReal.coe_pos.mpr hγ) hv_hjb hv_c2 hv_cont hv_mono
            hv_conc2 hv_ratio hxγ_ne hbγ_ne hy_pos
        simpa only [hzero_y, mul_zero] using tendsto_const_nhds.mul (hL_tend.add hJ_tend)
  -- 3. Pass to the limit j → ∞ in the stopped Itô identity
  have hvx_tend : Tendsto (fun j ↦ v (x + ε j)) atTop (𝓝 (v x)) :=
    (hv_cont.continuousAt (Ici_mem_nhds (ha.trans_le hax))).tendsto.comp
      (by simpa using tendsto_const_nhds.add hε_tend)
  have hlhs_tend : Tendsto (fun j ↦
      (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω + ε j) ∂P) +
        (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) -
        v (x + ε j)) atTop
      (𝓝 ((∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω) ∂P) +
        (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) -
        v x)) :=
    (hterm_tend.add tendsto_const_nhds).sub hvx_tend
  have heq_zero : (∫ ω, Real.exp (-δ * (stopPt t τ ω : ℝ)) * v (Xc (stopPt t τ ω) ω) ∂P) +
      (∫ ω, ∫ s in Set.Ioc 0 (stopPt t τ ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) -
      v x = 0 :=
    tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun j ↦ (hident j).2.2.2.symm)
  linarith

private lemma cleanSurplus_exit_boundary {Xc : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous (fun r ↦ Xc r ω))
    {a b : ℝ} {t : ℝ≥0} (hlt : hittingAfter Xc (Set.Icc a b)ᶜ 0 ω < (t : WithTop ℝ≥0)) :
    Xc (stopPt t (hittingAfter Xc (Set.Icc a b)ᶜ 0) ω) ω ≤ a ∨
      b ≤ Xc (stopPt t (hittingAfter Xc (Set.Icc a b)ᶜ 0) ω) ω := by
  let τ := hittingAfter Xc (Set.Icc a b)ᶜ 0
  have hne_top : τ ω ≠ ⊤ := ne_top_of_lt hlt
  set s := (τ ω).untop hne_top
  have hτ_eq : τ ω = (s : WithTop ℝ≥0) := (WithTop.coe_untop (τ ω) hne_top).symm
  have hs_lt : s < t := WithTop.coe_lt_coe.mp (hτ_eq ▸ hlt)
  have hstop : stopPt t τ ω = s := by
    have hmin : min (t : WithTop ℝ≥0) (τ ω) = (s : WithTop ℝ≥0) := by
      rw [hτ_eq, ← WithTop.coe_min, min_eq_right hs_lt.le]
    simp only [stopPt_def, hmin, WithTop.untop_coe]
  rw [hstop]
  by_contra hmem
  push Not at hmem
  have hci : ContinuousWithinAt (fun r ↦ Xc r ω) (Set.Ici s) s :=
    (show Set.Ici s = insert s (Set.Ioi s) by ext u; simp [le_iff_lt_or_eq, or_comm]) ▸
      continuousWithinAt_insert_self.mpr (hrc s)
  have hev := Metric.mem_nhdsWithin_iff.mp (hci.eventually (isOpen_Ioo.mem_nhds hmem))
  obtain ⟨r, hr_pos, hr⟩ := hev
  have hτ_lt : τ ω < ((s + ⟨r / 2, by positivity⟩ : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hτ_eq]
    have hr2 : (0 : ℝ≥0) < ⟨r / 2, by positivity⟩ := by
      exact_mod_cast half_pos hr_pos
    exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right s hr2)
  obtain ⟨u, ⟨h0u, hu_lt⟩, hu_out⟩ := hittingAfter_lt_iff.mp hτ_lt
  have hsu : s ≤ u := by
    have hle : τ ω ≤ (u : WithTop ℝ≥0) := hittingAfter_le_of_mem h0u hu_out
    rw [hτ_eq] at hle
    exact WithTop.coe_le_coe.mp hle
  have hdist : dist u s < r := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu))]
    have : (u : ℝ) < (s : ℝ) + r / 2 := by exact_mod_cast hu_lt
    linarith
  have hioo : Xc u ω ∈ Set.Ioo a b := hr ⟨hdist, hsu⟩
  exact hu_out ⟨hioo.1.le, hioo.2.le⟩

/-- **Exact NPV equality for a periodic-classical barrier strategy**: under the hypotheses of
Proposition 2.2 (`p1`) and `\delta > 0`, any admissible periodic-classical barrier strategy achieves
`V^{b_\gamma}(x) = v(x)`. -/
theorem expectedNpv_barrier_eq_of_isHjbSolution {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {δ σ μ η x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η ≤ μ) (hx : 0 ≤ x) {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0)
    (hv_ratio : AntitoneOn (fun y ↦ deriv v y / deriv (deriv v) y) (Set.Ioi 0))
    (hxγ_ne : {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty)
    (hbγ_ne : {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty) {u ν X : ℝ≥0 → Ω → ℝ}
    (hBar : IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v
      (maxRetentionThreshold σ μ v) (dividendBarrierThreshold v) u ν X) :
    expectedNpv δ Nγ ν X P = v x := by
  have hAdm := hBar.isAdmissible
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have ⟨hF_int, hle, hS_int_ae⟩ := expectedNpv_le_aux hγ hSetup hx hAdm hv_hjb hv_c2 hv_cont
    hv_mono hv_conc2
  refine le_antisymm hle ?_
  have hv0 : v 0 = 0 := ((isHjbSolution_def δ σ μ η (γ : ℝ) v).mp hv_hjb).1
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [hv0]; exact expectedNpv_nonneg δ Nγ P hAdm.nonneg_ν
  obtain ⟨hv_nn, K, hK_pos, hv_lin⟩ :=
    nonneg_and_linear_growth_of_concave hv0 hv_c2 hv_cont hv_mono hv_conc2
  have hv_mono_Ici : MonotoneOn v (Set.Ici 0) := by
    intro y₁ hy₁ y₂ hy₂ h12
    rcases eq_or_lt_of_le hy₁ with rfl | hy₁_pos
    · rw [hv0]; exact hv_nn y₂ hy₂
    · exact hv_mono hy₁_pos (hy₁_pos.trans_le h12) h12
  let hSetup'' := hSetup.ambientNullAugmentation.rightCont
  let Xc := cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
    hAdm.leftContinuous_ν
  have hu_bi : TauCeti.BrownianIntegrable ((ℋ.ambientNullAugmentation P).rightCont) P u :=
    brownianIntegrable_rightCont_of_mem_Icc hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
  have hstep : ∀ t : ℝ≥0, v x ≤ Real.exp (-δ * (t : ℝ)) *
      (K * (1 + x + (|η| + |μ|) * (t : ℝ) + σ * (1 + 4 * (t : ℝ)))) +
      expectedNpv δ Nγ ν X P := by
    intro t
    let M (ω : Ω) : ℝ := sSup ((fun r ↦ |hSetup''.isFilteredBrownian.itoIntegral u r ω|) ''
      Set.Icc 0 t)
    have hM_memLp : MemLp M 2 P :=
      hSetup''.isFilteredBrownian.memLp_sSup_abs_itoIntegral
        hSetup''.ae_continuous_W hu_bi t
    have hM_int : Integrable M P := hM_memLp.integrable one_le_two
    have hM_sq_int : Integrable (fun ω ↦ (M ω) ^ 2) P := hM_memLp.integrable_sq
    have hM_nn : ∀ᵐ ω ∂P, 0 ≤ M ω := by
      filter_upwards [cleanIto_indist hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
        hAdm.leftContinuous_ν] with ω hito
      have hcont : Continuous (fun r ↦ |hSetup''.isFilteredBrownian.itoIntegral u r ω|) :=
        (continuous_cleanIto hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
          hAdm.leftContinuous_ν ω).abs.congr fun r ↦ by rw [hito r]
      exact (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcont).bddAbove ⟨0, ⟨le_rfl,
        bot_le⟩, rfl⟩)
    have hM_int_le : ∫ ω, M ω ∂P ≤ 1 + 4 * (t : ℝ) := by
      have h1 : ∫ ω, M ω ∂P ≤ ∫ ω, (1 + (M ω) ^ 2) ∂P := by
        refine integral_mono_ae hM_int ((integrable_const (1 : ℝ)).add hM_sq_int)
          (.of_forall fun ω ↦ by nlinarith [sq_nonneg (M ω - 1)])
      rw [integral_add (integrable_const (1 : ℝ)) hM_sq_int, integral_const, smul_eq_mul,
        probReal_univ, one_mul] at h1
      have h2 := hSetup''.isFilteredBrownian.integral_sq_sSup_abs_itoIntegral_le
        hSetup''.ae_continuous_W hu_bi t
      have h3 : ∫ p : ℝ≥0 × Ω, (u p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤ (t : ℝ) := by
        have htm : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
          rw [timeMeasure_def, ← nnvolume_def]
        have : IsFiniteMeasure (timeMeasure t) :=
          htm ▸ isFiniteMeasure_restrict.mpr
            (by rw [nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_ne_top)
        have hsq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (u p.1 p.2) ^ 2)
            ((timeMeasure t).prod P) := by
          simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def,
            Function.uncurry_def] using (hu_bi.memLp t).integrable_sq
        have hle1 : ∫ p : ℝ≥0 × Ω, (u p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
            ∫ _ : ℝ≥0 × Ω, (1 : ℝ) ∂((timeMeasure t).prod P) :=
          integral_mono hsq_int (integrable_const 1) fun p ↦ by
            have ha := abs_le_one_of_mem_Icc (hAdm.u_mem_Icc p.1 p.2)
            rw [← sq_abs]; nlinarith [abs_nonneg (u p.1 p.2)]
        rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, ← Set.univ_prod_univ,
          Measure.prod_prod, measure_univ (μ := P), mul_one, htm, Measure.restrict_apply_univ,
          nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hle1
        exact htm ▸ hle1
      linarith
    let Z (ω : Ω) : ℝ := x + (|η| + |μ|) * (t : ℝ) + σ * M ω
    let Y (ω : Ω) : ℝ := K * (1 + Z ω)
    have hZ_m : AEStronglyMeasurable Z P :=
      ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ x + (|η| + |μ|) *
        (t : ℝ)) P).add (hM_int.aestronglyMeasurable.const_mul σ))
    have hY_int : Integrable Y P :=
      (((integrable_const (1 : ℝ)).add ((integrable_const _).add (hM_int.const_mul σ))).const_mul K)
    have hY_int_le : ∫ ω, Y ω ∂P ≤ K * (1 + x + (|η| + |μ|) * (t : ℝ) + σ * (1 + 4 * (t : ℝ))) := by
      have hY_eq : ∫ ω, Y ω ∂P = K * (1 + x + (|η| + |μ|) * (t : ℝ) + σ * ∫ ω, M ω ∂P) := by
        have hY_rw : Y = fun ω ↦ K * ((1 + x + (|η| + |μ|) * (t : ℝ)) + σ * M ω) := by
          ext ω; dsimp only [Y, Z]; ring
        rw [hY_rw, integral_const_mul,
          integral_add (integrable_const (1 + x + (|η| + |μ|) * (t : ℝ))) (hM_int.const_mul σ),
          integral_const, integral_const_mul, smul_eq_mul, probReal_univ, one_mul]
      rw [hY_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hM_int_le hσ.le])
        hK_pos.le
    have hXc_le_Z : ∀ᵐ ω ∂P, ∀ s ≤ t, Xc s ω ≤ Z ω := by
      filter_upwards [cleanIto_indist hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
        hAdm.leftContinuous_ν,
        cleanSurplus_le_cleanContinuousSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u
          hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.nonneg_ν] with ω hito hle_cont s hst
      have h1 := hle_cont s
      rw [cleanContinuousSurplus_apply] at h1
      have hdrift_le : ∫ r in Set.Ioc 0 s, (η - (1 - u r ω) * μ) ∂TauCeti.nnvolume ≤
          (|η| + |μ|) * (t : ℝ) := by
        have hpt : ∀ r ∈ Set.Ioc 0 s, ‖η - (1 - u r ω) * μ‖ ≤ |η| + |μ| := fun r _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_drift_le (hAdm.u_mem_Icc r ω)
        have hnorm := norm_setIntegral_le_of_norm_le_const (by
          rw [TauCeti.nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_lt_top) hpt
        rw [Real.norm_eq_abs, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal] at hnorm
        have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
        calc ∫ r in Set.Ioc 0 s, (η - (1 - u r ω) * μ) ∂TauCeti.nnvolume
          _ ≤ |∫ r in Set.Ioc 0 s, (η - (1 - u r ω) * μ) ∂TauCeti.nnvolume| := le_abs_self _
          _ ≤ (|η| + |μ|) * (s : ℝ) := hnorm
          _ ≤ (|η| + |μ|) * (t : ℝ) := mul_le_mul_of_nonneg_left hst' (by positivity)
      have hito_le : cleanIto hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
          hAdm.leftContinuous_ν s ω ≤ M ω := by
        have hcont : Continuous (fun r ↦ |hSetup''.isFilteredBrownian.itoIntegral u r ω|) :=
          (continuous_cleanIto hγ hSetup hAdm.stronglyPredictable_u hAdm.u_mem_Icc
            hAdm.leftContinuous_ν ω).abs.congr fun r ↦ by rw [hito r]
        rw [hito s]
        exact (le_abs_self _).trans (le_csSup (isCompact_Icc.image hcont).bddAbove
          ⟨s, ⟨bot_le, hst⟩, rfl⟩)
      dsimp only [Z]
      linarith [mul_le_mul_of_nonneg_left hito_le hσ.le]
    let a (m : ℕ) : ℝ := min (x / 2) (1 / ((m : ℝ) + 1))
    let b (m : ℕ) : ℝ := max x ((m : ℝ) + 1)
    let τ (m : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter Xc (Set.Icc (a m) (b m))ᶜ 0
    have ha_pos (m : ℕ) : 0 < a m := lt_min (half_pos hx_pos) (by positivity)
    have hax (m : ℕ) : a m ≤ x := (min_le_left _ _).trans (by linarith)
    have hxb (m : ℕ) : x ≤ b m := le_max_left _ _
    have ha_tend : Tendsto a atTop (𝓝 0) := by
      refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil (2 / x))] with m hm
      have hlt : 1 / ((m : ℝ) + 1) ≤ x / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have h1 : 2 / x < (m : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hm)
        have h2 : 2 < (m : ℝ) * x := (div_lt_iff₀ hx_pos).mp h1
        linarith
      exact (min_eq_right hlt).symm
    have hv_a_tend : Tendsto (fun m ↦ v (a m)) atTop (𝓝 0) := by
      rw [← hv0]
      exact (hv_cont 0 le_rfl).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ha_tend, .of_forall fun m ↦ (ha_pos m).le⟩)
    have htail_int_all (m : ℕ) : Integrable (fun ω ↦ if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) P := by
      have hset : MeasurableSet {ω | (m : ℝ) + 1 ≤ hZ_m.mk Z ω} :=
        measurableSet_le measurable_const hZ_m.stronglyMeasurable_mk.measurable
      refine (hY_int.indicator hset).congr (hZ_m.ae_eq_mk.mono fun ω hω ↦ ?_)
      simp only [Set.indicator, Set.mem_ofPred_eq, ← hω]
    have htail_tend : Tendsto (fun m : ℕ ↦ ∫ ω, (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) ∂P)
        atTop (𝓝 0) := by
      suffices h : Tendsto (fun m : ℕ ↦ ∫ ω, (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) by
        simpa only [integral_zero] using h
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |Y ω|)
        (fun m ↦ (htail_int_all m).aestronglyMeasurable) hY_int.norm ?_ ?_
      · intro m
        exact .of_forall fun ω ↦ by
          by_cases h : (m : ℝ) + 1 ≤ Z ω <;> simp [h, Real.norm_eq_abs]
      · refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (Nat.ceil (max (Z ω) 0))] with m hm
        have hlt : ¬ (m : ℝ) + 1 ≤ Z ω := by
          have h1 : max (Z ω) 0 < (m : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hm)
          linarith [le_max_left (Z ω) 0]
        simp [hlt]
    have hterm_le (m : ℕ) :
        (∫ ω, Real.exp (-δ * (stopPt t (τ m) ω : ℝ)) * v (Xc (stopPt t (τ m) ω) ω) ∂P) ≤
          v (a m) + Real.exp (-δ * (t : ℝ)) * (∫ ω, Y ω ∂P) +
            (∫ ω, (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) ∂P) := by
      have hbd_m := cleanSurplus_bounds_up_to_exit hγ hSetup σ μ η x hAdm.stronglyPredictable_u
        hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.controlledSurplus hAdm.nonneg_ν
        hAdm.ae_ν_le_surplusLeftLimit (ha_pos m).le (hax m) (hxb m)
      have hint_lhs : Integrable (fun ω ↦ Real.exp (-δ * (stopPt t (τ m) ω : ℝ)) *
          v (Xc (stopPt t (τ m) ω) ω)) P := by
        have hm_st : Measurable fun ω ↦ (stopPt t (τ m) ω : ℝ) :=
          (measurable_stopPt (isStoppingTime_hittingAfter_cleanSurplus hγ hSetup σ μ η x
            hAdm.stronglyPredictable_u hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.adapted_ν
            (a m) (b m)) t).mono ((ℋ.ambientNullAugmentation P).rightCont.le t) le_rfl
        have hm_Xc : Measurable fun ω ↦ Xc (stopPt t (τ m) ω) ω :=
          measurable_cleanSurplus_stopPt hγ hSetup σ μ η x hAdm.stronglyPredictable_u
            hAdm.u_mem_Icc hAdm.adapted_ν hAdm.leftContinuous_ν
            (isStoppingTime_hittingAfter_cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u
              hAdm.u_mem_Icc hAdm.leftContinuous_ν hAdm.adapted_ν (a m) (b m)) t
        have hv_c : Continuous (fun y ↦ v (max 0 y)) :=
          hv_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
        have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (-δ * (stopPt t (τ m) ω : ℝ)) *
            v (Xc (stopPt t (τ m) ω) ω)) P :=
          (((Real.continuous_exp.measurable.comp ((measurable_const (a := -δ)).mul hm_st)).mul
            (hv_c.measurable.comp hm_Xc)).aestronglyMeasurable).congr
              (hbd_m.mono fun ω hbd ↦ by
                have hnn := (hbd (stopPt t (τ m) ω) coe_stopPt_le_right).1.1
                dsimp only [Function.comp_def, Pi.mul_apply]
                rw [max_eq_right hnn])
        refine Integrable.mono' (integrable_const (Real.exp (|δ| * (t : ℝ)) * v (b m))) haesm ?_
        filter_upwards [hbd_m] with ω hbd
        have hmem := (hbd (stopPt t (τ m) ω) coe_stopPt_le_right).1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hv_nn _ hmem.1)]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hv_mono_Ici hmem.1 (hx.trans (hxb m)) hmem.2)
          (hv_nn _ hmem.1) (Real.exp_pos _).le
        have h1 : -δ * (stopPt t (τ m) ω : ℝ) ≤ |δ| * (stopPt t (τ m) ω : ℝ) := by
          nlinarith [neg_le_abs δ, NNReal.coe_nonneg (stopPt t (τ m) ω)]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr stopPt_le_left) (abs_nonneg δ))
      have htail_int : Integrable (fun ω ↦ if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) P :=
        htail_int_all m
      have hrhs_int : Integrable (fun ω ↦ v (a m) + Real.exp (-δ * (t : ℝ)) * Y ω +
          (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0)) P :=
        ((integrable_const (v (a m))).add (hY_int.const_mul _)).add htail_int
      have hmono := integral_mono_ae hint_lhs hrhs_int (by
        filter_upwards [hbd_m, hXc_le_Z, hM_nn] with ω hbd hleZ hM0
        have hmem := (hbd (stopPt t (τ m) ω) coe_stopPt_le_right).1
        have hY_nn : 0 ≤ Y ω := by
          dsimp only [Y, Z]; positivity
        have hZ_ge : Xc (stopPt t (τ m) ω) ω ≤ Z ω := hleZ _ stopPt_le_left
        have hv_le_Y : v (Xc (stopPt t (τ m) ω) ω) ≤ Y ω :=
          (hv_lin _ hmem.1).trans (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le)
        have hexp_le1 : Real.exp (-δ * (stopPt t (τ m) ω : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (stopPt t (τ m) ω)])
        have htail_nn : 0 ≤ (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) := by
          split_ifs <;> linarith
        have hva_nn : 0 ≤ v (a m) := hv_nn _ (ha_pos m).le
        have hmid_nn : 0 ≤ Real.exp (-δ * (t : ℝ)) * Y ω :=
          mul_nonneg (Real.exp_pos _).le hY_nn
        by_cases hlt : τ m ω < (t : WithTop ℝ≥0)
        · rcases cleanSurplus_exit_boundary
            (isRightContinuous_cleanSurplus hγ hSetup σ μ η x hAdm.stronglyPredictable_u
              hAdm.u_mem_Icc hAdm.leftContinuous_ν ω) hlt with hlo | hhi
          · have h1 : Real.exp (-δ * (stopPt t (τ m) ω : ℝ)) * v (Xc (stopPt t (τ m) ω) ω) ≤
                v (a m) :=
              (mul_le_of_le_one_left (hv_nn _ hmem.1) hexp_le1).trans
                (hv_mono_Ici hmem.1 (ha_pos m).le hlo)
            linarith
          · have hZm : (m : ℝ) + 1 ≤ Z ω := (le_max_right x ((m : ℝ) + 1)).trans (hhi.trans hZ_ge)
            rw [ite_eq_left hZm]
            have h1 : Real.exp (-δ * (stopPt t (τ m) ω : ℝ)) * v (Xc (stopPt t (τ m) ω) ω) ≤
                Y ω :=
              (mul_le_of_le_one_left (hv_nn _ hmem.1) hexp_le1).trans hv_le_Y
            linarith
        · have hst_eq : stopPt t (τ m) ω = t := stopPt_eq_self_iff.mpr (not_lt.mp hlt)
          rw [hst_eq]
          have h1 : Real.exp (-δ * (t : ℝ)) * v (Xc t ω) ≤ Real.exp (-δ * (t : ℝ)) * Y ω :=
            mul_le_mul_of_nonneg_left (hst_eq ▸ hv_le_Y) (Real.exp_pos _).le
          linarith)
      have hrhs_eq : (∫ ω, (v (a m) + Real.exp (-δ * (t : ℝ)) * Y ω +
          (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0)) ∂P) =
          v (a m) + Real.exp (-δ * (t : ℝ)) * (∫ ω, Y ω ∂P) +
            (∫ ω, (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) ∂P) := by
        rw [integral_add (f := fun ω ↦ v (a m) + Real.exp (-δ * (t : ℝ)) * Y ω)
          (g := fun ω ↦ if (m : ℝ) + 1 ≤ Z ω then Y ω else 0)
          ((integrable_const (v (a m))).add (hY_int.const_mul _)) htail_int,
          integral_add (f := fun _ ↦ v (a m))
            (g := fun ω ↦ Real.exp (-δ * (t : ℝ)) * Y ω)
            (integrable_const (v (a m))) (hY_int.const_mul _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
      exact hrhs_eq ▸ hmono
    have hdiv_le (m : ℕ) :
        (∫ ω, ∫ s in Set.Ioc 0 (stopPt t (τ m) ω), Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω) ∂P) ≤
          expectedNpv δ Nγ ν X P := by
      rw [expectedNpv_def]
      have hdiv_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t (τ m) ω),
          Real.exp (-δ * (s : ℝ)) * ν s ω ∂(Nγ ω)) P :=
        (discounted_ito_expectation_stopped_eps hγ hSetup δ σ μ η x hAdm.controlledSurplus
          hAdm.stronglyPredictable_u hAdm.u_mem_Icc hAdm.adapted_ν hAdm.leftContinuous_ν
          hAdm.nonneg_ν hAdm.ae_ν_le_surplusLeftLimit (ha_pos m).le (hax m) (hxb m) hv_c2
          zero_lt_one t).2.1
      refine integral_mono_ae hdiv_int hF_int ?_
      filter_upwards [hS_int_ae,
        cleanSurplus_ae_eq hγ hSetup σ μ η x hAdm.stronglyPredictable_u hAdm.u_mem_Icc
          hAdm.leftContinuous_ν hAdm.controlledSurplus] with ω hS_int hX_eq
      have hsub : Set.Ioc 0 (stopPt t (τ m) ω) ⊆
          {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ ruinTime X ω} := by
        intro s hs
        have hle_τ : (s : WithTop ℝ≥0) ≤ τ m ω :=
          (WithTop.coe_le_coe.mpr hs.2).trans coe_stopPt_le_right
        have hruin_eq : ruinTime Xc ω = ruinTime X ω := by simp only [Xc, ruinTime_def, hX_eq]
        exact ⟨hs.1, hruin_eq ▸ hle_τ.trans
          (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hAdm.stronglyPredictable_u
            hAdm.u_mem_Icc hAdm.leftContinuous_ν (ha_pos m).le ω)⟩
      exact setIntegral_mono_set hS_int
        (.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (hAdm.nonneg_ν s ω))
        (Eventually.of_forall hsub)
    have hbound (m : ℕ) : v x ≤ v (a m) + Real.exp (-δ * (t : ℝ)) * (∫ ω, Y ω ∂P) +
        (∫ ω, (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) ∂P) + expectedNpv δ Nγ ν X P := by
      have heq := ver5_barrier_eq hγ hSetup hσ hη hημ hv_hjb hv_c2 hv_cont hv_mono hv_conc2
        hv_ratio hxγ_ne hbγ_ne hBar (ha_pos m) (hax m) (hxb m) t
      linarith [hterm_le m, hdiv_le m]
    have hlim_m : Tendsto (fun m : ℕ ↦ v (a m) + Real.exp (-δ * (t : ℝ)) * (∫ ω, Y ω ∂P) +
        (∫ ω, (if (m : ℝ) + 1 ≤ Z ω then Y ω else 0) ∂P) + expectedNpv δ Nγ ν X P)
        atTop (𝓝 (0 + Real.exp (-δ * (t : ℝ)) * (∫ ω, Y ω ∂P) + 0 + expectedNpv δ Nγ ν X P)) :=
      ((hv_a_tend.add tendsto_const_nhds).add htail_tend).add tendsto_const_nhds
    have hle_t := ge_of_tendsto' hlim_m hbound
    have hmul_le := mul_le_mul_of_nonneg_left hY_int_le (Real.exp_pos (-δ * (t : ℝ))).le
    linarith
  have ht_tend : Tendsto (fun n : ℕ ↦ Real.exp (-δ * (n : ℝ)) *
      (K * (1 + x + (|η| + |μ|) * (n : ℝ) + σ * (1 + 4 * (n : ℝ)))) +
      expectedNpv δ Nγ ν X P) atTop (𝓝 (0 + expectedNpv δ Nγ ν X P)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have hlin : ∀ n : ℕ, Real.exp (-δ * (n : ℝ)) *
        (K * (1 + x + (|η| + |μ|) * (n : ℝ) + σ * (1 + 4 * (n : ℝ)))) =
        (K * (1 + x + σ)) * Real.exp (-(δ * (n : ℝ))) +
        (K * (|η| + |μ| + 4 * σ) / δ) * ((δ * (n : ℝ)) * Real.exp (-(δ * (n : ℝ)))) := fun n ↦ by
      rw [neg_mul]; field_simp [hδ.ne']; ring
    simp_rw [hlin]
    have hδn : Tendsto (fun n : ℕ ↦ δ * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun n : ℕ ↦ (K * (1 + x + σ)) * Real.exp (-(δ * (n : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K * (1 + x + σ))).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hδn)
    have ht2 : Tendsto (fun n : ℕ ↦ (K * (|η| + |μ| + 4 * σ) / δ) *
        ((δ * (n : ℝ)) * Real.exp (-(δ * (n : ℝ))))) atTop (𝓝 0) := by
      have hxe := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hδn
      simp only [Function.comp_def, pow_one] at hxe
      simpa using (tendsto_const_nhds (x := K * (|η| + |μ| + 4 * σ) / δ)).mul hxe
    simpa using ht1.add ht2
  simpa using ge_of_tendsto' ht_tend fun n ↦ hstep (n : ℝ≥0)

/-- **Verification Theorem (Theorem 2.3 / `\eqref{ver0}`)**: on a filtered Brownian--Poisson setup
whose initial `\sigma`-algebra contains all `P`-null sets, any `C^2` concave increasing solution `v`
to the HJB equation satisfying the hypotheses of Proposition 2.2 (`p1`) equals the value function
`V(x)` for every `x \ge 0`, and there exists an optimal periodic-classical barrier strategy
`\pi^{b_\gamma} = (u^{b_\gamma}, L^{b_\gamma})` realizing `V^{b_\gamma}(x) = v(x) = V(x)`. -/
theorem ver0 {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0}
    {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0)
    (hv_ratio : AntitoneOn (fun y ↦ deriv v y / deriv (deriv v) y) (Set.Ioi 0))
    (hxγ_ne : {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty)
    (hbγ_ne : {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty) {x : ℝ} (hx : 0 ≤ x) :
    valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v
          (maxRetentionThreshold σ μ v) (dividendBarrierThreshold v) u ν X ∧
        expectedNpv δ Nγ ν X P = v x ∧
        expectedNpv δ Nγ ν X P = valueFunction ℋ W Nγ P δ σ μ η x := by
  obtain ⟨u, ν, X, hBar, _⟩ := exists_isPeriodicBarrierStrategy hγ hSetup hComplete hδ hσ hη hημ
    hx hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne
    (dividendBarrierThreshold_nonneg hbγ_ne) rfl
  have hnpv_eq : expectedNpv δ Nγ ν X P = v x :=
    expectedNpv_barrier_eq_of_isHjbSolution hγ hSetup hδ hσ hη hημ hx hv_hjb hv_c2 hv_cont
      hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne hBar
  have hV_le : valueFunction ℋ W Nγ P δ σ μ η x ≤ v x :=
    valueFunction_le_of_isHjbSolution hγ hSetup hx hv_hjb hv_c2 hv_cont hv_mono hv_conc2
  have hV_ge : expectedNpv δ Nγ ν X P ≤ valueFunction ℋ W Nγ P δ σ μ η x := by
    rw [valueFunction_def]
    refine le_csSup ?_ ⟨u, ν, X, hBar.isAdmissible, rfl⟩
    exact ⟨v x, by rintro _ ⟨u', ν', X', hAdm', rfl⟩; exact
      (expectedNpv_le_of_isHjbSolution hγ hSetup hx hAdm' hv_hjb hv_c2 hv_cont hv_mono hv_conc2).2⟩
  have hV_eq : valueFunction ℋ W Nγ P δ σ μ η x = v x := le_antisymm hV_le (hnpv_eq ▸ hV_ge)
  exact ⟨hV_eq, u, ν, X, hBar, hnpv_eq, hnpv_eq.trans hV_eq.symm⟩

/-- **Verification Theorem on the ambient null augmentation**: removes the explicit completeness
assumption on `ℋ 0` by passing to `ℋ.ambientNullAugmentation P`. -/
theorem ver0_ambientNullAugmentation {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0)
    (hv_ratio : AntitoneOn (fun y ↦ deriv v y / deriv (deriv v) y) (Set.Ioi 0))
    (hxγ_ne : {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty)
    (hbγ_ne : {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty) {x : ℝ} (hx : 0 ≤ x) :
    valueFunction (ℋ.ambientNullAugmentation P) W Nγ P δ σ μ η x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy (ℋ.ambientNullAugmentation P) W Nγ P σ μ η x v
          (maxRetentionThreshold σ μ v) (dividendBarrierThreshold v) u ν X ∧
        expectedNpv δ Nγ ν X P = v x ∧
        expectedNpv δ Nγ ν X P = valueFunction (ℋ.ambientNullAugmentation P) W Nγ P δ σ μ η x :=
  ver0 hγ hSetup.ambientNullAugmentation
    (fun _ hAm hA0 ↦ ℋ.measurableSet_ambientNullAugmentation_of_null P 0 hAm hA0)
    hδ hσ hη hημ hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne hx

/-- **Non-vacuity of Theorem 2.3 on the canonical Brownian--Poisson probability space**: for every
`\gamma > 0`, there exists a nontrivial filtered probability space carrying an independent Brownian
motion `W` and intensity-`\gamma` Poisson process `N^\gamma` on which Theorem 2.3 holds. -/
theorem ver0_on_canonicalSetup {γ : ℝ≥0} (hγ : 0 < γ)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ y > 0, deriv (deriv v) y < 0)
    (hv_ratio : AntitoneOn (fun y ↦ deriv v y / deriv (deriv v) y) (Set.Ioi 0))
    (hxγ_ne : {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty)
    (hbγ_ne : {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℋ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (Nγ : Ω → Measure ℝ≥0) (P : @Measure Ω mΩ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧ ℋ.IsRightContinuous ∧
      IsBrownianPoissonSetup ℋ W Nγ γ P ∧
      ∀ x ≥ 0, valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
        ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v
            (maxRetentionThreshold σ μ v) (dividendBarrierThreshold v) u ν X ∧
          expectedNpv δ Nγ ν X P = v x := by
  obtain ⟨Ω, mΩ, ℋ, W, Nγ, P, hNontriv, hProb, hRC, hComp, hSetup⟩ := exists_brownianPoissonSetup γ
  refine ⟨Ω, mΩ, ℋ, W, Nγ, P, hNontriv, hProb, hRC, hSetup, fun x hx ↦ ?_⟩
  obtain ⟨hV, u, ν, X, hBar, hNpv, _⟩ :=
    ver0 hγ hSetup hComp hδ hσ hη hημ hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio
      hxγ_ne hbγ_ne hx
  exact ⟨hV, u, ν, X, hBar, hNpv⟩

end BarrierEquality

end Papers.arxiv_2312_17131

end
