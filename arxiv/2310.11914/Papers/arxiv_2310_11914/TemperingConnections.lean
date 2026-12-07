module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Francesca R. Crucinio, Anna
   Korba, "A connection between Tempering and Entropic Mirror Descent", arXiv:2310.11914 (v3),
   https://arxiv.org/abs/2310.11914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_11914.Defs
public import Papers.arxiv_2310_11914.ExamplesAndAlgorithms
public import Papers.arxiv_2310_11914.MirrorDescentRate
public import Papers.arxiv_2310_11914.TemperingFDivergence
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Tempering–Mirror Descent Bridges, Scaling Corollaries, and Sign Errata

Cross-module synthesis for *A connection between Tempering and Entropic Mirror Descent*
(`arXiv:2310.11914v3`) under standard Lean axioms:

* Dual-to-primal equivalence (`eq:prox_algo` ↔ `eq:dual_iter`), KL descent (`eq:kl_decrease`)
  from both `IsMirrorDescentStep` and multiplicative KL updates, `n = 0` variational equivalence,
  Figure 1 `C_n ≤ 1 - λ_n` rate bound, derivation of `eq:rate_KL_upper_bound_lambda` via
  `prop_rate_md`, Pinsker TV rate, and sharp asymptotic convergence `∏ (1 - γ_k) → 0` under
  divergence of `∑ γ_k` (plus a Gaussian counterexample for summable step sizes).
* Adaptive `Θ(d^{1/2})` step-count scaling (`eq:lambda_sequence`), `d`-dimensional isotropic
  Gaussian Fisher information (`sub:examples_sequences`), non-differentiability of `|t - 1|` at `1`
  (`sec:relevant_work`), and safe-mixture normalization (`alg:srais`, Remark 3).
* Genuine-carrier Gaussian counterexamples for the Section 5 KL-integral sign reversal and
  Appendix E lower-limit derivative sign omission.
-/

open MeasureTheory Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11914

public section

noncomputable section

section MirrorDescentTemperingBridges

variable {α : Type*} [MeasurableSpace α]

/-- Dual-to-primal mirror descent equivalence (`eq:prox_algo` ↔ `eq:dual_iter`): if `μNext`
satisfies the dual update `llr μNext ref - llr μCurr ref = -γ * gradF μCurr - c` a.e. w.r.t.
`μNext` and every `ν ∈ C`, then `μNext` satisfies `IsMirrorDescentStep` for `negEntropy ref`. -/
theorem isMirrorDescentStep_of_dual_iter {ref : Measure α} [SigmaFinite ref]
    {F : Measure α → ℝ} {gradF : Measure α → α → ℝ} {C : Set (Measure α)}
    {γ c : ℝ} {μCurr μNext : Measure α}
    (hγ : 0 < γ) (hNextC : μNext ∈ C) (hNextProb : IsProbabilityMeasure μNext)
    (hCProb : ∀ ν ∈ C, IsProbabilityMeasure ν)
    (hC_Next : ∀ ν ∈ C, ν ≪ μNext)
    (hdual_next : ∀ᵐ x ∂μNext, llr μNext ref x - llr μCurr ref x = -γ * gradF μCurr x - c)
    (hdual_C : ∀ ν ∈ C, ∀ᵐ x ∂ν, llr μNext ref x - llr μCurr ref x = -γ * gradF μCurr x - c)
    (hF_next : Integrable (gradF μCurr) μNext)
    (hF_C : ∀ ν ∈ C, Integrable (gradF μCurr) ν)
    (hφ_next_next : Integrable (llr μNext ref) μNext)
    (hφ_curr_next : Integrable (llr μCurr ref) μNext)
    (hφ_self_C : ∀ ν ∈ C, Integrable (llr ν ref) ν)
    (hφ_next_C : ∀ ν ∈ C, Integrable (llr μNext ref) ν)
    (hφ_curr_C : ∀ ν ∈ C, Integrable (llr μCurr ref) ν)
    (hC_ref : ∀ ν ∈ C, ν ≪ ref) :
    IsMirrorDescentStep F (negEntropy ref) gradF (fun m x ↦ llr m ref x) C γ μCurr μNext := by
  rw [isMirrorDescentStep_iff]
  refine ⟨hNextC, fun ν hν ↦ ?_⟩
  have hνProb := hCProb ν hν
  have hid := three_point_prox_of_dual_iter (φ := negEntropy ref) (gradF := gradF)
    (gradφ := fun m x ↦ llr m ref x) hγ (by simp) (hdual_C ν hν) hdual_next
    (hF_C ν hν) hF_next (hφ_next_C ν hν) (hφ_curr_C ν hν) hφ_next_next hφ_curr_next
  have hB : 0 ≤ bregmanDivOn (negEntropy ref) (fun x ↦ llr μNext ref x) ν μNext := by
    rw [bregmanDivOn_negEntropy_eq_toReal_klDiv (hC_Next ν hν) (hC_ref ν hν)
      (hφ_self_C ν hν) (hφ_next_C ν hν)]
    exact ENNReal.toReal_nonneg
  have hB' : 0 ≤ γ⁻¹ * bregmanDivOn (negEntropy ref) (fun x ↦ llr μNext ref x) ν μNext :=
    mul_nonneg (inv_nonneg.mpr hγ.le) hB
  linarith

/-- One-step KL descent inequality (`eq:kl_decrease` and Section 5): for an entropic mirror
descent step with `0 < γ ≤ 1` on `F(μ) = (klDiv μ π).toReal` and `φ = negEntropy ref`,
`0 ≤ KL(μCurr | μNext) ≤ KL(μCurr | π) - KL(μNext | π)`. -/
theorem klDiv_decrease_of_mirrorDescent {ref π μCurr μNext : Measure α}
    [SigmaFinite ref] [IsProbabilityMeasure π] {C : Set (Measure α)} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hCurr : μCurr ∈ C)
    (hC_seg : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ε) • μNext + ENNReal.ofReal ε • μCurr ∈ C)
    (hC_prob : ∀ m ∈ C, IsProbabilityMeasure m)
    (hC_ref : ∀ m ∈ C, m ≪ ref) (hC_π : ∀ m ∈ C, m ≪ π)
    (hC_mut : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≪ m₂)
    (hint_ref : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ ref) m₁)
    (hint_π : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ π) m₁)
    (hφ_var : HasFirstVariationOn (negEntropy ref) C μNext (fun x ↦ llr μNext ref x))
    (hstep : IsMirrorDescentStep (fun m ↦ (klDiv m π).toReal) (negEntropy ref)
      (fun m x ↦ llr m π x) (fun m x ↦ llr m ref x) C γ μCurr μNext) :
    0 ≤ (klDiv μCurr μNext).toReal ∧
      (klDiv μCurr μNext).toReal ≤ (klDiv μCurr π).toReal - (klDiv μNext π).toReal := by
  have hNext : μNext ∈ C := hstep.1
  have := hC_prob μCurr hCurr
  have := hC_prob μNext hNext
  have hSmooth := isRelativelySmoothOn_klDiv_negEntropy hC_prob hC_ref hC_π hC_mut
    (fun m₁ hm₁ m₂ hm₂ ↦ hint_ref m₁ hm₁ m₂ hm₂) hint_π
  have h3pt := three_point_ineq_mirrorDescentStep hγ0 hCurr hstep hC_seg hφ_var
    (hint_π μNext hNext μCurr hCurr) (hint_π μCurr hCurr μCurr hCurr)
    (hint_ref μCurr hCurr μNext hNext) (hint_ref μCurr hCurr μCurr hCurr)
    (hint_ref μNext hNext μNext hNext) (hint_ref μNext hNext μCurr hCurr)
  have hB_nc : 0 ≤ bregmanDivOn (negEntropy ref) (fun x ↦ llr μCurr ref x) μNext μCurr := by
    rw [bregmanDivOn_negEntropy_eq_toReal_klDiv (hC_mut μNext hNext μCurr hCurr)
      (hC_ref μNext hNext) (hint_ref μNext hNext μNext hNext)
      (hint_ref μNext hNext μCurr hCurr)]
    exact ENNReal.toReal_nonneg
  have hdesc := step_three_point_descent hSmooth hCurr hNext hγ0 (by linarith) hB_nc h3pt
  have hself := step_descent_self (F := fun m ↦ (klDiv m π).toReal) (φ := negEntropy ref)
    (gradF := fun m x ↦ llr m π x) (gradφ := fun m x ↦ llr m ref x) hdesc
  rw [bregmanDivOn_negEntropy_eq_toReal_klDiv (hC_mut μCurr hCurr μNext hNext)
    (hC_ref μCurr hCurr) (hint_ref μCurr hCurr μCurr hCurr)
    (hint_ref μCurr hCurr μNext hNext)] at hself
  have hnn : 0 ≤ (klDiv μCurr μNext).toReal := ENNReal.toReal_nonneg
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
  exact ⟨hnn, by nlinarith⟩

/-- One-step KL descent inequality (`eq:kl_decrease` and Section 5) directly from the
multiplicative entropic mirror descent / tempering step `μNext ∝ μCurr^(1 - γ) * π^γ` with
`0 < γ ≤ 1`: `0 ≤ KL(μCurr | μNext) ≤ KL(μCurr | π) - KL(μNext | π)`. -/
theorem klDiv_decrease_of_kl_step {ref π μCurr μNext : Measure α}
    [SigmaFinite ref] [IsProbabilityMeasure π] [IsProbabilityMeasure μCurr]
    [IsProbabilityMeasure μNext] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hπ_ref : π ≪ ref) (hCurr_π : μCurr ≪ π) (hNext_π : μNext ≪ π)
    (hπ_Curr : π ≪ μCurr) (hπ_Next : π ≪ μNext)
    (hint_ref : ∀ m₁ m₂, (m₁ = π ∨ m₁ = μCurr ∨ m₁ = μNext) →
      (m₂ = π ∨ m₂ = μCurr ∨ m₂ = μNext) → Integrable (llr m₁ ref) m₂)
    (hstep : ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μNext.rnDeriv ref x).toReal =
      Z * (μCurr.rnDeriv ref x).toReal ^ (1 - γ) * (π.rnDeriv ref x).toReal ^ γ)) :
    0 ≤ (klDiv μCurr μNext).toReal ∧
      (klDiv μCurr μNext).toReal ≤ (klDiv μCurr π).toReal - (klDiv μNext π).toReal := by
  let C : Set (Measure α) := {m | m = π ∨ m = μCurr ∨ m = μNext}
  have hπC : π ∈ C := Or.inl rfl
  have hCurrC : μCurr ∈ C := Or.inr (Or.inl rfl)
  have hNextC : μNext ∈ C := Or.inr (Or.inr rfl)
  have hC_prob : ∀ m ∈ C, IsProbabilityMeasure m :=
    fun _ h ↦ h.elim (· ▸ inferInstance) fun h' ↦ h'.elim (· ▸ inferInstance) (· ▸ inferInstance)
  have hC_π : ∀ m ∈ C, m ≪ π :=
    fun _ h ↦ h.elim (· ▸ .rfl) fun h' ↦ h'.elim (· ▸ hCurr_π) (· ▸ hNext_π)
  have hπ_C : ∀ m ∈ C, π ≪ m :=
    fun _ h ↦ h.elim (· ▸ .rfl) fun h' ↦ h'.elim (· ▸ hπ_Curr) (· ▸ hπ_Next)
  have hC_ref : ∀ m ∈ C, m ≪ ref := fun m hm ↦ (hC_π m hm).trans hπ_ref
  have hC_mut : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≪ m₂ := fun m₁ hm₁ m₂ hm₂ ↦
    (hC_π m₁ hm₁).trans (hπ_C m₂ hm₂)
  have hC_int_π : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ π) m₁ := fun m₁ hm₁ m₂ hm₂ ↦ by
    have := hC_prob m₁ hm₁; have := hC_prob m₂ hm₂
    refine ((hint_ref m₂ m₁ hm₂ hm₁).sub (hint_ref π m₁ hπC hm₁)).congr ?_
    filter_upwards [hC_mut m₁ hm₁ m₂ hm₂ (TauCeti.llr_add_llr (hC_π m₂ hm₂) (hC_ref m₂ hm₂))]
      with x hx
    exact (eq_sub_of_add_eq hx).symm
  have hSmooth := isRelativelySmoothOn_klDiv_negEntropy hC_prob hC_ref hC_π hC_mut
    (fun m₁ hm₁ m₂ hm₂ ↦ hint_ref m₂ m₁ hm₂ hm₁) hC_int_π
  obtain ⟨Z, hZ, hZs⟩ := hstep
  have hB_nc : 0 ≤ bregmanDivOn (negEntropy ref) (fun x ↦ llr μCurr ref x) μNext μCurr := by
    rw [bregmanDivOn_negEntropy_eq_toReal_klDiv (hC_mut μNext hNextC μCurr hCurrC)
      (hC_ref μNext hNextC) (hint_ref μNext μNext hNextC hNextC)
      (hint_ref μCurr μNext hCurrC hNextC)]
    exact ENNReal.toReal_nonneg
  have h3pt := three_point_prox_of_dual_iter (φ := negEntropy ref)
    (gradF := fun m x ↦ llr m π x) (gradφ := fun m x ↦ llr m ref x) hγ0 (by simp)
    (dual_iter_of_kl_rnDeriv_toReal_ae hZ (hC_mut μCurr hCurrC μCurr hCurrC) hCurr_π hCurr_π
      (hC_ref μCurr hCurrC) hπ_ref hZs)
    (dual_iter_of_kl_rnDeriv_toReal_ae hZ (hC_mut μNext hNextC μCurr hCurrC) hNext_π hCurr_π
      (hC_ref μCurr hCurrC) hπ_ref hZs)
    (hC_int_π μCurr hCurrC μCurr hCurrC) (hC_int_π μNext hNextC μCurr hCurrC)
    (hint_ref μNext μCurr hNextC hCurrC) (hint_ref μCurr μCurr hCurrC hCurrC)
    (hint_ref μNext μNext hNextC hNextC) (hint_ref μCurr μNext hCurrC hNextC)
  have hdesc := step_three_point_descent hSmooth hCurrC hNextC hγ0 (by linarith) hB_nc h3pt.le
  have hself := step_descent_self (F := fun m ↦ (klDiv m π).toReal) (φ := negEntropy ref)
    (gradF := fun m x ↦ llr m π x) (gradφ := fun m x ↦ llr m ref x) hdesc
  rw [bregmanDivOn_negEntropy_eq_toReal_klDiv (hC_mut μCurr hCurrC μNext hNextC)
    (hC_ref μCurr hCurrC) (hint_ref μCurr μCurr hCurrC hCurrC)
    (hint_ref μNext μCurr hNextC hCurrC)] at hself
  have hnn : 0 ≤ (klDiv μCurr μNext).toReal := ENNReal.toReal_nonneg
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
  exact ⟨hnn, by nlinarith⟩

/-- First mirror descent step equivalence (`main_arxiv.tex:520-522`): for `0 < λ` and finite
KL divergences, `(1 - λ) KL(μ | μ₀) + λ KL(μ | π)` matches the `n = 0` mirror descent proximal
objective up to a `μ`-independent constant. -/
theorem weighted_klDiv_eq_mirrorDescentStep_zero {π μ₀ μ : Measure α}
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hμμ₀ : μ ≪ μ₀) (hμπ : μ ≪ π) (hμ₀π : μ₀ ≪ π) {lam : ℝ} (hlam : 0 < lam)
    (h_int_μμ₀ : Integrable (llr μ μ₀) μ) (h_int_μ₀π_μ : Integrable (llr μ₀ π) μ) :
    (1 - lam) * (klDiv μ μ₀).toReal + lam * (klDiv μ π).toReal =
      lam * ((klDiv μ₀ π).toReal + (∫ x, llr μ₀ π x ∂μ - ∫ x, llr μ₀ π x ∂μ₀) +
        lam⁻¹ * (klDiv μ μ₀).toReal) +
        lam * (∫ x, llr μ₀ π x ∂μ₀ - (klDiv μ₀ π).toReal) := by
  rw [toReal_klDiv_of_measure_eq hμμ₀ (by simp), toReal_klDiv_of_measure_eq hμπ (by simp),
    toReal_klDiv_of_measure_eq hμ₀π (by simp)]
  have hae : llr μ π =ᵐ[μ] fun x ↦ llr μ μ₀ x + llr μ₀ π x :=
    (TauCeti.llr_add_llr hμμ₀ hμπ).symm
  rw [integral_congr_ae hae, integral_add h_int_μμ₀ h_int_μ₀π_μ]
  field_simp [hlam.ne']; ring

/-- General schedule rate bound matching Figure 1 (`fig:rates`): `rateCoeffGeneral 1 γ n ≤ 1 - λ_n`
where `λ_n = scheduleOfStepSize γ n`. -/
theorem rateCoeffGeneral_le_one_sub_scheduleOfStepSize {γ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1) :
    rateCoeffGeneral 1 γ n ≤ 1 - scheduleOfStepSize γ n := by
  rw [one_sub_scheduleOfStepSize]; exact rateCoeffGeneral_le_prod hn hγ

/-- Schedule-indexed Figure 1 bound (`main_arxiv.tex:354, 364`):
`rateCoeffGeneral 1 (stepSizeOfSchedule lam) n ≤ 1 - lam n`. -/
theorem rateCoeffGeneral_stepSizeOfSchedule_le_one_sub {lam : ℕ → ℝ} {n : ℕ}
    (h0 : lam 0 = 0) (hn : 1 ≤ n)
    (hmono : ∀ k ∈ Finset.Icc 1 n, lam (k - 1) < lam k ∧ lam k < 1) :
    rateCoeffGeneral 1 (stepSizeOfSchedule lam) n ≤ 1 - lam n := by
  have hγ : ∀ k ∈ Finset.Icc 1 n, 0 < stepSizeOfSchedule lam k ∧ stepSizeOfSchedule lam k < 1 :=
    fun k hk ↦ by
      have hk1 : (k - 1) < n := by rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; omega
      have hprev : lam (k - 1) < 1 := by
        rcases eq_or_ne (k - 1) 0 with hkz | hkz
        · rw [hkz, h0]; exact zero_lt_one
        · exact (hmono (k - 1) (Finset.mem_Icc.mpr ⟨by omega, hk1.le⟩)).2
      exact (stepSizeOfSchedule_lt_one_iff hprev).mpr (hmono k hk)
  have h1 := rateCoeffGeneral_le_one_sub_scheduleOfStepSize hn hγ
  rwa [scheduleOfStepSize_stepSizeOfSchedule h0 fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hkz
    · rw [h0]; norm_num
    · exact (hmono k (Finset.mem_Icc.mpr ⟨by omega, hk.le⟩)).2.ne] at h1

private lemma ac_of_ae_rnDeriv_pos {π μ₀ : Measure α}
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) : μ₀ ≪ π := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hπs ↦ ?_
  have hle : ∫⁻ x in s, π.rnDeriv μ₀ x ∂μ₀ ≤ π s := Measure.setLIntegral_rnDeriv_le s
  rw [hπs, nonpos_iff_eq_zero, lintegral_eq_zero_iff (Measure.measurable_rnDeriv π μ₀)] at hle
  have hzero : ∀ᵐ x ∂μ₀, x ∈ s → π.rnDeriv μ₀ x = 0 :=
    (ae_restrict_iff' hs).mp hle
  have hnot : ∀ᵐ x ∂μ₀, x ∉ s := by
    filter_upwards [hpos, hzero] with x hx_pos hx_z hxs
    exact hx_pos.ne' (hx_z hxs)
  exact measure_mono_null (show s ⊆ {x | ¬ x ∉ s} from fun x hx hxn ↦ hxn hx) (ae_iff.mp hnot)

/-- Derivation of `eq:rate_KL_upper_bound_lambda` (`main_arxiv.tex:238-241`) directly via
Proposition 1 (`prop_rate_md`) and the tempering/mirror-descent correspondence. -/
theorem klDiv_temperedMeasure_target_le_via_prop_rate_md {π μ₀ : Measure α}
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] {lam : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (h0 : lam 0 = 0) (hle : lam 1 ≤ lam n)
    (hmono : ∀ k ∈ Finset.Icc 1 n, lam (k - 1) < lam k ∧ lam k < 1)
    (hπ_μ₀ : π ≪ μ₀) (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x)
    (hIntExp : ∀ k ≤ n, Integrable (fun x ↦ Real.exp (lam k * logDensityRatio π μ₀ x)) μ₀)
    (hint_μ₀ : ∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = temperedMeasure π μ₀ (lam k)) →
      (m₂ = π ∨ ∃ k ≤ n, m₂ = temperedMeasure π μ₀ (lam k)) →
      Integrable (llr m₁ μ₀) m₂) :
    (klDiv (temperedMeasure π μ₀ (lam n)) π).toReal ≤
      (lam 1)⁻¹ * (1 - lam n) * (klDiv π μ₀).toReal := by
  let γ : ℕ → ℝ := stepSizeOfSchedule lam
  let μ : ℕ → Measure α := fun k ↦ temperedMeasure π μ₀ (lam k)
  have hprev_lt : ∀ k ∈ Finset.Icc 1 n, lam (k - 1) < 1 := fun k hk ↦ by
    rcases eq_or_ne (k - 1) 0 with hkz | hkz
    · rw [hkz, h0]; exact zero_lt_one
    · exact (hmono (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by
        rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; omega⟩)).2
  have hγ_bd : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1 := fun k hk ↦
    (stepSizeOfSchedule_lt_one_iff (hprev_lt k hk)).mpr (hmono k hk)
  have hprob : ∀ k ≤ n, IsProbabilityMeasure (μ k) := fun k hk ↦
    isProbabilityMeasure_temperedMeasure (hIntExp k hk)
  have hμ₀_π : μ₀ ≪ π := ac_of_ae_rnDeriv_pos hpos
  have hμ_π : ∀ k ≤ n, μ k ≪ π := fun k _ ↦
    (temperedMeasure_absolutelyContinuous π μ₀ (lam k)).trans hμ₀_π
  have hπ_μ : ∀ k ≤ n, π ≪ μ k := fun k hk ↦ by
    dsimp only [μ]
    rw [temperedMeasure_eq_tilted (hIntExp k hk)]
    exact hπ_μ₀.trans (absolutelyContinuous_tilted (hIntExp k hk))
  have hstep : ∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂μ₀, ((μ (k + 1)).rnDeriv μ₀ x).toReal =
      Z * ((μ k).rnDeriv μ₀ x).toReal ^ (1 - γ (k + 1)) * (π.rnDeriv μ₀ x).toReal ^ γ (k + 1) :=
    fun k hk ↦ by
      have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
      have h1k : 1 - lam k ≠ 0 := sub_ne_zero.mpr (hprev_lt (k + 1) hk1).ne'
      have hrec : 1 - lam (k + 1) = (1 - γ (k + 1)) * (1 - lam k) := by
        simp only [γ, stepSizeOfSchedule_apply, Nat.add_sub_cancel]; field_simp [h1k]; ring
      let Z : ℝ := Real.exp (-(logPartition π μ₀ (lam (k + 1)) -
        (1 - γ (k + 1)) * logPartition π μ₀ (lam k)))
      refine ⟨Z, Real.exp_pos _, ?_⟩
      filter_upwards [rnDeriv_temperedMeasure_mul_rpow hpos hrec (hIntExp k hk.le)
        (hIntExp (k + 1) hk)] with x hx
      dsimp only [μ]
      rw [mul_assoc, hx, ← mul_assoc, show Z * Real.exp (logPartition π μ₀ (lam (k + 1)) -
        (1 - γ (k + 1)) * logPartition π μ₀ (lam k)) = 1 by
          simp only [Z, ← Real.exp_add, neg_add_cancel, Real.exp_zero], one_mul]
  have hrate := prop_rate_md (ref := μ₀) (π := π) (μ := μ) (n := n) (γ := γ) hn hγ_bd hprob
    hπ_μ₀ hμ_π hπ_μ hint_μ₀ hstep
  have hlam1_pos : 0 < lam 1 := by
    have := (hmono 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)).1; rwa [h0] at this
  have hlamn_pos : 0 < lam n := lt_of_lt_of_le hlam1_pos hle
  have hlam_ne : ∀ k ∈ Finset.Icc 1 n, lam k ≠ 1 := fun k hk ↦ (hmono k hk).2.ne
  rw [rateCoeffGeneral_div_stepSizeOfSchedule_one h0 hlam_ne hlam1_pos.ne' hlamn_pos.ne'] at hrate
  rw [show μ 0 = μ₀ by simp [μ, h0, temperedMeasure_zero]] at hrate
  have hle_coeff : (1 - lam n) / lam n ≤ (lam 1)⁻¹ * (1 - lam n) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam1_pos hle)
      (sub_nonneg.mpr (hmono n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).2.le)
  exact hrate.trans (mul_le_mul_of_nonneg_right hle_coeff ENNReal.toReal_nonneg)

/-- Pinsker TV convergence rate (`main_arxiv.tex:214` fn. 1):
`tvDist (μ n) π ^ 2 ≤ 2 * (γ 1)⁻¹ * (∏ k ∈ Icc 1 n, (1 - γ k)) * (klDiv π (μ 0)).toReal`. -/
theorem tvDist_sq_le_two_mul_rate_bound {ref π : Measure α} [SigmaFinite ref]
    [IsProbabilityMeasure π] {μ : ℕ → Measure α} {γ : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hγ : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1)
    (hprob : ∀ k ≤ n, IsProbabilityMeasure (μ k)) (hπ_ref : π ≪ ref)
    (hμ_π : ∀ k ≤ n, μ k ≪ π) (hπ_μ : ∀ k ≤ n, π ≪ μ k)
    (hint_ref : ∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = μ k) → (m₂ = π ∨ ∃ k ≤ n, m₂ = μ k) →
      Integrable (llr m₁ ref) m₂)
    (hstep : ∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μ (k + 1)).rnDeriv ref x).toReal =
      Z * ((μ k).rnDeriv ref x).toReal ^ (1 - γ (k + 1)) *
        (π.rnDeriv ref x).toReal ^ γ (k + 1))
    (hfin : klDiv (μ n) π ≠ ⊤) :
    tvDist (μ n) π ^ 2 ≤
      2 * ((γ 1)⁻¹ * (∏ k ∈ Finset.Icc 1 n, (1 - γ k)) * (klDiv π (μ 0)).toReal) := by
  have := hprob n le_rfl
  have hpinsker : tvDist (μ n) π ^ 2 ≤ 2 * (klDiv (μ n) π).toReal := by
    have h1 := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ n) (ν := π)
    rw [← MeasureTheory.ofReal_tvDist (μ n) π] at h1
    have h2 : ENNReal.ofReal (tvDist (μ n) π ^ 2) ≤
        ENNReal.ofReal (2 * (klDiv (μ n) π).toReal) := by
      simpa [ENNReal.ofReal_pow tvDist_nonneg, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_toReal hfin] using h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  exact hpinsker.trans (mul_le_mul_of_nonneg_left
    (prop_rate_md_upper_bound hn hγ hprob hπ_ref hμ_π hπ_μ hint_ref hstep) (by norm_num))

/-- Sharp Proposition 1 asymptotic limit (`main_arxiv.tex:196, 210`): if `γ k < 1` and
`∑_{k=1}^n γ k → ∞`, then `∏_{k=1}^n (1 - γ k) → 0`. -/
theorem tendsto_prod_one_sub_zero_of_not_summable {γ : ℕ → ℝ}
    (hγ1 : ∀ k, γ k < 1)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, γ k) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.Icc 1 n, (1 - γ k)) atTop (𝓝 0) := by
  have hle_exp : ∀ n : ℕ, 0 ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k) ∧
      ∏ k ∈ Finset.Icc 1 n, (1 - γ k) ≤ Real.exp (-(∑ k ∈ Finset.Icc 1 n, γ k)) := by
    intro n
    refine ⟨Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hγ1 k).le, ?_⟩
    rw [neg_eq_neg_one_mul, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (hγ1 k).le) fun k _ ↦ by
      simpa [neg_one_mul] using Real.one_sub_le_exp_neg (γ k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv))
    (fun n ↦ (hle_exp n).1) (fun n ↦ (hle_exp n).2)

/-- Under divergence of `∑ γ_k` and `0 < γ_k < 1`, `rateCoeffGeneral 1 γ n → 0`. -/
theorem tendsto_rateCoeffGeneral_zero_of_not_summable {γ : ℕ → ℝ}
    (hγ0 : ∀ k, 0 < γ k) (hγ1 : ∀ k, γ k < 1)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, γ k) atTop atTop) :
    Tendsto (fun n : ℕ ↦ rateCoeffGeneral 1 γ n) atTop (𝓝 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ rateCoeffGeneral 1 γ n := fun n ↦ by
    rw [rateCoeffGeneral_apply]
    exact inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (div_nonneg (hγ0 k).le (hγ0 1).le)
      (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hγ1 i])))
  have hupper : ∀ᶠ n in atTop, rateCoeffGeneral 1 γ n ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact rateCoeffGeneral_le_prod hn fun k _ ↦ ⟨hγ0 k, hγ1 k⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_prod_one_sub_zero_of_not_summable hγ1 hdiv)
    (Filter.Eventually.of_forall hnonneg) hupper

/-- Counterexample showing `∏ (1 - γ_k) → 0` and KL convergence fail (`main_arxiv.tex:196, 210`)
when `∑ γ_k < ∞`: for `γ_k = (1 / 2)^(k + 1)` on `N(0, 1) → N(1, 1)`, `∏ (1 - γ_k) ≥ 1 / 2`,
`rateCoeffGeneral 1 γ n ≥ 1 / 4`, and `KL(μ_n | π) ≥ 1 / 8` for all `n`. -/
theorem not_tendsto_prod_one_sub_zero_geometric :
    let γ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let π : Measure ℝ := gaussianReal 1 1
    (∀ k, 0 < γ k ∧ γ k < 1) ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k)) ∧
      (∀ n : ℕ, 1 ≤ n → (1 / 4 : ℝ) ≤ rateCoeffGeneral 1 γ n) ∧
      (∀ n : ℕ, (1 / 8 : ℝ) ≤
        (klDiv (temperedMeasure π μ₀ (scheduleOfStepSize γ n)) π).toReal) := by
  intro γ μ₀ π
  have hγ_bd : ∀ k, 0 < γ k ∧ γ k < 1 := fun k ↦
    ⟨by positivity, pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero k)⟩
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, γ k = 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
        Finset.sum_insert (by simp), ih]
      simp only [γ]; ring
  have hprod_ge : ∀ n : ℕ, 1 - ∑ k ∈ Finset.Icc 1 n, γ k ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
        Finset.prod_insert (by simp), Finset.sum_insert (by simp)]
      have hm := Finset.sum_nonneg (s := Finset.Icc 1 m) fun k _ ↦ (hγ_bd k).1.le
      nlinarith [(hγ_bd (m + 1)).1, (hγ_bd (m + 1)).2, ih]
  have hhalf : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k) := fun n ↦ by
    have h1 := hprod_ge n; rw [hsum n] at h1
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hrate_ge : ∀ n : ℕ, 1 ≤ n → (1 / 4 : ℝ) ≤ rateCoeffGeneral 1 γ n := fun n hn ↦ by
    rw [rateCoeffGeneral_apply]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * 1)⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ (k - 1) := by
      intro k hk
      have hpk : ∏ i ∈ Finset.Icc 1 k, (1 - γ i * 1)⁻¹ ≤ 2 := by
        simp only [mul_one, Finset.prod_inv_distrib]
        rw [inv_le_iff_one_le_mul₀ (Finset.prod_pos fun i _ ↦ sub_pos.mpr (hγ_bd i).2)]
        linarith [hhalf k]
      have hrat : γ k / γ 1 = (1 / 2 : ℝ) ^ (k - 1) := by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
        simp only [γ, Nat.add_sub_cancel]; rw [pow_add, pow_add]; norm_num; ring
      rw [hrat]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) by positivity]
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * 1)⁻¹ ≤
        4 := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (k - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
        clear hterm hn
        induction n with
        | zero => simp
        | succ m ih =>
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
            Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]; ring
      rw [hgeom]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 n,
        (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * 1)⁻¹ :=
      Finset.sum_pos (fun k _ ↦ mul_pos (div_pos (hγ_bd k).1 (hγ_bd 1).1)
        (Finset.prod_pos fun i _ ↦ inv_pos.mpr (sub_pos.mpr (by linarith [(hγ_bd i).2]))))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    rw [le_inv_comm₀ (by norm_num) hsum_pos]; linarith
  refine ⟨hγ_bd, hhalf, hrate_ge, fun n ↦ ?_⟩
  rw [show temperedMeasure π μ₀ (scheduleOfStepSize γ n) =
      gaussianReal (scheduleOfStepSize γ n * 1) 1 from temperedMeasure_gaussian_mean 1 _,
    toReal_klDiv_gaussianReal_same_var (scheduleOfStepSize γ n * 1) 1 one_ne_zero]
  simp only [NNReal.coe_one, mul_one]
  have hsq_ge : (1 / 8 : ℝ) ≤ (scheduleOfStepSize γ n - 1) ^ 2 / 2 := by
    have h1 : 1 - scheduleOfStepSize γ n = ∏ k ∈ Finset.Icc 1 n, (1 - γ k) :=
      one_sub_scheduleOfStepSize γ n
    have h2 : (1 / 2 : ℝ) ≤ 1 - scheduleOfStepSize γ n := by rw [h1]; exact hhalf n
    nlinarith
  linarith

end MirrorDescentTemperingBridges

section AdaptiveScalingAndSafeProposals

private lemma integrable_exp_logDensityRatio_gaussian_var {τ lam : ℝ} (hτ : 0 < τ)
    (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) :
    Integrable (fun x : ℝ ↦ Real.exp (lam *
        logDensityRatio (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1) x))
      (gaussianReal 0 1) := by
  set α : ℝ := 1 / τ ^ 2 - 1
  set β : ℝ := 1 + α * lam
  set vβ : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  set Z : ℝ := Real.exp (-lam * Real.log τ) / Real.sqrt β
  have hPDF : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x *
      Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ))) volume := by
    refine ((integrable_gaussianPDFReal 0 vβ).const_mul Z).congr ?_
    filter_upwards with x
    have hlt : gaussianPDFReal 0 1 x *
        Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ)) =
        Z * gaussianPDFReal 0 vβ x := by
      simpa only [α, β, vβ, Z] using gaussian_var_tilt_identity_aux hτ hβ x
    exact hlt.symm
  have hwd : Integrable (fun x : ℝ ↦
      Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ))) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable (Filter.Eventually.of_forall fun _ ↦
        gaussianPDF_lt_top)]
    refine hPDF.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
  refine hwd.congr ?_
  filter_upwards [logDensityRatio_gaussian_var hτ] with x hx
  rw [hx]
where
  gaussian_var_tilt_identity_aux {τ lam : ℝ} (hτ : 0 < τ)
      (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) (x : ℝ) :
      gaussianPDFReal 0 1 x *
          Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ)) =
        (Real.exp (-lam * Real.log τ) / Real.sqrt (1 + (1 / τ ^ 2 - 1) * lam)) *
          gaussianPDFReal 0 ⟨(1 + (1 / τ ^ 2 - 1) * lam)⁻¹, inv_nonneg.mpr hβ.le⟩ x := by
    set β : ℝ := 1 + (1 / τ ^ 2 - 1) * lam
    set vβ : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
    have hvβ_coe : (vβ : ℝ) = β⁻¹ := rfl
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, hvβ_coe]
    have hsq : Real.sqrt (2 * Real.pi * β⁻¹) = Real.sqrt (2 * Real.pi) / Real.sqrt β := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
    have hsqrtβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hexp :
        Real.exp (-x ^ 2 / 2) *
            Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ)) =
          Real.exp (-lam * Real.log τ) * Real.exp (-x ^ 2 / (2 * β⁻¹)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [β]
      field_simp [hβ.ne', hτ.ne']; ring
    have hβeq : Real.sqrt (1 + (1 / τ ^ 2 - 1) * lam) = Real.sqrt β := rfl
    rw [hsq, inv_div, mul_assoc, hexp, hβeq,
      ← mul_assoc (Real.exp (-lam * Real.log τ) / Real.sqrt β), div_mul_div_comm,
      mul_comm (Real.exp (-lam * Real.log τ)) (Real.sqrt β), mul_div_mul_left _ _ hsqrtβ,
      div_eq_inv_mul]
    ring

/-- Discrete `Θ(d^{1/2})` adaptive step-count scaling
(`eq:lambda_sequence`, `main_arxiv.tex:295-298`): if `lam 0 = 0` and each step satisfies
`lam (k + 1) - lam k = c * (d * I₁ (lam k))^(-1/2)` with `0 < m ≤ I₁ u ≤ M`, then `lam n` grows
linearly between `c * (d * M)^(-1/2)` and `c * (d * m)^(-1/2)` per step, yielding `Θ(d^{1/2})`
steps to reach `lam ≥ 1`. -/
theorem adaptiveSchedule_step_bounds {I₁ : ℝ → ℝ} {lam : ℕ → ℝ} {c m M : ℝ} {d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hm : 0 < m) (hI_lo : ∀ u, m ≤ I₁ u) (hI_hi : ∀ u, I₁ u ≤ M)
    (h0 : lam 0 = 0)
    (hstep : ∀ k : ℕ, lam (k + 1) - lam k = c * ((d : ℝ) * I₁ (lam k)) ^ (-(1 / 2 : ℝ))) :
    (∀ n : ℕ, (n : ℝ) * (c * ((d : ℝ) * M) ^ (-(1 / 2 : ℝ))) ≤ lam n ∧
        lam n ≤ (n : ℝ) * (c * ((d : ℝ) * m) ^ (-(1 / 2 : ℝ)))) ∧
      (∀ T : ℕ, ((d : ℝ) * M) ^ (1 / 2 : ℝ) / c ≤ T → 1 ≤ lam T) ∧
      (∀ n : ℕ, (n : ℝ) < ((d : ℝ) * m) ^ (1 / 2 : ℝ) / c → lam n < 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : 0 < (d : ℝ) * m := mul_pos hd_pos hm
  have hM_pos : 0 < (d : ℝ) * M := lt_of_lt_of_le hm_pos (mul_le_mul_of_nonneg_left
    ((hI_lo 0).trans (hI_hi 0)) hd_pos.le)
  have hbound : ∀ k : ℕ, c * ((d : ℝ) * M) ^ (-(1 / 2 : ℝ)) ≤ lam (k + 1) - lam k ∧
      lam (k + 1) - lam k ≤ c * ((d : ℝ) * m) ^ (-(1 / 2 : ℝ)) := fun k ↦ by
    rw [hstep k]
    have hI_pos : 0 < (d : ℝ) * I₁ (lam k) := mul_pos hd_pos (lt_of_lt_of_le hm (hI_lo (lam k)))
    have hanti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      fun {x y} hx hxy ↦ Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)
    exact ⟨mul_le_mul_of_nonneg_left (hanti hI_pos (mul_le_mul_of_nonneg_left (hI_hi _) hd_pos.le))
        hc.le,
      mul_le_mul_of_nonneg_left (hanti hm_pos (mul_le_mul_of_nonneg_left (hI_lo _) hd_pos.le))
        hc.le⟩
  have hlin : ∀ n : ℕ, (n : ℝ) * (c * ((d : ℝ) * M) ^ (-(1 / 2 : ℝ))) ≤ lam n ∧
      lam n ≤ (n : ℝ) * (c * ((d : ℝ) * m) ^ (-(1 / 2 : ℝ))) := fun n ↦ by
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      obtain ⟨hl, hu⟩ := hbound k
      push_cast
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  refine ⟨hlin, fun T hT ↦ ?_, fun n hn ↦ ?_⟩
  · have hpos : 0 < ((d : ℝ) * M) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hM_pos _
    have h1 := (hlin T).1
    have hmul : 1 ≤ (T : ℝ) * (c * ((d : ℝ) * M) ^ (-(1 / 2 : ℝ))) := by
      have hdiv : (((d : ℝ) * M) ^ (1 / 2 : ℝ)) = (((d : ℝ) * M) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        rw [Real.rpow_neg hM_pos.le, inv_inv]
      rw [hdiv, div_le_iff₀ hc] at hT
      have := mul_le_mul_of_nonneg_right hT hpos.le
      rwa [inv_mul_cancel₀ hpos.ne', mul_assoc] at this
    exact hmul.trans h1
  · have hpos : 0 < ((d : ℝ) * m) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hm_pos _
    have h1 := (hlin n).2
    have hdiv : (((d : ℝ) * m) ^ (1 / 2 : ℝ)) = (((d : ℝ) * m) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [Real.rpow_neg hm_pos.le, inv_inv]
    rw [hdiv, lt_div_iff₀ hc] at hn
    have hlt := mul_lt_mul_of_pos_right hn hpos
    rw [inv_mul_cancel₀ hpos.ne', mul_assoc] at hlt
    exact h1.trans_lt hlt

/-- `d`-dimensional isotropic Gaussian Fisher information (different variances,
`sub:examples_sequences`, `main_arxiv.tex:326`): `I_d(λ) = d · α² / (2 (1 + α λ)²)` for
`N(0, Id) → N(0, τ² Id)`. -/
theorem temperingFisherInfo_gaussian_var_pi {d : ℕ} {τ lam : ℝ} (hτ : 0 < τ)
    (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) :
    let vτ : ℝ≥0 := ⟨τ ^ 2, sq_nonneg τ⟩
    temperingFisherInfo (Measure.pi fun _ : Fin d ↦ gaussianReal 0 vτ)
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) lam =
      (d : ℝ) * ((1 / τ ^ 2 - 1) ^ 2 / (2 * (1 + (1 / τ ^ 2 - 1) * lam) ^ 2)) := by
  intro vτ
  set μ₀ := gaussianReal 0 1
  set π := gaussianReal 0 vτ
  have hvτ : vτ ≠ 0 := fun h ↦ (pow_pos hτ 2).ne' (congrArg Subtype.val h)
  have hπμ : π ≪ μ₀ :=
    (gaussianReal_absolutelyContinuous 0 hvτ).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hμ₀π : μ₀ ≪ π :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 hvτ)
  have hint_exp := integrable_exp_logDensityRatio_gaussian_var hτ hβ
  set vβ : ℝ≥0 := ⟨(1 + (1 / τ ^ 2 - 1) * lam)⁻¹, inv_nonneg.mpr hβ.le⟩
  have hvβ : vβ ≠ 0 := fun h ↦ (inv_pos.mpr hβ).ne' (congrArg Subtype.val h)
  have hac_β : gaussianReal 0 vβ ≪ μ₀ :=
    (gaussianReal_absolutelyContinuous 0 hvβ).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hmem : MemLp (logDensityRatio π μ₀) 2 (temperedMeasure π μ₀ lam) := by
    rw [temperedMeasure_gaussian_var hτ hβ]
    have h4 : MemLp (id : ℝ → ℝ) (4 : ℝ≥0∞) (gaussianReal 0 vβ) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := vβ) 4
    have hinv : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have hnn : ((4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by norm_num
      simpa [ENNReal.coe_inv] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
    have htriple : (4 : ℝ≥0∞).HolderTriple 4 2 := ⟨hinv⟩
    have hsq : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 vβ) :=
      (h4.mul h4).ae_eq (Filter.Eventually.of_forall fun x ↦ by simp [sq])
    have hlin : MemLp (fun x : ℝ ↦ x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ) 2
        (gaussianReal 0 vβ) :=
      (((hsq.const_mul (1 - 1 / τ ^ 2)).const_mul (2 : ℝ)⁻¹).sub
        (memLp_const (Real.log τ))).ae_eq
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
    exact hlin.ae_eq (hac_β.ae_eq (logDensityRatio_gaussian_var hτ)).symm
  rw [temperingFisherInfo_pi (d := d) π μ₀ hπμ hμ₀π lam hint_exp hmem,
    temperingFisherInfo_gaussian_var hτ hβ]

/-- `d`-dimensional isotropic Gaussian Fisher information (shifted means,
`sub:examples_sequences`, `main_arxiv.tex:340`): `I_d(λ) = d · m²` for
`N(0, Id) → N(m · 1_d, Id)`. -/
theorem temperingFisherInfo_gaussian_mean_pi {d : ℕ} (m lam : ℝ) :
    temperingFisherInfo (Measure.pi fun _ : Fin d ↦ gaussianReal m 1)
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) lam = (d : ℝ) * m ^ 2 := by
  set μ₀ := gaussianReal 0 1
  set π := gaussianReal m 1
  have hπμ : π ≪ μ₀ :=
    (gaussianReal_absolutelyContinuous m one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hμ₀π : μ₀ ≪ π :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' m one_ne_zero)
  have hint_exp : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀ := by
    refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (lam * m)).const_mul
      (Real.exp (-(lam * m ^ 2 / 2)))).congr ?_
    filter_upwards [logDensityRatio_gaussian_mean m] with x hx
    rw [hx, ← Real.exp_add]; congr 1; ring
  have hac_m : gaussianReal (lam * m) 1 ≪ μ₀ :=
    (gaussianReal_absolutelyContinuous (lam * m) one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hmem : MemLp (logDensityRatio π μ₀) 2 (temperedMeasure π μ₀ lam) := by
    rw [temperedMeasure_gaussian_mean m lam]
    have hlin : MemLp (fun x : ℝ ↦ m * x - m ^ 2 / 2) 2 (gaussianReal (lam * m) 1) :=
      ((memLp_id_gaussianReal (μ := lam * m) (v := 1) 2).const_mul m).sub
        (memLp_const (m ^ 2 / 2))
    exact hlin.ae_eq (hac_m.ae_eq (logDensityRatio_gaussian_mean m)).symm
  rw [temperingFisherInfo_pi (d := d) π μ₀ hπμ hμ₀π lam hint_exp hmem,
    temperingFisherInfo_gaussian_mean m lam]

/-- Non-differentiability of `f(t) = |t - 1|` at `t = 1` (`sec:relevant_work`,
`main_arxiv.tex:595`), explaining why total variation distance lies outside the `C^2` regime of
Proposition 2. -/
theorem not_differentiableAt_abs_sub_one : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t - 1|) 1 := by
  intro hdiff
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ |t - 1|) 1 (Set.Ici 1) 1 := by
    have hid : HasDerivWithinAt (fun t : ℝ ↦ t - 1) 1 (Set.Ici 1) 1 :=
      ((hasDerivAt_id' (1 : ℝ)).sub_const 1).hasDerivWithinAt
    refine hid.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) (by simp)
    exact abs_of_nonneg (sub_nonneg.mpr ht)
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ |t - 1|) (-1) (Set.Iic 1) 1 := by
    have hid : HasDerivWithinAt (fun t : ℝ ↦ -(t - 1)) (-1) (Set.Iic 1) 1 :=
      ((hasDerivAt_id' (1 : ℝ)).sub_const 1).neg.hasDerivWithinAt
    refine hid.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) (by simp)
    exact abs_of_nonpos (sub_nonpos.mpr ht)
  have heq :=
    ((uniqueDiffWithinAt_Ici 1).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h1).symm.trans
      ((uniqueDiffWithinAt_Iic 1).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h2)
  norm_num at heq

/-- Normalization and limit of the safe SRAIS proposal `(1 - r) * q + r * q₀` (Remark 3,
`main_arxiv.tex:966-967`). -/
theorem safeProposal_integral_eq_one {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {q q₀ : E → ℝ} (hq : Integrable q μ) (hq₀ : Integrable q₀ μ)
    (hq1 : ∫ x, q x ∂μ = 1) (hq₀1 : ∫ x, q₀ x ∂μ = 1) (r : ℝ) :
    ∫ x, ((1 - r) * q x + r * q₀ x) ∂μ = 1 := by
  rw [integral_add (hq.const_mul _) (hq₀.const_mul _), integral_const_mul, integral_const_mul,
    hq1, hq₀1]; ring

/-- As `r_n → 0`, the safe SRAIS proposal `(1 - r_n) * q_n + r_n * q₀` converges pointwise to
`q` whenever `q_n(x) → q(x)`. -/
theorem tendsto_safeProposal {ι : Type*} {l : Filter ι} {r : ι → ℝ} {qn : ι → ℝ} {q q₀ : ℝ}
    (hr : Tendsto r l (𝓝 0)) (hq : Tendsto qn l (𝓝 q)) :
    Tendsto (fun n ↦ (1 - r n) * qn n + r n * q₀) l (𝓝 q) := by
  convert ((tendsto_const_nhds.sub hr).mul hq).add (hr.mul_const q₀) using 2
  ring

end AdaptiveScalingAndSafeProposals

section SignErrataCounterexamples

/-- Counterexample for the Section 5 KL-integral sign reversal (`main_arxiv.tex:531-532`):
on `μ₀ = N(0, 1)` and `π = N(1, 1)` with `λ = 0 < 1 = λ'`, `I(u) = 1`, so
`∫ u in 0..1, (0 - u) * I(u) = -1 / 2 ≠ 1 / 2 = KL(μ_0 | μ_1)` (the correct integrand is
`(λ' - u) * I(u)` as in Appendix E and `klDiv_temperedMeasure_eq_intervalIntegral`). -/
theorem klDiv_gaussian_neq_reversed_integral :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let π : Measure ℝ := gaussianReal 1 1
    (klDiv (temperedMeasure π μ₀ 0) (temperedMeasure π μ₀ 1)).toReal = 1 / 2 ∧
      (∫ u in (0 : ℝ)..1, (0 - u) * temperingFisherInfo π μ₀ u) = -(1 / 2) ∧
      (klDiv (temperedMeasure π μ₀ 0) (temperedMeasure π μ₀ 1)).toReal ≠
        ∫ u in (0 : ℝ)..1, (0 - u) * temperingFisherInfo π μ₀ u := by
  intro μ₀ π
  have hμ₀ : temperedMeasure π μ₀ 0 = gaussianReal 0 1 := temperedMeasure_zero
  have h1 : temperedMeasure π μ₀ 1 = gaussianReal 1 1 := by
    simpa using temperedMeasure_gaussian_mean 1 1
  have hkl : (klDiv (temperedMeasure π μ₀ 0) (temperedMeasure π μ₀ 1)).toReal = 1 / 2 := by
    rw [hμ₀, h1, toReal_klDiv_gaussianReal_same_var 0 1 one_ne_zero]
    norm_num
  have hint : ∫ u in (0 : ℝ)..1, (0 - u) * temperingFisherInfo π μ₀ u = -(1 / 2) := by
    have hI : ∀ u : ℝ, (0 - u) * temperingFisherInfo π μ₀ u = -u := fun u ↦ by
      change (0 - u) * temperingFisherInfo (gaussianReal 1 1) (gaussianReal 0 1) u = -u
      rw [temperingFisherInfo_gaussian_mean]; ring
    rw [intervalIntegral.integral_congr (fun u _ ↦ hI u), intervalIntegral.integral_neg,
      integral_id]
    norm_num
  exact ⟨hkl, hint, by rw [hkl, hint]; norm_num⟩

/-- Counterexample for the Appendix E derivative sign omission (`main_arxiv.tex:1047`):
on `μ₀ = N(0, 1)`, `π = N(1, 1)`, `λ(t) = t`, `λ_n = 1`, `t = 0`, the derivative of
`s ↦ KL(μ_s | μ_1)` at `s = 0` is `-1`, not `+1 = λ'(0) * (1 - 0) * I(0)`. -/
theorem not_hasDerivAt_klDiv_gaussian_pos_sign :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let π : Measure ℝ := gaussianReal 1 1
    HasDerivAt (fun s ↦ (klDiv (temperedMeasure π μ₀ s) (temperedMeasure π μ₀ 1)).toReal)
      (-(1 * (1 - 0) * temperingFisherInfo π μ₀ 0)) 0 ∧
      ¬ HasDerivAt (fun s ↦ (klDiv (temperedMeasure π μ₀ s) (temperedMeasure π μ₀ 1)).toReal)
        (1 * (1 - 0) * temperingFisherInfo π μ₀ 0) 0 := by
  intro μ₀ π
  have hfn : (fun s : ℝ ↦ (klDiv (temperedMeasure π μ₀ s) (temperedMeasure π μ₀ 1)).toReal) =
      fun s ↦ (s - 1) ^ 2 / 2 := by
    ext s
    rw [temperedMeasure_gaussian_mean 1 s, temperedMeasure_gaussian_mean 1 1, mul_one, mul_one,
      toReal_klDiv_gaussianReal_same_var s 1 one_ne_zero]
    simp only [NNReal.coe_one, mul_one]
  have hderiv : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (-1) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).sub_const 1).fun_pow 2).div_const 2 using 1
    norm_num
  have hI : temperingFisherInfo π μ₀ 0 = 1 := by
    rw [temperingFisherInfo_gaussian_mean]; norm_num
  rw [hfn, hI]
  refine ⟨by simpa using hderiv, fun hbad ↦ ?_⟩
  have heq := hderiv.unique hbad
  norm_num at heq

end SignErrataCounterexamples

end

end

end Papers.arxiv_2310_11914
