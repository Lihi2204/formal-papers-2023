module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicolas Chopin, Francesca R. Crucinio, Anna Korba, "A connection between Tempering and Entropic
   Mirror Descent", arXiv:2310.11914 (v1), https://arxiv.org/abs/2310.11914. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See Papers/arxiv_2310_11914/README.md. -/
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2310_11914.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
/-! # Tempering Path, Schedule Bijection, f-Divergence Expansion, and KL Identities
Sections 3.1 & 5, Proposition 2, and Appendices B & E of `arXiv:2310.11914v1`, proved under
standard Lean axioms: tempering path, schedule-step-size bijection & KL rate, Fisher information,
second-order $f$-divergence asymptotic, and variational, integral, derivative, and bias KL laws. -/
open MeasureTheory Filter Topology Asymptotics InformationTheory
open scoped ENNReal NNReal
namespace Papers.arxiv_2310_11914
public section
noncomputable section
variable {α : Type*} [MeasurableSpace α] {π μ₀ : Measure α}
private theorem measS (π μ₀ : Measure α) : Measurable (logDensityRatio π μ₀) :=
  logDensityRatio_def π μ₀ ▸ measurable_llr π μ₀
private def tempRatio (π μ₀ : Measure α) (lam t : ℝ) (x : α) : ℝ :=
  Real.exp ((t - lam) * logDensityRatio π μ₀ x - (logPartition π μ₀ t - logPartition π μ₀ lam))
/-- The normalizing integral `∫ exp(λ * s(x)) dμ₀(x)` is strictly positive for nonzero `μ₀`. -/
theorem integral_exp_logDensityRatio_pos [NeZero μ₀] {lam : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    0 < ∫ x, Real.exp (lam * logDensityRatio π μ₀ x) ∂μ₀ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hInt,
    Set.eq_univ_of_forall (s := Function.support _) fun _ ↦ (Real.exp_pos _).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ₀)
/-- The tempered measure coincides with `μ₀.tilted (fun x ↦ lam * logDensityRatio π μ₀ x)`. -/
theorem temperedMeasure_eq_tilted [NeZero μ₀] {lam : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    temperedMeasure π μ₀ lam = μ₀.tilted (fun x ↦ lam * logDensityRatio π μ₀ x) := by
  rw [temperedMeasure_def, tilted_eq_withDensity_nnreal]; congr 1; funext x
  rw [logPartition_apply, Real.exp_sub, Real.exp_log (integral_exp_logDensityRatio_pos hInt)]
  exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
/-- `temperedMeasure π μ₀ lam` is a probability measure whenever `exp(λ * s)` is integrable. -/
theorem isProbabilityMeasure_temperedMeasure [IsProbabilityMeasure μ₀] {lam : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    IsProbabilityMeasure (temperedMeasure π μ₀ lam) :=
  temperedMeasure_eq_tilted hInt ▸ isProbabilityMeasure_tilted hInt
/-- At `λ = 0`, the log-partition function vanishes for any probability measure `μ₀`. -/
theorem logPartition_zero [IsProbabilityMeasure μ₀] : logPartition π μ₀ 0 = 0 := by simp
/-- At `λ = 0`, the tempered measure equals `μ₀`. -/
theorem temperedMeasure_zero [IsProbabilityMeasure μ₀] :
    temperedMeasure π μ₀ 0 = μ₀ := by simp [temperedMeasure_def]
private theorem expS_ae [SigmaFinite π] (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) :
    (fun x ↦ Real.exp (logDensityRatio π μ₀ x)) =ᵐ[μ₀] fun x ↦ (π.rnDeriv μ₀ x).toReal := by
  filter_upwards [hpos, π.rnDeriv_lt_top μ₀] with x hx0 hxt
  rw [logDensityRatio_apply, llr_def]; exact Real.exp_log (ENNReal.toReal_pos hx0.ne' hxt.ne)
/-- At `λ = 1`, `logPartition π μ₀ 1 = 0` when `π ≪ μ₀` with `μ₀`-a.e. positive density. -/
theorem logPartition_one [IsProbabilityMeasure π] [SigmaFinite μ₀] (hπμ : π ≪ μ₀)
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) : logPartition π μ₀ 1 = 0 := by
  rw [logPartition_apply]; simp_rw [one_mul]
  rw [integral_congr_ae (expS_ae hpos), Measure.integral_toReal_rnDeriv hπμ]; simp
/-- At `λ = 1`, `temperedMeasure π μ₀ 1 = π` when `π ≪ μ₀` with `μ₀`-a.e. positive density. -/
theorem temperedMeasure_one [IsProbabilityMeasure π] [SigmaFinite μ₀] (hπμ : π ≪ μ₀)
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) : temperedMeasure π μ₀ 1 = π := by
  rw [temperedMeasure_def, logPartition_one hπμ hpos, withDensity_congr_ae (by
    filter_upwards [expS_ae hpos, π.rnDeriv_lt_top μ₀] with x hx hxt
    rw [one_mul, sub_zero, hx, ENNReal.ofReal_toReal hxt.ne]),
    Measure.withDensity_rnDeriv_eq π μ₀ hπμ]
/-- For `λ ∈ [0, 1]`, `exp(λ * s)` is integrable when `μ₀, π` are finite with `0 < dπ/dμ₀` a.e. -/
theorem integrable_exp_logDensityRatio_of_mem_Icc [IsFiniteMeasure μ₀] [IsFiniteMeasure π]
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀ := by
  refine ((integrable_const (1 : ℝ)).add (Measure.integrable_toReal_rnDeriv (μ := π))).mono'
    ((measurable_const.mul (measS π μ₀)).exp.aestronglyMeasurable) ?_
  filter_upwards [expS_ae hpos] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_or_gt (logDensityRatio π μ₀ x) 0 with hs | hs
  · linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h0 hs),
      ENNReal.toReal_nonneg (a := π.rnDeriv μ₀ x)]
  · linarith [hx ▸ Real.exp_le_exp.mpr (by nlinarith : lam * logDensityRatio π μ₀ x ≤ _)]
/-- Shifting along the tempering family equals tilting `μ_lam` by `(lam' - lam) * s`. -/
theorem temperedMeasure_tilted_shift [NeZero μ₀] {lam lam' : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (hInt' : Integrable (fun x ↦ Real.exp (lam' * logDensityRatio π μ₀ x)) μ₀) :
    (temperedMeasure π μ₀ lam).tilted (fun x ↦ (lam' - lam) * logDensityRatio π μ₀ x) =
      temperedMeasure π μ₀ lam' := by
  rw [temperedMeasure_eq_tilted hInt, temperedMeasure_eq_tilted hInt', tilted_tilted hInt]
  congr 1; funext x; simp only [Pi.add_apply]; ring
private theorem rnDeriv_temperedMeasure_ae [IsProbabilityMeasure μ₀] {lam lam' : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (hInt' : Integrable (fun x ↦ Real.exp (lam' * logDensityRatio π μ₀ x)) μ₀) :
    (fun x ↦ ((temperedMeasure π μ₀ lam').rnDeriv (temperedMeasure π μ₀ lam) x).toReal)
      =ᵐ[temperedMeasure π μ₀ lam] tempRatio π μ₀ lam lam' := by
  have := isProbabilityMeasure_temperedMeasure hInt; rw [← temperedMeasure_tilted_shift hInt hInt']
  have hS : ∫ x, Real.exp ((lam' - lam) * logDensityRatio π μ₀ x) ∂(temperedMeasure π μ₀ lam) =
      (∫ x, Real.exp (lam' * logDensityRatio π μ₀ x) ∂μ₀) /
        (∫ x, Real.exp (lam * logDensityRatio π μ₀ x) ∂μ₀) := by
    rw [temperedMeasure_eq_tilted hInt, integral_exp_tilted]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.add_apply]; congr 1; ring)
  filter_upwards [rnDeriv_tilted_left_self ((measS π μ₀).const_mul (lam' - lam)).aemeasurable]
    with x hx
  rw [hx, ENNReal.toReal_ofReal (by rw [hS]; positivity), hS, tempRatio, logPartition_apply,
    logPartition_apply, Real.exp_sub, Real.exp_sub,
    Real.exp_log (integral_exp_logDensityRatio_pos hInt'),
    Real.exp_log (integral_exp_logDensityRatio_pos hInt)]
/-- Log-likelihood ratio `log(dπ/dμ_λ)` equals `(1 - λ) * s + ψ(λ)` `μ₀`-a.e. -/
theorem llr_target_temperedMeasure_ae [IsProbabilityMeasure μ₀] [SigmaFinite π]
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) {lam : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    llr π (temperedMeasure π μ₀ lam) =ᵐ[μ₀]
      fun x ↦ (1 - lam) * logDensityRatio π μ₀ x + logPartition π μ₀ lam := by
  have hZ := integral_exp_logDensityRatio_pos hInt
  have hrn := toReal_rnDeriv_tilted_right π μ₀ hInt; rw [← temperedMeasure_eq_tilted hInt] at hrn
  filter_upwards [hrn, hpos, π.rnDeriv_lt_top μ₀] with x hx hx0 hxt; rw [llr_def]; dsimp only
  rw [hx, Real.log_mul (mul_pos (Real.exp_pos _) hZ).ne' (ENNReal.toReal_pos hx0.ne' hxt.ne).ne',
    Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp, ← logPartition_apply,
    logDensityRatio_apply, llr_def]; dsimp only; ring
section MultRec
variable [IsProbabilityMeasure μ₀] [SigmaFinite π] (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x)
  {lamCurr lamNext γ : ℝ} (hstep : 1 - lamNext = (1 - γ) * (1 - lamCurr))
  (hIntCurr : Integrable (fun x ↦ Real.exp (lamCurr * logDensityRatio π μ₀ x)) μ₀)
  (hIntNext : Integrable (fun x ↦ Real.exp (lamNext * logDensityRatio π μ₀ x)) μ₀)
include hpos hstep hIntCurr hIntNext
/-- Multiplicative entropic mirror descent recursion on the tempering path. -/
theorem temperedMeasure_tilted_llr :
    (temperedMeasure π μ₀ lamCurr).tilted (fun x ↦ γ * llr π (temperedMeasure π μ₀ lamCurr) x) =
      temperedMeasure π μ₀ lamNext := by have := isProbabilityMeasure_tilted hIntNext; rw [
    tilted_congr (g := fun x ↦ (lamNext - lamCurr) * logDensityRatio π μ₀ x +
        γ * logPartition π μ₀ lamCurr) (by
      filter_upwards [(temperedMeasure_eq_tilted hIntCurr ▸ tilted_absolutelyContinuous μ₀ _)
        (llr_target_temperedMeasure_ae hpos hIntCurr)] with x hx
      rw [hx, show lamNext - lamCurr = γ * (1 - lamCurr) by linarith]; ring),
    temperedMeasure_eq_tilted hIntCurr, tilted_tilted hIntCurr, show _ + _ =
      (fun x ↦ lamNext * logDensityRatio π μ₀ x) + (fun _ ↦ γ * logPartition π μ₀ lamCurr) from
        funext fun _ ↦ by simp only [Pi.add_apply]; ring,
    ← tilted_tilted hIntNext, tilted_const, ← temperedMeasure_eq_tilted hIntNext]
/-- Radon-Nikodym density form of the multiplicative recursion on the tempering path. -/
theorem rnDeriv_temperedMeasure_mul_rpow :
    ∀ᵐ x ∂μ₀, ((temperedMeasure π μ₀ lamCurr).rnDeriv μ₀ x).toReal ^ (1 - γ) *
        (π.rnDeriv μ₀ x).toReal ^ γ =
      Real.exp (logPartition π μ₀ lamNext - (1 - γ) * logPartition π μ₀ lamCurr) *
        ((temperedMeasure π μ₀ lamNext).rnDeriv μ₀ x).toReal := by
  have hI0 : Integrable (fun x ↦ Real.exp (0 * logDensityRatio π μ₀ x)) μ₀ := by simp
  have hC := rnDeriv_temperedMeasure_ae hI0 hIntCurr
  have hN := rnDeriv_temperedMeasure_ae hI0 hIntNext; rw [temperedMeasure_zero] at hC hN
  filter_upwards [hC, hN, expS_ae hpos] with x hxC hxN hπ
  simp only [tempRatio, logPartition_zero, sub_zero] at hxC hxN
  rw [hxC, hxN, ← hπ, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1
  rw [show lamNext = (1 - γ) * lamCurr + γ by linarith]; ring
end MultRec
/-- Closed-form KL divergence: `KL(μ_{λ₁} | μ_{λ₂}) = (λ₁ - λ₂) E_{μ_{λ₁}}[s] + ψ(λ₂) - ψ(λ₁)`. -/
theorem klDiv_temperedMeasure_temperedMeasure [IsProbabilityMeasure μ₀] {lamPrev lamCurr : ℝ}
    (hIntPrev : Integrable (fun x ↦ Real.exp (lamPrev * logDensityRatio π μ₀ x)) μ₀)
    (hIntCurr : Integrable (fun x ↦ Real.exp (lamCurr * logDensityRatio π μ₀ x)) μ₀)
    (hIntS : Integrable (logDensityRatio π μ₀) (temperedMeasure π μ₀ lamPrev)) :
    (klDiv (temperedMeasure π μ₀ lamPrev) (temperedMeasure π μ₀ lamCurr)).toReal =
      (lamPrev - lamCurr) * (∫ x, logDensityRatio π μ₀ x ∂(temperedMeasure π μ₀ lamPrev)) +
        logPartition π μ₀ lamCurr - logPartition π μ₀ lamPrev := by
  have := isProbabilityMeasure_temperedMeasure hIntPrev
  have := isProbabilityMeasure_temperedMeasure hIntCurr
  have hac : temperedMeasure π μ₀ lamPrev ≪ temperedMeasure π μ₀ lamCurr :=
    temperedMeasure_tilted_shift hIntCurr hIntPrev ▸ tilted_absolutelyContinuous _ _
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae (g := fun x ↦
      (lamPrev - lamCurr) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ lamPrev - logPartition π μ₀ lamCurr)) (by
      filter_upwards [hac (rnDeriv_temperedMeasure_ae hIntCurr hIntPrev)] with x hx
      rw [llr_def]; dsimp only; rw [hx, tempRatio, Real.log_exp]),
    integral_sub (hIntS.const_mul _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]; ring
/-- Complement identity `1 - λ_n = ∏_{k=1}^n (1 - γ_k)`. -/
theorem one_sub_scheduleOfStepSize (γ : ℕ → ℝ) (n : ℕ) :
    1 - scheduleOfStepSize γ n = ∏ k ∈ Finset.Icc 1 n, (1 - γ k) := by simp
/-- Recovering step sizes from the induced schedule (`n ≥ 1`, `γ k ≠ 1` for `1 ≤ k ≤ n - 1`). -/
theorem stepSizeOfSchedule_scheduleOfStepSize {γ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ k ∈ Finset.Icc 1 (n - 1), γ k ≠ 1) :
    stepSizeOfSchedule (scheduleOfStepSize γ) n = γ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [stepSizeOfSchedule_apply, Nat.add_sub_cancel, scheduleOfStepSize_apply,
    show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
    Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
  have hne : ∏ k ∈ Finset.Icc 1 m, (1 - γ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hγ k (by simpa using hk)).symm
  field_simp [hne]; ring
/-- Recovering a schedule from its induced step sizes (`lam 0 = 0`, `lam k ≠ 1` for `k < n`). -/
theorem scheduleOfStepSize_stepSizeOfSchedule {lam : ℕ → ℝ} {n : ℕ}
    (h0 : lam 0 = 0) (hlam : ∀ k < n, lam k ≠ 1) :
    scheduleOfStepSize (stepSizeOfSchedule lam) n = lam n := by
  suffices ∀ m ≤ n, ∏ k ∈ Finset.Icc 1 m, (1 - stepSizeOfSchedule lam k) = 1 - lam m by
    rw [scheduleOfStepSize_apply, this n le_rfl]; ring
  intro m; induction m with | zero => intro _; simp [h0] | succ m ih =>
    intro hm; rw [
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
      Finset.prod_insert (by simp), ih (Nat.le_of_succ_le hm), stepSizeOfSchedule_apply,
      Nat.add_sub_cancel]
    have hne : 1 - lam m ≠ 0 := sub_ne_zero.mpr (hlam m hm).symm; field_simp [hne]; ring
/-- When `λ_{n-1} < 1`, the induced step size lies in `(0, 1)` iff `λ_{n-1} < λ_n < 1`. -/
theorem stepSizeOfSchedule_lt_one_iff {lam : ℕ → ℝ} {n : ℕ} (hprev : lam (n - 1) < 1) :
    (0 < stepSizeOfSchedule lam n ∧ stepSizeOfSchedule lam n < 1) ↔
      (lam (n - 1) < lam n ∧ lam n < 1) := by
  rw [stepSizeOfSchedule_apply, div_pos_iff_of_pos_right (sub_pos.mpr hprev),
    div_lt_one (sub_pos.mpr hprev), sub_pos]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- When `λ_{n-1} < 1` and `λ_n = 1`, the induced bridging step size equals `1`. -/
theorem stepSizeOfSchedule_eq_one_of_eq_one {lam : ℕ → ℝ} {n : ℕ}
    (hprev : lam (n - 1) < 1) (h1 : lam n = 1) : stepSizeOfSchedule lam n = 1 := by
  rw [stepSizeOfSchedule_apply, h1]; exact div_self (sub_pos.mpr hprev).ne'
section ScheduleRate
variable {lam : ℕ → ℝ} {n : ℕ} (h0 : lam 0 = 0) (hlam : ∀ k ∈ Finset.Icc 1 n, lam k ≠ 1)
include h0 hlam
/-- Explicit sum formula for `(rateCoeffGeneral 1 (stepSizeOfSchedule lam) n)⁻¹`. -/
theorem inv_rateCoeffGeneral_stepSizeOfSchedule_eq_sum :
    (rateCoeffGeneral 1 (stepSizeOfSchedule lam) n)⁻¹ = (lam 1)⁻¹ *
      ∑ k ∈ Finset.Icc 1 n, (lam k - lam (k - 1)) / ((1 - lam (k - 1)) * (1 - lam k)) := by
  rw [rateCoeffGeneral_apply, inv_inv, show stepSizeOfSchedule lam 1 = lam 1 by simp [h0],
    Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : ∀ j < k, lam j ≠ 1 := fun j hj ↦ (Nat.eq_zero_or_pos j).elim
    (fun h ↦ by rw [h, h0]; norm_num)
    (fun hp ↦ hlam j (Finset.mem_Icc.mpr ⟨hp, hj.le.trans (Finset.mem_Icc.mp hk).2⟩))
  have hprod : ∏ i ∈ Finset.Icc 1 k, (1 - stepSizeOfSchedule lam i * 1)⁻¹ = (1 - lam k)⁻¹ := by
    simp only [mul_one, Finset.prod_inv_distrib]
    rw [← one_sub_scheduleOfStepSize, scheduleOfStepSize_stepSizeOfSchedule h0 hlt]
  rw [hprod, stepSizeOfSchedule_apply]; simp only [div_eq_mul_inv, mul_inv]; ring
/-- Telescoping closed form `(C_n)⁻¹ = λ_n / (λ_1 (1 - λ_n))`. -/
theorem inv_rateCoeffGeneral_stepSizeOfSchedule_eq :
    (rateCoeffGeneral 1 (stepSizeOfSchedule lam) n)⁻¹ = lam n / (lam 1 * (1 - lam n)) := by
  rw [inv_rateCoeffGeneral_stepSizeOfSchedule_eq_sum h0 hlam]
  have hne : ∀ m ≤ n, 1 - lam m ≠ 0 := fun m hm ↦ (Nat.eq_zero_or_pos m).elim
    (fun h ↦ by rw [h, h0]; norm_num)
    (fun hp ↦ sub_ne_zero.mpr (hlam m (Finset.mem_Icc.mpr ⟨hp, hm⟩)).symm)
  suffices ∀ m ≤ n, ∑ k ∈ Finset.Icc 1 m, (lam k - lam (k - 1)) /
      ((1 - lam (k - 1)) * (1 - lam k)) = 1 / (1 - lam m) - 1 by
    rw [this n le_rfl]; have hn := hne n le_rfl; field_simp [hn]; ring
  intro m; induction m with | zero => intro _; simp [h0] | succ m ih =>
    intro hm; rw [
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
      Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hm), Nat.add_sub_cancel]
    have h1 := hne (m + 1) hm; have h2 := hne m (Nat.le_of_succ_le hm); field_simp [h1, h2]; ring
/-- Simplified rate factor `C_n / γ_1 = (1 - λ_n) / λ_n`. -/
theorem rateCoeffGeneral_div_stepSizeOfSchedule_one (h1 : lam 1 ≠ 0) (hn : lam n ≠ 0) :
    rateCoeffGeneral 1 (stepSizeOfSchedule lam) n / stepSizeOfSchedule lam 1 =
      (1 - lam n) / lam n := by
  rw [← inv_inv (rateCoeffGeneral 1 (stepSizeOfSchedule lam) n),
    inv_rateCoeffGeneral_stepSizeOfSchedule_eq h0 hlam, inv_div,
    show stepSizeOfSchedule lam 1 = lam 1 by simp [h0]]; field_simp [h1, hn]
end ScheduleRate
section ScheduleKL
variable [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] (hπμ : π ≪ μ₀)
  (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) (hIntπ : Integrable (logDensityRatio π μ₀) π)
include hπμ hpos hIntπ
/-- Direct KL convergence bound: for `0 < λ < 1`, `KL(μ_λ | π) ≤ ((1 - λ) / λ) * KL(π | μ₀)`. -/
theorem klDiv_temperedMeasure_target_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hIntS : Integrable (logDensityRatio π μ₀) (temperedMeasure π μ₀ lam)) :
    (klDiv (temperedMeasure π μ₀ lam) π).toReal ≤ ((1 - lam) / lam) * (klDiv π μ₀).toReal := by
  have hIL := integrable_exp_logDensityRatio_of_mem_Icc (π := π) hpos h0.le h1.le
  have hI1 := integrable_exp_logDensityRatio_of_mem_Icc (π := π) hpos zero_le_one le_rfl
  have hKL0 := klDiv_temperedMeasure_temperedMeasure (lamCurr := 0) hIL (by simp) hIntS
  have hKLπ := klDiv_temperedMeasure_temperedMeasure hI1 hIL (by rwa [temperedMeasure_one hπμ hpos])
  have hEq := klDiv_temperedMeasure_temperedMeasure hIL hI1 hIntS
  simp only [temperedMeasure_zero, logPartition_zero, temperedMeasure_one hπμ hpos,
    logPartition_one hπμ hpos, sub_zero, add_zero] at hKL0 hKLπ hEq
  rw [toReal_klDiv_of_measure_eq hπμ (by simp), ← logDensityRatio_def, hEq, div_mul_eq_mul_div,
    le_div_iff₀ h0]
  nlinarith [ENNReal.toReal_nonneg (a := klDiv (temperedMeasure π μ₀ lam) μ₀),
    ENNReal.toReal_nonneg (a := klDiv π (temperedMeasure π μ₀ lam))]
/-- Schedule-based KL convergence bound: `KL(μ_{λ_n} | π) ≤ λ_1⁻¹ * (1 - λ_n) * KL(π | μ₀)`. -/
theorem klDiv_temperedMeasure_target_le_schedule {lam : ℕ → ℝ} {n : ℕ} (h1 : 0 < lam 1)
    (hle : lam 1 ≤ lam n) (hlt : lam n < 1)
    (hIntS : Integrable (logDensityRatio π μ₀) (temperedMeasure π μ₀ (lam n))) :
    (klDiv (temperedMeasure π μ₀ (lam n)) π).toReal ≤
      (lam 1)⁻¹ * (1 - lam n) * (klDiv π μ₀).toReal :=
  (klDiv_temperedMeasure_target_le hπμ hpos hIntπ (lt_of_lt_of_le h1 hle) hlt hIntS).trans <|
    mul_le_mul_of_nonneg_right (div_eq_inv_mul (1 - lam n) (lam n) ▸
      mul_le_mul_of_nonneg_right (inv_anti₀ h1 hle) (sub_nonneg.mpr hlt.le)) ENNReal.toReal_nonneg
end ScheduleKL
private def expMom (π μ₀ : Measure α) (k : ℕ) (u : ℝ) : ℝ :=
  ∫ x, (logDensityRatio π μ₀ x) ^ k * Real.exp (u * logDensityRatio π μ₀ x) ∂μ₀
private theorem aesm_pow_exp (π μ₀ : Measure α) (k : ℕ) (u : ℝ) : AEStronglyMeasurable
    (fun x ↦ (logDensityRatio π μ₀ x) ^ k * Real.exp (u * logDensityRatio π μ₀ x)) μ₀ :=
  (((measS π μ₀).pow_const k).mul (measurable_const.mul (measS π μ₀)).exp).aestronglyMeasurable
private theorem pow_mul_exp_le_of_mem_Icc {a b δ t s : ℝ} {k : ℕ}
    (hδ : 0 < δ) (ht : t ∈ Set.Icc (a + δ) (b - δ)) :
    |s| ^ k * Real.exp (t * s) ≤
      ((k.factorial : ℝ) / δ ^ k) * (Real.exp (b * s) + Real.exp (a * s)) := by
  have hside : ∀ u c : ℝ, 0 ≤ u → t * s ≤ c - δ * u →
      u ^ k * Real.exp (t * s) ≤ ((k.factorial : ℝ) / δ ^ k) * Real.exp c := fun u c hu hle ↦ by
    have h1 := Real.pow_div_factorial_le_exp (δ * u) (mul_nonneg hδ.le hu) k
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_pow] at h1
    have hbd : u ^ k * Real.exp (-(δ * u)) ≤ (k.factorial : ℝ) / δ ^ k := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hδ k)]
      nlinarith
    exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (pow_nonneg hu k)).trans_eq
      (by rw [sub_eq_add_neg, Real.exp_add]; ring)).trans
      (mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le)
  have hC : 0 ≤ (k.factorial : ℝ) / δ ^ k := by positivity
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    linarith [hside s (b * s) hs (by nlinarith [ht.2]), mul_nonneg hC (Real.exp_pos (a * s)).le]
  · rw [abs_of_neg hs]; linarith [hside (-s) (a * s) (by linarith) (by nlinarith [ht.1]),
      mul_nonneg hC (Real.exp_pos (b * s)).le]
private theorem ball_Ioo {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    0 < min (t - a) (b - t) / 2 ∧ Metric.ball t (min (t - a) (b - t) / 2) ⊆
      Set.Icc (a + min (t - a) (b - t) / 2) (b - min (t - a) (b - t) / 2) := by
  have := sub_pos.mpr ht.1; have := sub_pos.mpr ht.2
  refine ⟨by positivity, fun u hu ↦ ?_⟩; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
  exact ⟨by linarith [min_le_left (t - a) (b - t)], by linarith [min_le_right (t - a) (b - t)]⟩
section ExpMomDom
variable {a b : ℝ} (ha : Integrable (fun x ↦ Real.exp (a * logDensityRatio π μ₀ x)) μ₀)
  (hb : Integrable (fun x ↦ Real.exp (b * logDensityRatio π μ₀ x)) μ₀)
include ha hb
private theorem integrable_pow_mul_exp_of_mem_Ioo {t : ℝ} (k : ℕ) (ht : t ∈ Set.Ioo a b) :
    Integrable (fun x ↦ (logDensityRatio π μ₀ x) ^ k *
      Real.exp (t * logDensityRatio π μ₀ x)) μ₀ := by
  obtain ⟨hδ, hball⟩ := ball_Ioo ht; refine
    ((hb.add ha).const_mul ((k.factorial : ℝ) / (min (t - a) (b - t) / 2) ^ k)).mono'
      (aesm_pow_exp π μ₀ k t) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact pow_mul_exp_le_of_mem_Icc hδ (hball (Metric.mem_ball_self hδ))
private theorem intExp_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Integrable (fun x ↦ Real.exp (t * logDensityRatio π μ₀ x)) μ₀ := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_of_mem_Ioo ha hb 0 ht
private theorem expMom0_pos [NeZero μ₀] {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    0 < expMom π μ₀ 0 t := by
  simpa only [expMom, pow_zero, one_mul] using
    integral_exp_logDensityRatio_pos (intExp_of_Ioo ha hb ht)
private theorem hasDerivAt_expMom {t : ℝ} (k : ℕ) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (expMom π μ₀ k) (expMom π μ₀ (k + 1) t) t := by
  set δ := min (t - a) (b - t) / 2; obtain ⟨hδ, hball⟩ := ball_Ioo ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (Filter.Eventually.of_forall fun u ↦ aesm_pow_exp π μ₀ k u)
    (integrable_pow_mul_exp_of_mem_Ioo ha hb k ht) (aesm_pow_exp π μ₀ (k + 1) t)
    (Filter.Eventually.of_forall fun x u hu ↦ show ‖(logDensityRatio π μ₀ x) ^ (k + 1) *
        Real.exp (u * logDensityRatio π μ₀ x)‖ ≤ (((k + 1).factorial : ℝ) / δ ^ (k + 1)) *
          (Real.exp (b * logDensityRatio π μ₀ x) + Real.exp (a * logDensityRatio π μ₀ x)) from by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      exact pow_mul_exp_le_of_mem_Icc hδ (hball hu)) ((hb.add ha).const_mul _)
    (Filter.Eventually.of_forall fun x u _ ↦ by
      have h1 : HasDerivAt (fun v ↦ v * logDensityRatio π μ₀ x) (logDensityRatio π μ₀ x) u := by
        simpa using (hasDerivAt_id u).mul_const (logDensityRatio π μ₀ x)
      convert (h1.exp).const_mul ((logDensityRatio π μ₀ x) ^ k) using 1; rw [pow_succ]; ring)).2
/-- Integrability of `s^k` under `temperedMeasure π μ₀ lam` on `(a, b)`. -/
theorem integrable_pow_logDensityRatio_temperedMeasure [NeZero μ₀] {lam : ℝ} (k : ℕ)
    (hlam : lam ∈ Set.Ioo a b) :
    Integrable (fun x ↦ (logDensityRatio π μ₀ x) ^ k) (temperedMeasure π μ₀ lam) := by
  have hI0 := intExp_of_Ioo ha hb hlam
  rw [temperedMeasure_eq_tilted hI0, integrable_tilted_iff hI0]
  simpa only [smul_eq_mul, mul_comm] using integrable_pow_mul_exp_of_mem_Ioo ha hb k hlam
private theorem integral_pow_temperedMeasure_eq_div [NeZero μ₀] {lam : ℝ} (k : ℕ)
    (hlam : lam ∈ Set.Ioo a b) : ∫ x, (logDensityRatio π μ₀ x) ^ k ∂(temperedMeasure π μ₀ lam) =
      expMom π μ₀ k lam / expMom π μ₀ 0 lam := by
  rw [temperedMeasure_eq_tilted (intExp_of_Ioo ha hb hlam), integral_tilted]
  simp only [expMom, pow_zero, one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
/-- First derivative of the log-partition function: `ψ'(λ) = E_{μ_λ}[s(X)]`. -/
theorem hasDerivAt_logPartition [NeZero μ₀] {lam : ℝ} (hlam : lam ∈ Set.Ioo a b) :
    HasDerivAt (logPartition π μ₀)
      (∫ x, logDensityRatio π μ₀ x ∂(temperedMeasure π μ₀ lam)) lam := by
  rw [show logPartition π μ₀ = fun u ↦ Real.log (expMom π μ₀ 0 u) from
    funext fun u ↦ by simp only [logPartition_apply, expMom, pow_zero, one_mul]]
  convert (hasDerivAt_expMom ha hb 0 hlam).log (expMom0_pos ha hb hlam).ne' using 1
  simpa only [pow_one] using integral_pow_temperedMeasure_eq_div ha hb 1 hlam
/-- The score function `t_λ(x) = s(x) - ψ'(λ)` has zero expectation under `μ_λ`. -/
theorem integral_scoreAt_eq_zero [IsProbabilityMeasure μ₀] {lam : ℝ} (hlam : lam ∈ Set.Ioo a b) :
    ∫ x, scoreAt π μ₀ lam x ∂(temperedMeasure π μ₀ lam) = 0 := by
  have := isProbabilityMeasure_temperedMeasure (intExp_of_Ioo ha hb hlam)
  simp only [scoreAt_apply, (hasDerivAt_logPartition ha hb hlam).deriv]
  rw [integral_sub (by simpa only [pow_one] using
    integrable_pow_logDensityRatio_temperedMeasure ha hb 1 hlam) (integrable_const _)]; simp
/-- The Fisher information equals `∫ (scoreAt π μ₀ λ x)^2 dμ_λ(x)`. -/
theorem temperingFisherInfo_eq_integral_scoreAt_sq [IsProbabilityMeasure μ₀] {lam : ℝ}
    (hlam : lam ∈ Set.Ioo a b) :
    temperingFisherInfo π μ₀ lam = ∫ x, scoreAt π μ₀ lam x ^ 2 ∂(temperedMeasure π μ₀ lam) := by
  rw [temperingFisherInfo_apply, ProbabilityTheory.variance_eq_integral (measS π μ₀).aemeasurable]
  simp only [scoreAt_apply, (hasDerivAt_logPartition ha hb hlam).deriv]
private theorem temperingFisherInfo_eq_div [IsProbabilityMeasure μ₀] {lam : ℝ}
    (hlam : lam ∈ Set.Ioo a b) : temperingFisherInfo π μ₀ lam =
      (expMom π μ₀ 2 lam * expMom π μ₀ 0 lam - expMom π μ₀ 1 lam ^ 2) / expMom π μ₀ 0 lam ^ 2 := by
  have := isProbabilityMeasure_temperedMeasure (intExp_of_Ioo ha hb hlam)
  rw [temperingFisherInfo_apply, ProbabilityTheory.variance_eq_sub
    ((memLp_two_iff_integrable_sq (measS π μ₀).aestronglyMeasurable).mpr
      (integrable_pow_logDensityRatio_temperedMeasure ha hb 2 hlam))]
  simp only [Pi.pow_apply, integral_pow_temperedMeasure_eq_div ha hb 2 hlam,
    show ∫ x, logDensityRatio π μ₀ x ∂(temperedMeasure π μ₀ lam) =
      expMom π μ₀ 1 lam / expMom π μ₀ 0 lam by
        simpa only [pow_one] using integral_pow_temperedMeasure_eq_div ha hb 1 hlam]
  field_simp [(expMom0_pos ha hb hlam).ne']
/-- Second derivative of the log-partition function equals the Fisher information `I(λ)`. -/
theorem hasDerivAt_deriv_logPartition [IsProbabilityMeasure μ₀] {lam : ℝ}
    (hlam : lam ∈ Set.Ioo a b) :
    HasDerivAt (deriv (logPartition π μ₀)) (temperingFisherInfo π μ₀ lam) lam := by
  rw [temperingFisherInfo_eq_div ha hb hlam, sq (expMom π μ₀ 1 lam)]
  exact ((hasDerivAt_expMom ha hb 1 hlam).div (hasDerivAt_expMom ha hb 0 hlam)
    (expMom0_pos ha hb hlam).ne').congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hlam] with u hu
      rw [Pi.div_apply, (hasDerivAt_logPartition ha hb hu).deriv]
      simpa only [pow_one] using integral_pow_temperedMeasure_eq_div ha hb 1 hu
/-- The Fisher information is differentiable on `(a, b)`. -/
theorem differentiableAt_temperingFisherInfo [IsProbabilityMeasure μ₀] {lam : ℝ}
    (hlam : lam ∈ Set.Ioo a b) : DifferentiableAt ℝ (temperingFisherInfo π μ₀) lam := by
  let hM (k : ℕ) := (hasDerivAt_expMom ha hb k hlam).differentiableAt
  exact ((((hM 2).mul (hM 0)).sub ((hM 1).pow 2)).div ((hM 0).pow 2)
    (pow_ne_zero 2 (expMom0_pos ha hb hlam).ne')).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hlam] with u hu; exact temperingFisherInfo_eq_div ha hb hu
private theorem hasDerivAt_scoreAt [IsProbabilityMeasure μ₀] {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (x : α) : HasDerivAt (fun u ↦ scoreAt π μ₀ u x) (-temperingFisherInfo π μ₀ t) t := by
  simpa only [scoreAt_apply, zero_sub] using
    (hasDerivAt_const t (logDensityRatio π μ₀ x)).fun_sub (hasDerivAt_deriv_logPartition ha hb ht)
/-- Bartlett's second identity: `I(λ) = - E_{μ_λ}[∂_λ t_λ(X)]`. -/
theorem temperingFisherInfo_eq_neg_integral_deriv_scoreAt [IsProbabilityMeasure μ₀] {lam : ℝ}
    (hlam : lam ∈ Set.Ioo a b) : temperingFisherInfo π μ₀ lam =
      -∫ x, deriv (fun t ↦ scoreAt π μ₀ t x) lam ∂(temperedMeasure π μ₀ lam) := by
  have := isProbabilityMeasure_temperedMeasure (intExp_of_Ioo ha hb hlam)
  simp_rw [fun x ↦ (hasDerivAt_scoreAt ha hb hlam x).deriv]; simp
end ExpMomDom
/-- Rescaled variance identity: `Var_{μ_λ}[log(dπ/dμ_λ)] = (1 - λ)^2 * I(λ)`. -/
theorem variance_llr_target_temperedMeasure [IsProbabilityMeasure μ₀] [SigmaFinite π]
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) {lam : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    ProbabilityTheory.variance (fun x ↦ llr π (temperedMeasure π μ₀ lam) x)
        (temperedMeasure π μ₀ lam) = (1 - lam) ^ 2 * temperingFisherInfo π μ₀ lam := by
  have := isProbabilityMeasure_temperedMeasure hInt
  rw [ProbabilityTheory.variance_congr ((temperedMeasure_eq_tilted hInt ▸
      tilted_absolutelyContinuous μ₀ _) (llr_target_temperedMeasure_ae hpos hInt)),
    ProbabilityTheory.variance_add_const ((measS π μ₀).const_mul (1 - lam)).aestronglyMeasurable,
    ProbabilityTheory.variance_const_mul, temperingFisherInfo_apply]
private def fDivD1 (f : ℝ → ℝ) (π μ₀ : Measure α) (lam t : ℝ) (x : α) : ℝ :=
  deriv f (tempRatio π μ₀ lam t x) * (tempRatio π μ₀ lam t x * scoreAt π μ₀ t x)
private def fDivD2 (f : ℝ → ℝ) (π μ₀ : Measure α) (lam t : ℝ) (x : α) : ℝ :=
  deriv f (tempRatio π μ₀ lam t x) * tempRatio π μ₀ lam t x *
      (scoreAt π μ₀ t x ^ 2 - temperingFisherInfo π μ₀ t) +
    deriv (deriv f) (tempRatio π μ₀ lam t x) * (tempRatio π μ₀ lam t x * scoreAt π μ₀ t x) ^ 2
private theorem measCompDiff {h : ℝ → ℝ} (hh : ∀ u > 0, DifferentiableAt ℝ h u) (lam t : ℝ) :
    Measurable fun x ↦ h (tempRatio π μ₀ lam t x) :=
  (continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn h (Set.Ioi 0) from
    fun v hv ↦ (hh v hv).continuousAt.continuousWithinAt)).measurable.comp
      ((((measurable_const.mul (measS π μ₀)).sub measurable_const).exp :
        Measurable (tempRatio π μ₀ lam t)).subtype_mk (h := fun _ ↦ Real.exp_pos _))
private theorem aesm_fDivD1 {f : ℝ → ℝ} (hfdiff₂ : ∀ u > 0, DifferentiableAt ℝ (deriv f) u)
    (lam t : ℝ) (μ : Measure α) : AEStronglyMeasurable (fDivD1 f π μ₀ lam t) μ :=
  ((measCompDiff hfdiff₂ lam t).mul ((((measurable_const.mul (measS π μ₀)).sub
    measurable_const).exp).mul ((measS π μ₀).sub measurable_const))).aestronglyMeasurable
/-- Integral representation of `fDiv f (temperedMeasure π μ₀ lam') (temperedMeasure π μ₀ lam)`. -/
theorem fDiv_temperedMeasure_eq_integral [IsProbabilityMeasure μ₀] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {lam lam' : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (hInt' : Integrable (fun x ↦ Real.exp (lam' * logDensityRatio π μ₀ x)) μ₀)
    (hfInt : Integrable (fun x ↦ f (Real.exp ((lam' - lam) * logDensityRatio π μ₀ x -
      (logPartition π μ₀ lam' - logPartition π μ₀ lam)))) (temperedMeasure π μ₀ lam)) :
    (fDiv f (temperedMeasure π μ₀ lam') (temperedMeasure π μ₀ lam)).toReal = ∫ x, f (Real.exp
      ((lam' - lam) * logDensityRatio π μ₀ x - (logPartition π μ₀ lam' - logPartition π μ₀ lam)))
        ∂(temperedMeasure π μ₀ lam) := by
  set μ := temperedMeasure π μ₀ lam; set r := tempRatio π μ₀ lam lam'; set a := fDivSubgrad f
  have := isProbabilityMeasure_temperedMeasure hInt
  have := isProbabilityMeasure_temperedMeasure hInt'
  have hac : temperedMeasure π μ₀ lam' ≪ μ :=
    temperedMeasure_tilted_shift hInt hInt' ▸ tilted_absolutelyContinuous _ _
  have hrn := rnDeriv_temperedMeasure_ae hInt hInt'
  have hrI : Integrable r μ := Measure.integrable_toReal_rnDeriv.congr hrn
  have hnn : ∀ x, 0 ≤ f (r x) - a * (r x - 1) :=
    fun _ ↦ sub_nonneg.mpr (fDivSubgrad_spec hf hf1 (Real.exp_pos _))
  have hfI : Integrable (fun x ↦ f (r x)) μ := hfInt
  have hlI : Integrable (fun x ↦ a * (r x - 1)) μ := (hrI.sub (integrable_const 1)).const_mul a
  have hEq : ∫ x, (f (r x) - a * (r x - 1)) ∂μ = ∫ x, f (r x) ∂μ := by
    rw [integral_sub hfI hlI, integral_const_mul, integral_sub hrI (integrable_const 1),
      ← integral_congr_ae hrn, Measure.integral_toReal_rnDeriv hac]; simp
  rw [fDiv_of_ac f hac, lintegral_congr_ae (g := fun x ↦ ENNReal.ofReal (f (r x) - a * (r x - 1)))
        (by filter_upwards [hrn] with x hx
            rw [hx, fDivIntegrand_def, fDivShifted_of_pos f a (show 0 < r x from Real.exp_pos _)]),
    ← ofReal_integral_eq_lintegral_ofReal (show Integrable (fun x ↦ f (r x) - a * (r x - 1)) μ from
      hfI.sub hlI) (Filter.Eventually.of_forall hnn),
    hEq, ENNReal.toReal_ofReal (hEq ▸ integral_nonneg hnn)]; rfl
private theorem abs_sub_le_of_mem_uIcc {lam h u : ℝ} (hu : u ∈ Set.uIcc lam (lam + h)) :
    |u - lam| ≤ |h| := by
  rcases Set.mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
private theorem norm_taylor_quad_le {φ : ℝ → ℝ} {lam c h B : ℝ} (h0 : φ lam = 0)
    (hd1 : ∀ u ∈ Set.uIcc lam (lam + h), DifferentiableAt ℝ φ u)
    (hB : ∀ u ∈ Set.uIcc lam (lam + h), ‖deriv φ u - c * (u - lam)‖ ≤ B) :
    |φ (lam + h) - c / 2 * h ^ 2| ≤ B * |h| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ ((hd1 u hu).hasDerivAt.fun_sub (by
      convert (((hasDerivAt_id' u).sub_const lam).fun_pow 2).const_mul (c / 2) using 1
      simp only [Nat.cast_ofNat, mul_one]; ring)).hasDerivWithinAt)
    hB (convex_uIcc lam (lam + h)) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [h0, Real.norm_eq_abs] using hmv
private theorem tendsto_taylor_quad {φ : ℝ → ℝ} {lam c : ℝ} (h0 : φ lam = 0)
    (hd1 : ∀ᶠ t in 𝓝 lam, DifferentiableAt ℝ φ t)
    (hd1_at : HasDerivAt φ 0 lam) (hd2 : HasDerivAt (deriv φ) c lam) :
    Tendsto (fun h ↦ (φ (lam + h) - c / 2 * h ^ 2) / h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.mp
    (hd1.and ((hasDerivAt_iff_isLittleO.mp hd2).bound (half_pos hε)))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin]
    with h hh (hne : h ≠ 0); rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hsub : ∀ u ∈ Set.uIcc lam (lam + h), dist u lam < δ := fun u hu ↦
    (Real.dist_eq u lam).symm ▸ (abs_sub_le_of_mem_uIcc hu).trans_lt hh
  have hmv := norm_taylor_quad_le (c := c) (B := ε / 2 * |h|) h0
    (fun u hu ↦ (hB (hsub u hu)).1) fun u hu ↦ by
      have hb := (hB (hsub u hu)).2
      rw [hd1_at.deriv, sub_zero, smul_eq_mul, mul_comm (u - lam) c, Real.norm_eq_abs] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc hu) (by positivity))
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_pow,
    div_lt_iff₀ (sq_pos_of_pos (abs_pos.mpr hne))]
  calc |φ (lam + h) - c / 2 * h ^ 2| ≤ ε / 2 * |h| * |h| := hmv
    _ = (ε / 2) * |h| ^ 2 := by ring
    _ < ε * |h| ^ 2 := by nlinarith [sq_pos_of_pos (abs_pos.mpr hne)]
private theorem isBigO_taylor_cube {φ : ℝ → ℝ} {lam c δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (h0 : φ lam = 0) (hd1_at : deriv φ lam = 0)
    (hd1 : ∀ t ∈ Metric.ball lam δ, DifferentiableAt ℝ φ t)
    (hd2 : ∀ t ∈ Metric.ball lam δ, DifferentiableAt ℝ (deriv φ) t)
    (hLip : ∀ t ∈ Metric.ball lam δ, ‖deriv (deriv φ) t - c‖ ≤ M * |t - lam|) :
    (fun h ↦ φ (lam + h) - c / 2 * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 := by
  rw [isBigO_iff]; refine ⟨M, ?_⟩; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hsub : Set.uIcc lam (lam + h) ⊆ Metric.ball lam δ := fun u hu ↦
    Metric.mem_ball.mpr ((Real.dist_eq u lam).symm ▸ (abs_sub_le_of_mem_uIcc hu).trans_lt hh)
  have hmv := norm_taylor_quad_le (c := c) (B := M * |h| ^ 2) h0 (fun u hu ↦ hd1 u (hsub hu))
    fun u hu ↦ by
      have hsu := (Set.uIcc_subset_uIcc_left hu).trans hsub
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv ↦ ((hd2 v (hsu hv)).hasDerivAt.fun_sub (by
          simpa using ((hasDerivAt_id' v).sub_const lam).const_mul c)).hasDerivWithinAt)
        (fun v hv ↦ (hLip v (hsu hv)).trans (mul_le_mul_of_nonneg_left
          (abs_sub_le_of_mem_uIcc (Set.uIcc_subset_uIcc_left hu hv)) hM))
        (convex_uIcc lam u) Set.left_mem_uIcc Set.right_mem_uIcc
      simp only [hd1_at, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at h1
      rw [Real.norm_eq_abs]; nlinarith [abs_sub_le_of_mem_uIcc hu, mul_nonneg hM (abs_nonneg h)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  linarith [show M * |h| ^ 2 * |h| = M * |h| ^ 3 by ring]
section FDivPtwise
variable [IsProbabilityMeasure μ₀] {a b : ℝ}
  (ha : Integrable (fun x ↦ Real.exp (a * logDensityRatio π μ₀ x)) μ₀)
  (hb : Integrable (fun x ↦ Real.exp (b * logDensityRatio π μ₀ x)) μ₀)
include ha hb
private theorem hasDerivAt_tempRatio {lam t : ℝ} (ht : t ∈ Set.Ioo a b) (x : α) :
    HasDerivAt (fun u ↦ tempRatio π μ₀ lam u x) (tempRatio π μ₀ lam t x * scoreAt π μ₀ t x) t := by
  have hd := hasDerivAt_logPartition ha hb ht; rw [← hd.deriv] at hd
  simpa only [tempRatio, scoreAt_apply] using ((by
    simpa using ((hasDerivAt_id t).sub_const lam).mul_const (logDensityRatio π μ₀ x) :
    HasDerivAt (fun u ↦ (u - lam) * logDensityRatio π μ₀ x) _ t).fun_sub (hd.sub_const _)).exp
private theorem hasDerivAt_fDivIntegrand {f : ℝ → ℝ} (hfdiff : ∀ u > 0, DifferentiableAt ℝ f u)
    {lam t : ℝ} (ht : t ∈ Set.Ioo a b) (x : α) :
    HasDerivAt (fun u ↦ f (tempRatio π μ₀ lam u x)) (fDivD1 f π μ₀ lam t x) t := by
  simpa only [Function.comp_def, fDivD1] using
    (hfdiff (tempRatio π μ₀ lam t x) (Real.exp_pos _)).hasDerivAt.comp t
      (hasDerivAt_tempRatio ha hb ht x)
private theorem hasDerivAt_fDivD1 {f : ℝ → ℝ} (hfdiff₂ : ∀ u > 0, DifferentiableAt ℝ (deriv f) u)
    {lam t : ℝ} (ht : t ∈ Set.Ioo a b) (x : α) :
    HasDerivAt (fun u ↦ fDivD1 f π μ₀ lam u x) (fDivD2 f π μ₀ lam t x) t := by
  have hr := hasDerivAt_tempRatio (lam := lam) ha hb ht x
  have hfp : HasDerivAt (fun u ↦ deriv f (tempRatio π μ₀ lam u x))
      (deriv (deriv f) (tempRatio π μ₀ lam t x) *
        (tempRatio π μ₀ lam t x * scoreAt π μ₀ t x)) t := by
    simpa only [Function.comp_def] using
      (hfdiff₂ (tempRatio π μ₀ lam t x) (Real.exp_pos _)).hasDerivAt.comp t hr
  dsimp only [fDivD1, fDivD2]
  convert hfp.fun_mul (hr.fun_mul (hasDerivAt_scoreAt ha hb ht x)) using 1; ring
private theorem iteratedDeriv_two_tempRatio {f : ℝ → ℝ}
    (hfdiff : ∀ u > 0, DifferentiableAt ℝ f u) (hfdiff₂ : ∀ u > 0, DifferentiableAt ℝ (deriv f) u)
    {lam δ u : ℝ} (hball : Metric.ball lam δ ⊆ Set.Ioo a b) (hu : u ∈ Metric.ball lam δ) (x : α) :
    iteratedDeriv 2 (fun v ↦ f (tempRatio π μ₀ lam v x)) u = fDivD2 f π μ₀ lam u x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hasDerivAt_fDivD1 ha hb hfdiff₂ (hball hu) x).congr_of_eventuallyEq <| by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    exact (hasDerivAt_fDivIntegrand ha hb hfdiff (hball hv) x).deriv).deriv
end FDivPtwise
section FDivergenceDeriv
variable [IsProbabilityMeasure μ₀] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
  (hfdiff : ∀ u > 0, DifferentiableAt ℝ f u) (hfdiff₂ : ∀ u > 0, DifferentiableAt ℝ (deriv f) u)
  {a b lam δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball lam δ ⊆ Set.Ioo a b)
  (ha : Integrable (fun x ↦ Real.exp (a * logDensityRatio π μ₀ x)) μ₀)
  (hb : Integrable (fun x ↦ Real.exp (b * logDensityRatio π μ₀ x)) μ₀)
  (hfInt : ∀ t ∈ Metric.ball lam δ, Integrable (fun x ↦ f (Real.exp
    ((t - lam) * logDensityRatio π μ₀ x - (logPartition π μ₀ t - logPartition π μ₀ lam))))
      (temperedMeasure π μ₀ lam))
  {bound₁ : α → ℝ} (hbound₁_int : Integrable bound₁ (temperedMeasure π μ₀ lam))
  (hbound₁ : ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ, ‖deriv (fun u ↦
    f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
      (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ bound₁ x)
include hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int hbound₁
private theorem hasDerivAt_fDiv_on {t : ℝ} (ht : t ∈ Metric.ball lam δ) :
    HasDerivAt (fun u ↦ (fDiv f (temperedMeasure π μ₀ u) (temperedMeasure π μ₀ lam)).toReal)
      (∫ x, fDivD1 f π μ₀ lam t x ∂(temperedMeasure π μ₀ lam)) t :=
  ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
    (Filter.Eventually.of_forall fun u ↦ (measCompDiff hfdiff lam u).aestronglyMeasurable)
    (hfInt t ht) (aesm_fDivD1 hfdiff₂ lam t _) (by filter_upwards [hbound₁] with x hx u hu; rw [
      ← (hasDerivAt_fDivIntegrand ha hb hfdiff (hball hu) x).deriv]; exact hx u hu)
    hbound₁_int (Filter.Eventually.of_forall fun x u hu ↦
      hasDerivAt_fDivIntegrand ha hb hfdiff (hball hu) x)).2).congr_of_eventuallyEq <| by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
    exact fDiv_temperedMeasure_eq_integral hf hf1
      (intExp_of_Ioo ha hb (hball (Metric.mem_ball_self hδ))) (intExp_of_Ioo ha hb (hball hu))
      (hfInt u hu)
/-- First derivative of `λ' ↦ D_f(μ_{λ'} | μ_λ)` vanishes at `λ' = λ`. -/
theorem hasDerivAt_fDiv_temperedMeasure_self :
    HasDerivAt (fun t ↦ (fDiv f (temperedMeasure π μ₀ t) (temperedMeasure π μ₀ lam)).toReal) 0
      lam := by
  convert hasDerivAt_fDiv_on hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int hbound₁
    (Metric.mem_ball_self hδ) using 1
  simp only [fDivD1, tempRatio, sub_self, zero_mul, Real.exp_zero, one_mul, integral_const_mul,
    integral_scoreAt_eq_zero ha hb (hball (Metric.mem_ball_self hδ)), mul_zero]
section SecondDeriv
variable {bound₂ : α → ℝ} (hbound₂_int : Integrable bound₂ (temperedMeasure π μ₀ lam))
  (hbound₂ : ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ, ‖iteratedDeriv 2 (fun u ↦
    f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
      (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ bound₂ x)
include hbound₂_int hbound₂
private theorem hasDerivAt_deriv_fDiv_on {t : ℝ} (ht : t ∈ Metric.ball lam δ)
    (hg''_m : AEStronglyMeasurable (fDivD2 f π μ₀ lam t) (temperedMeasure π μ₀ lam)) :
    HasDerivAt (deriv fun u ↦ (fDiv f (temperedMeasure π μ₀ u) (temperedMeasure π μ₀ lam)).toReal)
      (∫ x, fDivD2 f π μ₀ lam t x ∂(temperedMeasure π μ₀ lam)) t :=
  ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
    (Filter.Eventually.of_forall fun u ↦ aesm_fDivD1 hfdiff₂ lam u _)
    (hbound₁_int.mono' (aesm_fDivD1 hfdiff₂ lam t _) <| by filter_upwards [hbound₁] with x hx; rw [
      ← (hasDerivAt_fDivIntegrand ha hb hfdiff (hball ht) x).deriv]; exact hx t ht) hg''_m
    (by filter_upwards [hbound₂] with x hx u hu
        rw [← iteratedDeriv_two_tempRatio ha hb hfdiff hfdiff₂ hball hu x]; exact hx u hu)
    hbound₂_int (Filter.Eventually.of_forall fun x u hu ↦
      hasDerivAt_fDivD1 ha hb hfdiff₂ (hball hu) x)).2).congr_of_eventuallyEq <| by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
    exact (hasDerivAt_fDiv_on hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int hbound₁
      hu).deriv
/-- Second derivative of `λ' ↦ D_f(μ_{λ'} | μ_λ)` at `λ' = λ` equals `f''(1) * I(λ)`. -/
theorem hasDerivAt_deriv_fDiv_temperedMeasure_self :
    HasDerivAt (deriv fun t ↦ (fDiv f (temperedMeasure π μ₀ t) (temperedMeasure π μ₀ lam)).toReal)
      (deriv (deriv f) 1 * temperingFisherInfo π μ₀ lam) lam := by
  have hlam := hball (Metric.mem_ball_self hδ)
  have := isProbabilityMeasure_temperedMeasure (intExp_of_Ioo ha hb hlam)
  have hI1 : Integrable (logDensityRatio π μ₀) (temperedMeasure π μ₀ lam) := by
    simpa only [pow_one] using integrable_pow_logDensityRatio_temperedMeasure ha hb 1 hlam
  have hSq : Integrable (fun x ↦ scoreAt π μ₀ lam x ^ 2) (temperedMeasure π μ₀ lam) :=
    (((integrable_pow_logDensityRatio_temperedMeasure ha hb 2 hlam).sub
      (hI1.const_mul (2 * deriv (logPartition π μ₀) lam))).add
        (integrable_const (deriv (logPartition π μ₀) lam ^ 2))).congr <|
      Filter.Eventually.of_forall fun _ ↦ by
        simp only [scoreAt_apply, Pi.add_apply, Pi.sub_apply]; ring
  have hA : Integrable (fun x ↦ deriv f 1 * (scoreAt π μ₀ lam x ^ 2 -
      temperingFisherInfo π μ₀ lam)) (temperedMeasure π μ₀ lam) :=
    (hSq.sub (integrable_const _)).const_mul _
  have hD2 : fDivD2 f π μ₀ lam lam = fun x ↦ deriv f 1 * (scoreAt π μ₀ lam x ^ 2 -
      temperingFisherInfo π μ₀ lam) + deriv (deriv f) 1 * scoreAt π μ₀ lam x ^ 2 :=
    funext fun _ ↦ by simp only [fDivD2, tempRatio, sub_self, zero_mul, Real.exp_zero, mul_one,
      one_mul]
  convert hasDerivAt_deriv_fDiv_on hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int hbound₁
    hbound₂_int hbound₂ (Metric.mem_ball_self hδ)
    (hD2 ▸ (hA.add (hSq.const_mul _)).aestronglyMeasurable) using 1
  rw [hD2, integral_add hA (hSq.const_mul _), integral_const_mul,
    integral_sub hSq (integrable_const _), integral_const_mul,
    ← temperingFisherInfo_eq_integral_scoreAt_sq ha hb hlam]; simp
/-- Second-order Taylor asymptotic: `D_f(μ_{λ + h} | μ_λ) = (f''(1) * I(λ) / 2) * h^2 + o(h^2)`. -/
theorem tendsto_fDiv_temperedMeasure_sub_quadratic :
    Tendsto (fun h ↦ ((fDiv f (temperedMeasure π μ₀ (lam + h)) (temperedMeasure π μ₀ lam)).toReal -
      (deriv (deriv f) 1 * temperingFisherInfo π μ₀ lam / 2) * h ^ 2) / h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have := isProbabilityMeasure_temperedMeasure
    (intExp_of_Ioo ha hb (hball (Metric.mem_ball_self hδ)))
  exact tendsto_taylor_quad (by rw [fDiv_self hf1]; simp)
    (by filter_upwards [Metric.ball_mem_nhds lam hδ] with t ht; exact
        (hasDerivAt_fDiv_on hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int hbound₁
          ht).differentiableAt)
    (hasDerivAt_fDiv_temperedMeasure_self hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int
      hbound₁)
    (hasDerivAt_deriv_fDiv_temperedMeasure_self hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt
      hbound₁_int hbound₁ hbound₂_int hbound₂)
/-- Cubic-remainder Taylor expansion for `f`-divergences along the tempering path. -/
theorem isBigO_fDiv_temperedMeasure_sub_quadratic
    (hfdiff₃ : ∀ u > 0, DifferentiableAt ℝ (deriv (deriv f)) u)
    {bound₃ : α → ℝ} (hbound₃_int : Integrable bound₃ (temperedMeasure π μ₀ lam))
    (hbound₃ : ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ, ‖iteratedDeriv 3 (fun u ↦
      f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ bound₃ x) :
    (fun h ↦ (fDiv f (temperedMeasure π μ₀ (lam + h)) (temperedMeasure π μ₀ lam)).toReal -
      (deriv (deriv f) 1 * temperingFisherInfo π μ₀ lam / 2) * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 := by
  set μ := temperedMeasure π μ₀ lam
  set φ : ℝ → ℝ := fun t ↦ (fDiv f (temperedMeasure π μ₀ t) μ).toReal
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_temperedMeasure (intExp_of_Ioo ha hb (hball (Metric.mem_ball_self hδ)))
  have hmR : ∀ u, Measurable (tempRatio π μ₀ lam u) := fun _ ↦
    ((measurable_const.mul (measS π μ₀)).sub measurable_const).exp
  have hg''_m : ∀ u, AEStronglyMeasurable (fDivD2 f π μ₀ lam u) μ := fun u ↦
    ((((measCompDiff hfdiff₂ lam u).mul (hmR u)).mul
        (((measS π μ₀).sub measurable_const).pow_const 2 |>.sub measurable_const)).add
      ((measCompDiff hfdiff₃ lam u).mul (((hmR u).mul
        ((measS π μ₀).sub measurable_const)).pow_const 2))).aestronglyMeasurable
  have hd2 : ∀ t ∈ Metric.ball lam δ, HasDerivAt (deriv φ) (∫ x, fDivD2 f π μ₀ lam t x ∂μ) t :=
    fun t ht ↦ hasDerivAt_deriv_fDiv_on hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt
      hbound₁_int hbound₁ hbound₂_int hbound₂ ht (hg''_m t)
  have hg''_i : ∀ u ∈ Metric.ball lam δ, Integrable (fDivD2 f π μ₀ lam u) μ := fun u hu ↦
    hbound₂_int.mono' (hg''_m u) <| by filter_upwards [hbound₂] with x hx; rw [
      ← iteratedDeriv_two_tempRatio ha hb hfdiff hfdiff₂ hball hu x]; exact hx u hu
  refine isBigO_taylor_cube (φ := φ) (M := ∫ x, ‖bound₃ x‖ ∂μ) hδ
    (integral_nonneg fun _ ↦ norm_nonneg _)
    (by change (fDiv f μ μ).toReal = 0; rw [fDiv_self hf1]; simp)
    (hasDerivAt_fDiv_temperedMeasure_self hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int
      hbound₁).deriv
    (fun t ht ↦ (hasDerivAt_fDiv_on hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt hbound₁_int hbound₁
      ht).differentiableAt) (fun t ht ↦ (hd2 t ht).differentiableAt) fun t ht ↦ ?_
  rw [(hd2 t ht).deriv, (hasDerivAt_deriv_fDiv_temperedMeasure_self hf hf1 hfdiff hfdiff₂ hδ hball
    ha hb hfInt hbound₁_int hbound₁ hbound₂_int hbound₂).unique (hd2 lam (Metric.mem_ball_self hδ)),
    ← integral_sub (hg''_i t ht) (hg''_i lam (Metric.mem_ball_self hδ))]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae ((hg''_i t ht).sub (hg''_i lam (Metric.mem_ball_self hδ))).norm
      (hbound₃_int.norm.mul_const |t - lam|) ?_).trans_eq (integral_mul_const _ _)
  filter_upwards [hbound₃] with x hx
  have hder : ∀ u ∈ Metric.ball lam δ, HasDerivWithinAt (fun v ↦ fDivD2 f π μ₀ lam v x)
      (iteratedDeriv 3 (fun v ↦ f (tempRatio π μ₀ lam v x)) u) (Metric.ball lam δ) u := by
    intro u hu
    have hr := (hasDerivAt_tempRatio (lam := lam) ha hb (hball hu) x).differentiableAt
    have hs := (hasDerivAt_scoreAt ha hb (hball hu) x).differentiableAt
    rw [iteratedDeriv_succ, (show iteratedDeriv 2 (fun v ↦ f (tempRatio π μ₀ lam v x)) =ᶠ[𝓝 u]
      fun v ↦ fDivD2 f π μ₀ lam v x by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
        exact iteratedDeriv_two_tempRatio ha hb hfdiff hfdiff₂ hball hv x).deriv_eq]
    exact (show DifferentiableAt ℝ (fun v ↦ fDivD2 f π μ₀ lam v x) u from by
      dsimp only [fDivD2]
      exact (((((hfdiff₂ (tempRatio π μ₀ lam u x) (Real.exp_pos _)).comp u hr).fun_mul hr).fun_mul
        ((hs.fun_pow 2).fun_sub (differentiableAt_temperingFisherInfo ha hb (hball hu)))).fun_add
        (((hfdiff₃ (tempRatio π μ₀ lam u x) (Real.exp_pos _)).comp u hr).fun_mul
          ((hr.fun_mul hs).fun_pow 2)))).hasDerivAt.hasDerivWithinAt
  have hmv : ‖fDivD2 f π μ₀ lam t x - fDivD2 f π μ₀ lam lam x‖ ≤ bound₃ x * ‖t - lam‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hx
      (convex_ball lam δ) (Metric.mem_ball_self hδ) ht
  exact (Real.norm_eq_abs _).symm ▸ hmv.trans (by
    rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
end SecondDeriv
end FDivergenceDeriv
private theorem deriv2_at_one {f g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 1)
    (hf : ∀ x > 0, HasDerivAt f (g x) x) : deriv (deriv f) 1 = c :=
  (hg.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)] with x hx
    exact (hf x hx).deriv).deriv
/-- KL divergence generator `f(x) = x * log x` satisfies `f(1) = 0` and `f''(1) = 1`. -/
theorem mul_log_one_and_second_deriv :
    ((1 : ℝ) * Real.log 1 = 0) ∧ deriv (deriv (fun x : ℝ ↦ x * Real.log x)) 1 = 1 :=
  ⟨by simp, deriv2_at_one (g := fun x ↦ Real.log x + 1)
    (by simpa using (Real.hasDerivAt_log one_ne_zero).add_const (1 : ℝ)) fun x hx ↦ by
      convert (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne') using 1
      rw [one_mul, mul_inv_cancel₀ hx.ne']⟩
/-- Reverse KL generator `f(x) = -log x` satisfies `f(1) = 0` and `f''(1) = 1`. -/
theorem neg_log_one_and_second_deriv :
    (-Real.log (1 : ℝ) = 0) ∧ deriv (deriv (fun x : ℝ ↦ -Real.log x)) 1 = 1 :=
  ⟨by simp, deriv2_at_one (g := fun x ↦ -x⁻¹)
    (by simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).fun_neg)
    fun x hx ↦ (Real.hasDerivAt_log hx.ne').fun_neg⟩
/-- `α`-divergence generator satisfies `f_α(1) = 0` and `f_α''(1) = 1` for `α ≠ 0, 1`. -/
theorem alphaDivFun_one_and_second_deriv {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (((1 : ℝ) ^ a - 1 - a * (1 - 1)) / (a * (a - 1)) = 0) ∧
      deriv (deriv (fun x : ℝ ↦ (x ^ a - 1 - a * (x - 1)) / (a * (a - 1)))) 1 = 1 := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  refine ⟨by simp, deriv2_at_one (g := fun x ↦ (x ^ (a - 1) - 1) / (a - 1)) (by
    convert ((Real.hasDerivAt_rpow_const (p := a - 1)
      (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))).sub_const 1).div_const (a - 1) using 1
    simp [ha1']) fun x hx ↦ ?_⟩
  convert (((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).sub_const 1).fun_sub
    (by simpa using ((hasDerivAt_id' x).sub_const 1).const_mul a)).div_const (a * (a - 1)) using 1
  field_simp [ha0, ha1']
/-- `χ²`-divergence generator `f(x) = (x - 1)^2` satisfies `f(1) = 0` and `f''(1) = 2`. -/
theorem chiSqFun_one_and_second_deriv :
    (((1 : ℝ) - 1) ^ 2 = 0) ∧ deriv (deriv (fun x : ℝ ↦ (x - 1) ^ 2)) 1 = 2 :=
  ⟨by norm_num, deriv2_at_one (g := fun x ↦ 2 * (x - 1))
    (by simpa using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul 2)
    fun x _ ↦ by simpa using ((hasDerivAt_id' x).sub_const 1).fun_pow 2⟩
/-- On tempered measures, the `x * log x` `f`-divergence equals `klDiv`. -/
theorem fDiv_temperedMeasure_mul_log_eq_klDiv [IsProbabilityMeasure μ₀] {lam lam' : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (hInt' : Integrable (fun x ↦ Real.exp (lam' * logDensityRatio π μ₀ x)) μ₀) :
    fDiv (fun t : ℝ ↦ t * Real.log t) (temperedMeasure π μ₀ lam') (temperedMeasure π μ₀ lam) =
      klDiv (temperedMeasure π μ₀ lam') (temperedMeasure π μ₀ lam) :=
  have := isProbabilityMeasure_temperedMeasure hInt
  have := isProbabilityMeasure_temperedMeasure hInt'
  fDiv_mul_log _ _
/-- On tempered measures, the `(x - 1)^2` `f`-divergence equals `chiSqDiv`. -/
theorem fDiv_temperedMeasure_sub_one_sq_eq_chiSqDiv [IsProbabilityMeasure μ₀] {lam lam' : ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (hInt' : Integrable (fun x ↦ Real.exp (lam' * logDensityRatio π μ₀ x)) μ₀) :
    fDiv (fun t : ℝ ↦ (t - 1) ^ 2) (temperedMeasure π μ₀ lam') (temperedMeasure π μ₀ lam) =
      chiSqDiv (temperedMeasure π μ₀ lam') (temperedMeasure π μ₀ lam) :=
  have := isProbabilityMeasure_temperedMeasure hInt
  have := isProbabilityMeasure_temperedMeasure hInt'
  fDiv_sub_one_sq _ _
section Variational
variable [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] {μ : Measure α} [IsProbabilityMeasure μ]
  (hμμ₀ : μ ≪ μ₀) (hμπ : μ ≪ π) {lam : ℝ}
  (hIntExp : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
include hμμ₀ hμπ hIntExp
private theorem llr_temperedMeasure_right_ae : llr μ (temperedMeasure π μ₀ lam) =ᵐ[μ]
    fun x ↦ (1 - lam) * llr μ μ₀ x + lam * llr μ π x + logPartition π μ₀ lam := by
  rw [temperedMeasure_eq_tilted hIntExp]; filter_upwards [llr_tilted_right hμμ₀ hIntExp,
    hμμ₀ (Measure.rnDeriv_mul_rnDeriv (μ := μ) (ν := π) (κ := μ₀) hμπ),
    Measure.rnDeriv_pos hμμ₀, Measure.rnDeriv_pos hμπ,
    hμπ (μ.rnDeriv_lt_top π), hμμ₀ (π.rnDeriv_lt_top μ₀)] with x hx hxm h0 hπ hπt hπ0t
  have hp : 0 < π.rnDeriv μ₀ x := pos_iff_ne_zero.mpr fun hz ↦ h0.ne' (by simpa [hz] using hxm.symm)
  rw [hx, ← logPartition_apply, logDensityRatio_apply, llr_def, llr_def, llr_def]; dsimp only
  rw [show (μ.rnDeriv μ₀ x).toReal = (μ.rnDeriv π x).toReal * (π.rnDeriv μ₀ x).toReal by
      rw [show μ.rnDeriv μ₀ x = _ * _ from hxm.symm, ENNReal.toReal_mul],
    Real.log_mul (ENNReal.toReal_pos hπ.ne' hπt.ne).ne' (ENNReal.toReal_pos hp.ne' hπ0t.ne).ne']
  ring
variable (hInt₀ : Integrable (llr μ μ₀) μ) (hIntπ : Integrable (llr μ π) μ)
include hInt₀ hIntπ
/-- Variational identity: `(1 - λ) KL(μ | μ₀) + λ KL(μ | π) = KL(μ | μ_λ) - ψ(λ)`. -/
theorem weighted_klDiv_eq_klDiv_temperedMeasure_sub_logPartition :
    (1 - lam) * (klDiv μ μ₀).toReal + lam * (klDiv μ π).toReal =
      (klDiv μ (temperedMeasure π μ₀ lam)).toReal - logPartition π μ₀ lam := by
  have := isProbabilityMeasure_temperedMeasure hIntExp
  have hμac : μ ≪ temperedMeasure π μ₀ lam :=
    temperedMeasure_eq_tilted hIntExp ▸ hμμ₀.trans (absolutelyContinuous_tilted hIntExp)
  have hA : Integrable (fun x ↦ (1 - lam) * llr μ μ₀ x) μ := hInt₀.const_mul (1 - lam)
  have hB : Integrable (fun x ↦ lam * llr μ π x) μ := hIntπ.const_mul lam
  rw [toReal_klDiv_of_measure_eq hμac (by simp), toReal_klDiv_of_measure_eq hμμ₀ (by simp),
    toReal_klDiv_of_measure_eq hμπ (by simp),
    integral_congr_ae (llr_temperedMeasure_right_ae hμμ₀ hμπ hIntExp),
    integral_add (show Integrable (fun x ↦ (1 - lam) * llr μ μ₀ x + lam * llr μ π x) μ from
      hA.add hB) (integrable_const _), integral_add hA hB,
    integral_const_mul, integral_const_mul]; simp
/-- `temperedMeasure π μ₀ lam` uniquely minimizes `μ ↦ (1 - λ) KL(μ | μ₀) + λ KL(μ | π)`. -/
theorem temperedMeasure_unique_minimizer_weighted_klDiv :
    -logPartition π μ₀ lam ≤ (1 - lam) * (klDiv μ μ₀).toReal + lam * (klDiv μ π).toReal ∧
      ((1 - lam) * (klDiv μ μ₀).toReal + lam * (klDiv μ π).toReal = -logPartition π μ₀ lam ↔
        μ = temperedMeasure π μ₀ lam) := by
  have := isProbabilityMeasure_temperedMeasure hIntExp
  have hμac : μ ≪ temperedMeasure π μ₀ lam :=
    temperedMeasure_eq_tilted hIntExp ▸ hμμ₀.trans (absolutelyContinuous_tilted hIntExp)
  have hfin : klDiv μ (temperedMeasure π μ₀ lam) ≠ ⊤ := by
    rw [klDiv_of_ac_of_integrable hμac ((((hInt₀.const_mul (1 - lam)).add (hIntπ.const_mul lam)).add
      (integrable_const _)).congr (llr_temperedMeasure_right_ae hμμ₀ hμπ hIntExp).symm)]
    exact ENNReal.ofReal_ne_top
  rw [weighted_klDiv_eq_klDiv_temperedMeasure_sub_logPartition hμμ₀ hμπ hIntExp hInt₀ hIntπ]
  refine ⟨by linarith [ENNReal.toReal_nonneg (a := klDiv μ (temperedMeasure π μ₀ lam))],
    fun heq ↦ klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp (by linarith)
      |>.resolve_right hfin), by rintro rfl; simp⟩
end Variational
section KLIntegral
variable [IsProbabilityMeasure μ₀] {a b : ℝ}
  (ha : Integrable (fun x ↦ Real.exp (a * logDensityRatio π μ₀ x)) μ₀)
  (hb : Integrable (fun x ↦ Real.exp (b * logDensityRatio π μ₀ x)) μ₀)
include ha hb
/-- Integral representation: `KL(μ_{λ₁} | μ_{λ₂}) = ∫ u in λ₁..λ₂, (λ₂ - u) * I(u)`. -/
theorem klDiv_temperedMeasure_eq_intervalIntegral {lamPrev lamCurr : ℝ}
    (hPrev : lamPrev ∈ Set.Ioo a b) (hCurr : lamCurr ∈ Set.Ioo a b) :
    (klDiv (temperedMeasure π μ₀ lamPrev) (temperedMeasure π μ₀ lamCurr)).toReal =
      ∫ u in lamPrev..lamCurr, (lamCurr - u) * temperingFisherInfo π μ₀ u := by
  have hsub := Set.ordConnected_Ioo.uIcc_subset hPrev hCurr
  have hv : ∀ x ∈ Set.uIcc lamPrev lamCurr,
      HasDerivAt (deriv (logPartition π μ₀)) (temperingFisherInfo π μ₀ x) x :=
    fun x hx ↦ hasDerivAt_deriv_logPartition ha hb (hsub hx)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ by simpa using (hasDerivAt_const x lamCurr).fun_sub (hasDerivAt_id' x)) hv
    intervalIntegrable_const (ContinuousOn.intervalIntegrable fun x hx ↦
      (differentiableAt_temperingFisherInfo ha hb (hsub hx)).continuousAt.continuousWithinAt)]
  simp only [sub_self, zero_mul, zero_sub, neg_mul, one_mul, intervalIntegral.integral_neg,
    sub_neg_eq_add, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
      have hd := hasDerivAt_logPartition ha hb (hsub hx); rwa [← hd.deriv] at hd)
      (ContinuousOn.intervalIntegrable fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt),
    klDiv_temperedMeasure_temperedMeasure (intExp_of_Ioo ha hb hPrev) (intExp_of_Ioo ha hb hCurr)
      (by simpa only [pow_one] using integrable_pow_logDensityRatio_temperedMeasure ha hb 1 hPrev),
    (hasDerivAt_logPartition ha hb hPrev).deriv]; ring
/-- Time derivative of `KL(μ_{λ(t)} | μ_{λ_n})` along a differentiable schedule `λ`. -/
theorem hasDerivAt_klDiv_temperedMeasure_comp {lamN t lam' : ℝ} {lam : ℝ → ℝ}
    (ht : lam t ∈ Set.Ioo a b) (hN : lamN ∈ Set.Ioo a b) (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun s ↦ (klDiv (temperedMeasure π μ₀ (lam s)) (temperedMeasure π μ₀ lamN)).toReal)
      (-lam' * (lamN - lam t) * temperingFisherInfo π μ₀ (lam t)) t := by
  set F : ℝ → ℝ := fun u ↦ (lamN - u) * temperingFisherInfo π μ₀ u
  have hFc : ContinuousOn F (Set.Ioo a b) := fun u hu ↦
    ((continuousAt_const.sub continuousAt_id).mul
      (differentiableAt_temperingFisherInfo ha hb hu).continuousAt).continuousWithinAt
  convert ((intervalIntegral.integral_hasDerivAt_left
    (hFc.mono (Set.ordConnected_Ioo.uIcc_subset ht hN)).intervalIntegrable
    (hFc.stronglyMeasurableAtFilter isOpen_Ioo (lam t) ht)
    (hFc.continuousAt (isOpen_Ioo.mem_nhds ht))).comp t hlam).congr_of_eventuallyEq (by
      filter_upwards [hlam.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with s hs
      exact klDiv_temperedMeasure_eq_intervalIntegral ha hb hs hN) using 1; simp only [F]; ring
/-- Time derivative of `KL(μ_{λ(t)} | π)` along a differentiable schedule `λ`. -/
theorem hasDerivAt_klDiv_temperedMeasure_target_comp [IsProbabilityMeasure π] (hπμ : π ≪ μ₀)
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) {t lam' : ℝ} {lam : ℝ → ℝ}
    (ht : lam t ∈ Set.Ioo a b) (h1 : (1 : ℝ) ∈ Set.Ioo a b) (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun s ↦ (klDiv (temperedMeasure π μ₀ (lam s)) π).toReal)
      (-lam' * (1 - lam t) * temperingFisherInfo π μ₀ (lam t)) t := by
  simpa [temperedMeasure_one hπμ hpos] using hasDerivAt_klDiv_temperedMeasure_comp ha hb ht h1 hlam
end KLIntegral
/-- Log-normalizing-constant bias identity along a tempering schedule with `λ_0 = 0, λ_T = 1`. -/
theorem logPartition_sub_sum_integral_log_smcWeight [IsProbabilityMeasure μ₀] {lam : ℕ → ℝ} {T : ℕ}
    (h0 : lam 0 = 0) (hT : lam T = 1)
    (hIntExp : ∀ k ≤ T, Integrable (fun x ↦ Real.exp (lam k * logDensityRatio π μ₀ x)) μ₀)
    (hIntS : ∀ k < T, Integrable (logDensityRatio π μ₀) (temperedMeasure π μ₀ (lam k))) :
    logPartition π μ₀ 1 - ∑ n ∈ Finset.Icc 1 T, ∫ x, Real.log (smcWeight π μ₀ (lam (n - 1)) (lam n)
      x) ∂(temperedMeasure π μ₀ (lam (n - 1))) = ∑ n ∈ Finset.Icc 1 T,
        (klDiv (temperedMeasure π μ₀ (lam (n - 1))) (temperedMeasure π μ₀ (lam n))).toReal := by
  symm; rw [Finset.sum_congr rfl fun n hn ↦ show _ = (logPartition π μ₀ (lam n) -
      logPartition π μ₀ (lam (n - 1))) - ∫ x, Real.log (smcWeight π μ₀ (lam (n - 1)) (lam n) x)
        ∂(temperedMeasure π μ₀ (lam (n - 1))) by
    have hp : n - 1 < T := by rcases Finset.mem_Icc.mp hn with ⟨_, _⟩; omega
    rw [klDiv_temperedMeasure_temperedMeasure (hIntExp (n - 1) hp.le)
      (hIntExp n (Finset.mem_Icc.mp hn).2) (hIntS (n - 1) hp),
      show (fun x ↦ Real.log (smcWeight π μ₀ (lam (n - 1)) (lam n) x)) =
        fun x ↦ (lam n - lam (n - 1)) * logDensityRatio π μ₀ x from
        funext fun x ↦ by rw [smcWeight_apply, Real.log_exp], integral_const_mul]; ring,
    Finset.sum_sub_distrib]; congr 1; suffices ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m,
      (logPartition π μ₀ (lam n) - logPartition π μ₀ (lam (n - 1))) =
      logPartition π μ₀ (lam m) - logPartition π μ₀ (lam 0) by
    rw [this T, h0, hT, logPartition_zero, sub_zero]
  intro m; induction m with | zero => simp | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
      Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
end
end
end Papers.arxiv_2310_11914
