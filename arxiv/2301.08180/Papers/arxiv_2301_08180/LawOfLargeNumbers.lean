module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2301_08180.ConditionalVariational
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.Probability.LargeDeviations.Sanov
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2301_08180.ExcessAndRemark
import Papers.arxiv_2301_08180.LocalLDP
import Papers.arxiv_2301_08180.LocalMCLDP
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Strict Convexity, Unique Zeros, Exponential Concentration, and Laws of Large Numbers

Variational attainment, strict convexity on finite effective domains, non-degeneracy, and
unique-zero characterizations for `alohaRateLIB`, `alohaRateGIB`, `alohaRateLMC`, `alohaRateGMC`,
and `alohaSuccessRateLIB`, together with `Remark 1.2` (`rem-LDPSN`) and `Corollaries 1.12 (L) &
1.13 (L)` (`cor-LLNSALOHA`, `cor-LLNSALOHA-MC`), from `arXiv:2301.08180v1`
(`main.tex`). Proved under standard Lean axioms.

## Formalization Notes

None. -/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2301_08180

/-! ### 1. General variational attainment and strict convexity engine -/

section VariationalEngine

private lemma integrable_min_const {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e) (m : ℕ) :
    Integrable (fun e ↦ min (u e) (m : ℝ)) μ :=
  Integrable.of_bound (hu.min measurable_const).aestronglyMeasurable (m : ℝ)
    (Eventually.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (le_min (hu0 e) (by positivity))]; exact min_le_right _ _)

private lemma integrable_of_min_nat_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    {C : ℝ} (hC : ∀ m : ℕ, ∫ e, min (u e) (m : ℝ) ∂μ ≤ C) : Integrable u μ := by
  have hsup : ∀ e, ENNReal.ofReal (u e) = ⨆ m : ℕ, ENNReal.ofReal (min (u e) (m : ℝ)) := fun e ↦
    le_antisymm (le_iSup_of_le ⌈u e⌉₊ (by rw [min_eq_left (Nat.le_ceil (u e))]))
      (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hmono : Monotone fun (m : ℕ) (e : E) ↦ ENNReal.ofReal (min (u e) (m : ℝ)) :=
    fun _ _ hmn e ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hlint : ∫⁻ e, ENNReal.ofReal (u e) ∂μ ≤ ENNReal.ofReal C := by
    simp_rw [hsup]
    rw [lintegral_iSup (f := fun (m : ℕ) (e : E) ↦ ENNReal.ofReal (min (u e) (m : ℝ)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (hu.min measurable_const)) hmono]
    refine iSup_le fun m ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_min_const μ hu hu0 m)
      (Eventually.of_forall fun e ↦ le_min (hu0 e) (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hC m)
  refine ⟨hu.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun e ↦ (‖u e‖ₑ : ℝ≥0∞)) = fun e ↦ ENNReal.ofReal (u e) from
    funext fun e ↦ Real.eNorm_eq_ofReal (hu0 e)]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

private lemma integral_min_sub_min_le_of_klDiv_le {E : Type*} [MeasurableSpace E]
    (μ π : ProbabilityMeasure E) {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {A : ℝ} (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal A)
    {t : ℝ} (ht : 0 < t) (m M : ℕ) :
    ∫ e, (min (u e) (M : ℝ) - min (u e) (m : ℝ)) ∂(μ : Measure E) ≤
      (A + Real.log (1 + Real.exp (-(m : ℝ)) *
        ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E))) / t := by
  let g : E → ℝ := fun e ↦ min (u e) (M : ℝ) - min (u e) (m : ℝ)
  have hg_meas : Measurable g := (hu.min measurable_const).sub (hu.min measurable_const)
  have hg_bd : ∀ e, |g e| ≤ (M : ℝ) + (m : ℝ) := fun e ↦ (abs_sub _ _).trans (add_le_add
    (by rw [abs_of_nonneg (le_min (hu0 e) (by positivity))]; exact min_le_right _ _)
    (by rw [abs_of_nonneg (le_min (hu0 e) (by positivity))]; exact min_le_right _ _))
  have hf_int : Integrable (fun e ↦ t * g e) (μ : Measure E) :=
    Integrable.of_bound (measurable_const.mul hg_meas).aestronglyMeasurable (t * ((M : ℝ) + m))
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left (hg_bd e) ht.le)
  have hef_int : Integrable (fun e ↦ Real.exp (t * g e)) (π : Measure E) :=
    Integrable.of_bound
      (Real.measurable_exp.comp (measurable_const.mul hg_meas)).aestronglyMeasurable
      (Real.exp (t * ((M : ℝ) + m))) (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg_bd e)) ht.le))
  have hpt : ∀ e, Real.exp (t * g e) ≤ 1 + Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) :=
    fun e ↦ by
      by_cases he : (m : ℝ) < u e
      · have hg_le : g e ≤ u e := by
          dsimp [g]; linarith [min_le_left (u e) (M : ℝ), le_min (hu0 e) (Nat.cast_nonneg m)]
        have h1 : t * g e ≤ (t + 1) * u e - (m : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hg_le ht.le]
        have h2 : Real.exp (t * g e) ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by
          rw [← Real.exp_add, neg_add_eq_sub]; exact Real.exp_le_exp.mpr h1
        linarith
      · push Not at he
        have hg0 : g e ≤ 0 := by
          dsimp [g]; rw [min_eq_left he]; linarith [min_le_left (u e) (M : ℝ)]
        have : Real.exp (t * g e) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
          ht.le hg0)
        linarith [show 0 ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) by positivity]
  have hZ_dom : ∫ e, Real.exp (t * g e) ∂(π : Measure E) ≤
      1 + Real.exp (-(m : ℝ)) * ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E) :=
    (integral_mono hef_int
      ((integrable_const (1 : ℝ)).add ((hexp (t + 1) (by positivity)).const_mul _)) hpt).trans_eq
      (by simp only [Pi.add_apply]
          rw [integral_add (integrable_const _) ((hexp (t + 1) (by positivity)).const_mul _),
            integral_const, integral_const_mul]; simp)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hA0).mp
    ((TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int).trans hkl)
  have hlog := Real.log_le_log (integral_exp_pos hef_int) hZ_dom
  rw [integral_const_mul] at hreal; rw [le_div_iff₀' ht]; linarith

private lemma integrable_of_klDiv_le {E : Type*} [MeasurableSpace E]
    (μ π : ProbabilityMeasure E) {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {A : ℝ} (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal A) :
    Integrable u (μ : Measure E) :=
  integrable_of_min_nat_le (μ : Measure E) hu hu0 fun M ↦ by
    simpa [Nat.cast_zero, min_eq_right (hu0 _)] using
      integral_min_sub_min_le_of_klDiv_le μ π hu hu0 hexp hA0 hkl zero_lt_one 0 M

private lemma integral_sub_min_le_of_klDiv_le {E : Type*} [MeasurableSpace E]
    (μ π : ProbabilityMeasure E) {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hu_int : Integrable u (μ : Measure E))
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {A : ℝ} (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal A)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∫ e, u e ∂(μ : Measure E) - ∫ e, min (u e) (m : ℝ) ∂(μ : Measure E) ≤
      (A + Real.log (1 + Real.exp (-(m : ℝ)) *
        ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E))) / t := by
  have ht_lim : Tendsto
      (fun M : ℕ ↦ ∫ e, (min (u e) (M : ℝ) - min (u e) (m : ℝ)) ∂(μ : Measure E))
      atTop (𝓝 (∫ e, (u e - min (u e) (m : ℝ)) ∂(μ : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun e ↦ u e + (m : ℝ))
      (fun _ ↦ ((hu.min measurable_const).sub (hu.min measurable_const)).aestronglyMeasurable)
      (hu_int.add (integrable_const _)) (fun M ↦ Eventually.of_forall fun e ↦ ?_)
      (Eventually.of_forall fun e ↦ Tendsto.sub (tendsto_atTop_of_eventually_const (i₀ := ⌈u e⌉₊)
        fun M hM ↦ min_eq_left ((Nat.le_ceil (u e)).trans (Nat.cast_le.mpr hM)))
        tendsto_const_nhds)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      [rw [abs_of_nonneg (le_min (hu0 e) (by positivity))];
        rw [abs_of_nonneg (le_min (hu0 e) (by positivity))]] <;>
      [exact min_le_left _ _; exact min_le_right _ _]
  rw [integral_sub hu_int (integrable_min_const (μ : Measure E) hu hu0 m)] at ht_lim
  exact le_of_tendsto ht_lim (Eventually.of_forall fun M ↦
    integral_min_sub_min_le_of_klDiv_le μ π hu hu0 hexp hA0 hkl ht m M)

private lemma exists_eq_coupledMomentInf {E W : Type*}
    [TopologicalSpace E] [DiscreteTopology E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (π : ProbabilityMeasure E) {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (w : E → W) (hw_cont : Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, w e ∂(μ : Measure E)))
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {x : ℝ × W}
    (hx : (⨅ (μ : ProbabilityMeasure E)
      (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
        ∫ e, w e ∂(μ : Measure E) = x.2), klDiv (μ : Measure E) (π : Measure E)) ≠ ∞) :
    ∃ μ : ProbabilityMeasure E, Integrable u (μ : Measure E) ∧
      ∫ e, u e ∂(μ : Measure E) = x.1 ∧ ∫ e, w e ∂(μ : Measure E) = x.2 ∧
      klDiv (μ : Measure E) (π : Measure E) =
        ⨅ (μ' : ProbabilityMeasure E)
          (_ : Integrable u (μ' : Measure E) ∧ ∫ e, u e ∂(μ' : Measure E) = x.1 ∧
            ∫ e, w e ∂(μ' : Measure E) = x.2), klDiv (μ' : Measure E) (π : Measure E) := by
  let I : ℝ × W → ℝ≥0∞ := fun y ↦ ⨅ (μ : ProbabilityMeasure E)
    (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = y.1 ∧
      ∫ e, w e ∂(μ : Measure E) = y.2), klDiv (μ : Measure E) (π : Measure E)
  change I x ≠ ∞ at hx; lift I x to ℝ≥0 using hx with A hA; let a : ℝ≥0 := A + 1
  have hseq : ∀ n : ℕ, ∃ μ : ProbabilityMeasure E,
      (Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
        ∫ e, w e ∂(μ : Measure E) = x.2) ∧
      klDiv (μ : Measure E) (π : Measure E) <
        (A : ℝ≥0∞) + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    simpa only [I, iInf_lt_iff, exists_prop] using
      (hA ▸ ENNReal.lt_add_right ENNReal.coe_ne_top (by positivity) :
        I x < (A : ℝ≥0∞) + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞))
  choose μ hμ_mom hμ_lt using hseq
  have hμ_le : ∀ n : ℕ, μ n ∈ {ν : ProbabilityMeasure E | sanovRate π ν ≤ (a : ℝ≥0∞)} :=
    fun n ↦ (hμ_lt n).le.trans (by
      rw [show (a : ℝ≥0∞) = (A : ℝ≥0∞) + (1 : ℝ≥0) from by simp [a]]
      exact add_le_add le_rfl (ENNReal.coe_le_coe.mpr
        (inv_le_one_of_one_le₀ (show (1 : ℝ≥0) ≤ (n : ℝ≥0) + 1 by exact_mod_cast Nat.succ_pos n))))
  obtain ⟨μ₀, hμ₀K, φ, hφ_mono, hφ_lim⟩ :=
    ((isGoodRateFunction_sanovRate_polish π).isCompact_sublevel a
      ENNReal.coe_ne_top).tendsto_subseq hμ_le
  have hkl₀ : klDiv (μ₀ : Measure E) (π : Measure E) ≤ ENNReal.ofReal (a : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, ← sanovRate_def]; exact hμ₀K
  have hu₀_int := integrable_of_klDiv_le μ₀ π hu hu0 hexp a.coe_nonneg hkl₀
  have hw₀ : ∫ e, w e ∂(μ₀ : Measure E) = x.2 := by
    have htend : Tendsto (fun k : ℕ ↦ ∫ e, w e ∂(μ (φ k) : Measure E)) atTop
        (𝓝 (∫ e, w e ∂(μ₀ : Measure E))) := hw_cont.continuousAt.tendsto.comp hφ_lim
    rw [show (fun k : ℕ ↦ ∫ e, w e ∂(μ (φ k) : Measure E)) = fun _ ↦ x.2 from
      funext fun k ↦ (hμ_mom (φ k)).2.2] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hu₀ : ∫ e, u e ∂(μ₀ : Measure E) = x.1 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let t : ℝ := ((a : ℝ) + 1) / (ε / 6); have ht : 0 < t := by positivity
    let Z : ℝ := ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E)
    have hlim0 : Tendsto (fun m : ℕ ↦ Real.log (1 + Real.exp (-(m : ℝ)) * Z) / t) atTop (𝓝 0) :=
      by simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const Z))).div_const t
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim0).2 (ε / 6) (by positivity)).exists
    have htrunc_cont := continuous_integral_discrete_bounded (fun e ↦ min (u e) (m : ℝ))
      (Nat.cast_nonneg m) fun e ↦ by
        rw [abs_of_nonneg (le_min (hu0 e) (by positivity))]; exact min_le_right _ _
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp
      (htrunc_cont.continuousAt.tendsto.comp hφ_lim) (ε / 6) (by positivity)
    have hkm := hk k le_rfl
    dsimp only [Function.comp_apply] at hkm
    have htail : ∀ ν : ProbabilityMeasure E, Integrable u (ν : Measure E) →
        sanovRate π ν ≤ (a : ℝ≥0∞) →
        |∫ e, u e ∂(ν : Measure E) - ∫ e, min (u e) (m : ℝ) ∂(ν : Measure E)| < ε / 3 := by
      intro ν hν_int hν_kl
      have hnn := sub_nonneg.mpr (integral_mono
        (integrable_min_const (ν : Measure E) hu hu0 m) hν_int fun _ ↦ min_le_left _ _)
      have hkl' : klDiv (ν : Measure E) (π : Measure E) ≤ ENNReal.ofReal (a : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ← sanovRate_def]; exact hν_kl
      have hb := integral_sub_min_le_of_klDiv_le ν π hu hu0 hν_int hexp a.coe_nonneg hkl' ht m
      have hdiv_lt : (a : ℝ) / t < ε / 6 := by
        rw [div_lt_iff₀ ht]; have : t * (ε / 6) = (a : ℝ) + 1 := div_mul_cancel₀ _ (by positivity)
        linarith
      rw [abs_of_nonneg hnn, add_div] at *; linarith
    have hb1 := htail (μ (φ k)) (hμ_mom (φ k)).1 (hμ_le (φ k))
    have hb2 := htail μ₀ hu₀_int hμ₀K
    rw [Real.dist_eq] at hkm ⊢
    rw [(hμ_mom (φ k)).2.1] at hb1
    have h1 := abs_sub_le (∫ e, u e ∂(μ₀ : Measure E))
      (∫ e, min (u e) (m : ℝ) ∂(μ₀ : Measure E)) x.1
    have h2 := abs_sub_le (∫ e, min (u e) (m : ℝ) ∂(μ₀ : Measure E))
      (∫ e, min (u e) (m : ℝ) ∂(μ (φ k) : Measure E)) x.1
    rw [abs_sub_comm (∫ e, min (u e) (m : ℝ) ∂(μ₀ : Measure E))
        (∫ e, min (u e) (m : ℝ) ∂(μ (φ k) : Measure E)),
      abs_sub_comm (∫ e, min (u e) (m : ℝ) ∂(μ (φ k) : Measure E)) x.1] at h2
    linarith
  have hkl_le : klDiv (μ₀ : Measure E) (π : Measure E) ≤ I x := by
    rw [← hA]; refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hclosed : IsClosed {ν : ProbabilityMeasure E | sanovRate π ν ≤ (A : ℝ≥0∞) + (δ : ℝ≥0∞)} :=
      (isGoodRateFunction_sanovRate_polish π).lowerSemicontinuous.isClosed_preimage _
    obtain ⟨N, hN⟩ := exists_nat_gt (δ : ℝ)⁻¹
    refine hclosed.mem_of_tendsto hφ_lim (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hφ_ge : N ≤ φ k := hk.trans (hφ_mono.id_le k)
    have hinv : (((φ k + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ (δ : ℝ≥0∞) := by
      refine ENNReal.coe_le_coe.mpr ?_; rw [← NNReal.coe_le_coe, NNReal.coe_inv]; push_cast
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1) hδ).mpr
        (hN.le.trans (by exact_mod_cast (by omega : N ≤ φ k + 1)))
    exact (hμ_lt (φ k)).le.trans (add_le_add_right hinv _)
  exact ⟨μ₀, hu₀_int, hu₀, hw₀, le_antisymm hkl_le (iInf₂_le μ₀ ⟨hu₀_int, hu₀, hw₀⟩)⟩

private lemma isProb_mixMeas {E : Type*} [MeasurableSpace E] (μ₁ μ₂ : ProbabilityMeasure E)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    IsProbabilityMeasure (Real.toNNReal t₁ • (μ₁ : Measure E) +
      Real.toNNReal t₂ • (μ₂ : Measure E)) := ⟨by
  have ha : Real.toNNReal t₁ + Real.toNNReal t₂ = 1 := by
    ext; simp [Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂, ht]
  simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
    ← ENNReal.coe_add, ha, ENNReal.coe_one]⟩

private def mixProbMeasure {E : Type*} [MeasurableSpace E] (μ₁ μ₂ : ProbabilityMeasure E)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) : ProbabilityMeasure E :=
  let _ := isProb_mixMeas μ₁ μ₂ ht₁ ht₂ ht
  (Real.toNNReal t₁ • (μ₁ : Measure E) + Real.toNNReal t₂ • (μ₂ : Measure E)).toProbabilityMeasure

private lemma coe_mixProbMeasure {E : Type*} [MeasurableSpace E] (μ₁ μ₂ : ProbabilityMeasure E)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    (mixProbMeasure μ₁ μ₂ ht₁ ht₂ ht : Measure E) =
      Real.toNNReal t₁ • (μ₁ : Measure E) + Real.toNNReal t₂ • (μ₂ : Measure E) := by
  let _ := isProb_mixMeas μ₁ μ₂ ht₁ ht₂ ht; exact Measure.coe_toProbabilityMeasure _

private lemma mixProbMeasure_coupled_moments {E W : Type*} [MeasurableSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : E → ℝ} {w : E → W}
    (hw_int : ∀ μ : ProbabilityMeasure E, Integrable w (μ : Measure E))
    {μ₁ μ₂ : ProbabilityMeasure E} {x₁ x₂ : ℝ × W} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1)
    (hu₁ : Integrable u (μ₁ : Measure E)) (hu₂ : Integrable u (μ₂ : Measure E))
    (hu₁_eq : ∫ e, u e ∂(μ₁ : Measure E) = x₁.1) (hu₂_eq : ∫ e, u e ∂(μ₂ : Measure E) = x₂.1)
    (hw₁_eq : ∫ e, w e ∂(μ₁ : Measure E) = x₁.2) (hw₂_eq : ∫ e, w e ∂(μ₂ : Measure E) = x₂.2) :
    let μ := mixProbMeasure μ₁ μ₂ ht₁ ht₂ ht
    Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = (t₁ • x₁ + t₂ • x₂).1 ∧
      ∫ e, w e ∂(μ : Measure E) = (t₁ • x₁ + t₂ • x₂).2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_mixProbMeasure]; exact hu₁.smul_measure_nnreal.add_measure hu₂.smul_measure_nnreal
  · rw [coe_mixProbMeasure, integral_add_measure hu₁.smul_measure_nnreal hu₂.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp_rw [NNReal.smul_def]
    rw [Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂, hu₁_eq, hu₂_eq]; rfl
  · rw [coe_mixProbMeasure,
      integral_add_measure (hw_int μ₁).smul_measure_nnreal (hw_int μ₂).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp_rw [NNReal.smul_def]
    rw [Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂, hw₁_eq, hw₂_eq]; rfl

private lemma strictConvexOn_coupledMomentInf {E W : Type*}
    [TopologicalSpace E] [DiscreteTopology E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (π : ProbabilityMeasure E) {u : E → ℝ} (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (w : E → W) (hw_int : ∀ μ : ProbabilityMeasure E, Integrable w (μ : Measure E))
    (hw_cont : Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, w e ∂(μ : Measure E)))
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E)) :
    let I : ℝ × W → ℝ≥0∞ := fun x ↦ ⨅ (μ : ProbabilityMeasure E)
      (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
        ∫ e, w e ∂(μ : Measure E) = x.2), klDiv (μ : Measure E) (π : Measure E)
    StrictConvexOn ℝ {x : ℝ × W | I x ≠ ∞} (fun x ↦ (I x).toReal) := by
  intro I
  have hconv : Convex ℝ {x : ℝ × W | I x ≠ ∞} := fun x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ ht ↦ by
    obtain ⟨μ₁, hu₁, hu₁_eq, hw₁_eq, hkl₁⟩ :=
      exists_eq_coupledMomentInf π hu hu0 w hw_cont hexp hx₁
    obtain ⟨μ₂, hu₂, hu₂_eq, hw₂_eq, hkl₂⟩ :=
      exists_eq_coupledMomentInf π hu hu0 w hw_cont hexp hx₂
    have hkl₁' : klDiv (μ₁ : Measure E) (π : Measure E) = I x₁ := hkl₁
    have hkl₂' : klDiv (μ₂ : Measure E) (π : Measure E) = I x₂ := hkl₂
    have ha : Real.toNNReal t₁ + Real.toNNReal t₂ = 1 := by
      ext; simp [Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂, ht]
    have hle : I (t₁ • x₁ + t₂ • x₂) ≤
        (Real.toNNReal t₁ : ℝ≥0∞) * I x₁ + (Real.toNNReal t₂ : ℝ≥0∞) * I x₂ := by
      refine (iInf₂_le (mixProbMeasure μ₁ μ₂ ht₁ ht₂ ht)
        (mixProbMeasure_coupled_moments hw_int ht₁ ht₂ ht hu₁ hu₂
          hu₁_eq hu₂_eq hw₁_eq hw₂_eq)).trans ?_
      rw [coe_mixProbMeasure, ← hkl₁', ← hkl₂']; exact TauCeti.klDiv_smul_add_smul_le ha
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hx₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hx₂⟩) hle
  refine ⟨hconv, fun x₁ hx₁ x₂ hx₂ hne t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  obtain ⟨μ₁, hu₁, hu₁_eq, hw₁_eq, hkl₁⟩ := exists_eq_coupledMomentInf π hu hu0 w hw_cont hexp hx₁
  obtain ⟨μ₂, hu₂, hu₂_eq, hw₂_eq, hkl₂⟩ := exists_eq_coupledMomentInf π hu hu0 w hw_cont hexp hx₂
  have hkl₁' : klDiv (μ₁ : Measure E) (π : Measure E) = I x₁ := hkl₁
  have hkl₂' : klDiv (μ₂ : Measure E) (π : Measure E) = I x₂ := hkl₂
  have hμ_ne : (μ₁ : Measure E) ≠ (μ₂ : Measure E) := fun heq ↦ hne <| by
    ext <;> [rw [← hu₁_eq, ← hu₂_eq, heq]; rw [← hw₁_eq, ← hw₂_eq, heq]]
  have ha : Real.toNNReal t₁ + Real.toNNReal t₂ = 1 := by
    ext; simp [Real.coe_toNNReal _ ht₁.le, Real.coe_toNNReal _ ht₂.le, ht]
  have hlt_kl : I (t₁ • x₁ + t₂ • x₂) <
      (Real.toNNReal t₁ : ℝ≥0∞) * I x₁ + (Real.toNNReal t₂ : ℝ≥0∞) * I x₂ := by
    refine (iInf₂_le (mixProbMeasure μ₁ μ₂ ht₁.le ht₂.le ht)
      (mixProbMeasure_coupled_moments hw_int ht₁.le ht₂.le ht hu₁ hu₂
        hu₁_eq hu₂_eq hw₁_eq hw₂_eq)).trans_lt ?_
    rw [coe_mixProbMeasure, ← hkl₁', ← hkl₂']
    exact TauCeti.klDiv_smul_add_smul_lt (Real.toNNReal_pos.mpr ht₁) (Real.toNNReal_pos.mpr ht₂)
      ha (hkl₁'.symm ▸ hx₁) (hkl₂'.symm ▸ hx₂) hμ_ne
  have hreal := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hx₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hx₂⟩) hlt_kl
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hx₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hx₂), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal _ ht₁.le,
    Real.coe_toNNReal _ ht₂.le] at hreal
  simpa only [smul_eq_mul] using hreal

private lemma strictConvexOn_toReal_add {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f g : E → ℝ≥0∞}
    (hf : StrictConvexOn ℝ {x | f x ≠ ∞} (fun x ↦ (f x).toReal))
    (hg : ConvexOn ℝ {x | g x ≠ ∞} (fun x ↦ (g x).toReal)) :
    StrictConvexOn ℝ {x | f x + g x ≠ ∞} (fun x ↦ (f x + g x).toReal) := by
  have hdom : {x | f x + g x ≠ ∞} = {x | f x ≠ ∞} ∩ {x | g x ≠ ∞} := by ext x; simp
  rw [hdom]; refine ⟨hf.1.inter hg.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hz := (hf.1.inter hg.1) hx hy ha.le hb.le hab; dsimp only
  rw [ENNReal.toReal_add hz.1 hz.2, ENNReal.toReal_add hx.1 hx.2, ENNReal.toReal_add hy.1 hy.2]
  have hf_lt := hf.2 hx.1 hy.1 hxy ha hb hab; have hg_le := hg.2 hx.2 hy.2 ha.le hb.le hab
  simp only [smul_eq_mul] at hf_lt hg_le ⊢; linarith

end VariationalEngine

/-! ### 2. Rate-function attainment and strict convexity -/

section RateAttainmentAndConvexity

private lemma integrable_exp_mul_mcRef (b p : ℝ) (κ : ℕ) (t : ℝ) :
    Integrable (fun ij : AlohaMCSupport κ ↦ Real.exp (t * (ij.1.1 : ℝ)))
      (alohaMCRefMeasure b p κ) := by
  have hmap : (alohaMCRefMeasure b p κ).map (fun ij : AlohaMCSupport κ ↦ ij.1.1) =
      poissonMeasure (∑ _ : Fin κ, Real.toNNReal (b * p / (κ : ℝ))) := by
    rw [alohaMCRefMeasure_def,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      show ((fun ij : AlohaMCSupport κ ↦ ij.1.1) ∘ alohaMCChannelSummary) =
        fun z : Fin κ → ℕ ↦ ∑ c, z c from funext fun z ↦ alohaMCChannelSummary_coe_fst z]
    exact TauCeti.Probability.map_sum_pi_poissonMeasure _
  have hint := integrable_exp_mul_poisson (∑ _ : Fin κ, Real.toNNReal (b * p / (κ : ℝ))) t
  rw [← hmap] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mp hint

private def alohaIBPair (κ k : ℕ) : ℝ × ℝ :=
  (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then 1 else 0)

private lemma integrable_alohaIBPair (κ : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Integrable (alohaIBPair κ) μ :=
  (integrable_ite_le μ κ).prodMk (Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable 1
    (Eventually.of_forall fun k ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num))

private lemma hasAlohaIBMoments_iff_prod (κ : ℕ) (μ : ProbabilityMeasure ℕ) (x : ℝ × ℝ × ℝ) :
    HasAlohaIBMoments κ μ x ↔
      Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧ ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
        ∫ k, alohaIBPair κ k ∂(μ : Measure ℕ) = x.2 := by
  rw [hasAlohaIBMoments_iff_integral]
  have hi := integrable_alohaIBPair κ (μ : Measure ℕ)
  have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi).symm
  dsimp at hsnd
  have hprod : ∫ k : ℕ, alohaIBPair κ k ∂(μ : Measure ℕ) =
      (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂(μ : Measure ℕ),
        (μ : Measure ℕ).real (Set.Iic κ)) := by
    refine Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi).symm ?_
    rw [hsnd]; simp only [alohaIBPair]
    rw [show (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) = (Set.Iic κ).indicator 1 from by
        ext k; simp [Set.indicator_apply], integral_indicator_one measurableSet_Iic]
  rw [hprod, Prod.ext_iff]

private lemma continuous_alohaIB_w (κ : ℕ) :
    Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k : ℕ, alohaIBPair κ k ∂(μ : Measure ℕ)) := by
  have hc₁ := continuous_integral_discrete_bounded (fun k ↦ if k ≤ κ then (k : ℝ) else 0)
    (Nat.cast_nonneg κ) fun k ↦ by
      split_ifs with h
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h
      · simp
  have hc₂ := continuous_integral_discrete_bounded (fun k ↦ if k ≤ κ then (1 : ℝ) else 0)
    zero_le_one fun k ↦ by split_ifs <;> norm_num
  refine (hc₁.prodMk hc₂).congr fun μ ↦ ?_
  have hi := integrable_alohaIBPair κ (μ : Measure ℕ)
  exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi)

private lemma alohaRateLIB_eq_coupled (b p : ℝ) (κ : ℕ) :
    alohaRateLIB b p κ = fun x : ℝ × ℝ × ℝ ↦ ⨅ (μ : ProbabilityMeasure ℕ)
      (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧ ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
        ∫ k, alohaIBPair κ k ∂(μ : Measure ℕ) = x.2),
      klDiv (μ : Measure ℕ) ((poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure :
        Measure ℕ) := by
  funext x; rw [alohaRateLIB_def, Measure.coe_toProbabilityMeasure]
  congr 1; funext μ; exact iInf_congr_Prop (hasAlohaIBMoments_iff_prod κ μ x) fun _ ↦ rfl

/-- Attainment of the variational infimum for `alohaRateLIB` whenever `alohaRateLIB b p κ x ≠ ∞`. -/
theorem exists_eq_alohaRateLIB (b p : ℝ) (κ : ℕ) {x : ℝ × ℝ × ℝ}
    (hx : alohaRateLIB b p κ x ≠ ∞) :
    ∃ μ : ProbabilityMeasure ℕ, HasAlohaIBMoments κ μ x ∧
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) = alohaRateLIB b p κ x := by
  rw [alohaRateLIB_eq_coupled] at hx ⊢
  obtain ⟨μ, hu_int, hu_eq, hw_eq, hkl⟩ := exists_eq_coupledMomentInf
    (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure (measurable_of_countable _)
    (fun k ↦ Nat.cast_nonneg k) (alohaIBPair κ) (continuous_alohaIB_w κ)
    (fun t _ ↦ by rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_poisson _ t) hx
  exact ⟨μ, (hasAlohaIBMoments_iff_prod κ μ x).mpr ⟨hu_int, hu_eq, hw_eq⟩,
    by simpa [Measure.coe_toProbabilityMeasure] using hkl⟩

/-- Attainment of the variational infimum for `alohaRateGIB` whenever `alohaRateGIB b p κ x ≠ ∞`. -/
theorem exists_eq_alohaRateGIB (b p : ℝ) (κ : ℕ) {x : ℝ × ℝ × ℝ}
    (hx : alohaRateGIB b p κ x ≠ ∞) :
    ∃ μ : ProbabilityMeasure ℕ, HasAlohaIBMoments κ μ x ∧
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
        alohaGlobalExcess b p x.1 = alohaRateGIB b p κ x := by
  rw [alohaRateGIB_def] at hx ⊢
  obtain ⟨μ, hμ, hkl⟩ := exists_eq_alohaRateLIB b p κ (ENNReal.add_ne_top.mp hx).1
  exact ⟨μ, hμ, by rw [hkl]⟩

private lemma alohaRateLMC_eq_coupled (b p : ℝ) (κ : ℕ) :
    alohaRateLMC b p κ = fun y ↦ ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
      (_ : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure (AlohaMCSupport κ)) ∧
        ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure (AlohaMCSupport κ)) = y.1 ∧
        ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure (AlohaMCSupport κ)) = y.2),
      klDiv (ν : Measure (AlohaMCSupport κ))
        ((alohaMCRefMeasure b p κ).toProbabilityMeasure : Measure (AlohaMCSupport κ)) := by
  rw [Measure.coe_toProbabilityMeasure]
  funext y; simp only [alohaRateLMC_def, hasAlohaMCMoments_iff]

/-- Attainment of the variational infimum for `alohaRateLMC` whenever `alohaRateLMC b p κ x ≠ ∞`. -/
theorem exists_eq_alohaRateLMC (b p : ℝ) (κ : ℕ) {x : ℝ × ℝ} (hx : alohaRateLMC b p κ x ≠ ∞) :
    ∃ ν : ProbabilityMeasure (AlohaMCSupport κ), HasAlohaMCMoments ν x ∧
      klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) = alohaRateLMC b p κ x := by
  have _ : PolishSpace (AlohaMCSupport κ) := (isClosed_discrete _).polishSpace
  have hw_cont := continuous_integral_discrete_bounded (fun ij : AlohaMCSupport κ ↦ (ij.1.2 : ℝ))
    (Nat.cast_nonneg κ) fun ij ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (mem_alohaMCSupport_iff.mp ij.2).2
  rw [alohaRateLMC_eq_coupled] at hx ⊢
  obtain ⟨ν, hu_int, hu_eq, hw_eq, hkl⟩ := exists_eq_coupledMomentInf
    (alohaMCRefMeasure b p κ).toProbabilityMeasure (measurable_of_countable _)
    (fun _ ↦ Nat.cast_nonneg _) (fun ij : AlohaMCSupport κ ↦ (ij.1.2 : ℝ)) hw_cont
    (fun t _ ↦ by rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_mcRef b p κ t) hx
  exact ⟨ν, hasAlohaMCMoments_iff.mpr ⟨hu_int, hu_eq, hw_eq⟩,
    by simpa [Measure.coe_toProbabilityMeasure] using hkl⟩

private lemma hasAlohaSingleChannelMoments_iff_scaled {κ : ℕ} (hκ : 1 ≤ κ)
    (μ : ProbabilityMeasure ℕ) (x : ℝ × ℝ) :
    HasAlohaSingleChannelMoments κ μ x ↔
      Integrable (fun g : ℕ ↦ (κ : ℝ) * (g : ℝ)) (μ : Measure ℕ) ∧
        ∫ g, (κ : ℝ) * (g : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
        ∫ g, (if g = 1 then (κ : ℝ) else 0) ∂(μ : Measure ℕ) = x.2 := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hind : ∫ g, (if g = 1 then (κ : ℝ) else 0) ∂(μ : Measure ℕ) =
      (κ : ℝ) * (μ : Measure ℕ).real {1} := by
    rw [show (fun g : ℕ ↦ if g = 1 then (κ : ℝ) else 0) =
        fun g : ℕ ↦ (κ : ℝ) * ({1} : Set ℕ).indicator (1 : ℕ → ℝ) g from by
          ext g; by_cases hg : g = 1 <;> simp [hg],
      integral_const_mul, integral_indicator_one (measurableSet_singleton 1)]
  rw [hasAlohaSingleChannelMoments_iff, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hκ0),
    integral_const_mul, hind, eq_div_iff hκ0, eq_div_iff hκ0, mul_comm _ (κ : ℝ),
    mul_comm _ (κ : ℝ)]

private lemma exists_eq_singleChannelInf (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) {x : ℝ × ℝ}
    (hx : (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) ≠ ∞) :
    ∃ μ : ProbabilityMeasure ℕ, HasAlohaSingleChannelMoments κ μ x ∧
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) =
        ⨅ (μ' : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ' x),
          klDiv (μ' : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) := by
  let w : ℕ → ℝ := fun g ↦ if g = 1 then (κ : ℝ) else 0
  have hw_cont := continuous_integral_discrete_bounded w (Nat.cast_nonneg κ) fun g ↦ by
    by_cases hg : g = 1 <;> simp [w, hg]
  have heq : (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) =
      ⨅ (μ : ProbabilityMeasure ℕ) (_ : Integrable (fun g : ℕ ↦ (κ : ℝ) * (g : ℝ)) (μ : Measure ℕ) ∧
        ∫ g, (κ : ℝ) * (g : ℝ) ∂(μ : Measure ℕ) = x.1 ∧ ∫ g, w g ∂(μ : Measure ℕ) = x.2),
      klDiv (μ : Measure ℕ)
        ((poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).toProbabilityMeasure : Measure ℕ) := by
    rw [Measure.coe_toProbabilityMeasure]
    congr 1; funext μ; exact iInf_congr_Prop (hasAlohaSingleChannelMoments_iff_scaled hκ μ x)
      fun _ ↦ rfl
  rw [heq] at hx ⊢
  obtain ⟨μ, hu_int, hu_eq, hw_eq, hkl⟩ := exists_eq_coupledMomentInf
    (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).toProbabilityMeasure
    (measurable_of_countable _) (fun g ↦ mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg g))
    w hw_cont (fun t _ ↦ by
      rw [Measure.coe_toProbabilityMeasure]
      simpa [mul_assoc] using
        integrable_exp_mul_poisson (Real.toNNReal (b * p / (κ : ℝ))) (t * κ)) hx
  exact ⟨μ, (hasAlohaSingleChannelMoments_iff_scaled hκ μ x).mpr ⟨hu_int, hu_eq, hw_eq⟩,
    by simpa [Measure.coe_toProbabilityMeasure] using hkl⟩

/-- Attainment of the single-channel variational infimum inside `alohaRateGMC` whenever `1 ≤ κ`
and `alohaRateGMC b p κ x ≠ ∞`. -/
theorem exists_eq_alohaRateGMC_singleChannel (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) {x : ℝ × ℝ}
    (hx : alohaRateGMC b p κ x ≠ ∞) :
    ∃ μ : ProbabilityMeasure ℕ, HasAlohaSingleChannelMoments κ μ x ∧
      (κ : ℝ≥0∞) *
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) +
        alohaGlobalExcess b p x.1 = alohaRateGMC b p κ x := by
  have hinf : (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) ≠ ∞ := by
    rw [alohaRateGMC_def] at hx
    exact fun htop ↦ (ENNReal.add_ne_top.mp hx).1
      (by rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))])
  obtain ⟨μ, hμ, hkl⟩ := exists_eq_singleChannelInf b p hκ hinf
  exact ⟨μ, hμ, by rw [alohaRateGMC_def, hkl]⟩

/-- Attainment of the contracted throughput rate `alohaSuccessRateLIB` whenever it is finite. -/
theorem exists_eq_alohaSuccessRateLIB (b p : ℝ) (κ : ℕ) {s : ℝ}
    (hs : alohaSuccessRateLIB b p κ s ≠ ∞) :
    ∃ μ : ProbabilityMeasure ℕ,
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s ∧
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) =
        alohaSuccessRateLIB b p κ s := by
  have hcont : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := continuous_fst.comp continuous_snd
  have hrate : alohaSuccessRateLIB b p κ s =
      contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (alohaRateLIB b p κ) s := by
    rw [alohaSuccessRateLIB_eq_iInf, contractedRate_alohaRateLIB_delivered]
  rw [hrate] at hs ⊢
  obtain ⟨x, hxs, hx_rate⟩ :=
    (isGoodRateFunction_alohaRateLIB b p κ).exists_eq_contractedRate hcont hs
  obtain ⟨μ, hμ, hkl⟩ := exists_eq_alohaRateLIB b p κ (hx_rate ▸ hs)
  exact ⟨μ, (hasAlohaIBMoments_iff.mp hμ).2.2.1.trans hxs, hkl.trans hx_rate⟩

/-- Strict convexity of `x ↦ (alohaRateLIB b p κ x).toReal` on its finite effective domain. -/
theorem strictConvexOn_alohaRateLIB (b p : ℝ) (κ : ℕ) :
    StrictConvexOn ℝ {x | alohaRateLIB b p κ x ≠ ∞} (fun x ↦ (alohaRateLIB b p κ x).toReal) := by
  have hw_int : ∀ μ : ProbabilityMeasure ℕ, Integrable (alohaIBPair κ) (μ : Measure ℕ) :=
    fun μ ↦ integrable_alohaIBPair κ (μ : Measure ℕ)
  rw [alohaRateLIB_eq_coupled]
  exact strictConvexOn_coupledMomentInf
    (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure (measurable_of_countable _)
    (fun k ↦ Nat.cast_nonneg k) (alohaIBPair κ) hw_int (continuous_alohaIB_w κ)
    (fun t _ ↦ by rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_poisson _ t)

/-- Convexity of the finite effective domain of `alohaRateLIB b p κ`. -/
theorem convex_dom_alohaRateLIB (b p : ℝ) (κ : ℕ) : Convex ℝ {x | alohaRateLIB b p κ x ≠ ∞} :=
  (strictConvexOn_alohaRateLIB b p κ).1

/-- Strict convexity of `x ↦ (alohaRateLMC b p κ x).toReal` on its finite effective domain. -/
theorem strictConvexOn_alohaRateLMC (b p : ℝ) (κ : ℕ) :
    StrictConvexOn ℝ {x | alohaRateLMC b p κ x ≠ ∞} (fun x ↦ (alohaRateLMC b p κ x).toReal) := by
  have _ : PolishSpace (AlohaMCSupport κ) := (isClosed_discrete _).polishSpace
  let w : AlohaMCSupport κ → ℝ := fun ij ↦ (ij.1.2 : ℝ)
  have hw_int : ∀ ν : ProbabilityMeasure (AlohaMCSupport κ), Integrable w (ν : Measure _) :=
    fun ν ↦ Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (κ : ℝ)
      (Eventually.of_forall fun ij ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (mem_alohaMCSupport_iff.mp ij.2).2)
  have hw_cont := continuous_integral_discrete_bounded w (Nat.cast_nonneg κ) fun ij ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (mem_alohaMCSupport_iff.mp ij.2).2
  rw [alohaRateLMC_eq_coupled]
  exact strictConvexOn_coupledMomentInf (alohaMCRefMeasure b p κ).toProbabilityMeasure
    (measurable_of_countable _) (fun _ ↦ Nat.cast_nonneg _) w hw_int hw_cont
    (fun t _ ↦ by rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_mcRef b p κ t)

/-- Convexity of the finite effective domain of `alohaRateLMC b p κ`. -/
theorem convex_dom_alohaRateLMC (b p : ℝ) (κ : ℕ) : Convex ℝ {x | alohaRateLMC b p κ x ≠ ∞} :=
  (strictConvexOn_alohaRateLMC b p κ).1

private lemma alohaGlobalExcessReal_nonneg {b p a : ℝ} (hb : 0 ≤ b) (hp₁ : p < 1)
    (ha₀ : 0 ≤ a) (hab : a ≤ b) : 0 ≤ alohaGlobalExcessReal b p a := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have : a = 0 := le_antisymm hab ha₀; subst this; simp [alohaGlobalExcessReal_def]
  · have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp₁.ne)
    have hmul : b * (1 - p) * ((1 - a / b) / (1 - p)) = b - a := by
      have hbne : b ≠ 0 := hb_pos.ne'; field_simp
    have hkl : alohaGlobalExcessReal b p a = b * (1 - p) * klFun ((1 - a / b) / (1 - p)) := by
      rw [alohaGlobalExcessReal_def, klFun_apply]
      calc (b - a) * Real.log ((1 - a / b) / (1 - p)) + a - b * p
          = (b - a) * Real.log ((1 - a / b) / (1 - p)) + b * (1 - p) - (b - a) := by ring
        _ = b * (1 - p) * ((1 - a / b) / (1 - p) * Real.log ((1 - a / b) / (1 - p)) + 1 -
            (1 - a / b) / (1 - p)) := by
          linear_combination -Real.log ((1 - a / b) / (1 - p)) * hmul + hmul
    rw [hkl]
    exact mul_nonneg (mul_nonneg hb_pos.le (sub_pos.mpr hp₁).le)
      (klFun_nonneg (div_nonneg (sub_nonneg.mpr ((div_le_one hb_pos).mpr hab))
        (sub_pos.mpr hp₁).le))

private lemma convexOn_toReal_alohaGlobalExcess {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) :
    ConvexOn ℝ {a : ℝ | alohaGlobalExcess b p a ≠ ∞}
      (fun a ↦ (alohaGlobalExcess b p a).toReal) := by
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · rw [show {a : ℝ | alohaGlobalExcess b 1 a ≠ ∞} = {b} from by
      ext a; exact ⟨fun ha ↦ by_contra fun h ↦ ha (alohaGlobalExcess_one_of_ne h),
        by rintro rfl; simp [alohaGlobalExcess_one_self hb]⟩]
    exact (convexOn_const (0 : ℝ) (convex_singleton b)).congr fun a ha ↦ by
      rw [Set.mem_singleton_iff.mp ha, alohaGlobalExcess_one_self hb, ENNReal.toReal_zero]
  · rw [show {a : ℝ | alohaGlobalExcess b p a ≠ ∞} = Set.Icc 0 b from by
      ext a; refine ⟨fun ha ↦ by_contra fun h ↦ ?_, fun ⟨h0, hb'⟩ ↦ ?_⟩
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        exact h.elim (fun h' ↦ ha (alohaGlobalExcess_of_lt_zero h'))
          fun h' ↦ ha (alohaGlobalExcess_of_gt h')
      · rw [Set.mem_ofPred_eq, alohaGlobalExcess_of_mem h0 hb' hp_lt.ne]
        exact ENNReal.ofReal_ne_top]
    have hconv : ConvexOn ℝ (Set.Icc 0 b) (alohaGlobalExcessReal b p) := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [Set.Icc_self]
        exact (convexOn_const (0 : ℝ) (convex_singleton 0)).congr fun a ha ↦ by
          rw [Set.mem_singleton_iff.mp ha]; simp [alohaGlobalExcessReal_def]
      · exact convexOn_alohaGlobalExcessReal hb_pos hp_lt
    exact hconv.congr fun a ha ↦ by
      rw [alohaGlobalExcess_eq_ofReal ha.1 ha.2 hp_lt.ne,
        ENNReal.toReal_ofReal (alohaGlobalExcessReal_nonneg hb hp_lt ha.1 ha.2)]

private lemma convexOn_toReal_alohaGlobalExcess_fst {W : Type*} [AddCommMonoid W] [SMul ℝ W]
    {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) :
    ConvexOn ℝ {x : ℝ × W | alohaGlobalExcess b p x.1 ≠ ∞}
      (fun x ↦ (alohaGlobalExcess b p x.1).toReal) := by
  have h := convexOn_toReal_alohaGlobalExcess hb hp₁
  refine ⟨fun x hx y hy a b' ha hb' hab ↦ h.1 hx hy ha hb' hab,
    fun x hx y hy a b' ha hb' hab ↦ h.2 hx hy ha hb' hab⟩

/-- Strict convexity of `x ↦ (alohaRateGIB b p κ x).toReal` on its finite effective domain
(`0 ≤ b`, `p ≤ 1`). -/
theorem strictConvexOn_alohaRateGIB {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) (κ : ℕ) :
    StrictConvexOn ℝ {x | alohaRateGIB b p κ x ≠ ∞} (fun x ↦ (alohaRateGIB b p κ x).toReal) := by
  simpa only [alohaRateGIB_def] using strictConvexOn_toReal_add (strictConvexOn_alohaRateLIB b p κ)
    (convexOn_toReal_alohaGlobalExcess_fst (W := ℝ × ℝ) hb hp₁)

/-- Convexity of the finite effective domain of `alohaRateGIB b p κ` (`0 ≤ b`, `p ≤ 1`). -/
theorem convex_dom_alohaRateGIB {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) (κ : ℕ) :
    Convex ℝ {x | alohaRateGIB b p κ x ≠ ∞} :=
  (strictConvexOn_alohaRateGIB hb hp₁ κ).1

/-- Strict convexity of `x ↦ (alohaRateGMC b p κ x).toReal` on its finite effective domain
(`0 ≤ b`, `p ≤ 1`, `1 ≤ κ`). -/
theorem strictConvexOn_alohaRateGMC {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) :
    StrictConvexOn ℝ {x | alohaRateGMC b p κ x ≠ ∞} (fun x ↦ (alohaRateGMC b p κ x).toReal) := by
  have heq : alohaRateGMC b p κ = fun x ↦ alohaRateLMC b p κ x + alohaGlobalExcess b p x.1 :=
    funext (alohaRateGMC_eq_alohaRateLMC_add_excess b p hκ)
  simpa only [heq] using strictConvexOn_toReal_add (strictConvexOn_alohaRateLMC b p κ)
    (convexOn_toReal_alohaGlobalExcess_fst (W := ℝ) hb hp₁)

/-- Convexity of the finite effective domain of `alohaRateGMC b p κ` (`0 ≤ b`, `p ≤ 1`,
`1 ≤ κ`). -/
theorem convex_dom_alohaRateGMC {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) :
    Convex ℝ {x | alohaRateGMC b p κ x ≠ ∞} :=
  (strictConvexOn_alohaRateGMC hb hp₁ hκ).1

/-- Strict convexity of `s ↦ (alohaSuccessRateLIB b p κ s).toReal` on its finite effective
domain. -/
theorem strictConvexOn_alohaSuccessRateLIB (b p : ℝ) (κ : ℕ) :
    StrictConvexOn ℝ {s | alohaSuccessRateLIB b p κ s ≠ ∞}
      (fun s ↦ (alohaSuccessRateLIB b p κ s).toReal) := by
  let π := (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure
  let u : ℕ → ℝ := fun k ↦ if k ≤ κ then (k : ℝ) else 0
  let w : ℕ → ℝ := fun _ ↦ 0
  let I : ℝ × ℝ → ℝ≥0∞ := fun x ↦ ⨅ (μ : ProbabilityMeasure ℕ)
    (_ : Integrable u (μ : Measure ℕ) ∧ ∫ k, u k ∂(μ : Measure ℕ) = x.1 ∧
      ∫ k, w k ∂(μ : Measure ℕ) = x.2), klDiv (μ : Measure ℕ) (π : Measure ℕ)
  have hu_bd : ∀ k, 0 ≤ u k ∧ u k ≤ (κ : ℝ) := fun k ↦ by
    dsimp [u]; split_ifs with h <;> constructor <;> [positivity; exact_mod_cast h; rfl; positivity]
  have hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun k ↦ Real.exp (t * u k)) (π : Measure ℕ) :=
    fun t ht ↦ Integrable.of_bound
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_of_countable _))).aestronglyMeasurable
      (Real.exp (t * (κ : ℝ))) (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu_bd k).2 ht))
  have hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ)) := by
    simp only [w, integral_zero]; exact continuous_const
  have hsc : StrictConvexOn ℝ {x | I x ≠ ∞} (fun x ↦ (I x).toReal) :=
    strictConvexOn_coupledMomentInf π (measurable_of_countable _) (fun k ↦ (hu_bd k).1)
      w (fun _ ↦ integrable_const _) hw_cont hexp
  have heq : ∀ s : ℝ, I (s, 0) = alohaSuccessRateLIB b p κ s := fun s ↦ by
    rw [alohaSuccessRateLIB_eq_iInf]; dsimp only [I, π]; rw [Measure.coe_toProbabilityMeasure]
    congr 1; funext μ
    exact iInf_congr_Prop ⟨fun ⟨_, h1, _⟩ ↦ (sum_Iic_mul_eq_integral κ _).trans h1,
      fun h ↦ ⟨integrable_ite_le _ κ, (sum_Iic_mul_eq_integral κ _).symm.trans h, by simp [w]⟩⟩
      fun _ ↦ rfl
  refine ⟨fun s₁ hs₁ s₂ hs₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_,
    fun s₁ hs₁ s₂ hs₂ hne t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  · have hmem := hsc.1 (show (s₁, 0) ∈ {x | I x ≠ ∞} by simpa [heq] using hs₁)
      (show (s₂, 0) ∈ {x | I x ≠ ∞} by simpa [heq] using hs₂) ht₁ ht₂ ht
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, heq] using hmem
  · have hlt := hsc.2 (show (s₁, 0) ∈ {x | I x ≠ ∞} by simpa [heq] using hs₁)
      (show (s₂, 0) ∈ {x | I x ≠ ∞} by simpa [heq] using hs₂)
      (fun h ↦ hne (congrArg Prod.fst h)) ht₁ ht₂ ht
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, heq] using hlt

end RateAttainmentAndConvexity

/-! ### 3. Unique-zero characterizations (`Corollaries 1.12 & 1.13`) and domain non-degeneracy -/

section UniqueZerosAndNontriviality

private lemma hasAlohaIBMoments_poisson {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    HasAlohaIBMoments κ (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure
      (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ) := by
  rw [hasAlohaIBMoments_iff_integral, Measure.coe_toProbabilityMeasure]
  refine ⟨by simpa using integrable_natCast_rpow_poissonMeasure (Real.toNNReal (b * p)) zero_le_one,
    ?_, (alohaThroughputIB_eq_integral_poisson hb hp κ).symm,
    (alohaSlotSuccessRateIB_eq_poisson_Iic hb hp κ).symm⟩
  rw [integral_natCast_poissonMeasure, Real.coe_toNNReal _ (mul_nonneg hb hp), alohaAttemptRate_def,
    mul_comm b p]

/-- Unique-zero characterization (`Corollary 1.12`) for `alohaRateLIB`:
`alohaRateLIB b p κ x = 0 ↔ x = (a_p, s_{IB}(p, κ), r_{IB}(p, κ))` (`0 ≤ b, p`). -/
theorem alohaRateLIB_eq_zero_iff {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) (x : ℝ × ℝ × ℝ) :
    alohaRateLIB b p κ x = 0 ↔
      x = (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ) := by
  let π := (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure
  constructor
  · intro hx
    obtain ⟨μ, hμ, hkl⟩ := exists_eq_alohaRateLIB b p κ (hx ▸ ENNReal.zero_ne_top)
    rw [hx, klDiv_eq_zero_iff] at hkl
    have hμ_eq : μ = π := ProbabilityMeasure.toMeasure_injective (by
      simpa [π, Measure.coe_toProbabilityMeasure] using hkl)
    subst hμ_eq
    have hm := hasAlohaIBMoments_iff_integral.mp hμ
    have hmπ := hasAlohaIBMoments_iff_integral.mp (hasAlohaIBMoments_poisson hb hp κ)
    ext <;> [exact hm.2.1.symm.trans hmπ.2.1; exact hm.2.2.1.symm.trans hmπ.2.2.1;
      exact hm.2.2.2.symm.trans hmπ.2.2.2]
  · rintro rfl; rw [alohaRateLIB_def]
    refine le_antisymm ((iInf₂_le π (hasAlohaIBMoments_poisson hb hp κ)).trans ?_) bot_le
    rw [Measure.coe_toProbabilityMeasure, klDiv_self]

private lemma alohaGlobalExcess_attemptRate_eq_zero {b p : ℝ} (hb : 0 ≤ b) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) : alohaGlobalExcess b p (alohaAttemptRate b p) = 0 := by
  rw [alohaAttemptRate_def]
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · simpa using alohaGlobalExcess_one_self hb
  · rw [alohaGlobalExcess_of_mem (mul_nonneg hp₀ hb) (mul_le_of_le_one_left hb hp₁) hp_lt.ne]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · rw [mul_comm p b, show 1 - b * p / b = 1 - p by field_simp [hb_pos.ne'],
        div_self (sub_pos.mpr hp_lt).ne', Real.log_one, mul_zero, zero_add, sub_self,
        ENNReal.ofReal_zero]

/-- Unique-zero characterization (`Corollary 1.12`) for `alohaRateGIB`:
`alohaRateGIB b p κ x = 0 ↔ x = (a_p, s_{IB}(p, κ), r_{IB}(p, κ))` (`0 ≤ b`, `0 ≤ p ≤ 1`). -/
theorem alohaRateGIB_eq_zero_iff {b p : ℝ} (hb : 0 ≤ b) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (κ : ℕ)
    (x : ℝ × ℝ × ℝ) :
    alohaRateGIB b p κ x = 0 ↔
      x = (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ) := by
  rw [alohaRateGIB_def, add_eq_zero]
  exact ⟨fun ⟨hL, _⟩ ↦ (alohaRateLIB_eq_zero_iff hb hp₀ κ x).mp hL,
    fun h ↦ h ▸ ⟨(alohaRateLIB_eq_zero_iff hb hp₀ κ _).mpr rfl,
      alohaGlobalExcess_attemptRate_eq_zero hb hp₀ hp₁⟩⟩

private lemma hasAlohaSingleChannelMoments_poisson {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    HasAlohaSingleChannelMoments κ
      (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).toProbabilityMeasure
      (alohaAttemptRate b p, alohaThroughputMC b p κ) := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_nn : 0 ≤ b * p / (κ : ℝ) := by positivity
  rw [hasAlohaSingleChannelMoments_iff, Measure.coe_toProbabilityMeasure]
  refine ⟨by simpa using
      integrable_natCast_rpow_poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))) zero_le_one, ?_, ?_⟩
  · rw [integral_natCast_poissonMeasure, Real.coe_toNNReal _ hr_nn, alohaAttemptRate_def,
      mul_comm p b]
  · rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hr_nn, alohaThroughputMC_def]
    simp [Nat.factorial_one]; ring

/-- Unique-zero characterization (`Corollary 1.13`) for `alohaRateLMC`:
`alohaRateLMC b p κ x = 0 ↔ x = (a_p, s_{MC}(p, κ))` (`0 ≤ b, p`, `1 ≤ κ`). -/
theorem alohaRateLMC_eq_zero_iff {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ)
    (x : ℝ × ℝ) :
    alohaRateLMC b p κ x = 0 ↔ x = (alohaAttemptRate b p, alohaThroughputMC b p κ) := by
  let π := (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).toProbabilityMeasure
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alohaRateLMC_eq_mul_singleChannel b p hκ x, mul_eq_zero,
    or_iff_right (Nat.cast_ne_zero.mpr (by omega))]
  constructor
  · intro hinf
    obtain ⟨μ, hμ, hkl⟩ := exists_eq_singleChannelInf b p hκ (hinf ▸ ENNReal.zero_ne_top)
    rw [hinf, klDiv_eq_zero_iff] at hkl
    have hμ_eq : μ = π := ProbabilityMeasure.toMeasure_injective (by
      simpa [π, Measure.coe_toProbabilityMeasure] using hkl)
    rw [hμ_eq] at hμ
    have hmπ := hasAlohaSingleChannelMoments_iff.mp (hasAlohaSingleChannelMoments_poisson hb hp hκ)
    have hm' := hasAlohaSingleChannelMoments_iff.mp hμ
    exact Prod.ext ((div_left_inj₀ hκ0).mp (hm'.2.1.symm.trans hmπ.2.1))
      ((div_left_inj₀ hκ0).mp (hm'.2.2.symm.trans hmπ.2.2))
  · rintro rfl
    refine le_antisymm ((iInf₂_le π (hasAlohaSingleChannelMoments_poisson hb hp hκ)).trans ?_)
      bot_le
    rw [Measure.coe_toProbabilityMeasure, klDiv_self]

/-- Unique-zero characterization (`Corollary 1.13`) for `alohaRateGMC`:
`alohaRateGMC b p κ x = 0 ↔ x = (a_p, s_{MC}(p, κ))` (`0 ≤ b`, `0 ≤ p ≤ 1`, `1 ≤ κ`). -/
theorem alohaRateGMC_eq_zero_iff {b p : ℝ} (hb : 0 ≤ b) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {κ : ℕ} (hκ : 1 ≤ κ) (x : ℝ × ℝ) :
    alohaRateGMC b p κ x = 0 ↔ x = (alohaAttemptRate b p, alohaThroughputMC b p κ) := by
  rw [alohaRateGMC_eq_alohaRateLMC_add_excess b p hκ x, add_eq_zero]
  exact ⟨fun ⟨hL, _⟩ ↦ (alohaRateLMC_eq_zero_iff hb hp₀ hκ x).mp hL,
    fun h ↦ h ▸ ⟨(alohaRateLMC_eq_zero_iff hb hp₀ hκ _).mpr rfl,
      alohaGlobalExcess_attemptRate_eq_zero hb hp₀ hp₁⟩⟩

/-- `alohaSuccessRateLIB b p κ` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_alohaSuccessRateLIB (b p : ℝ) (κ : ℕ) :
    IsGoodRateFunction (alohaSuccessRateLIB b p κ) := by
  have hrate : alohaSuccessRateLIB b p κ =
      contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (alohaRateLIB b p κ) :=
    funext fun s ↦ by rw [alohaSuccessRateLIB_eq_iInf, contractedRate_alohaRateLIB_delivered]
  rw [hrate]
  exact (isGoodRateFunction_alohaRateLIB b p κ).contractedRate (continuous_fst.comp continuous_snd)

/-- Unique-zero characterization for the contracted throughput rate `alohaSuccessRateLIB`:
`alohaSuccessRateLIB b p κ s = 0 ↔ s = alohaThroughputIB b p κ` (`0 ≤ b, p`). -/
theorem alohaSuccessRateLIB_eq_zero_iff {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) (s : ℝ) :
    alohaSuccessRateLIB b p κ s = 0 ↔ s = alohaThroughputIB b p κ := by
  have hcont : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := continuous_fst.comp continuous_snd
  have hrate : alohaSuccessRateLIB b p κ =
      contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (alohaRateLIB b p κ) :=
    funext fun s' ↦ by rw [alohaSuccessRateLIB_eq_iInf, contractedRate_alohaRateLIB_delivered]
  constructor
  · intro hs; rw [hrate] at hs
    obtain ⟨x, hxs, hx_rate⟩ :=
      (isGoodRateFunction_alohaRateLIB b p κ).exists_eq_contractedRate hcont
        (hs ▸ ENNReal.zero_ne_top)
    rw [← hxs, (alohaRateLIB_eq_zero_iff hb hp κ x).mp (hx_rate.trans hs)]
  · rintro rfl; refine le_antisymm ?_ bot_le
    rw [alohaSuccessRateLIB_def]; simp_rw [alohaJointRateLIB_def]
    refine (iInf_le _ (alohaAttemptRate b p)).trans
      ((iInf_le _ (alohaSlotSuccessRateIB b p κ)).trans ?_)
    rw [(alohaRateLIB_eq_zero_iff hb hp κ _).mpr rfl]

private lemma klDiv_dirac_ne_top_of_singleton_ne_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : Measure E) (m : E)
    (hm : ν {m} ≠ 0) : klDiv (Measure.dirac m) ν ≠ ∞ :=
  klDiv_ne_top_iff.mpr ⟨Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    by_cases h : m ∈ s
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr h) hs0) hm
    · simp [h], integrable_dirac (by simp)⟩

private lemma mixDirac0_mem_poisson {r : ℝ≥0} (hr : 0 < r) (M : ℕ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    let μ := mixProbMeasure (Measure.dirac 0).toProbabilityMeasure
      (Measure.dirac M).toProbabilityMeasure (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
    Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
      ∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ) = t * (M : ℝ) ∧
      klDiv (μ : Measure ℕ) (poissonMeasure r) ≠ ∞ := by
  intro μ
  have hint0 : Integrable (fun k : ℕ ↦ (k : ℝ))
      ((Measure.dirac 0).toProbabilityMeasure : Measure ℕ) := by
    rw [Measure.coe_toProbabilityMeasure]; exact integrable_dirac (by simp)
  have hintM : Integrable (fun k : ℕ ↦ (k : ℝ))
      ((Measure.dirac M).toProbabilityMeasure : Measure ℕ) := by
    rw [Measure.coe_toProbabilityMeasure]; exact integrable_dirac (by simp)
  have hpoi : ∀ m : ℕ, poissonMeasure r {m} ≠ 0 := fun m h0 ↦
    (poissonMeasure_real_singleton_pos m hr).ne' (by simp [Measure.real, h0])
  have ha : Real.toNNReal (1 - t) + Real.toNNReal t = 1 := by
    ext; simp [Real.coe_toNNReal _ (sub_nonneg.mpr ht₁), Real.coe_toNNReal _ ht₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_mixProbMeasure]; exact hint0.smul_measure_nnreal.add_measure hintM.smul_measure_nnreal
  · rw [coe_mixProbMeasure, integral_add_measure hint0.smul_measure_nnreal
        hintM.smul_measure_nnreal, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, integral_dirac,
      integral_dirac]
    simp_rw [NNReal.smul_def]
    rw [Real.coe_toNNReal _ ht₀]; simp
  · rw [coe_mixProbMeasure]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ?_) (TauCeti.klDiv_smul_add_smul_le ha)
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
    exact ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        (klDiv_dirac_ne_top_of_singleton_ne_zero _ 0 (hpoi 0)),
      ENNReal.mul_ne_top ENNReal.coe_ne_top
        (klDiv_dirac_ne_top_of_singleton_ne_zero _ M (hpoi M))⟩

private lemma alohaGlobalExcess_self_ne_top {b p : ℝ} (hb : 0 ≤ b) (hp₁ : p ≤ 1) :
    alohaGlobalExcess b p b ≠ ∞ := by
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · rw [alohaGlobalExcess_one_self hb]; exact ENNReal.zero_ne_top
  · rw [alohaGlobalExcess_of_mem hb le_rfl hp_lt.ne]; exact ENNReal.ofReal_ne_top

/-- Non-degeneracy of `{x | alohaRateLIB b p κ x ≠ ∞}` for `0 < b` and `0 < p`. -/
theorem nontrivial_dom_alohaRateLIB {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    {x | alohaRateLIB b p κ x ≠ ∞}.Nontrivial := by
  have hpoi0 : poissonMeasure (Real.toNNReal (b * p)) {0} ≠ 0 := fun h0 ↦
    (poissonMeasure_real_singleton_pos 0 (Real.toNNReal_pos.mpr (mul_pos hb hp))).ne'
      (by simp [Measure.real, h0])
  have hmom0 : HasAlohaIBMoments κ (Measure.dirac 0).toProbabilityMeasure (0, 0, 1) := by
    rw [hasAlohaIBMoments_iff_integral, Measure.coe_toProbabilityMeasure]
    exact ⟨integrable_dirac (by simp), by simp, by simp, by
      rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (Nat.zero_le κ), Pi.one_apply, ENNReal.toReal_one]⟩
  have h0_mem : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ {x | alohaRateLIB b p κ x ≠ ∞} := by
    rw [Set.mem_ofPred_eq, alohaRateLIB_def]
    exact ne_top_of_le_ne_top (by
      rw [Measure.coe_toProbabilityMeasure]
      exact klDiv_dirac_ne_top_of_singleton_ne_zero _ 0 hpoi0)
      (iInf₂_le (Measure.dirac 0).toProbabilityMeasure hmom0)
  have hz_mem : (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ) ∈
      {x | alohaRateLIB b p κ x ≠ ∞} := by
    rw [Set.mem_ofPred_eq, (alohaRateLIB_eq_zero_iff hb.le hp.le κ _).mpr rfl]
    exact ENNReal.zero_ne_top
  refine ⟨_, h0_mem, _, hz_mem, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h; rw [alohaAttemptRate_def] at h1; linarith [mul_pos hp hb]

/-- Non-degeneracy of `{x | alohaRateGIB b p κ x ≠ ∞}` for `0 < b` and `0 < p ≤ 1`. -/
theorem nontrivial_dom_alohaRateGIB {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (κ : ℕ) :
    {x | alohaRateGIB b p κ x ≠ ∞}.Nontrivial := by
  have hr : 0 < Real.toNNReal (b * p) := Real.toNNReal_pos.mpr (mul_pos hb hp₀)
  let M : ℕ := max (κ + 1) (⌈b⌉₊ + 1)
  have hb_lt_M : b < (M : ℝ) := (Nat.le_ceil b).trans_lt (by exact_mod_cast (by omega : ⌈b⌉₊ < M))
  have hmem : ∀ N : ℕ, κ < N → b < (N : ℝ) →
      (b, (0 : ℝ), 1 - b / (N : ℝ)) ∈ {x | alohaRateGIB b p κ x ≠ ∞} := fun N hκN hbN ↦ by
    let t : ℝ := b / (N : ℝ)
    have ht₀ : 0 < t := div_pos hb (by linarith)
    have ht₁ : t < 1 := (div_lt_one (by linarith)).mpr hbN
    let μ := mixProbMeasure (Measure.dirac 0).toProbabilityMeasure
      (Measure.dirac N).toProbabilityMeasure (sub_nonneg.mpr ht₁.le) ht₀.le (sub_add_cancel 1 t)
    obtain ⟨hμ_int, hμ_fst, hkl_fin⟩ := mixDirac0_mem_poisson hr N ht₀.le ht₁.le
    rw [show t * (N : ℝ) = b from div_mul_cancel₀ _ (by linarith : (N : ℝ) ≠ 0)] at hμ_fst
    have hμ_s : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rcases eq_or_ne k 0 with rfl | hk0; · simp
        · have hkN : k ≠ N := by have := Finset.mem_Iic.mp hk; omega
          simp [μ, coe_mixProbMeasure, Measure.real_def, hk0, hkN]
    have hμ_r : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = 1 - b / (N : ℝ) := by
      rw [Finset.sum_eq_single 0 (fun k hk hk0 ↦ ?_) (by simp)]
      · simp [μ, coe_mixProbMeasure, Measure.real_def, show (0 : ℕ) ≠ N by omega, t,
          Real.coe_toNNReal _ (sub_nonneg.mpr ht₁.le)]
      · have hkN : k ≠ N := by have := Finset.mem_Iic.mp hk; omega
        simp [μ, coe_mixProbMeasure, Measure.real_def, hk0, hkN]
    rw [Set.mem_ofPred_eq, alohaRateGIB_def, alohaRateLIB_def]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hkl_fin
      (iInf₂_le μ (hasAlohaIBMoments_iff.mpr ⟨hμ_int, hμ_fst, hμ_s, hμ_r⟩)),
      alohaGlobalExcess_self_ne_top hb.le hp₁⟩
  refine ⟨_, hmem M (by omega) hb_lt_M,
    _, hmem (M + 1) (by omega) (hb_lt_M.trans (by exact_mod_cast Nat.lt_succ_self M)), fun h ↦ ?_⟩
  have h2 := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) h
  have hlt : b / ((M + 1 : ℕ) : ℝ) < b / (M : ℝ) :=
    div_lt_div_of_pos_left hb (hb.trans hb_lt_M) (by exact_mod_cast Nat.lt_succ_self M)
  dsimp at h2; linarith

/-- Non-degeneracy of `{x | alohaRateLMC b p κ x ≠ ∞}` for `0 < b`, `0 < p`, and `1 ≤ κ`. -/
theorem nontrivial_dom_alohaRateLMC {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ) :
    {x | alohaRateLMC b p κ x ≠ ∞}.Nontrivial := by
  have hr : 0 < Real.toNNReal (b * p / (κ : ℝ)) := Real.toNNReal_pos.mpr (by positivity)
  let z₀ : Fin κ → ℕ := fun _ ↦ 0
  have href : alohaMCRefMeasure b p κ {alohaMCChannelSummary z₀} ≠ 0 := fun h0 ↦ by
    have hpi : (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) {z₀} =
        0 := measure_mono_null (Set.singleton_subset_iff.mpr rfl) <| by
      rwa [alohaMCRefMeasure_def, Measure.map_apply (measurable_of_countable _)
        (measurableSet_singleton _)] at h0
    rw [← Set.univ_pi_singleton, Measure.pi_pi] at hpi
    rcases Finset.prod_eq_zero_iff.mp hpi with ⟨c, _, hc⟩
    exact (poissonMeasure_real_singleton_pos 0 hr).ne' (by rw [Measure.real_def, hc,
      ENNReal.toReal_zero])
  have hmom0 : HasAlohaMCMoments (Measure.dirac (alohaMCChannelSummary z₀)).toProbabilityMeasure
      (0, 0) := by
    rw [hasAlohaMCMoments_iff, Measure.coe_toProbabilityMeasure]
    exact ⟨integrable_dirac (by simp), by rw [integral_dirac]; simp [z₀],
      by rw [integral_dirac]; simp [z₀]⟩
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ {x | alohaRateLMC b p κ x ≠ ∞} := by
    rw [Set.mem_ofPred_eq, alohaRateLMC_def]
    exact ne_top_of_le_ne_top (by
      rw [Measure.coe_toProbabilityMeasure]; exact klDiv_dirac_ne_top_of_singleton_ne_zero _ _ href)
      (iInf₂_le (Measure.dirac (alohaMCChannelSummary z₀)).toProbabilityMeasure hmom0)
  have hz_mem : (alohaAttemptRate b p, alohaThroughputMC b p κ) ∈
      {x | alohaRateLMC b p κ x ≠ ∞} := by
    rw [Set.mem_ofPred_eq, (alohaRateLMC_eq_zero_iff hb.le hp.le hκ _).mpr rfl]
    exact ENNReal.zero_ne_top
  refine ⟨_, h0_mem, _, hz_mem, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h; rw [alohaAttemptRate_def] at h1; linarith [mul_pos hp hb]

/-- Non-degeneracy of `{x | alohaRateGMC b p κ x ≠ ∞}` for `0 < b`, `0 < p ≤ 1`, and `1 ≤ κ`. -/
theorem nontrivial_dom_alohaRateGMC {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {κ : ℕ} (hκ : 1 ≤ κ) : {x | alohaRateGMC b p κ x ≠ ∞}.Nontrivial := by
  have hr : 0 < Real.toNNReal (b * p / (κ : ℝ)) := Real.toNNReal_pos.mpr (by positivity)
  let M : ℕ := max 2 (⌈b / (κ : ℝ)⌉₊ + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hbκ_lt_M : b / (κ : ℝ) < (M : ℝ) :=
    (Nat.le_ceil (b / (κ : ℝ))).trans_lt (by exact_mod_cast (by omega : ⌈b / (κ : ℝ)⌉₊ < M))
  let t : ℝ := (b / (κ : ℝ)) / (M : ℝ)
  have ht₀ : 0 < t := div_pos (div_pos hb (Nat.cast_pos.mpr hκ)) hM_pos
  have ht₁ : t < 1 := (div_lt_one hM_pos).mpr hbκ_lt_M
  let μ := mixProbMeasure (Measure.dirac 0).toProbabilityMeasure
    (Measure.dirac M).toProbabilityMeasure (sub_nonneg.mpr ht₁.le) ht₀.le (sub_add_cancel 1 t)
  obtain ⟨hμ_int, hμ_fst, hkl_fin⟩ := mixDirac0_mem_poisson hr M ht₀.le ht₁.le
  rw [show t * (M : ℝ) = b / (κ : ℝ) from div_mul_cancel₀ _ hM_pos.ne'] at hμ_fst
  have hμ_snd : (μ : Measure ℕ).real {1} = (0 : ℝ) / (κ : ℝ) := by
    have hM1 : (1 : ℕ) ≠ M := by omega
    simp [μ, coe_mixProbMeasure, Measure.real_def, hM1]
  have hb0_mem : (b, (0 : ℝ)) ∈ {x | alohaRateGMC b p κ x ≠ ∞} := by
    rw [Set.mem_ofPred_eq, alohaRateGMC_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top κ)
      (ne_top_of_le_ne_top hkl_fin (iInf₂_le μ
        (hasAlohaSingleChannelMoments_iff.mpr ⟨hμ_int, hμ_fst, hμ_snd⟩))),
      alohaGlobalExcess_self_ne_top hb.le hp₁⟩
  have hz_mem : (alohaAttemptRate b p, alohaThroughputMC b p κ) ∈
      {x | alohaRateGMC b p κ x ≠ ∞} := by
    rw [Set.mem_ofPred_eq, (alohaRateGMC_eq_zero_iff hb.le hp₀.le hp₁ hκ _).mpr rfl]
    exact ENNReal.zero_ne_top
  refine ⟨_, hb0_mem, _, hz_mem, fun h ↦ ?_⟩
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · have h2 := congrArg Prod.snd h; rw [alohaThroughputMC_def] at h2
    linarith [show 0 < 1 * b * Real.exp (-(b * 1 / (κ : ℝ))) by positivity]
  · have h1 := congrArg Prod.fst h; rw [alohaAttemptRate_def] at h1; nlinarith

end UniqueZerosAndNontriviality

/-! ### 4. Below-mean throughput decay (`Remark 1.2`) and concentration / LLNs -/

section ConcentrationAndLLN

private lemma limsup_log_closed_lt_zero_of_hasLDP {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I)
    {F : Set X} (hF : IsClosed F) (hc : 0 < sInf (I '' F)) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (μ N F)) atTop < 0 := by
  have hup := hLDP.upper_bound F hF
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at hup
  refine hup.trans_lt ?_
  rw [← sInf_image, EReal.neg_lt_zero]; exact EReal.coe_ennreal_pos.mpr hc

private lemma eventually_measure_le_exp_of_limsup_lt_zero {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {E : ∀ N, Set (Ω N)}
    (hup : limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (P N (E N))) atTop < 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      P N (E N) ≤ ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) := by
  obtain ⟨r, hr_lt0, hr_up⟩ := EReal.exists_between_coe_real hup
  let γ : ℝ := -r; have hγ : 0 < γ := neg_pos.mpr (EReal.coe_lt_coe_iff.mp hr_up)
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hr_lt0, eventually_ge_atTop 1] with N hN hN1
  rcases eq_or_ne (P N (E N)) 0 with h0 | hne0
  · simp [h0]
  · have htop : P N (E N) ≠ ∞ := measure_ne_top (P N) (E N)
    have hreal_pos : 0 < (P N).real (E N) := ENNReal.toReal_pos hne0 htop
    rw [ENNReal.log_pos_real hne0 htop, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hN
    have hlog : Real.log ((P N).real (E N)) ≤ -γ * (N : ℝ) := by
      have hmul := (inv_mul_lt_iff₀ (by exact_mod_cast hN1 : (0 : ℝ) < (N : ℝ))).mp hN
      rw [Measure.real_def]; dsimp [γ]; linarith [mul_comm (N : ℝ) r]
    calc P N (E N) = ENNReal.ofReal ((P N).real (E N)) := (ofReal_measureReal htop).symm
      _ ≤ ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
          ENNReal.ofReal_le_ofReal
            ((Real.exp_log hreal_pos).symm.trans_le (Real.exp_le_exp.mpr hlog))

private lemma eventually_compl_ball_le_exp_of_map {Ω : ℕ → Type*} {X : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {f : ∀ N, Ω N → X} (hf : ∀ N, Measurable (f N)) {μ : ℕ → Measure X}
    (hμ : ∀ N, μ N = (P N).map (f N)) {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      P N {ω | δ ≤ dist (f N ω) x₀} ≤ ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) := by
  have _ : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ ⟨by
    rw [hμ N, Measure.map_apply (hf N) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have heq : ∀ N, P N {ω | δ ≤ dist (f N ω) x₀} = μ N (Metric.ball x₀ δ)ᶜ := fun N ↦ by
    rw [hμ N, Measure.map_apply (hf N) Metric.isOpen_ball.isClosed_compl.measurableSet]
    congr 1; ext ω; simp [not_lt]
  simpa only [heq] using eventually_measure_le_exp_of_limsup_lt_zero (Ω := fun _ ↦ X)
    (P := μ) (E := fun _ ↦ (Metric.ball x₀ δ)ᶜ)
    (limsup_log_closed_lt_zero_of_hasLDP hLDP Metric.isOpen_ball.isClosed_compl
      (sInf_compl_ball_pos_of_unique_zero hI hzero hδ))

private lemma tendsto_compl_ball_of_map {Ω : ℕ → Type*} {X : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {f : ∀ N, Ω N → X} (hf : ∀ N, Measurable (f N)) {μ : ℕ → Measure X}
    (hμ : ∀ N, μ N = (P N).map (f N)) {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | δ ≤ dist (f N ω) x₀}) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hev⟩ := eventually_compl_ball_le_exp_of_map hf hμ hLDP hI hzero hδ
  have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (-γ * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hγ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev] with N hN; rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hN

private lemma tendsto_margin_of_dist {Ω : ℕ → Type*} {X : Type*}
    [∀ N, MeasurableSpace (Ω N)] [PseudoMetricSpace X]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {f : ∀ N, Ω N → X} {x₀ : X} {δ : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ (P N).real {ω | δ ≤ dist (f N ω) x₀}) atTop (𝓝 0))
    {g : ∀ N, Ω N → ℝ} {y₀ : ℝ} (hle : ∀ N ω, |g N ω - y₀| ≤ dist (f N ω) x₀) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | δ ≤ |g N ω - y₀|}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ measureReal_nonneg)
    fun N ↦ measureReal_mono fun ω hω ↦ hω.trans (hle N ω)

private lemma ae_tendsto_of_hasLDP_add_one {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ μ (n + 1)) I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀)
    {Y : ℕ → Ω → X} (hY_meas : ∀ N, Measurable (Y N)) (hY_law : ∀ N, HasLaw (Y N) (μ N) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ Y N ω) atTop (𝓝 x₀) := by
  have hmap : (fun n : ℕ ↦ P.map (Y (n + 1))) = fun n : ℕ ↦ μ (n + 1) :=
    funext fun n ↦ (hY_law (n + 1)).map_eq
  filter_upwards [ae_tendsto_of_hasLDP_of_unique_zero (fun n ↦ hY_meas (n + 1)) (hmap ▸ hLDP)
    hI hzero] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).mp hω

private lemma ae_tendsto_infinitePi_of_hasLDP_add_one {X : Type*} {Ω : ℕ → Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSingletonClass (Ω N)] [∀ N, Finite (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {f : ∀ N, Ω N → X} {μ : ℕ → Measure X} (hμ : ∀ N, μ N = (P N).map (f N)) {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ μ (n + 1)) I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀) :
    ∀ᵐ ω ∂(Measure.infinitePi P), Tendsto (fun N : ℕ ↦ f N (ω N)) atTop (𝓝 x₀) := by
  refine ae_tendsto_of_hasLDP_add_one hLDP hI hzero
    (fun N ↦ (measurable_of_finite _).comp (measurable_pi_apply N)) fun N ↦
    HasLaw.mk ((measurable_of_finite _).comp (measurable_pi_apply N)).aemeasurable ?_
  change (Measure.infinitePi P).map (f N ∘ Function.eval N) = μ N
  rw [← Measure.map_map (measurable_of_finite _) (measurable_pi_apply N),
    Measure.infinitePi_map_eval, hμ N]

/-- Variational equality equating `sInf (alohaSuccessRateLIB b p κ '' Set.Iic s₀)` to the
relative-entropy infimum over laws with truncated mean at most `s₀` (`Remark 1.2`). -/
theorem alohaSuccessRateLIB_Iic_eq_iInf (b p : ℝ) (κ : ℕ) (s₀ : ℝ) :
    sInf (alohaSuccessRateLIB b p κ '' Set.Iic s₀) =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) ≤ s₀),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [sInf_image]; refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμ ↦ (biInf_le (alohaSuccessRateLIB b p κ) hμ).trans ?_
    rw [alohaSuccessRateLIB_eq_iInf]; exact (iInf_le _ μ).trans (iInf_le _ rfl)
  · refine le_iInf₂ fun s hs ↦ ?_; rw [alohaSuccessRateLIB_eq_iInf]
    exact le_iInf₂ fun μ hμ ↦ iInf₂_le μ (hμ.trans_le hs)

/-- Strict positivity (`Remark 1.2`) of the contracted below-mean rate infimum
`sInf (alohaSuccessRateLIB b p κ '' Set.Iic (s_{IB} - ε))` for `0 ≤ b, p` and `0 < ε`. -/
theorem sInf_alohaSuccessRateLIB_Iic_pos {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    0 < sInf (alohaSuccessRateLIB b p κ '' Set.Iic (alohaThroughputIB b p κ - ε)) := by
  have hsub : Set.Iic (alohaThroughputIB b p κ - ε) ⊆
      (Metric.ball (alohaThroughputIB b p κ) ε)ᶜ := fun s hs ↦ by
    simp only [Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt]; rw [Set.mem_Iic] at hs
    linarith [neg_le_abs (s - alohaThroughputIB b p κ)]
  exact (sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_alohaSuccessRateLIB b p κ)
    (alohaSuccessRateLIB_eq_zero_iff hb hp κ) hε).trans_le (sInf_le_sInf (Set.image_mono hsub))

/-- Strict positivity (`Remark 1.2`) in the direct variational form
`inf {H(μ | Poi_{bp}) : ∑_{k ≤ κ} k μ(k) ≤ s_{IB}(p, κ) - ε} > 0`. -/
theorem iInf_klDiv_le_throughput_sub_pos {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    0 < ⨅ (μ : ProbabilityMeasure ℕ)
      (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) ≤
        alohaThroughputIB b p κ - ε),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [← alohaSuccessRateLIB_Iic_eq_iInf]; exact sInf_alohaSuccessRateLIB_Iic_pos hb hp κ hε

/-- Exponential decay rate (`Remark 1.2`):
`limsup_{N → ∞} N⁻¹ log ℙ^{(N)}_{L,IB}(S_N ≤ N (s_{IB}(p, κ) - ε)) < 0`. -/
theorem limsup_log_alohaLocalIB_delivered_le_lt_zero {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (alohaLocalIBMeasure b p N
      {ω | (alohaLocalIBDelivered κ ω : ℝ) ≤ (N : ℝ) * (alohaThroughputIB b p κ - ε)}))
      atTop < 0 := by
  have hLDP := hasLDP_alohaLocalIB_delivered hb hp κ
  have hrate : (fun s ↦ ⨅ (μ : ProbabilityMeasure ℕ)
      (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) =
      alohaSuccessRateLIB b p κ := funext fun s ↦ (alohaSuccessRateLIB_eq_iInf b p κ s).symm
  rw [hrate] at hLDP
  have hup := limsup_log_closed_lt_zero_of_hasLDP hLDP isClosed_Iic
    (sInf_alohaSuccessRateLIB_Iic_pos hb hp κ hε)
  refine (limsup_congr ?_).trans_lt hup
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hset : (fun ω : AlohaLocalIBConfig b N ↦ (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ)) ⁻¹'
      Set.Iic (alohaThroughputIB b p κ - ε) =
      {ω : AlohaLocalIBConfig b N |
        (alohaLocalIBDelivered κ ω : ℝ) ≤ (N : ℝ) * (alohaThroughputIB b p κ - ε)} := by
    ext ω; simp [div_le_iff₀' hN0]
  rw [Measure.map_apply (measurable_of_finite _) measurableSet_Iic, hset]

/-- Explicit exponential upper bound (`Remark 1.2`) on `ℙ^{(N)}_{L,IB}(S_N ≤ N (s_{IB} - ε))`. -/
theorem eventually_alohaLocalIB_delivered_le_exp {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      alohaLocalIBMeasure b p N
        {ω | (alohaLocalIBDelivered κ ω : ℝ) ≤ (N : ℝ) * (alohaThroughputIB b p κ - ε)} ≤
        ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
  eventually_measure_le_exp_of_limsup_lt_zero
    (Ω := fun N ↦ AlohaLocalIBConfig b N) (P := fun N ↦ alohaLocalIBMeasure b p N)
    (E := fun N ↦ {ω | (alohaLocalIBDelivered κ ω : ℝ) ≤ (N : ℝ) * (alohaThroughputIB b p κ - ε)})
    (limsup_log_alohaLocalIB_delivered_le_lt_zero hb hp κ hε)

/-- Exponential decay rate (`Corollary 1.12 (L)`) outside any `δ`-ball around
`(a_p, s_{IB}(p, κ), r_{IB}(p, κ))` under `ℙ^{(N)}_{L,IB}`. -/
theorem limsup_log_alohaLocalIB_compl_ball_lt_zero {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (alohaLocalIBLaw b p κ N
      (Metric.ball (alohaAttemptRate b p, alohaThroughputIB b p κ,
        alohaSlotSuccessRateIB b p κ) δ)ᶜ)) atTop < 0 :=
  limsup_log_closed_lt_zero_of_hasLDP (hasLDP_alohaLocalIB hb hp κ)
    Metric.isOpen_ball.isClosed_compl
    (sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_alohaRateLIB b p κ)
      (alohaRateLIB_eq_zero_iff hb hp κ) hδ)

/-- Explicit exponential concentration (`Corollary 1.12 (L)`) for `(A_N, S_N, R_N) / N` under
`ℙ^{(N)}_{L,IB}`. -/
theorem eventually_alohaLocalIB_compl_ball_le_exp {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      alohaLocalIBMeasure b p N {ω | δ ≤ dist (alohaLocalIBScaled κ ω)
        (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ)} ≤
        ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
  eventually_compl_ball_le_exp_of_map (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ alohaLocalIBLaw_def) (hasLDP_alohaLocalIB hb hp κ)
    (isGoodRateFunction_alohaRateLIB b p κ) (alohaRateLIB_eq_zero_iff hb hp κ) hδ

/-- Weak Law of Large Numbers (`Corollary 1.12 (L)`): convergence in probability of
`(A_N, S_N, R_N) / N` to `(a_p, s_{IB}(p, κ), r_{IB}(p, κ))` under `ℙ^{(N)}_{L,IB}`. -/
theorem tendsto_alohaLocalIB_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalIBMeasure b p N).real {ω | δ ≤ dist (alohaLocalIBScaled κ ω)
      (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ)})
      atTop (𝓝 0) :=
  tendsto_compl_ball_of_map (fun _ ↦ measurable_of_finite _) (fun _ ↦ alohaLocalIBLaw_def)
    (hasLDP_alohaLocalIB hb hp κ) (isGoodRateFunction_alohaRateLIB b p κ)
    (alohaRateLIB_eq_zero_iff hb hp κ) hδ

/-- Marginal Weak Law of Large Numbers for `A_N / N` under `ℙ^{(N)}_{L,IB}`. -/
theorem tendsto_alohaLocalIB_attempts_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalIBMeasure b p N).real
      {ω | δ ≤ |(alohaLocalIBAttempts ω : ℝ) / (N : ℝ) - alohaAttemptRate b p|}) atTop (𝓝 0) :=
  tendsto_margin_of_dist (tendsto_alohaLocalIB_in_prob hb hp κ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, ← alohaLocalIBScaled_fst, Real.dist_eq]; exact le_max_left _ _

/-- Marginal Weak Law of Large Numbers for `S_N / N` under `ℙ^{(N)}_{L,IB}`. -/
theorem tendsto_alohaLocalIB_delivered_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalIBMeasure b p N).real
      {ω | δ ≤ |(alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ) - alohaThroughputIB b p κ|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist (tendsto_alohaLocalIB_in_prob hb hp κ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, Prod.dist_eq, ← alohaLocalIBScaled_snd_fst, Real.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- Marginal Weak Law of Large Numbers for `R_N / N` under `ℙ^{(N)}_{L,IB}`. -/
theorem tendsto_alohaLocalIB_successSlots_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalIBMeasure b p N).real
      {ω | δ ≤ |(alohaLocalIBSuccessSlots κ ω : ℝ) / (N : ℝ) - alohaSlotSuccessRateIB b p κ|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist (tendsto_alohaLocalIB_in_prob hb hp κ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, Prod.dist_eq, ← alohaLocalIBScaled_snd_snd, Real.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- Strong Law of Large Numbers (`Corollary 1.12 (L)`) on any finite-measure realization
`Y N : Ω → ℝ × ℝ × ℝ` with `HasLaw (Y N) (alohaLocalIBLaw b p κ N) P`. -/
theorem ae_tendsto_alohaLocalIB_of_hasLaw {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ × ℝ × ℝ} (hY_meas : ∀ N, Measurable (Y N))
    (hY_law : ∀ N, HasLaw (Y N) (alohaLocalIBLaw b p κ N) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ Y N ω) atTop
      (𝓝 (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ)) :=
  ae_tendsto_of_hasLDP_add_one (hasLDP_alohaLocalIB_add_one hb hp κ)
    (isGoodRateFunction_alohaRateLIB b p κ) (alohaRateLIB_eq_zero_iff hb hp κ) hY_meas hY_law

/-- Canonical Strong Law of Large Numbers (`Corollary 1.12 (L)`) on the infinite product space
`Measure.infinitePi (alohaLocalIBMeasure b p)`. -/
theorem ae_tendsto_alohaLocalIB_infinitePi {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi (alohaLocalIBMeasure b p)),
      Tendsto (fun N : ℕ ↦ alohaLocalIBScaled κ (ω N)) atTop
        (𝓝 (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ)) :=
  ae_tendsto_infinitePi_of_hasLDP_add_one (fun _ ↦ alohaLocalIBLaw_def)
    (hasLDP_alohaLocalIB_add_one hb hp κ) (isGoodRateFunction_alohaRateLIB b p κ)
    (alohaRateLIB_eq_zero_iff hb hp κ)

/-- Exponential decay rate (`Corollary 1.13 (L)`) outside any `δ`-ball around
`(a_p, s_{MC}(p, κ))` under `ℙ^{(N)}_{L,MC}` (`1 ≤ κ`). -/
theorem limsup_log_alohaLocalMC_compl_ball_lt_zero {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (alohaLocalMCLaw b p κ N
      (Metric.ball (alohaAttemptRate b p, alohaThroughputMC b p κ) δ)ᶜ)) atTop < 0 :=
  limsup_log_closed_lt_zero_of_hasLDP (hasLDP_alohaLocalMC hb hp hκ)
    Metric.isOpen_ball.isClosed_compl
    (sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_alohaRateLMC b p κ)
      (alohaRateLMC_eq_zero_iff hb hp hκ) hδ)

/-- Explicit exponential concentration (`Corollary 1.13 (L)`) for `(A_N, S_N) / N` under
`ℙ^{(N)}_{L,MC}` (`1 ≤ κ`). -/
theorem eventually_alohaLocalMC_compl_ball_le_exp {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      alohaLocalMCMeasure b p κ N
        {ω | δ ≤ dist (alohaLocalMCScaled ω) (alohaAttemptRate b p, alohaThroughputMC b p κ)} ≤
        ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
  eventually_compl_ball_le_exp_of_map (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ alohaLocalMCLaw_def) (hasLDP_alohaLocalMC hb hp hκ)
    (isGoodRateFunction_alohaRateLMC b p κ) (alohaRateLMC_eq_zero_iff hb hp hκ) hδ

/-- Weak Law of Large Numbers (`Corollary 1.13 (L)`): convergence in probability of
`(A_N, S_N) / N` to `(a_p, s_{MC}(p, κ))` under `ℙ^{(N)}_{L,MC}` (`1 ≤ κ`). -/
theorem tendsto_alohaLocalMC_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalMCMeasure b p κ N).real
      {ω | δ ≤ dist (alohaLocalMCScaled ω) (alohaAttemptRate b p, alohaThroughputMC b p κ)})
      atTop (𝓝 0) :=
  tendsto_compl_ball_of_map (fun _ ↦ measurable_of_finite _) (fun _ ↦ alohaLocalMCLaw_def)
    (hasLDP_alohaLocalMC hb hp hκ) (isGoodRateFunction_alohaRateLMC b p κ)
    (alohaRateLMC_eq_zero_iff hb hp hκ) hδ

/-- Marginal Weak Law of Large Numbers for `A_N / N` under `ℙ^{(N)}_{L,MC}` (`1 ≤ κ`). -/
theorem tendsto_alohaLocalMC_attempts_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalMCMeasure b p κ N).real
      {ω | δ ≤ |(alohaLocalMCAttempts ω : ℝ) / (N : ℝ) - alohaAttemptRate b p|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist (tendsto_alohaLocalMC_in_prob hb hp hκ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, ← alohaLocalMCScaled_fst, Real.dist_eq]; exact le_max_left _ _

/-- Marginal Weak Law of Large Numbers for `S_N / N` under `ℙ^{(N)}_{L,MC}` (`1 ≤ κ`). -/
theorem tendsto_alohaLocalMC_delivered_in_prob {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaLocalMCMeasure b p κ N).real
      {ω | δ ≤ |(alohaLocalMCDelivered ω : ℝ) / (N : ℝ) - alohaThroughputMC b p κ|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist (tendsto_alohaLocalMC_in_prob hb hp hκ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, ← alohaLocalMCScaled_snd, Real.dist_eq]; exact le_max_right _ _

/-- Strong Law of Large Numbers (`Corollary 1.13 (L)`) on any finite-measure realization
`Y N : Ω → ℝ × ℝ` with `HasLaw (Y N) (alohaLocalMCLaw b p κ N) P` (`1 ≤ κ`). -/
theorem ae_tendsto_alohaLocalMC_of_hasLaw {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ × ℝ} (hY_meas : ∀ N, Measurable (Y N))
    (hY_law : ∀ N, HasLaw (Y N) (alohaLocalMCLaw b p κ N) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ Y N ω) atTop
      (𝓝 (alohaAttemptRate b p, alohaThroughputMC b p κ)) :=
  ae_tendsto_of_hasLDP_add_one (hasLDP_alohaLocalMC_add_one hb hp hκ)
    (isGoodRateFunction_alohaRateLMC b p κ) (alohaRateLMC_eq_zero_iff hb hp hκ) hY_meas hY_law

/-- Canonical Strong Law of Large Numbers (`Corollary 1.13 (L)`) on the infinite product space
`Measure.infinitePi (alohaLocalMCMeasure b p κ)` (`1 ≤ κ`). -/
theorem ae_tendsto_alohaLocalMC_infinitePi {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    ∀ᵐ ω ∂(Measure.infinitePi (alohaLocalMCMeasure b p κ)),
      Tendsto (fun N : ℕ ↦ alohaLocalMCScaled (ω N)) atTop
        (𝓝 (alohaAttemptRate b p, alohaThroughputMC b p κ)) :=
  ae_tendsto_infinitePi_of_hasLDP_add_one (fun _ ↦ alohaLocalMCLaw_def)
    (hasLDP_alohaLocalMC_add_one hb hp hκ) (isGoodRateFunction_alohaRateLMC b p κ)
    (alohaRateLMC_eq_zero_iff hb hp hκ)

end ConcentrationAndLLN

end Papers.arxiv_2301_08180
