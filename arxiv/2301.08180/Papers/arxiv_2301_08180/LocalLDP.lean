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
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.Probability.LargeDeviations.InverseContraction
import PaperLib.Probability.LargeDeviations.Sanov
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2301_08180.PoissonCoupling
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Local-Rule `(L, IB)` Large Deviation Principle and Coupled Truncation Engine

General coupled truncated-Sanov contraction theorem (`hasLDP_of_coupledTrunc`) together with the
large deviation principle under the local transmission rule `(L)` for the interference-based
scenario `(IB)` (`Theorem 1.1`) and its contraction-principle corollaries
for `S_N / N`, `R_N / N`, and `(A_N, S_N) / N` (`Remark 1.2`), from Wolfgang
König and Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large deviations and
analysis of bad events* (`arXiv:2301.08180v1`, `main.tex`).
The multi-channel `(L, MC)` LDP (`Theorem 1.7`), `Remark 1.9` for `(L)`, and the variational
single-channel reduction (`Remark 1.10`) are proved in `Papers/arxiv_2301_08180/LocalMCLDP.lean`.
All results are proved under standard Lean axioms.

## Main declarations

- **Coupled truncated-Sanov contraction engine (`§2.1` & `§2.4`)**:
  `continuous_integral_discrete_bounded`, `hasLDP_nat_of_add_one`, `hasLDP_of_coupledTrunc`.
- **Protocol `(L, IB)` LDP (`Theorem 1.1` & `§2.1`)**: `isGoodRateFunction_alohaRateLIB`,
  `hasLDP_alohaLocalIB_add_one`, `hasLDP_alohaLocalIB`.
- **Contraction corollaries (`Remark 1.2`)**: `contractedRate_alohaRateLIB_delivered`,
  `hasLDP_alohaLocalIB_delivered`, `contractedRate_alohaRateLIB_successSlots`,
  `hasLDP_alohaLocalIB_successSlots`, `hasLDP_alohaLocalIB_attempts_delivered`.

## Source correspondence

- `main.tex`, `§1.4.1` (`Theorem 1.1`,
  `\eqref{Idefmicro}`, lines 326–335) & `§2.1` (`\label{sec-ProofLDPmicroslot}`, `\eqref{cutting}`,
  lines 548–593): LDP for `(A_N, S_N, R_N) / N` under `ℙ^{(N)}_{L,IB}`.
- `main.tex`, `Remark 1.2` (`\label{rem-LDPSN}`, lines 351–359):
  contraction principle for `S_N / N`, `R_N / N`, and `(A_N, S_N) / N` under rule `(L)`.

## Formalization Notes

None. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Papers.arxiv_2301_08180

/-! ### 1. Truncated Sanov contraction, uniform integrability, and rate identification -/

section TruncatedSanov

private lemma speed_tendsto_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]; simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma speed_eventually_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
  Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)

private def bcfOfDiscreteBounded {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (g : E → ℝ) {B : ℝ} (_hB0 : 0 ≤ B) (hB : ∀ e : E, |g e| ≤ B) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨g, continuous_of_discreteTopology⟩ (2 * B) fun x y ↦ by
    rw [Real.dist_eq]
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB x) (hB y)
      _ = 2 * B := by ring

/-- Continuity of `μ ↦ ∫ e, g e ∂μ` on `ProbabilityMeasure E` when `E` is discrete and `g` is
bounded. -/
theorem continuous_integral_discrete_bounded {E : Type*} [TopologicalSpace E]
    [DiscreteTopology E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ e : E, |g e| ≤ B) :
    Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, g e ∂(μ : Measure E)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (bcfOfDiscreteBounded g hB0 hB)

private lemma integrable_of_min_nat_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    {C : ℝ} (hC : ∀ m : ℕ, ∫ e, min (u e) (m : ℝ) ∂μ ≤ C) :
    Integrable u μ := by
  have hC0 : 0 ≤ C := (integral_nonneg fun e ↦ le_min (hu0 e) (by positivity)).trans (hC 0)
  have hsup_pt : ∀ e : E, ENNReal.ofReal (u e) = ⨆ m : ℕ, ENNReal.ofReal (min (u e) (m : ℝ)) := by
    intro e
    refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    refine le_iSup_of_le ⌈u e⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil (u e))]
  have hmono : Monotone fun (m : ℕ) (e : E) ↦ ENNReal.ofReal (min (u e) (m : ℝ)) :=
    fun _ _ hmn e ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hlint : ∫⁻ e, ENNReal.ofReal (u e) ∂μ ≤ ENNReal.ofReal C := by
    simp_rw [hsup_pt]
    rw [lintegral_iSup (f := fun m e ↦ ENNReal.ofReal (min (u e) (m : ℝ)))
      (fun m ↦ ENNReal.measurable_ofReal.comp (hu_meas.min measurable_const)) hmono]
    refine iSup_le fun m ↦ ?_
    have hint_m : Integrable (fun e ↦ min (u e) (m : ℝ)) μ :=
      Integrable.of_bound (hu_meas.min measurable_const).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun e ↦ by
          rw [Real.norm_of_nonneg (le_min (hu0 e) (by positivity))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m
      (Eventually.of_forall fun e ↦ le_min (hu0 e) (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hC m)
  refine ⟨hu_meas.aestronglyMeasurable, ?_⟩
  have hnorm : (fun e ↦ (‖u e‖ₑ : ℝ≥0∞)) = fun e ↦ ENNReal.ofReal (u e) := by
    funext e; rw [Real.eNorm_eq_ofReal (hu0 e)]
  rw [HasFiniteIntegral, hnorm]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

private lemma integral_indicator_gt_le_of_klDiv_le {E : Type*} [MeasurableSpace E]
    (μ π : ProbabilityMeasure E) {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hu_int : Integrable u (μ : Measure E))
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {A : ℝ} (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal A)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∫ e, {e | (m : ℝ) < u e}.indicator u e ∂(μ : Measure E) ≤
      (A + Real.log (1 + Real.exp (-(m : ℝ)) *
        ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E))) / t := by
  let S : Set E := {e | (m : ℝ) < u e}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu_meas
  let Z : ℝ := ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E)
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hM : ∀ M : ℕ,
      ∫ e, S.indicator (fun x ↦ min (u x) (M : ℝ)) e ∂(μ : Measure E) ≤
        (A + Real.log (1 + Real.exp (-(m : ℝ)) * Z)) / t := by
    intro M
    let f : E → ℝ := fun e ↦ t * S.indicator (fun x ↦ min (u x) (M : ℝ)) e
    have hf_meas : Measurable f :=
      measurable_const.mul ((hu_meas.min measurable_const).indicator hS)
    have hf_bound : ∀ e, |f e| ≤ t * (M : ℝ) := fun e ↦ by
      have h0 : 0 ≤ f e := mul_nonneg ht.le
        (Set.indicator_nonneg (fun x _ ↦ le_min (hu0 x) (by positivity)) e)
      rw [abs_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      by_cases he : e ∈ S <;> simp [he]
    have hf_int : Integrable f (μ : Measure E) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable (t * (M : ℝ))
        (Eventually.of_forall fun e ↦ by rw [Real.norm_eq_abs]; exact hf_bound e)
    have hef_int : Integrable (fun e ↦ Real.exp (f e)) (π : Measure E) :=
      Integrable.of_bound (Real.measurable_exp.comp hf_meas).aestronglyMeasurable
        (Real.exp (t * (M : ℝ)))
        (Eventually.of_forall fun e ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hf_bound e)))
    have hpt_exp : ∀ e : E,
        Real.exp (f e) ≤ 1 + Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by
      intro e
      by_cases he : e ∈ S
      · have hme : (m : ℝ) < u e := he
        have h1 : f e ≤ t * u e := by
          dsimp [f]; rw [Set.indicator_of_mem he]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
        have h2 : Real.exp (t * u e) ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_le_exp.mpr h1]
      · simp only [f, Set.indicator_of_notMem he, mul_zero, Real.exp_zero]
        have : 0 ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by positivity
        linarith
    have hZ_dom : ∫ e, Real.exp (f e) ∂(π : Measure E) ≤ 1 + Real.exp (-(m : ℝ)) * Z := by
      have hrhs_int : Integrable (fun e ↦ 1 + Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e))
          (π : Measure E) :=
        (integrable_const (1 : ℝ)).add ((hexp (t + 1) (by positivity)).const_mul _)
      refine (integral_mono hef_int hrhs_int hpt_exp).trans_eq ?_
      rw [integral_add (integrable_const (1 : ℝ)) ((hexp (t + 1) (by positivity)).const_mul _),
        integral_const, integral_const_mul]
      simp [Z]
    have hdv := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int).trans hkl
    have hreal : ∫ e, f e ∂(μ : Measure E) - Real.log (∫ e, Real.exp (f e) ∂(π : Measure E)) ≤ A :=
      (ENNReal.ofReal_le_ofReal_iff hA0).mp hdv
    have hlog_le : Real.log (∫ e, Real.exp (f e) ∂(π : Measure E)) ≤
        Real.log (1 + Real.exp (-(m : ℝ)) * Z) :=
      Real.log_le_log (integral_exp_pos hef_int) hZ_dom
    have hmul_eq : ∫ e, f e ∂(μ : Measure E) =
        t * ∫ e, S.indicator (fun x ↦ min (u x) (M : ℝ)) e ∂(μ : Measure E) := by
      dsimp [f]; rw [integral_const_mul]
    rw [le_div_iff₀' ht]
    linarith
  have ht_lim : Tendsto
      (fun M : ℕ ↦ ∫ e, S.indicator (fun x ↦ min (u x) (M : ℝ)) e ∂(μ : Measure E))
      atTop (𝓝 (∫ e, S.indicator u e ∂(μ : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun e ↦ u e)
      (fun M ↦ ((hu_meas.min measurable_const).indicator hS).aestronglyMeasurable) hu_int
      (fun M ↦ Eventually.of_forall fun e ↦ ?_) (Eventually.of_forall fun e ↦ ?_)
    · have h0 : 0 ≤ S.indicator (fun x ↦ min (u x) (M : ℝ)) e :=
        Set.indicator_nonneg (fun x _ ↦ le_min (hu0 x) (by positivity)) e
      rw [Real.norm_of_nonneg h0]
      by_cases he : e ∈ S
      · rw [Set.indicator_of_mem he]; exact min_le_left _ _
      · rw [Set.indicator_of_notMem he]; exact hu0 e
    · by_cases he : e ∈ S
      · simp only [Set.indicator_of_mem he]
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈u e⌉₊) fun M hM ↦ ?_
        exact min_eq_left ((Nat.le_ceil (u e)).trans (Nat.cast_le.mpr hM))
      · simp [Set.indicator_of_notMem he]
  exact le_of_tendsto ht_lim (Eventually.of_forall hM)

private lemma integrable_of_klDiv_le {E : Type*} [MeasurableSpace E]
    (μ π : ProbabilityMeasure E) {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hexp : Integrable (fun e ↦ Real.exp (u e)) (π : Measure E))
    {A : ℝ} (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal A) :
    Integrable u (μ : Measure E) := by
  let Z : ℝ := ∫ e, Real.exp (u e) ∂(π : Measure E)
  refine integrable_of_min_nat_le (μ : Measure E) hu_meas hu0 (C := A + Real.log Z) fun m ↦ ?_
  let f : E → ℝ := fun e ↦ min (u e) (m : ℝ)
  have hf_meas : Measurable f := hu_meas.min measurable_const
  have hf_int : Integrable f (μ : Measure E) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (m : ℝ)
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (le_min (hu0 e) (by positivity))]
        exact min_le_right _ _)
  have hef_int : Integrable (fun e ↦ Real.exp (f e)) (π : Measure E) :=
    Integrable.of_bound (Real.measurable_exp.comp hf_meas).aestronglyMeasurable (Real.exp (m : ℝ))
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (min_le_right _ _))
  have hZ_dom : ∫ e, Real.exp (f e) ∂(π : Measure E) ≤ Z :=
    integral_mono hef_int hexp fun e ↦ Real.exp_le_exp.mpr (min_le_left _ _)
  have hdv := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int).trans hkl
  have hreal : ∫ e, f e ∂(μ : Measure E) - Real.log (∫ e, Real.exp (f e) ∂(π : Measure E)) ≤ A :=
    (ENNReal.ofReal_le_ofReal_iff hA0).mp hdv
  linarith [Real.log_le_log (integral_exp_pos hef_int) hZ_dom]

private lemma isExpGoodApprox_truncAvg {E W : Type*} [MeasurableSpace E]
    [NormedAddCommGroup W]
    (π : ProbabilityMeasure E) {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (ξ : ∀ n, Ω n → Fin (n + 1) → E)
    (hξ : ∀ n, MeasurePreserving (ξ n) (P n) (Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure E)))
    (g_tail : ∀ n, Ω n → W) :
    IsExpGoodApprox atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) P
      (fun n ω ↦ ((∑ j : Fin (n + 1), u (ξ n ω j)) / (n + 1 : ℝ), g_tail n ω))
      (fun m n ω ↦ ((∑ j : Fin (n + 1), min (u (ξ n ω j)) (m : ℝ)) / (n + 1 : ℝ), g_tail n ω)) := by
  rw [isExpGoodApprox_iff_forall_lt]
  intro δ hδ z
  let t : ℝ := (max (-z) 0 + 1) / δ
  have ht : 0 < t := by positivity
  let C : ℝ := ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E)
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hlim0 : Tendsto (fun m : ℕ ↦ Real.log (1 + Real.exp (-(m : ℝ)) * C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + Real.exp (-(m : ℝ)) * C) atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add (hexp0.mul_const C)
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  filter_upwards [(tendsto_order.mp hlim0).2 (1 / 2) (by positivity)] with m hm
  refine (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)).trans_lt
    (EReal.coe_lt_coe_iff.mpr (show -t * δ + 1 / 2 < z by
      have : t * δ = max (-z) 0 + 1 := div_mul_cancel₀ _ hδ.ne'
      linarith [le_max_left (-z) 0]))
  let Pn : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure E)
  let diff : E → ℝ := fun e ↦ u e - min (u e) (m : ℝ)
  have hdiff_meas : Measurable diff := hu_meas.sub (hu_meas.min measurable_const)
  have hdiff_nn : ∀ e, 0 ≤ diff e := fun e ↦ sub_nonneg.mpr (min_le_left _ _)
  let gn : E → ℝ≥0∞ := fun e ↦ ENNReal.ofReal (Real.exp (t * diff e))
  have hgm : Measurable gn :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hdiff_meas))
  have hg_int : Integrable (fun e ↦ Real.exp (t * diff e)) (π : Measure E) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add
        ((hexp (t + 1) (by positivity)).const_mul (Real.exp (-(m : ℝ)))))
      (Real.measurable_exp.comp (measurable_const.mul hdiff_meas)).aestronglyMeasurable
      (Eventually.of_forall fun e ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases he : (m : ℝ) < u e
    · have h1 : diff e ≤ u e := sub_le_self _ (le_min (hu0 e) (by positivity))
      have h2 : Real.exp (t * u e) ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      dsimp only [Pi.add_apply]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 ht.le)]
    · push Not at he
      have : diff e = 0 := sub_eq_zero.mpr (min_eq_left he).symm
      simp only [this, mul_zero, Real.exp_zero]
      have : 0 ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by positivity
      dsimp only [Pi.add_apply]
      linarith
  have hg_le : ∫ e, Real.exp (t * diff e) ∂(π : Measure E) ≤ 1 + Real.exp (-(m : ℝ)) * C := by
    refine (integral_mono hg_int ((integrable_const (1 : ℝ)).add
        ((hexp (t + 1) (by positivity)).const_mul (Real.exp (-(m : ℝ))))) fun e ↦ ?_).trans_eq ?_
    · by_cases he : (m : ℝ) < u e
      · have h1 : diff e ≤ u e := sub_le_self _ (le_min (hu0 e) (by positivity))
        have h2 : Real.exp (t * u e) ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        dsimp only [Pi.add_apply]
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 ht.le)]
      · push Not at he
        have : diff e = 0 := sub_eq_zero.mpr (min_eq_left he).symm
        simp only [this, mul_zero, Real.exp_zero]
        have : 0 ≤ Real.exp (-(m : ℝ)) * Real.exp ((t + 1) * u e) := by positivity
        dsimp only [Pi.add_apply]
        linarith
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const (1 : ℝ)) ((hexp (t + 1) (by positivity)).const_mul _),
        integral_const, integral_const_mul]
      simp [C]
  have hGn_lint : ∫⁻ w : Fin (n + 1) → E, (∏ j : Fin (n + 1), gn (w j)) ∂Pn =
      (ENNReal.ofReal (∫ e, Real.exp (t * diff e) ∂(π : Measure E))) ^ (n + 1) := by
    have hind : ProbabilityTheory.iIndepFun
        (fun (j : Fin (n + 1)) (w : Fin (n + 1) → E) ↦ gn (w j)) Pn :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ gn) (fun _ ↦ hgm)
    have hcoord : ∀ j : Fin (n + 1), ∫⁻ w, gn (w j) ∂Pn = ∫⁻ x, gn x ∂(π : Measure E) := fun j ↦
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ (π : Measure E)) j).lintegral_comp hgm
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
      (fun j ↦ hgm.comp (measurable_pi_apply j))]
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  have hmeas_eq :
      P n {ω | δ < dist
        ((∑ j : Fin (n + 1), u (ξ n ω j)) / (n + 1 : ℝ), g_tail n ω)
        ((∑ j : Fin (n + 1), min (u (ξ n ω j)) (m : ℝ)) / (n + 1 : ℝ), g_tail n ω)} =
      Pn {z : Fin (n + 1) → E | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)} := by
    have hset :
        {ω | δ < dist
          ((∑ j : Fin (n + 1), u (ξ n ω j)) / (n + 1 : ℝ), g_tail n ω)
          ((∑ j : Fin (n + 1), min (u (ξ n ω j)) (m : ℝ)) / (n + 1 : ℝ), g_tail n ω)} =
        (ξ n) ⁻¹' {z : Fin (n + 1) → E | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.dist_eq, dist_self, Real.dist_eq]
      have hsub_eq :
          (∑ j : Fin (n + 1), u (ξ n ω j)) / (n + 1 : ℝ) -
            (∑ j : Fin (n + 1), min (u (ξ n ω j)) (m : ℝ)) / (n + 1 : ℝ) =
          (∑ j : Fin (n + 1), diff (ξ n ω j)) / (n + 1 : ℝ) := by
        rw [← sub_div, ← Finset.sum_sub_distrib]
      have hnn : 0 ≤ (∑ j : Fin (n + 1), diff (ξ n ω j)) / (n + 1 : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun j _ ↦ hdiff_nn _) (by positivity)
      rw [hsub_eq, abs_of_nonneg hnn, max_eq_left hnn]
    have hmeasS : MeasurableSet
        {z : Fin (n + 1) → E | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)} :=
      measurableSet_lt measurable_const
        ((Finset.measurable_sum Finset.univ fun j _ ↦
          hdiff_meas.comp (measurable_pi_apply j)).div_const _)
    rw [hset, ← (hξ n).measure_preimage hmeasS.nullMeasurableSet]
  let thresh : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t * δ * (n + 1 : ℝ)))
  have hsub : {z : Fin (n + 1) → E | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)} ⊆
      {z : Fin (n + 1) → E | thresh ≤ ∏ j : Fin (n + 1), gn (z j)} := by
    intro z hz; simp only [Set.mem_ofPred_eq] at hz ⊢
    have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [lt_div_iff₀ hNpos] at hz
    have hprod_eq : (∏ j : Fin (n + 1), gn (z j)) =
        ENNReal.ofReal (Real.exp (t * ∑ j : Fin (n + 1), diff (z j))) := by
      simp only [gn, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.mul_sum]
    rw [hprod_eq]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  let B : ℝ := 1 + Real.exp (-(m : ℝ)) * C
  have hB_pos : 0 < B := by positivity
  have hmarkov : thresh * Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)} ≤
      (ENNReal.ofReal B) ^ (n + 1) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans
      ((mul_meas_ge_le_lintegral (Finset.measurable_prod Finset.univ fun j _ ↦
        hgm.comp (measurable_pi_apply j)) thresh).trans
        (hGn_lint.le.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hg_le) _)))
  rw [hmeas_eq]
  have hlog := ENNReal.log_monotone hmarkov
  rw [ENNReal.log_mul_add, ENNReal.log_pow, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, ENNReal.log_ofReal_of_pos hB_pos] at hlog
  change ((t * δ * (n + 1 : ℝ) : ℝ) : EReal) +
    ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)}) ≤
    ((n + 1 : ℕ) : EReal) * ((Real.log B : ℝ) : EReal) at hlog
  let invN : ℝ := (((n + 1 : ℝ≥0))⁻¹ : ℝ)
  have hinvN_pos : 0 < invN := by positivity
  have hinvN_eq : invN = ((n + 1 : ℝ))⁻¹ := by dsimp [invN]; push_cast; rfl
  have hNne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr hinvN_pos.le)
  have h1 : (invN : EReal) * (((t * δ * (n + 1 : ℝ) : ℝ) : EReal) +
      ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)})) =
      ((t * δ : ℝ) : EReal) + (invN : EReal) *
        ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)}) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hinvN_pos.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul]
    congr 2; rw [hinvN_eq]; field_simp
  have h2 : (invN : EReal) * (((n + 1 : ℕ) : EReal) * ((Real.log B : ℝ) : EReal)) =
      ((Real.log B : ℝ) : EReal) := by
    rw [show ((n + 1 : ℕ) : EReal) = (((n + 1 : ℝ) : ℝ) : EReal) by norm_cast, ← mul_assoc,
      ← EReal.coe_mul, hinvN_eq, inv_mul_cancel₀ hNne, EReal.coe_one, one_mul]
  rw [h1, h2] at hmul
  change (invN : EReal) * ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)}) ≤
    ((-t * δ + 1 / 2 : ℝ) : EReal)
  rcases eq_or_ne (ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)})) ⊥
    with hbot | hnbot
  · rw [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hinvN_pos)]; exact bot_le
  · have htop : ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)}) ≠ ⊤ := by
      rw [ne_eq, ENNReal.log_eq_top_iff]; exact measure_ne_top Pn _
    lift ENNReal.log (Pn {z | δ < (∑ j : Fin (n + 1), diff (z j)) / (n + 1 : ℝ)}) to ℝ
      using ⟨htop, hnbot⟩ with L
    rw [← EReal.coe_mul, ← EReal.coe_add] at hmul
    change ((t * δ + invN * L : ℝ) : EReal) ≤ ((Real.log B : ℝ) : EReal) at hmul
    rw [EReal.coe_le_coe_iff, ← EReal.coe_mul, EReal.coe_le_coe_iff] at *
    linarith [show Real.log B < 1 / 2 from hm]

private theorem expGoodApproxRate_contractedTrunc_eq_and_isGood {E W : Type*}
    [TopologicalSpace E] [DiscreteTopology E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (π : ProbabilityMeasure E) {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (w : E → W) (hw_cont : Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, w e ∂(μ : Measure E)))
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E)) :
    let T_trunc : ℕ → ProbabilityMeasure E → ℝ × W :=
      fun m μ ↦ (∫ e, min (u e) (m : ℝ) ∂(μ : Measure E), ∫ e, w e ∂(μ : Measure E))
    let I_trunc : ℕ → ℝ × W → ℝ≥0∞ := fun m ↦ contractedRate (T_trunc m) (sanovRate π)
    let I_exact : ℝ × W → ℝ≥0∞ := fun x ↦
      ⨅ (μ : ProbabilityMeasure E)
        (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
          ∫ e, w e ∂(μ : Measure E) = x.2),
        sanovRate π μ
    (∀ m : ℕ, Continuous (T_trunc m)) ∧
    expGoodApproxRate I_trunc = I_exact ∧
    IsGoodRateFunction I_exact ∧
    (∀ F : Set (ℝ × W), IsClosed F →
      (⨅ x ∈ F, I_exact x) ≤ limsup (fun m : ℕ ↦ ⨅ x ∈ F, I_trunc m x) atTop) := by
  intro T_trunc I_trunc I_exact
  have hT_cont : ∀ m : ℕ, Continuous (T_trunc m) := fun m ↦
    (continuous_integral_discrete_bounded (fun e ↦ min (u e) (m : ℝ)) (Nat.cast_nonneg m)
      fun e ↦ by
        rw [abs_of_nonneg (le_min (hu0 e) (Nat.cast_nonneg m))]; exact min_le_right _ _).prodMk
      hw_cont
  let T_exact : ProbabilityMeasure E → ℝ × W :=
    fun μ ↦ (∫ e, u e ∂(μ : Measure E), ∫ e, w e ∂(μ : Measure E))
  have hunif : ∀ (a : ℝ≥0),
      TendstoUniformlyOn T_trunc T_exact atTop {μ : ProbabilityMeasure E | sanovRate π μ ≤ a} ∧
      ContinuousOn T_exact {μ : ProbabilityMeasure E | sanovRate π μ ≤ a} := by
    intro a
    have hunif_a : TendstoUniformlyOn T_trunc T_exact atTop
        {μ : ProbabilityMeasure E | sanovRate π μ ≤ (a : ℝ≥0∞)} := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let t : ℝ := ((a : ℝ) + 1) / (ε / 2)
      have ht : 0 < t := by positivity
      let Z : ℝ := ∫ e, Real.exp ((t + 1) * u e) ∂(π : Measure E)
      have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      have hlim0 : Tendsto (fun m : ℕ ↦
          Real.log (1 + Real.exp (-(m : ℝ)) * Z) / t) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ 1 + Real.exp (-(m : ℝ)) * Z) atTop (𝓝 1) := by
          have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add (hexp0.mul_const Z)
        simpa [Function.comp_def] using
          ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_const t
      filter_upwards [(tendsto_order.mp hlim0).2 (ε / 2) (by positivity)] with m hm μ hμ
      have hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal (a : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ← sanovRate_def]; exact hμ
      have hu_int : Integrable u (μ : Measure E) :=
        integrable_of_klDiv_le μ π hu_meas hu0 (by simpa using hexp 1 zero_le_one) a.coe_nonneg hkl
      have hum_int : Integrable (fun e ↦ min (u e) (m : ℝ)) (μ : Measure E) :=
        Integrable.of_bound (hu_meas.min measurable_const).aestronglyMeasurable (m : ℝ)
          (Eventually.of_forall fun e ↦ by
            rw [Real.norm_of_nonneg (le_min (hu0 e) (by positivity))]; exact min_le_right _ _)
      have hS : MeasurableSet {e : E | (m : ℝ) < u e} := measurableSet_lt measurable_const hu_meas
      have hdiff_le : ∫ e, u e ∂(μ : Measure E) - ∫ e, min (u e) (m : ℝ) ∂(μ : Measure E) ≤
          ∫ e, {e : E | (m : ℝ) < u e}.indicator u e ∂(μ : Measure E) := by
        rw [← integral_sub hu_int hum_int]
        refine integral_mono (hu_int.sub hum_int) (hu_int.indicator hS) fun e ↦ ?_
        by_cases he : (m : ℝ) < u e
        · rw [Set.indicator_of_mem he]; linarith [show 0 ≤ min (u e) (m : ℝ) by
            exact le_min (hu0 e) (by positivity)]
        · push Not at he
          rw [Set.indicator_of_notMem (not_lt.mpr he), min_eq_left he, sub_self]
      have htail := integral_indicator_gt_le_of_klDiv_le μ π hu_meas hu0 hu_int hexp a.coe_nonneg
        hkl ht m
      have hdiv_lt : (a : ℝ) / t < ε / 2 := by
        rw [div_lt_iff₀ ht]
        have : t * (ε / 2) = (a : ℝ) + 1 := div_mul_cancel₀ _ (by positivity)
        linarith
      have hdist_eq : dist (T_exact μ) (T_trunc m μ) =
          ∫ e, u e ∂(μ : Measure E) - ∫ e, min (u e) (m : ℝ) ∂(μ : Measure E) := by
        simp only [T_exact, T_trunc, Prod.dist_eq, dist_self, Real.dist_eq]
        have hnn : 0 ≤ ∫ e, u e ∂(μ : Measure E) - ∫ e, min (u e) (m : ℝ) ∂(μ : Measure E) :=
          sub_nonneg.mpr (integral_mono hum_int hu_int fun _ ↦ min_le_left _ _)
        rw [abs_of_nonneg hnn, max_eq_left hnn]
      rw [hdist_eq]
      have hadd_div : ((a : ℝ) + Real.log (1 + Real.exp (-(m : ℝ)) * Z)) / t =
          (a : ℝ) / t + Real.log (1 + Real.exp (-(m : ℝ)) * Z) / t := add_div _ _ _
      linarith [show Real.log (1 + Real.exp (-(m : ℝ)) * Z) / t < ε / 2 from hm]
    exact ⟨hunif_a, hunif_a.continuousOn
      (Eventually.of_forall fun m ↦ (hT_cont m).continuousOn).frequently⟩
  have hexp_le : ∀ x : ℝ × W, expGoodApproxRate I_trunc x ≤ I_exact x := by
    intro x
    refine le_iInf₂ fun μ ⟨hu_int, hux, hwx⟩ ↦ ?_
    rcases eq_top_or_lt_top (sanovRate π μ) with htop | hfin
    · simp [htop]
    lift sanovRate π μ to ℝ≥0 using hfin.ne with a ha
    have hmem : μ ∈ {ν : ProbabilityMeasure E | sanovRate π ν ≤ (a : ℝ≥0∞)} := ha.symm.le
    have htend : Tendsto (fun m : ℕ ↦ T_trunc m μ) atTop (𝓝 x) := by
      have ht0 := (hunif a).1.tendsto_at hmem
      simpa [T_exact, hux, hwx] using ht0
    rw [expGoodApproxRate_apply]
    refine iSup₂_le fun δ hδ ↦ ?_
    have hev : ∀ᶠ m : ℕ in atTop,
        (⨅ y ∈ Metric.ball x δ, I_trunc m y) ≤ (a : ℝ≥0∞) := by
      filter_upwards [htend.eventually (Metric.ball_mem_nhds x hδ)] with m hm
      exact (biInf_le (I_trunc m) hm).trans (contractedRate_le.trans ha.symm.le)
    exact (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) hev)
  have hsubseq_limit : ∀ (a : ℝ≥0) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
      (μseq : ℕ → ProbabilityMeasure E),
      (∀ k, sanovRate π (μseq k) ≤ (a : ℝ≥0∞)) →
      ∃ μ₀ : ProbabilityMeasure E, sanovRate π μ₀ ≤ (a : ℝ≥0∞) ∧
        Integrable u (μ₀ : Measure E) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k : ℕ ↦ T_trunc (m (φ k)) (μseq (φ k))) atTop (𝓝 (T_exact μ₀)) := by
    intro a m hm μseq hμa
    have hK_comp : IsCompact {μ : ProbabilityMeasure E | sanovRate π μ ≤ (a : ℝ≥0∞)} :=
      (isGoodRateFunction_sanovRate_polish π).isCompact_sublevel a ENNReal.coe_ne_top
    obtain ⟨μ₀, hμ₀K, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hμa
    have hkl : klDiv (μ₀ : Measure E) (π : Measure E) ≤ ENNReal.ofReal (a : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal, ← sanovRate_def]; exact hμ₀K
    have hu₀_int : Integrable u (μ₀ : Measure E) :=
      integrable_of_klDiv_le μ₀ π hu_meas hu0 (by simpa using hexp 1 zero_le_one) a.coe_nonneg hkl
    have hφ_within : Tendsto (μseq ∘ φ) atTop
        (nhdsWithin μ₀ {μ : ProbabilityMeasure E | sanovRate π μ ≤ (a : ℝ≥0∞)}) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun k ↦ hμa (φ k))
    have hTex : Tendsto (fun k : ℕ ↦ T_exact (μseq (φ k))) atTop (𝓝 (T_exact μ₀)) :=
      ((hunif a).2.continuousWithinAt hμ₀K).tendsto.comp hφ_within
    have hdist0 : Tendsto
        (fun k : ℕ ↦ dist (T_exact (μseq (φ k))) (T_trunc (m (φ k)) (μseq (φ k))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hu_ev := (Metric.tendstoUniformlyOn_iff.mp (hunif a).1) ε hε
      filter_upwards [(hm.comp hφ_mono.tendsto_atTop).eventually hu_ev] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hk _ (hμa (φ k))
    have hTtr : Tendsto (fun k : ℕ ↦ T_trunc (m (φ k)) (μseq (φ k))) atTop (𝓝 (T_exact μ₀)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hdist0.add (tendsto_iff_dist_tendsto_zero.mp hTex))
        (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun k ↦ ?_)
      simpa [dist_comm] using
        dist_triangle (T_trunc (m (φ k)) (μseq (φ k))) (T_exact (μseq (φ k))) (T_exact μ₀)
    exact ⟨μ₀, hμ₀K, hu₀_int, φ, hφ_mono, hTtr⟩
  have hclosed_dom : ∀ F : Set (ℝ × W), IsClosed F →
      (⨅ x ∈ F, I_exact x) ≤ limsup (fun m : ℕ ↦ ⨅ x ∈ F, I_trunc m x) atTop := by
    intro F hF
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    by_contra hlt; push Not at hlt
    obtain ⟨a, ha_sup, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hev_m : ∀ᶠ m : ℕ in atTop, (⨅ x ∈ F, I_trunc m x) < (a : ℝ≥0∞) :=
      eventually_lt_of_limsup_lt ha_sup (by isBoundedDefault)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_m
    have hex : ∀ k : ℕ, ∃ μ : ProbabilityMeasure E,
        T_trunc (k + m₀) μ ∈ F ∧ sanovRate π μ ≤ (a : ℝ≥0∞) := by
      intro k
      have hk := hm₀ (k + m₀) (Nat.le_add_left m₀ k)
      simp only [I_trunc, contractedRate_apply, iInf_lt_iff, exists_prop, mem_preimage,
        mem_singleton_iff] at hk
      obtain ⟨x, hxF, μ, rfl, hμa⟩ := hk
      exact ⟨μ, hxF, hμa.le⟩
    choose μseq hμF hμa using hex
    obtain ⟨μ₀, hμ₀K, hu₀_int, φ, _, hTtr⟩ :=
      hsubseq_limit a (fun k ↦ k + m₀) (tendsto_add_atTop_nat m₀) μseq hμa
    have hmemF : T_exact μ₀ ∈ F :=
      hF.mem_of_tendsto hTtr (Eventually.of_forall fun k ↦ hμF (φ k))
    have hle : (⨅ x ∈ F, I_exact x) ≤ (a : ℝ≥0∞) :=
      (biInf_le I_exact hmemF).trans
        ((iInf₂_le μ₀ ⟨hu₀_int, rfl, rfl⟩).trans hμ₀K)
    exact not_lt_of_ge hle (hca.trans hc)
  have hexact_le : ∀ x : ℝ × W, I_exact x ≤ expGoodApproxRate I_trunc x := by
    intro x
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    by_contra hlt; push Not at hlt
    obtain ⟨a, ha_exp, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hex_k : ∀ k : ℕ, ∃ m ≥ k, ∃ μ : ProbabilityMeasure E,
        T_trunc m μ ∈ Metric.ball x (((k + 1 : ℝ))⁻¹) ∧ sanovRate π μ ≤ (a : ℝ≥0∞) := by
      intro k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℝ))⁻¹ := by positivity
      have hlim_lt : liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball x (((k + 1 : ℝ))⁻¹), I_trunc m y)
          atTop < (a : ℝ≥0∞) :=
        (le_iSup₂_of_le (((k + 1 : ℝ))⁻¹) hk_pos le_rfl).trans_lt
          (by simpa [expGoodApproxRate_apply] using ha_exp)
      obtain ⟨m, hm_lt, hm_ge⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
        |>.and_eventually (eventually_ge_atTop k)).exists
      simp only [I_trunc, contractedRate_apply, iInf_lt_iff, exists_prop, mem_preimage,
        mem_singleton_iff] at hm_lt
      obtain ⟨y, hyB, μ, rfl, hμa⟩ := hm_lt
      exact ⟨m, hm_ge, μ, hyB, hμa.le⟩
    choose mseq hmseq μseq hμB hμa using hex_k
    have hm_tendsto : Tendsto mseq atTop atTop :=
      tendsto_atTop_mono hmseq tendsto_id
    obtain ⟨μ₀, hμ₀K, hu₀_int, φ, hφ_mono, hTtr⟩ :=
      hsubseq_limit a mseq hm_tendsto μseq hμa
    have hdist_x : Tendsto (fun k : ℕ ↦ dist (T_trunc (mseq (φ k)) (μseq (φ k))) x)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun k ↦ ?_)
      simpa [one_div] using (Metric.mem_ball.mp (hμB (φ k))).le
    have hTx : T_exact μ₀ = x :=
      tendsto_nhds_unique hTtr (tendsto_iff_dist_tendsto_zero.mpr hdist_x)
    have hle : I_exact x ≤ (a : ℝ≥0∞) :=
      (iInf₂_le μ₀ ⟨hu₀_int, congrArg Prod.fst hTx, congrArg Prod.snd hTx⟩).trans hμ₀K
    exact not_lt_of_ge hle (hca.trans hc)
  have hrate_eq : expGoodApproxRate I_trunc = I_exact :=
    funext fun x ↦ le_antisymm (hexp_le x) (hexact_le x)
  have hgood : IsGoodRateFunction I_exact := by
    have hlsc : LowerSemicontinuous I_exact :=
      hrate_eq ▸ lowerSemicontinuous_expGoodApproxRate I_trunc
    refine ⟨hlsc, fun α hα ↦ ?_⟩
    lift α to ℝ≥0 using hα
    have hK_comp : IsCompact {μ : ProbabilityMeasure E | sanovRate π μ ≤ ((α + 1 : ℝ≥0) : ℝ≥0∞)} :=
      (isGoodRateFunction_sanovRate_polish π).isCompact_sublevel ((α + 1 : ℝ≥0) : ℝ≥0∞)
        ENNReal.coe_ne_top
    have hsub_im : {x : ℝ × W | I_exact x ≤ (α : ℝ≥0∞)} ⊆
        T_exact '' {μ : ProbabilityMeasure E | sanovRate π μ ≤ ((α + 1 : ℝ≥0) : ℝ≥0∞)} := by
      intro x hx
      have hlt : I_exact x < ((α + 1 : ℝ≥0) : ℝ≥0∞) :=
        hx.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right α zero_lt_one))
      simp only [I_exact, iInf_lt_iff, exists_prop] at hlt
      obtain ⟨μ, ⟨_, hux, hwx⟩, hμ_lt⟩ := hlt
      exact ⟨μ, hμ_lt.le, Prod.ext hux hwx⟩
    exact (hK_comp.image_of_continuousOn (hunif (α + 1)).2).of_isClosed_subset
      (hlsc.isClosed_preimage α) hsub_im
  exact ⟨hT_cont, hrate_eq, hgood, hclosed_dom⟩

private lemma limsup_nat_add_one (f : ℕ → EReal) :
    limsup (fun n : ℕ ↦ f (n + 1)) atTop = limsup f atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hb (by isBoundedDefault))
    exact limsup_le_of_le (by isBoundedDefault)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN (n + 1) (by omega)).le⟩)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hb (by isBoundedDefault))
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (hN n (by omega)).le

private lemma liminf_nat_add_one (f : ℕ → EReal) :
    liminf (fun n : ℕ ↦ f (n + 1)) atTop = liminf f atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hb (by isBoundedDefault))
    refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (hN n (by omega)).le
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hb (by isBoundedDefault))
    exact le_liminf_of_le (by isBoundedDefault)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN (n + 1) (by omega)).le⟩)

/-- Shifting a large deviation principle from `n + 1` to `N` along `atTop`. -/
theorem hasLDP_nat_of_add_one {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : ℕ → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ μ (n + 1)) I) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := by
    rw [← liminf_nat_add_one]
    simpa [Nat.cast_add, Nat.cast_one] using h.lower_bound G hG
  upper_bound F hF := by
    rw [← limsup_nat_add_one]
    simpa [Nat.cast_add, Nat.cast_one] using h.upper_bound F hF

/-- General coupled truncated-Sanov contraction theorem: if `Y_left` is exponentially equivalent to
`Y_right` and `Y_right` consists of empirical averages `(ū, w̄)` of i.i.d. `π`-distributed
variables in a discrete Polish space `E` where `u ≥ 0` has finite exponential moments of all
orders and `w` induces a continuous expectation functional on `ProbabilityMeasure E`, then
`(P n).map (Y_left n)` satisfies `HasLDP` with a good rate function given by the variational KL
infimum. -/
theorem hasLDP_of_coupledTrunc {E W : Type*}
    [TopologicalSpace E] [DiscreteTopology E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (π : ProbabilityMeasure E) {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (w : E → W) (hw_meas : Measurable w)
    (hw_cont : Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, w e ∂(μ : Measure E)))
    (hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun e ↦ Real.exp (t * u e)) (π : Measure E))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Y_left Y_right : ∀ n, Ω n → ℝ × W)
    (hY_left : ∀ n, Measurable (Y_left n)) (hY_right : ∀ n, Measurable (Y_right n))
    (heq : AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) P Y_left Y_right)
    (ξ : ∀ n, Ω n → Fin (n + 1) → E)
    (hξ : ∀ n, MeasurePreserving (ξ n) (P n) (Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure E)))
    (hY_eq : ∀ n ω, Y_right n ω =
      ((∑ j : Fin (n + 1), u (ξ n ω j)) / (n + 1 : ℝ),
        ((n + 1 : ℝ))⁻¹ • ∑ j : Fin (n + 1), w (ξ n ω j))) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ (P n).map (Y_left n))
      (fun x ↦ ⨅ (μ : ProbabilityMeasure E)
        (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
          ∫ e, w e ∂(μ : Measure E) = x.2),
        klDiv (μ : Measure E) (π : Measure E)) ∧
    IsGoodRateFunction
      (fun x : ℝ × W ↦ ⨅ (μ : ProbabilityMeasure E)
        (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
          ∫ e, w e ∂(μ : Measure E) = x.2),
        klDiv (μ : Measure E) (π : Measure E)) := by
  let T_trunc : ℕ → ProbabilityMeasure E → ℝ × W :=
    fun m μ ↦ (∫ e, min (u e) (m : ℝ) ∂(μ : Measure E), ∫ e, w e ∂(μ : Measure E))
  let I_trunc : ℕ → ℝ × W → ℝ≥0∞ := fun m ↦ contractedRate (T_trunc m) (sanovRate π)
  let I_exact : ℝ × W → ℝ≥0∞ := fun x ↦
    ⨅ (μ : ProbabilityMeasure E)
      (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
        ∫ e, w e ∂(μ : Measure E) = x.2),
      sanovRate π μ
  obtain ⟨hT_cont, hrate_eq, hgood, hclosed_dom⟩ :=
    expGoodApproxRate_contractedTrunc_eq_and_isGood π hu_meas hu0 w hw_cont hexp
  change (∀ m : ℕ, Continuous (T_trunc m)) at hT_cont
  change expGoodApproxRate I_trunc = I_exact at hrate_eq
  change IsGoodRateFunction I_exact at hgood
  change ∀ F : Set (ℝ × W), IsClosed F →
    (⨅ x ∈ F, I_exact x) ≤ limsup (fun m : ℕ ↦ ⨅ x ∈ F, I_trunc m x) atTop at hclosed_dom
  let Z : ℕ → ∀ n, Ω n → ℝ × W := fun m n ω ↦ T_trunc m (empiricalMeasureOfFintype (ξ n ω))
  have hZ_meas : ∀ m n, Measurable (Z m n) := fun m n ↦
    (hT_cont m).measurable.comp (measurable_empiricalMeasureOfFintype.comp (hξ n).measurable)
  have hZ_eq : ∀ m n ω, Z m n ω =
      ((∑ j : Fin (n + 1), min (u (ξ n ω j)) (m : ℝ)) / (n + 1 : ℝ),
        ((n + 1 : ℝ))⁻¹ • ∑ j : Fin (n + 1), w (ξ n ω j)) := by
    intro m n ω
    ext
    · dsimp only [Z, T_trunc]
      rw [integral_empiricalMeasureOfFintype (hu_meas.min measurable_const).stronglyMeasurable,
        Fintype.card_fin, smul_eq_mul, div_eq_inv_mul]
      push_cast; rfl
    · dsimp only [Z, T_trunc]
      rw [integral_empiricalMeasureOfFintype hw_meas.stronglyMeasurable, Fintype.card_fin]
      push_cast; rfl
  have hgood_approx : IsExpGoodApprox atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) P Y_right Z := by
    have h0 := isExpGoodApprox_truncAvg π hu_meas hu0 hexp P ξ hξ
      (fun n ω ↦ ((n + 1 : ℝ))⁻¹ • ∑ j : Fin (n + 1), w (ξ n ω j))
    convert h0 using 1
    · funext n ω; exact hY_eq n ω
    · funext m n ω; exact hZ_eq m n ω
  have hLDP_Z : ∀ m : ℕ,
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ (P n).map (Z m n)) (I_trunc m) := by
    intro m
    have hmap_emp : ∀ n : ℕ,
        (P n).map (Z m n) =
          ((Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure E)).map
            empiricalMeasureOfFintype).map (T_trunc m) := fun n ↦ by
      rw [Measure.map_map (hT_cont m).measurable measurable_empiricalMeasureOfFintype,
        ← (hξ n).map_eq, Measure.map_map ((hT_cont m).measurable.comp
          measurable_empiricalMeasureOfFintype) (hξ n).measurable]
      rfl
    simp_rw [hmap_emp]
    exact (hasLDP_empiricalMeasure_polish π).map
      (isGoodRateFunction_sanovRate_polish π) (hT_cont m)
  have hLDP_right :
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ (P n).map (Y_right n)) I_exact := by
    rw [← hrate_eq]
    exact hasLDP_of_isExpGoodApprox_of_isGoodRateFunction speed_tendsto_zero speed_eventually_pos
      hY_right hZ_meas hgood_approx hLDP_Z (hrate_eq.symm ▸ hgood) (hrate_eq.symm ▸ hclosed_dom)
  have hLDP_left :
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ (P n).map (Y_left n)) I_exact :=
    hLDP_right.of_areExponentiallyEquivalent speed_tendsto_zero hY_right hY_left heq.symm hgood
  have hI_eq : I_exact = fun x ↦
      ⨅ (μ : ProbabilityMeasure E)
        (_ : Integrable u (μ : Measure E) ∧ ∫ e, u e ∂(μ : Measure E) = x.1 ∧
          ∫ e, w e ∂(μ : Measure E) = x.2),
        klDiv (μ : Measure E) (π : Measure E) := by
    funext x; simp only [I_exact, sanovRate_def]
  exact ⟨hI_eq ▸ hLDP_left, hI_eq ▸ hgood⟩

end TruncatedSanov

/-! ### 2. Large deviation principle for `(L, IB)` (`Theorem 1.1` and `Remark 1.2`) -/

section LocalIBLDP

private lemma integrable_exp_mul_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp t)).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

private lemma continuous_integral_discrete_bounded_prod {E : Type*} [TopologicalSpace E]
    [DiscreteTopology E] [Countable E] [MeasurableSpace E] [BorelSpace E]
    (w₁ w₂ : E → ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ e, |w₁ e| ≤ B) (hB₂ : ∀ e, |w₂ e| ≤ B) :
    Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, (w₁ e, w₂ e) ∂(μ : Measure E)) := by
  have heq : (fun μ : ProbabilityMeasure E ↦ ∫ e, (w₁ e, w₂ e) ∂(μ : Measure E)) =
      fun μ : ProbabilityMeasure E ↦
        (∫ e, w₁ e ∂(μ : Measure E), ∫ e, w₂ e ∂(μ : Measure E)) := by
    funext μ
    have hi₁ : Integrable w₁ (μ : Measure E) :=
      Integrable.of_bound (measurable_of_countable w₁).aestronglyMeasurable B
        (Eventually.of_forall fun e ↦ by rw [Real.norm_eq_abs]; exact hB₁ e)
    have hi₂ : Integrable w₂ (μ : Measure E) :=
      Integrable.of_bound (measurable_of_countable w₂).aestronglyMeasurable B
        (Eventually.of_forall fun e ↦ by rw [Real.norm_eq_abs]; exact hB₂ e)
    have hi := hi₁.prodMk hi₂
    exact Prod.ext
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi).symm
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi).symm
  rw [heq]
  exact (continuous_integral_discrete_bounded w₁ hB0 hB₁).prodMk
    (continuous_integral_discrete_bounded w₂ hB0 hB₂)

private lemma alohaRateLIB_eq_exact (b p : ℝ) (κ : ℕ) :
    alohaRateLIB b p κ = fun x : ℝ × ℝ × ℝ ↦
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
          ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
            ∂(μ : Measure ℕ) = x.2),
        klDiv (μ : Measure ℕ)
          ((poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure : Measure ℕ) := by
  funext x
  rw [alohaRateLIB_def, Measure.coe_toProbabilityMeasure]
  congr 1; funext μ
  have hcond : (Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
      ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
      ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
        ∂(μ : Measure ℕ) = x.2) ↔
      HasAlohaIBMoments κ μ x := by
    rw [hasAlohaIBMoments_iff_integral]
    have hi₁ : Integrable (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (κ : ℝ)
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_eq_abs]; split_ifs with h
          · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h
          · simp)
    have hi₂ : Integrable (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Eventually.of_forall fun k ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hprod : ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
        ∂(μ : Measure ℕ) =
        (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂(μ : Measure ℕ),
         (μ : Measure ℕ).real (Set.Iic κ)) := by
      refine Prod.ext
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm ?_
      have h2 : (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
          ∂(μ : Measure ℕ)).2 = ∫ k : ℕ, (if k ≤ κ then (1 : ℝ) else 0) ∂(μ : Measure ℕ) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm
      rw [h2]
      have hfn : (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) =
          (Set.Iic κ).indicator (1 : ℕ → ℝ) := by
        ext k; simp [Set.indicator_apply]
      rw [hfn, integral_indicator_one measurableSet_Iic]
    rw [hprod, Prod.ext_iff]
  exact iInf_congr_Prop hcond.symm fun _ ↦ rfl

private lemma coupledTrunc_alohaLocalIB (b p : ℝ) (κ : ℕ) :
    IsGoodRateFunction (alohaRateLIB b p κ) ∧
    (0 ≤ b → 0 ≤ p →
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ alohaLocalIBLaw b p κ (n + 1)) (alohaRateLIB b p κ)) := by
  let π : ProbabilityMeasure ℕ := (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure
  let u : ℕ → ℝ := fun k ↦ (k : ℝ)
  let w : ℕ → ℝ × ℝ := fun k ↦ (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
  have hu_meas : Measurable u := measurable_of_countable u
  have hu0 : ∀ k : ℕ, 0 ≤ u k := fun k ↦ Nat.cast_nonneg k
  have hw_meas : Measurable w := measurable_of_countable w
  have hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ)) :=
    continuous_integral_discrete_bounded_prod _ _ (B := max (κ : ℝ) 1) (by positivity)
      (fun k ↦ by
        split_ifs with h
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (Nat.cast_le.mpr h).trans (le_max_left _ _)
        · rw [abs_zero]; positivity)
      (fun k ↦ by
        split_ifs
        · rw [abs_one]; exact le_max_right _ _
        · rw [abs_zero]; positivity)
  have hexp : ∀ t : ℝ, 0 ≤ t → Integrable (fun k : ℕ ↦ Real.exp (t * u k)) (π : Measure ℕ) :=
    fun t _ ↦ by
      rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_poissonMeasure _ t
  obtain ⟨_, _, hgood, _⟩ :=
    expGoodApproxRate_contractedTrunc_eq_and_isGood π hu_meas hu0 w hw_cont hexp
  have hI_eq :
      (fun x : ℝ × ℝ × ℝ ↦
        ⨅ (μ : ProbabilityMeasure ℕ)
          (_ : Integrable u (μ : Measure ℕ) ∧ ∫ k, u k ∂(μ : Measure ℕ) = x.1 ∧
            ∫ k, w k ∂(μ : Measure ℕ) = x.2),
          sanovRate π μ) = alohaRateLIB b p κ := by
    rw [alohaRateLIB_eq_exact]; funext x; simp only [sanovRate_def]; rfl
  refine ⟨hI_eq ▸ hgood, fun hb hp ↦ ?_⟩
  let P : ∀ n, Measure (Fin (n + 1) → ℕ × ℕ) := alohaLocalIBPoissonCoupling b p
  let ξ : ∀ n, (Fin (n + 1) → ℕ × ℕ) → Fin (n + 1) → ℕ := fun _ ω j ↦ (ω j).2
  have hξ : ∀ n, MeasurePreserving (ξ n) (P n)
      (Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure ℕ)) := by
    intro n
    let μ_bin : ProbabilityMeasure ℕ :=
      (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).toProbabilityMeasure
    have hmp_snd : ((dobrushinProbabilityCoupling μ_bin π).1 : Measure (ℕ × ℕ)).map Prod.snd =
        (π : Measure ℕ) := by
      simpa [Measure.coe_toProbabilityMeasure] using
        (dobrushinProbabilityCoupling μ_bin π).2.measurePreserving_snd.map_eq
    refine ⟨measurable_pi_iff.mpr fun j ↦
        measurable_snd.comp (measurable_pi_apply j), ?_⟩
    change (alohaLocalIBPoissonCoupling b p n).map
        (fun (ω : Fin (n + 1) → ℕ × ℕ) (j : Fin (n + 1)) ↦ (ω j).2) = _
    rw [alohaLocalIBPoissonCoupling_def, Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable]
    dsimp only [μ_bin, π] at hmp_snd ⊢
    simp_rw [hmp_snd]
  have hY_eq : ∀ n ω, alohaLocalIBCoupledRight κ n ω =
      ((∑ j : Fin (n + 1), u (ξ n ω j)) / (n + 1 : ℝ),
        ((n + 1 : ℝ))⁻¹ • ∑ j : Fin (n + 1), w (ξ n ω j)) := by
    intro n ω
    ext
    · simp [alohaLocalIBCoupledRight_def, u, ξ]
    · simp only [alohaLocalIBCoupledRight_def, w, ξ, alohaIBSlotFeature_snd_fst, div_eq_inv_mul]
      rw [Prod.smul_fst, smul_eq_mul, Prod.fst_sum]
    · simp only [alohaLocalIBCoupledRight_def, w, ξ, alohaIBSlotFeature_snd_snd, div_eq_inv_mul]
      rw [Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
  have hres := hasLDP_of_coupledTrunc π hu_meas hu0 w hw_meas hw_cont hexp P
    (alohaLocalIBCoupledLeft κ) (alohaLocalIBCoupledRight κ)
    (measurable_alohaLocalIBCoupledLeft κ) (measurable_alohaLocalIBCoupledRight κ)
    (areExponentiallyEquivalent_alohaLocalIB_poisson hb hp κ) ξ hξ hY_eq
  have hleft_law : (fun n ↦ (P n).map (alohaLocalIBCoupledLeft κ n)) =
      fun n ↦ alohaLocalIBLaw b p κ (n + 1) :=
    funext fun n ↦ map_alohaLocalIBCoupledLeft_eq b p κ n
  have hI_eq' : (fun x : ℝ × ℝ × ℝ ↦
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable u (μ : Measure ℕ) ∧ ∫ k, u k ∂(μ : Measure ℕ) = x.1 ∧
          ∫ k, w k ∂(μ : Measure ℕ) = x.2),
        klDiv (μ : Measure ℕ) (π : Measure ℕ)) = alohaRateLIB b p κ :=
    (alohaRateLIB_eq_exact b p κ).symm
  rw [hleft_law, hI_eq'] at hres
  exact hres.1

/-- `alohaRateLIB b p κ` is a good rate function on `ℝ × ℝ × ℝ`. -/
theorem isGoodRateFunction_alohaRateLIB (b p : ℝ) (κ : ℕ) :
    IsGoodRateFunction (alohaRateLIB b p κ) :=
  (coupledTrunc_alohaLocalIB b p κ).1

/-- Large deviation principle (`Theorem 1.1` for rule `(L)`): `(A_N, S_N, R_N) / N` satisfies
`HasLDP` along `atTop` at speed `(n + 1)⁻¹` with good rate function `alohaRateLIB b p κ`. -/
theorem hasLDP_alohaLocalIB_add_one {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ alohaLocalIBLaw b p κ (n + 1)) (alohaRateLIB b p κ) :=
  (coupledTrunc_alohaLocalIB b p κ).2 hb hp

/-- Large deviation principle (`Theorem 1.1` for rule `(L)`): `(A_N, S_N, R_N) / N` satisfies
`HasLDP` along `atTop` at speed `N⁻¹` with good rate function `alohaRateLIB b p κ`. -/
theorem hasLDP_alohaLocalIB {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaLocalIBLaw b p κ) (alohaRateLIB b p κ) :=
  hasLDP_nat_of_add_one (hasLDP_alohaLocalIB_add_one hb hp κ)

/-- Contraction identity (`Remark 1.2`) for `S_N / N` under rule `(L)`. -/
theorem contractedRate_alohaRateLIB_delivered (b p : ℝ) (κ : ℕ) (s : ℝ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (alohaRateLIB b p κ) s =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμs ↦ ?_
    rcases eq_top_or_lt_top
        (klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) with htop | hfin
    · simp [htop]
    lift klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) to ℝ≥0
      using hfin.ne with A hA
    have hkl : klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) ≤
        ENNReal.ofReal (A : ℝ) := by rw [ENNReal.ofReal_coe_nnreal, ← hA]
    have hu_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) :=
      integrable_of_klDiv_le μ (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure
        (measurable_of_countable _) (fun k ↦ Nat.cast_nonneg k)
        (by simpa [Measure.coe_toProbabilityMeasure] using
          integrable_exp_mul_poissonMeasure (Real.toNNReal (b * p)) 1)
        A.coe_nonneg (by simpa [Measure.coe_toProbabilityMeasure] using hkl)
    let x : ℝ × ℝ × ℝ := (∫ k, (k : ℝ) ∂(μ : Measure ℕ), s,
      ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k})
    have hx_mom : HasAlohaIBMoments κ μ x := hasAlohaIBMoments_iff.mpr ⟨hu_int, rfl, hμs, rfl⟩
    refine (biInf_le (alohaRateLIB b p κ)
      (show x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.2.1) ⁻¹' {s} from rfl)).trans ?_
    rw [alohaRateLIB_def]
    exact (iInf₂_le μ hx_mom).trans hA.symm.le
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    have hμs : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s :=
      hμ.2.2.1.trans hx
    exact iInf₂_le μ hμs

/-- Contraction-principle LDP (`Remark 1.2`) for `S_N / N` under rule `(L)`. -/
theorem hasLDP_alohaLocalIB_delivered {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
        (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ))
      (fun s ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) := by
  have hmap : (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
      (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaLocalIBLaw b p κ N).map (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := by
    funext N
    rw [alohaLocalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.1) (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaLocalIBScaled_snd_fst]
  have hrate : contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (alohaRateLIB b p κ) =
      fun s ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) :=
    funext (contractedRate_alohaRateLIB_delivered b p κ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaLocalIB hb hp κ).map (isGoodRateFunction_alohaRateLIB b p κ)
    (continuous_fst.comp continuous_snd)

/-- Contraction identity (`Remark 1.2`) for `R_N / N` under rule `(L)`. -/
theorem contractedRate_alohaRateLIB_successSlots (b p : ℝ) (κ : ℕ) (r : ℝ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (alohaRateLIB b p κ) r =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμr ↦ ?_
    rcases eq_top_or_lt_top
        (klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) with htop | hfin
    · simp [htop]
    lift klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) to ℝ≥0
      using hfin.ne with A hA
    have hkl : klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) ≤
        ENNReal.ofReal (A : ℝ) := by rw [ENNReal.ofReal_coe_nnreal, ← hA]
    have hu_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) :=
      integrable_of_klDiv_le μ (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure
        (measurable_of_countable _) (fun k ↦ Nat.cast_nonneg k)
        (by simpa [Measure.coe_toProbabilityMeasure] using
          integrable_exp_mul_poissonMeasure (Real.toNNReal (b * p)) 1)
        A.coe_nonneg (by simpa [Measure.coe_toProbabilityMeasure] using hkl)
    let x : ℝ × ℝ × ℝ := (∫ k, (k : ℝ) ∂(μ : Measure ℕ),
      ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}, r)
    have hx_mom : HasAlohaIBMoments κ μ x := hasAlohaIBMoments_iff.mpr ⟨hu_int, rfl, rfl, hμr⟩
    refine (biInf_le (alohaRateLIB b p κ)
      (show x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.2.2) ⁻¹' {r} from rfl)).trans ?_
    rw [alohaRateLIB_def]
    exact (iInf₂_le μ hx_mom).trans hA.symm.le
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    have hμr : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r := hμ.2.2.2.trans hx
    exact iInf₂_le μ hμr

/-- Contraction-principle LDP (`Remark 1.2`) for `R_N / N` under rule `(L)`. -/
theorem hasLDP_alohaLocalIB_successSlots {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
        (alohaLocalIBSuccessSlots κ ω : ℝ) / (N : ℝ))
      (fun r ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) := by
  have hmap : (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
      (alohaLocalIBSuccessSlots κ ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaLocalIBLaw b p κ N).map (fun x : ℝ × ℝ × ℝ ↦ x.2.2) := by
    funext N
    rw [alohaLocalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.2) (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaLocalIBScaled_snd_snd]
  have hrate : contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (alohaRateLIB b p κ) =
      fun r ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) :=
    funext (contractedRate_alohaRateLIB_successSlots b p κ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaLocalIB hb hp κ).map (isGoodRateFunction_alohaRateLIB b p κ)
    (continuous_snd.comp continuous_snd)

/-- Contraction identity (`Remark 1.2`) for `(A_N, S_N) / N` under rule `(L)`. -/
theorem contractedRate_alohaRateLIB_attempts_delivered (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ) :
    contractedRate (fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1)) (alohaRateLIB b p κ) x =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ ⟨hu_int, hμ1, hμ2⟩ ↦ ?_
    let y : ℝ × ℝ × ℝ := (x.1, x.2, ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k})
    have hy_mom : HasAlohaIBMoments κ μ y := hasAlohaIBMoments_iff.mpr ⟨hu_int, hμ1, hμ2, rfl⟩
    refine (biInf_le (alohaRateLIB b p κ)
      (show y ∈ (fun z : ℝ × ℝ × ℝ ↦ (z.1, z.2.1)) ⁻¹' {x} from Prod.ext rfl rfl)).trans ?_
    rw [alohaRateLIB_def]
    exact (iInf₂_le μ hy_mom).trans le_rfl
  · refine le_iInf₂ fun y hy ↦ ?_
    simp only [mem_preimage, mem_singleton_iff, Prod.ext_iff] at hy
    rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    exact iInf₂_le μ ⟨hμ.1, hμ.2.1.trans hy.1, hμ.2.2.1.trans hy.2⟩

/-- Contraction-principle LDP (`Remark 1.2`) for `(A_N, S_N) / N` under rule `(L)`. -/
theorem hasLDP_alohaLocalIB_attempts_delivered {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
        ((alohaLocalIBAttempts ω : ℝ) / (N : ℝ), (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ)))
      (fun x ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) := by
  have hmap : (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
      ((alohaLocalIBAttempts ω : ℝ) / (N : ℝ), (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ))) =
      fun N ↦ (alohaLocalIBLaw b p κ N).map (fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1)) := by
    funext N
    rw [alohaLocalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1))
        (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaLocalIBScaled_fst, alohaLocalIBScaled_snd_fst]
  have hrate : contractedRate (fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1)) (alohaRateLIB b p κ) =
      fun x ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) :=
    funext (contractedRate_alohaRateLIB_attempts_delivered b p κ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaLocalIB hb hp κ).map (isGoodRateFunction_alohaRateLIB b p κ)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

end LocalIBLDP

end Papers.arxiv_2301_08180
