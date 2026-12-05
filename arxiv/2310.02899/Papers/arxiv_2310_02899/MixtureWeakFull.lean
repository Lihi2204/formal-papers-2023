module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02899.CurieWeissExamples
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.FreeEnergyBasic
public import Papers.arxiv_2310_02899.FreeEnergyLegendre
public import Papers.arxiv_2310_02899.HalfConstrainedAndFullLDP
public import Papers.arxiv_2310_02899.LaplaceAsymptotics
public import Papers.arxiv_2310_02899.MicrocanonicalKernel
public import Papers.arxiv_2310_02899.TiltingTaylor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2310_02899.LDPConcentration

/-!
# Full Weak Convergence of Gibbs Mixture Measures and Limiting Gibbs States

Formalizes the limiting discrete Gibbs mixture measure `limitingMixtureProb`, full weak convergence
of the finite-volume mixture probability measures (`thm:mixture weak full`, `main.tex:619-626`),
the repaired limiting Gibbs weights and infinite-volume Gibbs state (`limitingGibbsWeight`,
`limitingGibbsState`, and the Giry-bind representation), and the degree-5 polynomial witness
separating the repaired limiting Gibbs state from the literal `main.tex:650` formula (which omits
the `^(1 / (2 * k_∞))` exponent) via a bounded continuous local observable, all proved under
standard Lean axioms (`arXiv:2310.02899v1`).

## Main declarations

- Limiting mixture measure: `limitingMixtureProb`, `isProbabilityMeasure_limitingMixtureProb`,
  `limitingMixtureProb_compl_eq_zero`, `gibbsMixtureProbMeasure`.
- Full mixture weak convergence (`thm:mixture weak full`): `tendsto_gibbsMixtureProb_full`,
  `tendsto_gibbsMixtureProbMeasure_full`.
- Limiting Gibbs weights and state: `limitingGibbsWeight`,
  `limitingGibbsWeight_eq_limitingWeightIntegral`, `limitingGibbsWeight_pos`, `limitingGibbsState`,
  `isProbabilityMeasure_limitingGibbsState`,
  `limitingMixtureProb_bind_grandCanonicalInf_eq_limitingGibbsState`.
- Literal `main.tex:650` formula and polynomial witness: `literalLimitingGibbsWeight650`,
  `literalLimitingGibbsState650`, `counterexample650Beta`, `counterexample650Potential`,
  `counterexample650Maxima`, `counterexample650Observable`, `contDiff_counterexample650Potential`,
  `globalMaxima_counterexample650Potential`, `isMaxOfType_counterexample650Potential`,
  `integral_counterexample650Observable_ne`, `limitingGibbsState_ne_literal650`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `thm:mixture weak full ` (`main.tex:610-626`): `limitingMixtureProb`,
  `isProbabilityMeasure_limitingMixtureProb`, `tendsto_gibbsMixtureProb_full`,
  `tendsto_gibbsMixtureProbMeasure_full`.
- Canonical weight factorization and limiting Gibbs state (`main.tex:634-652`):
  `limitingGibbsWeight`, `limitingGibbsWeight_eq_limitingWeightIntegral`, `limitingGibbsState`,
  `isProbabilityMeasure_limitingGibbsState`,
  `limitingMixtureProb_bind_grandCanonicalInf_eq_limitingGibbsState`.

## Formalization Notes

- At `main.tex:650`, the denominator of the limiting Gibbs state weights prints
  `|∂^{2 k_∞}[ψ^g](m*)|` instead of `|∂^{2 k_∞}[ψ^g](m*)|^{1 / (2 k_∞)}` (matching `main.tex:642`);
  `counterexample650Potential` refutes the literal formula
  (`integral_counterexample650Observable_ne`, `limitingGibbsState_ne_literal650`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Auxiliary Finite-Sum Measure Helpers -/

section MeasureHelpers

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ) (hint : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hint a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ) (hint : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add_measure (hint a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure t μ f fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)]

private lemma integral_finset_sum_smul_dirac {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] (s : Finset α) (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (f : α →ᵇ ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac a) = ∑ a ∈ s, w a * f a := by
  rw [integral_finset_sum_measure s _ f (fun a _ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac a) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    exact f.integrable _)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_ofReal (hw a ha)]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simpa only [Finset.sum_insert hat] using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonempty_maximaOfMaximalType {g : ℝ → ℝ} {S : Finset ℝ} (hS_ne : S.Nonempty) :
    (maximaOfMaximalType g S).Nonempty := by
  obtain ⟨m, hmS, hsup⟩ := Finset.exists_mem_eq_sup S hS_ne (maxType g)
  exact ⟨m, mem_maximaOfMaximalType_iff.mpr ⟨hmS, by rw [maximalType_def, hsup]⟩⟩

private lemma isMaxOfType_maxType {g : ℝ → ℝ} {m : ℝ} (hm : ∃ k, IsMaxOfType g m k) :
    IsMaxOfType g m (maxType g m) := by
  obtain ⟨k, hk⟩ := hm; rwa [maxType_eq_of_isMaxOfType hk]

private lemma isMaxOfType_of_mem_maximaOfMaximalType {g : ℝ → ℝ} {S : Finset ℝ}
    (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) {mStar : ℝ}
    (hm : mStar ∈ maximaOfMaximalType g S) :
    IsMaxOfType g mStar (maximalType g S) := by
  rcases mem_maximaOfMaximalType_iff.mp hm with ⟨hmS, hk⟩
  rw [← hk]; exact isMaxOfType_maxType (hS_type mStar hmS)

private lemma sum_limitingWeightIntegral_pos {g : ℝ → ℝ} {S : Finset ℝ} (hS_ne : S.Nonempty)
    (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) :
    0 < ∑ mStar ∈ maximaOfMaximalType g S, limitingWeightIntegral g mStar (maximalType g S) :=
  Finset.sum_pos (fun _ hm ↦ limitingWeightIntegral_pos
    (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)) (nonempty_maximaOfMaximalType hS_ne)

end MeasureHelpers

/-! ### Limiting Mixture Measure and Full Weak Convergence (`thm:mixture weak full`) -/

section MixtureWeakFull

/-- Limiting discrete Gibbs mixture probability measure (`thm:mixture weak full`,
`main.tex:624`). -/
noncomputable def limitingMixtureProb (g : ℝ → ℝ) (S : Finset ℝ) : Measure ℝ :=
  let kInf := maximalType g S
  let SInf := maximaOfMaximalType g S
  let Wtot := ∑ mStar ∈ SInf, limitingWeightIntegral g mStar kInf
  ∑ mStar ∈ SInf,
    ENNReal.ofReal (limitingWeightIntegral g mStar kInf / Wtot) • Measure.dirac mStar

/-- Definitional expansion of `limitingMixtureProb`. -/
theorem limitingMixtureProb_def (g : ℝ → ℝ) (S : Finset ℝ) :
    limitingMixtureProb g S =
      let kInf := maximalType g S
      let SInf := maximaOfMaximalType g S
      let Wtot := ∑ mStar ∈ SInf, limitingWeightIntegral g mStar kInf
      ∑ mStar ∈ SInf,
        ENNReal.ofReal (limitingWeightIntegral g mStar kInf / Wtot) • Measure.dirac mStar := by
  rfl

/-- `limitingMixtureProb g S` is a probability measure whenever `S` is nonempty and every point
of `S` is a maximum of finite type. -/
theorem isProbabilityMeasure_limitingMixtureProb {g : ℝ → ℝ} {S : Finset ℝ}
    (hS_ne : S.Nonempty) (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) :
    IsProbabilityMeasure (limitingMixtureProb g S) := by
  let kInf := maximalType g S
  let SInf := maximaOfMaximalType g S
  let Wtot := ∑ mStar ∈ SInf, limitingWeightIntegral g mStar kInf
  have hWtot_pos : 0 < Wtot := sum_limitingWeightIntegral_pos hS_ne hS_type
  have hnn : ∀ mStar ∈ SInf, 0 ≤ limitingWeightIntegral g mStar kInf / Wtot := fun mStar hm ↦
    div_nonneg (limitingWeightIntegral_pos
      (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)).le hWtot_pos.le
  refine ⟨?_⟩
  rw [limitingMixtureProb_def, finset_sum_measure_apply]
  change ∑ mStar ∈ SInf,
      (ENNReal.ofReal (limitingWeightIntegral g mStar kInf / Wtot) • Measure.dirac mStar) univ = 1
  simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, div_self hWtot_pos.ne',
    ENNReal.ofReal_one]

/-- `limitingMixtureProb g S` assigns zero mass to `(S : Set ℝ)ᶜ`. -/
theorem limitingMixtureProb_compl_eq_zero (g : ℝ → ℝ) (S : Finset ℝ) :
    limitingMixtureProb g S (S : Set ℝ)ᶜ = 0 := by
  rw [limitingMixtureProb_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun mStar hm ↦ ?_
  have hmS : mStar ∈ (S : Set ℝ) := Finset.mem_coe.mpr (mem_maximaOfMaximalType_iff.mp hm).1
  rw [smul_apply, Measure.dirac_apply' _ S.finite_toSet.isClosed.measurableSet.compl]
  simp [hmS]

/-- Sequence of finite-volume Gibbs mixture measures packaged as `ProbabilityMeasure ℝ`
(agreeing with `gibbsMixtureProb n g` for `1 ≤ n`). -/
noncomputable def gibbsMixtureProbMeasure (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (n : ℕ) : ProbabilityMeasure ℝ :=
  if h : 1 ≤ n then
    (⟨gibbsMixtureProb n g, isProbabilityMeasure_gibbsMixtureProb h hg⟩ : ProbabilityMeasure ℝ)
  else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ)

/-- Definitional expansion of `gibbsMixtureProbMeasure`. -/
theorem gibbsMixtureProbMeasure_def (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (n : ℕ) :
    gibbsMixtureProbMeasure g hg n =
      if h : 1 ≤ n then
        (⟨gibbsMixtureProb n g, isProbabilityMeasure_gibbsMixtureProb h hg⟩ : ProbabilityMeasure ℝ)
      else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by rfl

/-- Underlying measure of `gibbsMixtureProbMeasure g hg n` for `1 ≤ n`. -/
@[simp]
theorem coe_gibbsMixtureProbMeasure_of_pos {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    (gibbsMixtureProbMeasure g hg n : Measure ℝ) = gibbsMixtureProb n g := by
  rw [gibbsMixtureProbMeasure_def]
  split_ifs
  rfl

private lemma zeroSet_gibbsRateFn_eq_globalMaxima {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    zeroSet (gibbsRateFn g) = globalMaxima g := by
  ext m
  rw [mem_zeroSet_iff, gibbsRateFn_eq_zero_iff hg m, mem_globalMaxima_iff]
  have hEq : ∀ x : ℝ, g x + limitEntropyUnit x = tiltingFn g x := fun x ↦ by
    rw [limitEntropyUnit_apply, tiltingFn_def, add_assoc]
  simp_rw [hEq]

private lemma hasLDP_gibbsMixtureProbMeasure {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
      (fun n ↦ (gibbsMixtureProbMeasure g hg n : Measure ℝ)) (gibbsRateFn g) := by
  have hLDP := hasLDP_gibbsMixtureProb hg
  refine ⟨hLDP.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hcongr : (fun n : ℕ ↦ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((gibbsMixtureProbMeasure g hg n : Measure ℝ) G)) =ᶠ[atTop]
      fun n : ℕ ↦ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (gibbsMixtureProb n g G) :=
      eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only; rw [coe_gibbsMixtureProbMeasure_of_pos hg hn]
    rw [liminf_congr hcongr]; exact hLDP.lower_bound G hG
  · have hcongr : (fun n : ℕ ↦ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((gibbsMixtureProbMeasure g hg n : Measure ℝ) F)) =ᶠ[atTop]
      fun n : ℕ ↦ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (gibbsMixtureProb n g F) :=
      eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only; rw [coe_gibbsMixtureProbMeasure_of_pos hg hn]
    rw [limsup_congr hcongr]; exact hLDP.upper_bound F hF

private lemma gibbsMixtureProb_real_closedBall {n : ℕ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {mStar δ : ℝ} (hδ : 0 < δ)
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1) :
    (gibbsMixtureProb n g).real (Metric.closedBall mStar δ) =
      (gibbsPartitionFn n g)⁻¹ * (n : ℝ) *
        ∫ m in (mStar - δ)..(mStar + δ),
          Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n := by
  let a : ℝ := mStar - δ
  let b : ℝ := mStar + δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcb : Metric.closedBall mStar δ = Icc a b := Real.closedBall_eq_Icc
  have h1_not : (1 : ℝ) ∉ Icc a b := fun h ↦ lt_irrefl (1 : ℝ) (hsub h).2
  have hm1_not : (-1 : ℝ) ∉ Icc a b := fun h ↦ lt_irrefl (-1 : ℝ) (hsub h).1
  have hsub_Icc : Icc a b ⊆ Icc (-1 : ℝ) 1 := hsub.trans Ioo_subset_Icc_self
  let d : ℝ → ℝ := fun m ↦ (n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n
  have hd_nn : ∀ m, 0 ≤ d m := fun m ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
      (microPartitionFn_nonneg n (m * n) n)
  have hd_int_Icc : IntegrableOn d (Icc (-1 : ℝ) 1) volume := by
    simpa [d] using integrableOn_gibbsDensity (n := n) (ρ := 1) zero_lt_one hg
  have hd_int_ab : IntegrableOn d (Icc a b) volume := hd_int_Icc.mono_set hsub_Icc
  have hraw : gibbsMixtureMeasureRaw n g (Icc a b) = ENNReal.ofReal (∫ m in Icc a b, d m) := by
    rw [gibbsMixtureMeasureRaw_def, add_apply, add_apply,
      withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hd_int_ab (Eventually.of_forall hd_nn),
      smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc, Measure.dirac_apply' _ measurableSet_Icc]
    simp [h1_not, hm1_not]
  have hint_eq : ∫ m in Icc a b, d m =
      (n : ℝ) * ∫ m in a..b, Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun m _ ↦ by dsimp [d]; ring
  have hraw_nn : 0 ≤ ∫ m in Icc a b, d m := setIntegral_nonneg measurableSet_Icc fun m _ ↦ hd_nn m
  rw [Measure.real, hcb, gibbsMixtureProb_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← gibbsPartitionFn_def, hraw,
    ENNReal.toReal_ofReal hraw_nn, hint_eq, mul_assoc]

private lemma gibbsMixtureProb_real_closedBall_eq_scaled_localWeight {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {mStar δ : ℝ} (hδ : 0 < δ)
    (hsub : Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1) {k kInf : ℕ} :
    (gibbsMixtureProb n g).real (Metric.closedBall mStar δ) =
      ((gibbsPartitionFn n g)⁻¹ * Real.exp ((n : ℝ) * tiltingFn g mStar) *
          besselPrefactor n * (n : ℝ) ^ (-((1 : ℝ) / (2 * kInf)))) *
        ((n : ℝ) ^ (-((1 : ℝ) / (2 * k) - (1 : ℝ) / (2 * kInf))) *
          localWeightN g mStar k δ n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbp_pos : 0 < besselPrefactor n := besselPrefactor_pos hn
  have hexp_ne : Real.exp ((n : ℝ) * tiltingFn g mStar) ≠ 0 := Real.exp_ne_zero _
  rw [gibbsMixtureProb_real_closedBall hg hδ hsub, localWeightN_def]
  have hpow : (n : ℝ) ^ (-((1 : ℝ) / (2 * kInf))) *
      (n : ℝ) ^ (-((1 : ℝ) / (2 * k) - (1 : ℝ) / (2 * kInf))) *
      (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    have hexp : -((1 : ℝ) / (2 * kInf)) + -((1 : ℝ) / (2 * k) - (1 : ℝ) / (2 * kInf)) +
        ((1 : ℝ) / (2 * k) + 1) = 1 := by ring
    rw [hexp, Real.rpow_one]
  set I : ℝ := ∫ m in (mStar - δ)..(mStar + δ),
    Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n
  have hfac :
      ((gibbsPartitionFn n g)⁻¹ * Real.exp ((n : ℝ) * tiltingFn g mStar) *
          besselPrefactor n * (n : ℝ) ^ (-((1 : ℝ) / (2 * kInf)))) *
        ((n : ℝ) ^ (-((1 : ℝ) / (2 * k) - (1 : ℝ) / (2 * kInf))) *
          ((n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1) * I /
            (Real.exp ((n : ℝ) * tiltingFn g mStar) * besselPrefactor n))) =
      (gibbsPartitionFn n g)⁻¹ *
        ((n : ℝ) ^ (-((1 : ℝ) / (2 * kInf))) *
          (n : ℝ) ^ (-((1 : ℝ) / (2 * k) - (1 : ℝ) / (2 * kInf))) *
          (n : ℝ) ^ ((1 : ℝ) / (2 * k) + 1)) * I := by
    field_simp [hexp_ne, hbp_pos.ne']
  rw [hfac, hpow]

private lemma tendsto_inv_nat_nnreal_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 (0 : ℝ≥0)) := by
  rw [← NNReal.tendsto_coe]
  have h : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [NNReal.coe_zero, NNReal.coe_inv, NNReal.coe_natCast] using h

private lemma eventually_inv_nat_nnreal_pos_local :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n : ℝ≥0))⁻¹ :=
  eventually_ge_atTop 1 |>.mono fun n hn ↦
    inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))

private lemma exists_good_radius {S : Finset ℝ} (hS_sub : (S : Set ℝ) ⊆ Ioo (-1 : ℝ) 1) :
    ∃ δ > 0,
      (∀ mStar ∈ S, Icc (mStar - δ) (mStar + δ) ⊆ Ioo (-1 : ℝ) 1) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → 2 * δ < dist m₁ m₂) := by
  classical
  let margins : Finset ℝ := (S.image fun m ↦ (1 + m) / 2) ∪ (S.image fun m ↦ (1 - m) / 2)
  let dists : Finset ℝ :=
    ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ dist p.1 p.2 / 3
  let radii : Finset ℝ := insert 1 (margins ∪ dists)
  let δ : ℝ := radii.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    simp only [radii, margins, dists, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product] at hr
    rcases hr with rfl | (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨p, ⟨⟨_, _⟩, hne⟩, rfl⟩
    · exact zero_lt_one
    · have := (hS_sub (Finset.mem_coe.mpr hm)).1; linarith
    · have := (hS_sub (Finset.mem_coe.mpr hm)).2; linarith
    · exact div_pos (dist_pos.mpr hne) (by norm_num)
  refine ⟨δ, hδ_pos, fun mStar hm x hx ↦ ?_, fun m₁ hm₁ m₂ hm₂ hne ↦ ?_⟩
  · have h1 : δ ≤ (1 + mStar) / 2 := Finset.min'_le radii _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))))
    have h2 : δ ≤ (1 - mStar) / 2 := Finset.min'_le radii _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))))
    have hm_ioo := hS_sub (Finset.mem_coe.mpr hm)
    exact ⟨by linarith [hx.1, hm_ioo.1], by linarith [hx.2, hm_ioo.2]⟩
  · have h3 : δ ≤ dist m₁ m₂ / 3 := Finset.min'_le radii _
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(m₁, m₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hne⟩, rfl⟩)))
    linarith [dist_pos.mpr hne]

/-- **Theorem `thm:mixture weak full`** (`main.tex:619-626`): weak convergence of the finite-volume
Gibbs mixture measures `gibbsMixtureProb n g` to `limitingMixtureProb g S` on all bounded
continuous observables `f : ℝ →ᵇ ℝ`. -/
theorem tendsto_gibbsMixtureProb_full {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg_smooth : ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 1))
    {S : Finset ℝ} (hS_ne : S.Nonempty) (hS_eq : (S : Set ℝ) = globalMaxima g)
    (hS_sub : (S : Set ℝ) ⊆ Ioo (-1 : ℝ) 1)
    (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ m, f m ∂(gibbsMixtureProb n g)) atTop
      (𝓝 (∫ m, f m ∂(limitingMixtureProb g S))) := by
  classical
  let kInf := maximalType g S
  let SInf := maximaOfMaximalType g S
  let Wtot := ∑ mStar ∈ SInf, limitingWeightIntegral g mStar kInf
  have hWtot_pos : 0 < Wtot := sum_limitingWeightIntegral_pos hS_ne hS_type
  obtain ⟨δ, hδ_pos, hδ_sub, hδ_sep⟩ := exists_good_radius hS_sub
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun mStar ↦ Metric.closedBall mStar δ) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_closedBall] at hx₁ hx₂
    linarith [hδ_sep m₁ hm₁ m₂ hm₂ hne, dist_triangle m₁ x m₂, dist_comm m₁ x]
  obtain ⟨m₀, hm₀S⟩ := hS_ne
  have hpsi_const : ∀ mStar ∈ S, tiltingFn g mStar = tiltingFn g m₀ := fun mStar hm ↦ by
    have hm1 := mem_globalMaxima_iff.mp (hS_eq ▸ Finset.mem_coe.mpr hm)
    have hm0 := mem_globalMaxima_iff.mp (hS_eq ▸ Finset.mem_coe.mpr hm₀S)
    exact le_antisymm (hm0.2 mStar hm1.1) (hm1.2 m₀ hm0.1)
  have huniq : ∀ mStar ∈ S, ∀ m ∈ Icc (mStar - δ) (mStar + δ), m ≠ mStar →
      tiltingFn g m < tiltingFn g mStar := fun mStar hm m hm_icc hne ↦ by
    have hmStar_max := mem_globalMaxima_iff.mp (hS_eq ▸ Finset.mem_coe.mpr hm)
    have hm_icc1 : m ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hδ_sub mStar hm hm_icc)
    refine lt_of_le_of_ne (hmStar_max.2 m hm_icc1) fun heq ↦ ?_
    have hm_max : m ∈ globalMaxima g :=
      mem_globalMaxima_iff.mpr ⟨hm_icc1, fun x hx ↦ (hmStar_max.2 x hx).trans_eq heq.symm⟩
    have hmS : m ∈ S := Finset.mem_coe.mp (hS_eq.symm ▸ hm_max)
    have hdist : dist m mStar ≤ δ := Metric.mem_closedBall.mp (Real.closedBall_eq_Icc.symm ▸ hm_icc)
    linarith [hδ_sep m hmS mStar hm hne]
  let a : ℝ → ℕ → ℝ := fun mStar n ↦
    (n : ℝ) ^ (-((1 : ℝ) / (2 * maxType g mStar) - (1 : ℝ) / (2 * kInf))) *
      localWeightN g mStar (maxType g mStar) δ n
  let L : ℝ → ℝ := fun mStar ↦
    if maxType g mStar = kInf then limitingWeightIntegral g mStar kInf else 0
  have ha_tendsto : ∀ mStar ∈ S, Tendsto (a mStar) atTop (𝓝 (L mStar)) := fun mStar hm ↦ by
    have hmax := isMaxOfType_maxType (hS_type mStar hm)
    have hW := tendsto_localWeightN hg_smooth hmax hδ_pos (hδ_sub mStar hm) (huniq mStar hm)
    have hk_le : maxType g mStar ≤ kInf := le_maximalType hm
    by_cases hkeq : maxType g mStar = kInf
    · have hcongr : a mStar = localWeightN g mStar kInf δ := by funext n; simp [a, hkeq]
      rw [hcongr]; simpa [L, hkeq] using hW
    · have hk_lt : maxType g mStar < kInf := lt_of_le_of_ne hk_le hkeq
      have hk_pos : 0 < (2 : ℝ) * maxType g mStar := by
        have := (isMaxOfType_iff.mp hmax).1; positivity
      have hkInf_gt : (2 : ℝ) * maxType g mStar < (2 : ℝ) * kInf := by
        exact_mod_cast (show 2 * maxType g mStar < 2 * kInf by omega)
      have hexp_pos : 0 < (1 : ℝ) / (2 * maxType g mStar) - (1 : ℝ) / (2 * kInf) :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hk_pos hkInf_gt)
      have hpow0 : Tendsto
          (fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℝ) / (2 * maxType g mStar) - (1 : ℝ) / (2 * kInf))))
          atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hexp_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [a, L, hkeq] using hpow0.mul hW
  have hsum_L : ∑ mStar ∈ S, L mStar = Wtot := by
    simpa [L, Wtot, SInf, maximaOfMaximalType_def] using
      (Finset.sum_filter (p := fun mStar ↦ maxType g mStar = kInf)
        (f := fun mStar ↦ limitingWeightIntegral g mStar kInf) (s := S)).symm
  have hden_tendsto : Tendsto (fun n ↦ ∑ mStar ∈ S, a mStar n) atTop (𝓝 Wtot) := by
    rw [← hsum_L]; exact tendsto_finset_sum_real S ha_tendsto
  have hratio : ∀ m' ∈ S,
      Tendsto (fun n ↦ (gibbsMixtureProb n g).real (Metric.closedBall m' δ) /
          (gibbsMixtureProb n g).real (unionClosedBall S δ))
        atTop (𝓝 (L m' / Wtot)) := fun m' hm' ↦ by
    have hdiv := (ha_tendsto m' hm').div hden_tendsto hWtot_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have _ : IsProbabilityMeasure (gibbsMixtureProb n g) :=
      isProbabilityMeasure_gibbsMixtureProb (by omega : 1 ≤ n) hg_cont
    have hC_pos : 0 < (gibbsPartitionFn n g)⁻¹ * Real.exp ((n : ℝ) * tiltingFn g m₀) *
        besselPrefactor n * (n : ℝ) ^ (-((1 : ℝ) / (2 * kInf))) := by
      have hZ := gibbsPartitionFn_pos (by omega : 1 ≤ n) hg_cont
      have hbp := besselPrefactor_pos hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    have hnum : (gibbsMixtureProb n g).real (Metric.closedBall m' δ) =
        ((gibbsPartitionFn n g)⁻¹ * Real.exp ((n : ℝ) * tiltingFn g m₀) *
          besselPrefactor n * (n : ℝ) ^ (-((1 : ℝ) / (2 * kInf)))) * a m' n := by
      rw [← hpsi_const m' hm']
      exact gibbsMixtureProb_real_closedBall_eq_scaled_localWeight hn hg_cont hδ_pos
        (hδ_sub m' hm')
    have hden : (gibbsMixtureProb n g).real (unionClosedBall S δ) =
        ((gibbsPartitionFn n g)⁻¹ * Real.exp ((n : ℝ) * tiltingFn g m₀) *
          besselPrefactor n * (n : ℝ) ^ (-((1 : ℝ) / (2 * kInf)))) *
          ∑ mStar ∈ S, a mStar n := by
      rw [unionClosedBall_def, measureReal_biUnion_finset hdisj
        (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet), Finset.mul_sum]
      refine Finset.sum_congr rfl fun mStar hmStar ↦ ?_
      rw [← hpsi_const mStar hmStar]
      exact gibbsMixtureProb_real_closedBall_eq_scaled_localWeight hn hg_cont hδ_pos
        (hδ_sub mStar hmStar)
    dsimp only [Pi.div_apply]
    rw [hnum, hden, mul_div_mul_left _ _ hC_pos.ne']
  have hsum_tendsto : Tendsto
      (fun n ↦ ∑ m' ∈ S,
        ((gibbsMixtureProb n g).real (Metric.closedBall m' δ) /
          (gibbsMixtureProb n g).real (unionClosedBall S δ)) * f m')
      atTop (𝓝 (∫ m, f m ∂(limitingMixtureProb g S))) := by
    have hlim_eq : ∫ m, f m ∂(limitingMixtureProb g S) = ∑ m' ∈ S, (L m' / Wtot) * f m' := by
      rw [limitingMixtureProb_def, integral_finset_sum_smul_dirac SInf _ (fun mStar hm ↦
        div_nonneg (limitingWeightIntegral_pos
          (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)).le hWtot_pos.le) f]
      have hfilt := Finset.sum_filter (s := S) (p := fun m' ↦ maxType g m' = kInf)
        (f := fun m' ↦ (limitingWeightIntegral g m' kInf / Wtot) * f m')
      rw [show SInf = S.filter (fun m' ↦ maxType g m' = kInf) from maximaOfMaximalType_def g S,
        hfilt]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      by_cases hkeq : maxType g m' = kInf <;> simp [L, hkeq]
    rw [hlim_eq]
    exact tendsto_finset_sum_real S fun m' hm' ↦ (hratio m' hm').mul_const (f m')
  have hsplit := tendsto_integral_sub_weight_split tendsto_inv_nat_nnreal_zero
    eventually_inv_nat_nnreal_pos_local (hasLDP_gibbsMixtureProbMeasure hg_cont)
    (isGoodRateFunction_gibbsRateFn hg_cont)
    (hS_eq.trans (zeroSet_gibbsRateFn_eq_globalMaxima hg_cont).symm)
    hδ_pos (fun x hx y hy hxy ↦ by linarith [hδ_sep x hx y hy hxy]) f
  have hdiff0 : Tendsto (fun n ↦ (∫ m, f m ∂(gibbsMixtureProb n g)) -
      ∑ m' ∈ S, ((gibbsMixtureProb n g).real (Metric.closedBall m' δ) /
        (gibbsMixtureProb n g).real (unionClosedBall S δ)) * f m') atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hsplit.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [coe_gibbsMixtureProbMeasure_of_pos hg_cont hn, Real.norm_eq_abs]
  simpa using hdiff0.add hsum_tendsto

/-- `ProbabilityMeasure ℝ` weak-convergence formulation of `thm:mixture weak full`
(`main.tex:619-626`). -/
theorem tendsto_gibbsMixtureProbMeasure_full {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg_smooth : ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 1))
    {S : Finset ℝ} (hS_ne : S.Nonempty) (hS_eq : (S : Set ℝ) = globalMaxima g)
    (hS_sub : (S : Set ℝ) ⊆ Ioo (-1 : ℝ) 1)
    (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) :
    Tendsto (gibbsMixtureProbMeasure g hg_cont) atTop
      (𝓝 (⟨limitingMixtureProb g S,
        isProbabilityMeasure_limitingMixtureProb hS_ne hS_type⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  refine (tendsto_gibbsMixtureProb_full hg_cont hg_smooth hS_ne hS_eq hS_sub hS_type f).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [coe_gibbsMixtureProbMeasure_of_pos hg_cont hn]

end MixtureWeakFull

/-! ### Limiting Gibbs Weights and Infinite-Volume Gibbs States -/

section LimitingGibbsState

/-- Repaired canonical limiting Gibbs weight
`C^k(m*) / |∂^{2k} ψ^g(m*)|^{1 / (2k)}` (`main.tex:642`, repaired `main.tex:650`). -/
noncomputable def limitingGibbsWeight (g : ℝ → ℝ) (k : ℕ) (mStar : ℝ) : ℝ :=
  canonicalWeightConst k mStar /
    |iteratedDeriv (2 * k) (tiltingFn g) mStar| ^ ((1 : ℝ) / (2 * k))

/-- Definitional expansion of `limitingGibbsWeight`. -/
theorem limitingGibbsWeight_def (g : ℝ → ℝ) (k : ℕ) (mStar : ℝ) :
    limitingGibbsWeight g k mStar =
      canonicalWeightConst k mStar /
        |iteratedDeriv (2 * k) (tiltingFn g) mStar| ^ ((1 : ℝ) / (2 * k)) := by rfl

/-- Agreement `limitingGibbsWeight g k mStar = limitingWeightIntegral g mStar k` at a maximum of
type `k` (`main.tex:642`). -/
theorem limitingGibbsWeight_eq_limitingWeightIntegral {g : ℝ → ℝ} {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) :
    limitingGibbsWeight g k mStar = limitingWeightIntegral g mStar k :=
  (limitingWeightIntegral_eq_div_rpow hmax).symm

/-- Strict positivity of `limitingGibbsWeight g k mStar` at a maximum of type `k`. -/
theorem limitingGibbsWeight_pos {g : ℝ → ℝ} {mStar : ℝ} {k : ℕ}
    (hmax : IsMaxOfType g mStar k) :
    0 < limitingGibbsWeight g k mStar := by
  rw [limitingGibbsWeight_eq_limitingWeightIntegral hmax]
  exact limitingWeightIntegral_pos hmax

/-- Repaired infinite-volume limiting Gibbs state (`thm:limiting state full`, repaired
`main.tex:650` with the `^(1 / (2 * k_∞))` exponent). -/
noncomputable def limitingGibbsState (g : ℝ → ℝ) (S : Finset ℝ) : Measure (ℕ → ℝ) :=
  let kInf := maximalType g S
  let SInf := maximaOfMaximalType g S
  let Wtot := ∑ mStar ∈ SInf, limitingGibbsWeight g kInf mStar
  ∑ mStar ∈ SInf,
    ENNReal.ofReal (limitingGibbsWeight g kInf mStar / Wtot) •
      grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)

/-- Definitional expansion of `limitingGibbsState`. -/
theorem limitingGibbsState_def (g : ℝ → ℝ) (S : Finset ℝ) :
    limitingGibbsState g S =
      let kInf := maximalType g S
      let SInf := maximaOfMaximalType g S
      let Wtot := ∑ mStar ∈ SInf, limitingGibbsWeight g kInf mStar
      ∑ mStar ∈ SInf,
        ENNReal.ofReal (limitingGibbsWeight g kInf mStar / Wtot) •
          grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1) := by rfl

/-- `limitingGibbsState g S` is a probability measure whenever `S` is nonempty and every point of
`S` is a maximum of finite type. -/
theorem isProbabilityMeasure_limitingGibbsState {g : ℝ → ℝ} {S : Finset ℝ}
    (hS_ne : S.Nonempty) (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) :
    IsProbabilityMeasure (limitingGibbsState g S) := by
  let kInf := maximalType g S
  let SInf := maximaOfMaximalType g S
  let Wtot := ∑ mStar ∈ SInf, limitingGibbsWeight g kInf mStar
  have hWtot_pos : 0 < Wtot := Finset.sum_pos (fun _ hm ↦ limitingGibbsWeight_pos
    (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)) (nonempty_maximaOfMaximalType hS_ne)
  have hnn : ∀ mStar ∈ SInf, 0 ≤ limitingGibbsWeight g kInf mStar / Wtot := fun mStar hm ↦
    div_nonneg (limitingGibbsWeight_pos
      (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)).le hWtot_pos.le
  refine ⟨?_⟩
  rw [limitingGibbsState_def, finset_sum_measure_apply]
  change ∑ mStar ∈ SInf,
      (ENNReal.ofReal (limitingGibbsWeight g kInf mStar / Wtot) •
        grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)) univ = 1
  have hprob : ∀ mStar ∈ SInf,
      (ENNReal.ofReal (limitingGibbsWeight g kInf mStar / Wtot) •
        grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)) univ =
        ENNReal.ofReal (limitingGibbsWeight g kInf mStar / Wtot) := fun mStar hm ↦ by
    have hm_ioo := (isMaxOfType_iff.mp (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)).2.1
    have hA : (mStar, (1 : ℝ)) ∈ domainA := mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm_ioo⟩
    have hprob_inf := isProbabilityMeasure_grandCanonicalInf (mem_domainA_betaOpt_muOpt hA)
    rw [smul_apply, hprob_inf.measure_univ, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hprob, ← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div,
    div_self hWtot_pos.ne', ENNReal.ofReal_one]

private lemma exists_measurable_eq_on_finset {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Zero β] (s : Finset α) (f : α → β) :
    ∃ g : α → β, Measurable g ∧ ∀ a ∈ s, g a = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, measurable_const, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a t hat ih =>
    obtain ⟨g, hg_m, hg_eq⟩ := ih
    refine ⟨fun x ↦ if x = a then f a else g x,
      Measurable.ite (measurableSet_singleton a) measurable_const hg_m, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · simp
    · simp [show x ≠ a from fun h ↦ hat (h ▸ hxt), hg_eq x hxt]

private lemma sum_smul_dirac_bind {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (s : Finset α) (w : α → ℝ≥0∞) (f : α → Measure β) :
    (∑ a ∈ s, w a • Measure.dirac a).bind f = ∑ a ∈ s, w a • f a := by
  obtain ⟨g, hg_m, hg_eq⟩ := exists_measurable_eq_on_finset s f
  have hae : f =ᵐ[∑ a ∈ s, w a • Measure.dirac a] g := by
    change ∀ᵐ x ∂(∑ a ∈ s, w a • Measure.dirac a), f x = g x
    rw [ae_iff, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [smul_apply, Measure.dirac_apply a]
    simp [hg_eq a ha]
  have hf_aem : AEMeasurable f (∑ a ∈ s, w a • Measure.dirac a) := hg_m.aemeasurable.congr hae.symm
  ext A hA
  rw [Measure.bind_apply hA hf_aem, finset_sum_measure_apply]
  have hlint : ∫⁻ x, f x A ∂(∑ a ∈ s, w a • Measure.dirac a) =
      ∫⁻ x, g x A ∂(∑ a ∈ s, w a • Measure.dirac a) :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hlint]
  clear hae hf_aem hlint
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hgA : Measurable (fun x : α ↦ g x A) := (Measure.measurable_coe hA).comp hg_m
    rw [Finset.sum_insert hat, Finset.sum_insert hat, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac' a hgA,
      hg_eq a (Finset.mem_insert_self a t), smul_apply, smul_eq_mul,
      ih (fun x hx ↦ hg_eq x (Finset.mem_insert_of_mem hx))]

/-- Giry-bind representation: pushing `limitingMixtureProb g S` through the grand canonical
kernel `m ↦ grandCanonicalInf (betaOpt m 1) (muOpt m 1)` equals `limitingGibbsState g S`. -/
theorem limitingMixtureProb_bind_grandCanonicalInf_eq_limitingGibbsState
    {g : ℝ → ℝ} {S : Finset ℝ} (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) :
    (limitingMixtureProb g S).bind (fun m ↦ grandCanonicalInf (betaOpt m 1) (muOpt m 1)) =
      limitingGibbsState g S := by
  rw [limitingMixtureProb_def, sum_smul_dirac_bind, limitingGibbsState_def]
  have heq : ∀ mStar ∈ maximaOfMaximalType g S,
      limitingWeightIntegral g mStar (maximalType g S) =
        limitingGibbsWeight g (maximalType g S) mStar := fun mStar hm ↦
    (limitingGibbsWeight_eq_limitingWeightIntegral
      (isMaxOfType_of_mem_maximaOfMaximalType hS_type hm)).symm
  have hsum : ∑ mStar ∈ maximaOfMaximalType g S,
        limitingWeightIntegral g mStar (maximalType g S) =
      ∑ mStar ∈ maximaOfMaximalType g S, limitingGibbsWeight g (maximalType g S) mStar :=
    Finset.sum_congr rfl heq
  refine Finset.sum_congr rfl fun mStar hm ↦ by rw [heq mStar hm, hsum]

end LimitingGibbsState

/-! ### Literal `main.tex:650` Formula and Degree-5 Polynomial Witness -/

section Counterexample650

/-- Literal `main.tex:650` weight omitting the `^(1 / (2 * k))` exponent. -/
noncomputable def literalLimitingGibbsWeight650 (g : ℝ → ℝ) (k : ℕ) (mStar : ℝ) : ℝ :=
  canonicalWeightConst k mStar / |iteratedDeriv (2 * k) (tiltingFn g) mStar|

/-- Definitional expansion of `literalLimitingGibbsWeight650`. -/
theorem literalLimitingGibbsWeight650_def (g : ℝ → ℝ) (k : ℕ) (mStar : ℝ) :
    literalLimitingGibbsWeight650 g k mStar =
      canonicalWeightConst k mStar / |iteratedDeriv (2 * k) (tiltingFn g) mStar| := by rfl

/-- Literal `main.tex:650` infinite-volume measure omitting the `^(1 / (2 * k_∞))` exponent. -/
noncomputable def literalLimitingGibbsState650 (g : ℝ → ℝ) (S : Finset ℝ) : Measure (ℕ → ℝ) :=
  let kInf := maximalType g S
  let SInf := maximaOfMaximalType g S
  let Wtot := ∑ mStar ∈ SInf, literalLimitingGibbsWeight650 g kInf mStar
  ∑ mStar ∈ SInf,
    ENNReal.ofReal (literalLimitingGibbsWeight650 g kInf mStar / Wtot) •
      grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)

/-- Definitional expansion of `literalLimitingGibbsState650`. -/
theorem literalLimitingGibbsState650_def (g : ℝ → ℝ) (S : Finset ℝ) :
    literalLimitingGibbsState650 g S =
      let kInf := maximalType g S
      let SInf := maximaOfMaximalType g S
      let Wtot := ∑ mStar ∈ SInf, literalLimitingGibbsWeight650 g kInf mStar
      ∑ mStar ∈ SInf,
        ENNReal.ofReal (literalLimitingGibbsWeight650 g kInf mStar / Wtot) •
          grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1) := by rfl

/-- Critical inverse temperature tuning the zero-field Curie–Weiss maxima to `±1 / 2`. -/
noncomputable def counterexample650Beta : ℝ :=
  1 / (Real.sqrt (3 / 4) * (1 + Real.sqrt (3 / 4)))

/-- Definitional expansion of `counterexample650Beta`. -/
theorem counterexample650Beta_def :
    counterexample650Beta = 1 / (Real.sqrt (3 / 4) * (1 + Real.sqrt (3 / 4))) := by rfl

/-- Smooth degree-5 asymmetric polynomial potential with global maxima at `±1 / 2` of equal
type `k = 1` and unequal second derivatives. -/
noncomputable def counterexample650Potential (m : ℝ) : ℝ :=
  (counterexample650Beta / 2) * m ^ 2 - (2 - m) * (m ^ 2 - 1 / 4) ^ 2

/-- Definitional expansion of `counterexample650Potential`. -/
theorem counterexample650Potential_def :
    counterexample650Potential = fun m : ℝ ↦
      (counterexample650Beta / 2) * m ^ 2 - (2 - m) * (m ^ 2 - 1 / 4) ^ 2 := by rfl

/-- Pointwise evaluation of `counterexample650Potential`. -/
@[simp]
theorem counterexample650Potential_apply (m : ℝ) :
    counterexample650Potential m =
      (counterexample650Beta / 2) * m ^ 2 - (2 - m) * (m ^ 2 - 1 / 4) ^ 2 := by rfl

/-- Finite set of global maximizers `{1 / 2, -(1 / 2)}` of `counterexample650Potential`. -/
noncomputable def counterexample650Maxima : Finset ℝ :=
  {1 / 2, -(1 / 2)}

/-- Definitional expansion of `counterexample650Maxima`. -/
theorem counterexample650Maxima_def :
    counterexample650Maxima = ({1 / 2, -(1 / 2)} : Finset ℝ) := by rfl

/-- Bounded continuous local observable `y ↦ max (-1) (min 1 (y 0))` on `({0} : Finset ℕ) → ℝ`. -/
noncomputable def counterexample650Observable : (({0} : Finset ℕ) → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ max (-1 : ℝ) (min (1 : ℝ) (y ⟨0, by simp⟩)),
      continuous_const.max (continuous_const.min (continuous_apply _))⟩
    2 fun y z ↦ by
      have hbd : ∀ t : ℝ, |max (-1 : ℝ) (min (1 : ℝ) t)| ≤ 1 := fun t ↦
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      change dist (max (-1 : ℝ) (min (1 : ℝ) (y ⟨0, by simp⟩)))
        (max (-1 : ℝ) (min (1 : ℝ) (z ⟨0, by simp⟩))) ≤ 2
      rw [Real.dist_eq]
      calc |max (-1 : ℝ) (min (1 : ℝ) (y ⟨0, by simp⟩)) -
              max (-1 : ℝ) (min (1 : ℝ) (z ⟨0, by simp⟩))|
          ≤ |max (-1 : ℝ) (min (1 : ℝ) (y ⟨0, by simp⟩))| +
              |max (-1 : ℝ) (min (1 : ℝ) (z ⟨0, by simp⟩))| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hbd _) (hbd _)
        _ = 2 := by norm_num

/-- Pointwise evaluation of `counterexample650Observable`. -/
@[simp]
theorem counterexample650Observable_apply (y : ({0} : Finset ℕ) → ℝ) :
    counterexample650Observable y = max (-1 : ℝ) (min (1 : ℝ) (y ⟨0, by simp⟩)) := by rfl

/-- Smoothness of `counterexample650Potential`. -/
theorem contDiff_counterexample650Potential : ContDiff ℝ ∞ counterexample650Potential := by
  rw [counterexample650Potential_def]
  exact (contDiff_const.mul (contDiff_id.pow 2)).sub
    ((contDiff_const.sub contDiff_id).mul (((contDiff_id.pow 2).sub contDiff_const).pow 2))

private lemma counterexample650Beta_gt_half : (1 / 2 : ℝ) < counterexample650Beta := by
  rw [counterexample650Beta_def]
  have hr_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : Real.sqrt (3 / 4) < 1 := by
    calc Real.sqrt (3 / 4) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  rw [div_lt_div_iff₀ (by norm_num) (mul_pos hr_pos (by linarith))]
  nlinarith

private lemma cwZeroField_counterexample650Beta_maxima :
    globalMaxima (cwZeroField counterexample650Beta 1) = {1 / 2, -(1 / 2)} ∧
      iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) (1 / 2) < 0 ∧
      iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) (-(1 / 2)) < 0 := by
  have hβ_gt := counterexample650Beta_gt_half
  have hgt := globalMaxima_cwZeroField_of_gt (β := counterexample650Beta) (J := 1)
    (by linarith) zero_lt_one (by linarith)
  have hr_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hinner : 4 / (counterexample650Beta * 1) + 1 = (2 * Real.sqrt (3 / 4) + 1) ^ 2 := by
    rw [mul_one, counterexample650Beta_def, one_div, div_inv_eq_mul]
    nlinarith [hr_sq]
  have hmPlus :
      Real.sqrt (1 - ((Real.sqrt (4 / (counterexample650Beta * 1) + 1) - 1) / 2) ^ 2) = 1 / 2 := by
    rw [hinner, Real.sqrt_sq (by linarith),
      show (2 * Real.sqrt (3 / 4) + 1 - 1) / 2 = Real.sqrt (3 / 4) by ring, hr_sq,
      show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at hgt
  rw [hmPlus] at hgt
  exact ⟨hgt.2.1, hgt.2.2.1, hgt.2.2.2⟩

private lemma tiltingFn_counterexample650Potential_eq (m : ℝ) :
    tiltingFn counterexample650Potential m =
      tiltingFn (cwZeroField counterexample650Beta 1) m - (2 - m) * (m ^ 2 - 1 / 4) ^ 2 := by
  rw [tiltingFn_def, tiltingFn_def, counterexample650Potential_apply, cwZeroField_apply, mul_one]
  ring

/-- Exact global maximizers `{1 / 2, -(1 / 2)}` of `counterexample650Potential`. -/
theorem globalMaxima_counterexample650Potential :
    (counterexample650Maxima : Set ℝ) = globalMaxima counterexample650Potential := by
  have hcw := cwZeroField_counterexample650Beta_maxima.1
  have h12_cw := mem_globalMaxima_iff.mp (by rw [hcw]; simp :
    (1 / 2 : ℝ) ∈ globalMaxima (cwZeroField counterexample650Beta 1))
  have hm12_cw := mem_globalMaxima_iff.mp (by rw [hcw]; simp :
    (-(1 / 2) : ℝ) ∈ globalMaxima (cwZeroField counterexample650Beta 1))
  have hpen_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (2 - x) * (x ^ 2 - 1 / 4) ^ 2 := fun x hx ↦
    mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
  ext m
  rw [counterexample650Maxima_def, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff, mem_globalMaxima_iff]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, fun x hx ↦ ?_⟩
      rw [tiltingFn_counterexample650Potential_eq, tiltingFn_counterexample650Potential_eq]
      have h0 : ((2 : ℝ) - 1 / 2) * ((1 / 2 : ℝ) ^ 2 - 1 / 4) ^ 2 = 0 := by norm_num
      linarith [h12_cw.2 x hx, hpen_nn x hx, h0]
    · refine ⟨by norm_num, fun x hx ↦ ?_⟩
      rw [tiltingFn_counterexample650Potential_eq, tiltingFn_counterexample650Potential_eq]
      have h0 : ((2 : ℝ) - -(1 / 2)) * ((-(1 / 2) : ℝ) ^ 2 - 1 / 4) ^ 2 = 0 := by norm_num
      linarith [hm12_cw.2 x hx, hpen_nn x hx, h0]
  · rintro ⟨hm_icc, hmax⟩
    have hge := hmax (1 / 2) (by norm_num)
    rw [tiltingFn_counterexample650Potential_eq, tiltingFn_counterexample650Potential_eq] at hge
    have h0 : ((2 : ℝ) - 1 / 2) * ((1 / 2 : ℝ) ^ 2 - 1 / 4) ^ 2 = 0 := by norm_num
    have hpen_eq : (2 - m) * (m ^ 2 - 1 / 4) ^ 2 = 0 :=
      le_antisymm (by linarith [h12_cw.2 m hm_icc, h0]) (hpen_nn m hm_icc)
    have hsq0 : m ^ 2 - 1 / 4 = 0 := by
      rcases mul_eq_zero.mp hpen_eq with h1 | h2
      · linarith [hm_icc.2]
      · exact sq_eq_zero_iff.mp h2
    rcases mul_eq_zero.mp (show (m - 1 / 2) * (m + 1 / 2) = 0 by linarith) with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

private lemma contDiffOn_tiltingFn_cwZeroField (β J : ℝ) :
    ContDiffOn ℝ ∞ (tiltingFn (cwZeroField β J)) (Ioo (-1 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ ∞ (cwZeroField β J) (Ioo (-1 : ℝ) 1) :=
    (contDiff_cwZeroField β J).contDiffOn
  have hl1 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (1 + x) / 2) (Ioo (-1 : ℝ) 1) :=
    (contDiffOn_const.add contDiffOn_id).div_const 2
  have hl2 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (1 - x) / 2) (Ioo (-1 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).div_const 2
  have hs1 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt ((1 + x) / 2)) (Ioo (-1 : ℝ) 1) :=
    hl1.sqrt fun _ hx ↦ by linarith [hx.1]
  have hs2 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt ((1 - x) / 2)) (Ioo (-1 : ℝ) 1) :=
    hl2.sqrt fun _ hx ↦ by linarith [hx.2]
  rw [show tiltingFn (cwZeroField β J) = fun x ↦ cwZeroField β J x + 1 +
      Real.log ((Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2)) ^ 2) from
    funext (tiltingFn_def _)]
  exact (h1.add contDiffOn_const).add
    (((hs1.add hs2).pow 2).log fun _ hx ↦ pow_ne_zero 2
      (add_pos (Real.sqrt_pos.mpr (by linarith [hx.1]))
        (Real.sqrt_pos.mpr (by linarith [hx.2]))).ne')

private lemma hasDerivAt_penalty (m : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -((2 - x) * (x ^ 2 - 1 / 4) ^ 2))
      (5 * m ^ 4 - 8 * m ^ 3 - (3 / 2) * m ^ 2 + 2 * m + 1 / 16) m := by
  have heq : (fun x : ℝ ↦ -((2 - x) * (x ^ 2 - 1 / 4) ^ 2)) =
      fun x : ℝ ↦ x ^ 5 - 2 * x ^ 4 - (1 / 2) * x ^ 3 + x ^ 2 + (1 / 16) * x - 1 / 8 := by
    funext x; ring
  rw [heq]
  have hd := (((((hasDerivAt_pow 5 m).fun_sub ((hasDerivAt_pow 4 m).const_mul 2)).fun_sub
    ((hasDerivAt_pow 3 m).const_mul (1 / 2))).fun_add (hasDerivAt_pow 2 m)).fun_add
    ((hasDerivAt_id m).const_mul (1 / 16))).sub_const (1 / 8)
  exact hd.congr_deriv (by norm_num; ring)

private lemma hasDerivAt_deriv_penalty (m : ℝ) :
    HasDerivAt (deriv (fun x : ℝ ↦ -((2 - x) * (x ^ 2 - 1 / 4) ^ 2)))
      (20 * m ^ 3 - 24 * m ^ 2 - 3 * m + 2) m := by
  have hdeq : deriv (fun x : ℝ ↦ -((2 - x) * (x ^ 2 - 1 / 4) ^ 2)) =
      fun x : ℝ ↦ 5 * x ^ 4 - 8 * x ^ 3 - (3 / 2) * x ^ 2 + 2 * x + 1 / 16 :=
    funext fun x ↦ (hasDerivAt_penalty x).deriv
  rw [hdeq]
  have hd := (((((hasDerivAt_pow 4 m).const_mul 5).fun_sub
    ((hasDerivAt_pow 3 m).const_mul 8)).fun_sub
    ((hasDerivAt_pow 2 m).const_mul (3 / 2))).fun_add
    ((hasDerivAt_id m).const_mul 2)).add_const (1 / 16)
  exact hd.congr_deriv (by norm_num; ring)

private lemma deriv_tiltingFn_counterexample650Potential_pm (m : ℝ)
    (hm : m = 1 / 2 ∨ m = -(1 / 2)) :
    deriv (tiltingFn counterexample650Potential) m = 0 := by
  have hm_ioo : m ∈ Ioo (-1 : ℝ) 1 := by rcases hm with rfl | rfl <;> norm_num
  have hcw_d : HasDerivAt (tiltingFn (cwZeroField counterexample650Beta 1))
      (deriv (tiltingFn (cwZeroField counterexample650Beta 1)) m) m :=
    (((contDiffOn_tiltingFn_cwZeroField counterexample650Beta 1).differentiableOn
      (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm_ioo)).hasDerivAt
  have hfun : tiltingFn counterexample650Potential =
      fun x ↦ tiltingFn (cwZeroField counterexample650Beta 1) x +
        (-((2 - x) * (x ^ 2 - 1 / 4) ^ 2)) := by
    funext x; rw [tiltingFn_counterexample650Potential_eq]; ring
  rw [hfun, (hcw_d.fun_add (hasDerivAt_penalty m)).deriv,
    deriv_tiltingFn_cwZeroField counterexample650Beta 1 hm_ioo, counterexample650Beta_def]
  rcases hm with rfl | rfl <;> norm_num

private lemma iteratedDeriv_two_counterexample650Potential {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (tiltingFn counterexample650Potential) m =
      iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) m +
        (20 * m ^ 3 - 24 * m ^ 2 - 3 * m + 2) := by
  have hcw_cd := contDiffOn_tiltingFn_cwZeroField counterexample650Beta 1
  have hfun : tiltingFn counterexample650Potential =
      fun x ↦ tiltingFn (cwZeroField counterexample650Beta 1) x +
        (-((2 - x) * (x ^ 2 - 1 / 4) ^ 2)) := by
    funext x; rw [tiltingFn_counterexample650Potential_eq]; ring
  have hder_ev : deriv (tiltingFn counterexample650Potential) =ᶠ[𝓝 m]
      fun x ↦ deriv (tiltingFn (cwZeroField counterexample650Beta 1)) x +
        deriv (fun y : ℝ ↦ -((2 - y) * (y ^ 2 - 1 / 4) ^ 2)) x := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
    have hdx := ((hcw_cd.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    rw [hfun, (hdx.fun_add (hasDerivAt_penalty x)).deriv, (hasDerivAt_penalty x).deriv]
  have hcw_d2 : HasDerivAt (deriv (tiltingFn (cwZeroField counterexample650Beta 1)))
      (iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) m) m := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcd1 : ContDiffOn ℝ ∞ (deriv (tiltingFn (cwZeroField counterexample650Beta 1)))
        (Ioo (-1 : ℝ) 1) :=
      hcw_cd.deriv_of_isOpen isOpen_Ioo (by simp)
    exact ((hcd1.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hder_ev.deriv_eq,
    (hcw_d2.fun_add (hasDerivAt_deriv_penalty m)).deriv]

/-- Both maximizers `±1 / 2` of `counterexample650Potential` have type `k = 1`. -/
theorem isMaxOfType_counterexample650Potential :
    ∀ m ∈ counterexample650Maxima, IsMaxOfType counterexample650Potential m 1 := by
  intro m hm
  rw [counterexample650Maxima_def, Finset.mem_insert, Finset.mem_singleton] at hm
  have hm_ioo : m ∈ Ioo (-1 : ℝ) 1 := by rcases hm with rfl | rfl <;> norm_num
  have hD_neg : iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) m < 0 := by
    rcases hm with rfl | rfl
    · exact cwZeroField_counterexample650Beta_maxima.2.1
    · exact cwZeroField_counterexample650Beta_maxima.2.2
  have hd2_neg : iteratedDeriv 2 (tiltingFn counterexample650Potential) m < 0 := by
    rw [iteratedDeriv_two_counterexample650Potential hm_ioo]
    rcases hm with rfl | rfl <;> norm_num <;> linarith
  refine isMaxOfType_iff.mpr ⟨le_rfl, hm_ioo, by simpa using hd2_neg, fun j hj1 hj2 ↦ ?_⟩
  have hj : j = 1 := by omega
  subst hj; rw [iteratedDeriv_one]
  exact deriv_tiltingFn_counterexample650Potential_pm m hm

private lemma canonicalWeightConst_neg (k : ℕ) (m : ℝ) :
    canonicalWeightConst k (-m) = canonicalWeightConst k m := by
  rw [canonicalWeightConst_def, canonicalWeightConst_def]
  have h1 : (1 + -m) / 2 = (1 - m) / 2 := by ring
  have h2 : (1 - -m) / 2 = (1 + m) / 2 := by ring
  have hpsi : tiltingFn (fun _ ↦ 0) (-m) = tiltingFn (fun _ ↦ 0) m := by
    rw [tiltingFn_def, tiltingFn_def, h1, h2, add_comm (Real.sqrt ((1 - m) / 2))]
  have h22 : tiltingPartial22 (-m) = tiltingPartial33 m := by
    rw [tiltingPartial22_def, tiltingPartial33_def, h1, h2, add_comm (Real.sqrt ((1 - m) / 2))]
  have h33 : tiltingPartial33 (-m) = tiltingPartial22 m := by
    rw [tiltingPartial33_def, tiltingPartial22_def, h1, h2, add_comm (Real.sqrt ((1 - m) / 2))]
  rw [hpsi, neg_sq, h22, h33]; ring

private lemma clampUnit_neg (φ : ℝ) :
    max (-1 : ℝ) (min (1 : ℝ) (-φ)) = -max (-1 : ℝ) (min (1 : ℝ) φ) := by
  rcases le_total φ 1 with h1 | h1 <;> rcases le_total (-1) φ with h2 | h2 <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

private lemma integral_clamp_grandCanonicalSingle_eq {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    ∫ φ : ℝ, max (-1 : ℝ) (min (1 : ℝ) φ) ∂(grandCanonicalSingle β μ) =
      (grandCanonicalZ β μ)⁻¹ *
        ∫ φ : ℝ, Real.exp (-β * φ - μ * |φ|) * max (-1 : ℝ) (min (1 : ℝ) φ) := by
  have hZpos := grandCanonicalZ_pos h
  rw [grandCanonicalSingle_apply,
    integral_withDensity_eq_integral_toReal_smul (measurable_grandCanonicalDensity β μ)
      (ae_of_all _ fun φ ↦ by
        rw [grandCanonicalDensity_of_mem h]; exact ENNReal.ofReal_lt_top)]
  simp_rw [grandCanonicalDensity_of_mem h, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le)]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun φ ↦ by ring)

private lemma integral_observable_grandCanonicalInf {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    ∫ x, counterexample650Observable (projNat {0} x)
        ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1)) =
      ∫ φ : ℝ, max (-1 : ℝ) (min (1 : ℝ) φ)
        ∂(grandCanonicalSingle (betaOpt m 1) (muOpt m 1)) := by
  have hbm := mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩)
  have _ : IsProbabilityMeasure (grandCanonicalSingle (betaOpt m 1) (muOpt m 1)) :=
    isProbabilityMeasure_grandCanonicalSingle hbm
  have hcont : Continuous (fun φ : ℝ ↦ max (-1 : ℝ) (min (1 : ℝ) φ)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmap := Measure.infinitePi_map_eval
    (fun _ : ℕ ↦ grandCanonicalSingle (betaOpt m 1) (muOpt m 1)) (0 : ℕ)
  rw [grandCanonicalInf_apply]
  conv_rhs => rw [← hmap]
  rw [integral_map (measurable_pi_apply 0).aemeasurable hcont.aestronglyMeasurable]
  simp [counterexample650Observable_apply, projNat_apply]

private lemma integral_clamp_grandCanonicalSingle_neg {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    ∫ φ : ℝ, max (-1 : ℝ) (min (1 : ℝ) φ)
        ∂(grandCanonicalSingle (betaOpt (-m) 1) (muOpt (-m) 1)) =
      -(∫ φ : ℝ, max (-1 : ℝ) (min (1 : ℝ) φ)
        ∂(grandCanonicalSingle (betaOpt m 1) (muOpt m 1))) := by
  have hm' : -m ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hbm := mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩)
  have hbm' := mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm'⟩)
  have hbeta : betaOpt (-m) 1 = -betaOpt m 1 := by
    rw [betaOpt_apply, betaOpt_apply, neg_sq, neg_div]
  have hmu : muOpt (-m) 1 = muOpt m 1 := by rw [muOpt_apply, muOpt_apply, neg_sq]
  have hZ : grandCanonicalZ (betaOpt (-m) 1) (muOpt (-m) 1) =
      grandCanonicalZ (betaOpt m 1) (muOpt m 1) := by
    rw [hbeta, hmu, grandCanonicalZ_apply, grandCanonicalZ_apply, sub_neg_eq_add,
      ← sub_eq_add_neg, add_comm]
  rw [integral_clamp_grandCanonicalSingle_eq hbm', integral_clamp_grandCanonicalSingle_eq hbm,
    hZ, hbeta, hmu, ← mul_neg]
  congr 1
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [← hmp.integral_comp measurableEmbedding_neg (fun φ : ℝ ↦
      Real.exp (-(-betaOpt m 1) * φ - muOpt m 1 * |φ|) * max (-1 : ℝ) (min (1 : ℝ) φ)),
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  dsimp only
  rw [abs_neg, clampUnit_neg,
    show -(-betaOpt m 1) * -φ - muOpt m 1 * |φ| = -betaOpt m 1 * φ - muOpt m 1 * |φ| by ring]
  ring

private lemma integral_clamp_grandCanonicalSingle_half_pos :
    0 < ∫ φ : ℝ, max (-1 : ℝ) (min (1 : ℝ) φ)
      ∂(grandCanonicalSingle (betaOpt (1 / 2) 1) (muOpt (1 / 2) 1)) := by
  set β : ℝ := betaOpt (1 / 2) 1
  set μ : ℝ := muOpt (1 / 2) 1
  have hbm : (β, μ) ∈ domainA :=
    mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, by norm_num⟩)
  have hZpos : 0 < grandCanonicalZ β μ := grandCanonicalZ_pos hbm
  have hβ_neg : β < 0 := by
    dsimp [β]; rw [betaOpt_apply]
    have hr : 0 < Real.sqrt ((1 : ℝ) ^ 2 - (1 / 2) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hr (by linarith))
  rw [integral_clamp_grandCanonicalSingle_eq hbm]
  refine mul_pos (inv_pos.mpr hZpos) ?_
  let f : ℝ → ℝ := fun φ ↦ Real.exp (-β * φ - μ * |φ|) * max (-1 : ℝ) (min (1 : ℝ) φ)
  have hf_int : Integrable f volume := by
    refine (integrable_exp_neg_abs hbm).mono'
      (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
        (continuous_const.mul continuous_abs))).mul
        (continuous_const.max (continuous_const.min continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcl : |max (-1 : ℝ) (min (1 : ℝ) φ)| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact (mul_le_mul_of_nonneg_left hcl (Real.exp_pos _).le).trans_eq (mul_one _)
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hf_int.integrableOn
    hf_int.integrableOn]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (fun φ : ℝ ↦ -φ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext φ; simp
  have hleft : ∫ φ in Iic (0 : ℝ), f φ =
      ∫ φ in Ioi (0 : ℝ), -(Real.exp (β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ)) := by
    rw [← hmp.setIntegral_preimage_emb measurableEmbedding_neg f (Iic 0), hpre,
      integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ hφ ↦ ?_
    dsimp [f]
    rw [abs_neg, abs_of_pos (mem_Ioi.mp hφ), clampUnit_neg,
      show -β * -φ - μ * φ = β * φ - μ * φ by ring]
    ring
  have hright : ∫ φ in Ioi (0 : ℝ), f φ =
      ∫ φ in Ioi (0 : ℝ), Real.exp (-β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ) :=
    setIntegral_congr_fun measurableSet_Ioi fun φ hφ ↦ by
      dsimp [f]; rw [abs_of_pos (mem_Ioi.mp hφ)]
  have hint_r : IntegrableOn
      (fun φ : ℝ ↦ Real.exp (-β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ)) (Ioi 0) :=
    hf_int.integrableOn.congr_fun (fun φ hφ ↦ by dsimp [f]; rw [abs_of_pos (mem_Ioi.mp hφ)])
      measurableSet_Ioi
  have hint_l : IntegrableOn
      (fun φ : ℝ ↦ -(Real.exp (β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ))) (Ioi 0) := by
    have hcomp : IntegrableOn (f ∘ fun φ : ℝ ↦ -φ) (Ici 0) := by
      rw [← hpre]; exact (hmp.integrableOn_comp_preimage measurableEmbedding_neg).mpr
        hf_int.integrableOn
    rw [integrableOn_Ici_iff_integrableOn_Ioi] at hcomp
    refine hcomp.congr_fun (fun φ hφ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, f, abs_neg, abs_of_pos (mem_Ioi.mp hφ), clampUnit_neg]
    rw [show -β * -φ - μ * φ = β * φ - μ * φ by ring]; ring
  rw [hleft, hright, ← integral_add hint_l hint_r]
  have hpos_on : ∀ φ ∈ Ioi (0 : ℝ),
      0 < -(Real.exp (β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ)) +
        Real.exp (-β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ) := fun φ hφ ↦ by
    have hφ_pos : 0 < φ := mem_Ioi.mp hφ
    have hcl_pos : 0 < max (-1 : ℝ) (min (1 : ℝ) φ) :=
      lt_of_lt_of_le (lt_min zero_lt_one hφ_pos) (le_max_right _ _)
    have hexp_lt : Real.exp (β * φ - μ * φ) < Real.exp (-β * φ - μ * φ) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hsupp : Function.support
      (fun φ : ℝ ↦ -(Real.exp (β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ)) +
        Real.exp (-β * φ - μ * φ) * max (-1 : ℝ) (min (1 : ℝ) φ)) ∩ Ioi 0 = Ioi 0 := by
    ext φ; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro hφ; exact (hpos_on φ hφ).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun φ hφ ↦ (hpos_on φ hφ).le))
    (hint_l.add hint_r), hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Separation of the repaired limiting Gibbs state and the literal `main.tex:650` measure by the
bounded continuous local observable `counterexample650Observable`. -/
theorem integral_counterexample650Observable_ne :
    ∫ x, counterexample650Observable (projNat {0} x)
        ∂(limitingGibbsState counterexample650Potential counterexample650Maxima) ≠
      ∫ x, counterexample650Observable (projNat {0} x)
        ∂(literalLimitingGibbsState650 counterexample650Potential counterexample650Maxima) := by
  let g := counterexample650Potential
  let S := counterexample650Maxima
  have hS_pair : S = {1 / 2, -(1 / 2)} := counterexample650Maxima_def
  have hne_pm : (1 / 2 : ℝ) ≠ -(1 / 2) := by norm_num
  have hmax12 : IsMaxOfType g (1 / 2) 1 :=
    isMaxOfType_counterexample650Potential (1 / 2) (by simp [counterexample650Maxima_def])
  have hmaxm12 : IsMaxOfType g (-(1 / 2)) 1 :=
    isMaxOfType_counterexample650Potential (-(1 / 2)) (by simp [counterexample650Maxima_def])
  have hk12 : maxType g (1 / 2) = 1 := maxType_eq_of_isMaxOfType hmax12
  have hkm12 : maxType g (-(1 / 2)) = 1 := maxType_eq_of_isMaxOfType hmaxm12
  have hkInf : maximalType g S = 1 := by
    rw [maximalType_def, hS_pair, Finset.sup_insert, Finset.sup_singleton, hk12, hkm12, max_self]
  have hSInf : maximaOfMaximalType g S = S := by
    ext m
    rw [mem_maximaOfMaximalType_iff, hkInf, and_iff_left_iff_imp]
    intro hm
    rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  set D : ℝ := iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) (1 / 2)
  have hD_neg : D < 0 := cwZeroField_counterexample650Beta_maxima.2.1
  have hD_symm :
      iteratedDeriv 2 (tiltingFn (cwZeroField counterexample650Beta 1)) (-(1 / 2)) = D := by
    dsimp [D]
    rw [iteratedDeriv_two_tiltingFn_cwZeroField counterexample650Beta 1 (by norm_num),
      iteratedDeriv_two_tiltingFn_cwZeroField counterexample650Beta 1 (by norm_num)]
    norm_num
  have hd2_12 : iteratedDeriv 2 (tiltingFn g) (1 / 2) = D - 3 := by
    rw [iteratedDeriv_two_counterexample650Potential (by norm_num)]; ring
  have hd2_m12 : iteratedDeriv 2 (tiltingFn g) (-(1 / 2)) = D - 5 := by
    rw [iteratedDeriv_two_counterexample650Potential (by norm_num), hD_symm]; ring
  set a : ℝ := |iteratedDeriv 2 (tiltingFn g) (1 / 2)|
  set b : ℝ := |iteratedDeriv 2 (tiltingFn g) (-(1 / 2))|
  have ha_eq : a = 3 - D := by dsimp [a]; rw [hd2_12, abs_of_neg (by linarith)]; ring
  have hb_eq : b = 5 - D := by dsimp [b]; rw [hd2_m12, abs_of_neg (by linarith)]; ring
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hab_lt : a < b := by linarith
  set C : ℝ := canonicalWeightConst 1 (1 / 2)
  have hC_pos : 0 < C := canonicalWeightConst_pos le_rfl (by norm_num)
  have hC_neg : canonicalWeightConst 1 (-(1 / 2)) = C := canonicalWeightConst_neg 1 (1 / 2)
  have hobs_int : ∀ m ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun x ↦ counterexample650Observable (projNat {0} x))
        (grandCanonicalInf (betaOpt m 1) (muOpt m 1)) := fun m hm ↦ by
    have _ := isProbabilityMeasure_grandCanonicalInf
      (mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩))
    exact Integrable.of_bound
      (counterexample650Observable.continuous.comp (continuous_projNat {0})).aestronglyMeasurable
      ‖counterexample650Observable‖
      (Eventually.of_forall fun x ↦ counterexample650Observable.norm_coe_le_norm _)
  set I0 : ℝ := ∫ φ : ℝ, max (-1 : ℝ) (min (1 : ℝ) φ)
    ∂(grandCanonicalSingle (betaOpt (1 / 2) 1) (muOpt (1 / 2) 1))
  have hI0_pos : 0 < I0 := integral_clamp_grandCanonicalSingle_half_pos
  have hI_12 : ∫ x, counterexample650Observable (projNat {0} x)
      ∂(grandCanonicalInf (betaOpt (1 / 2) 1) (muOpt (1 / 2) 1)) = I0 :=
    integral_observable_grandCanonicalInf (by norm_num)
  have hI_m12 : ∫ x, counterexample650Observable (projNat {0} x)
      ∂(grandCanonicalInf (betaOpt (-(1 / 2)) 1) (muOpt (-(1 / 2)) 1)) = -I0 := by
    rw [integral_observable_grandCanonicalInf (by norm_num),
      integral_clamp_grandCanonicalSingle_neg (by norm_num)]
  have heval_sum : ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
      ∫ x, counterexample650Observable (projNat {0} x)
          ∂(∑ mStar ∈ S, ENNReal.ofReal (if mStar = 1 / 2 then w₁ else w₂) •
            grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)) =
        (w₁ - w₂) * I0 := fun w₁ w₂ hw₁ hw₂ ↦ by
    rw [integral_finset_sum_measure S _ _ (fun mStar hm ↦ by
      have hm_ioo : mStar ∈ Ioo (-1 : ℝ) 1 := by
        rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> norm_num
      exact (hobs_int mStar hm_ioo).smul_measure ENNReal.ofReal_ne_top)]
    rw [hS_pair, Finset.sum_pair hne_pm, integral_smul_measure,
      integral_smul_measure, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pm.symm), ENNReal.toReal_ofReal hw₁,
      ENNReal.toReal_ofReal hw₂, smul_eq_mul, smul_eq_mul, hI_12, hI_m12]
    ring
  have hsq_a : a ^ ((1 : ℝ) / (2 * (1 : ℕ))) = Real.sqrt a := by
    rw [Nat.cast_one, mul_one, Real.sqrt_eq_rpow]
  have hsq_b : b ^ ((1 : ℝ) / (2 * (1 : ℕ))) = Real.sqrt b := by
    rw [Nat.cast_one, mul_one, Real.sqrt_eq_rpow]
  have hw_rep12 : limitingGibbsWeight g 1 (1 / 2) = C / Real.sqrt a := by
    rw [limitingGibbsWeight_def, Nat.mul_one, hsq_a]
  have hw_repm12 : limitingGibbsWeight g 1 (-(1 / 2)) = C / Real.sqrt b := by
    rw [limitingGibbsWeight_def, Nat.mul_one, hC_neg, hsq_b]
  have hw_lit12 : literalLimitingGibbsWeight650 g 1 (1 / 2) = C / a := by
    rw [literalLimitingGibbsWeight650_def, Nat.mul_one]
  have hw_litm12 : literalLimitingGibbsWeight650 g 1 (-(1 / 2)) = C / b := by
    rw [literalLimitingGibbsWeight650_def, Nat.mul_one, hC_neg]
  have hWrep_tot : ∑ mStar ∈ S, limitingGibbsWeight g 1 mStar =
      C / Real.sqrt a + C / Real.sqrt b := by
    rw [hS_pair, Finset.sum_pair hne_pm, hw_rep12, hw_repm12]
  have hWlit_tot : ∑ mStar ∈ S, literalLimitingGibbsWeight650 g 1 mStar = C / a + C / b := by
    rw [hS_pair, Finset.sum_pair hne_pm, hw_lit12, hw_litm12]
  have hsr_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsr_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hrep_meas : limitingGibbsState g S =
      ∑ mStar ∈ S, ENNReal.ofReal
        (if mStar = 1 / 2 then Real.sqrt b / (Real.sqrt a + Real.sqrt b)
         else Real.sqrt a / (Real.sqrt a + Real.sqrt b)) •
        grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1) := by
    rw [limitingGibbsState_def]; dsimp only; rw [hkInf, hSInf, hWrep_tot]
    refine Finset.sum_congr rfl fun mStar hm ↦ ?_
    rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hw_rep12]; congr 2
      field_simp [hC_pos.ne', hsr_a.ne', hsr_b.ne', (add_pos hsr_a hsr_b).ne']; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pm.symm), hw_repm12]; congr 2
      field_simp [hC_pos.ne', hsr_a.ne', hsr_b.ne', (add_pos hsr_a hsr_b).ne']; ring
  have hlit_meas : literalLimitingGibbsState650 g S =
      ∑ mStar ∈ S, ENNReal.ofReal
        (if mStar = 1 / 2 then b / (a + b) else a / (a + b)) •
        grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1) := by
    rw [literalLimitingGibbsState650_def]; dsimp only; rw [hkInf, hSInf, hWlit_tot]
    refine Finset.sum_congr rfl fun mStar hm ↦ ?_
    rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hw_lit12]; congr 2
      field_simp [hC_pos.ne', ha_pos.ne', hb_pos.ne', (add_pos ha_pos hb_pos).ne']; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pm.symm), hw_litm12]; congr 2
      field_simp [hC_pos.ne', ha_pos.ne', hb_pos.ne', (add_pos ha_pos hb_pos).ne']; ring
  rw [hrep_meas, hlit_meas, heval_sum _ _ (by positivity) (by positivity),
    heval_sum _ _ (by positivity) (by positivity)]
  intro heq
  have hcoef := mul_right_cancel₀ hI0_pos.ne' heq
  have hcross : (Real.sqrt b - Real.sqrt a) * (a + b) = (b - a) * (Real.sqrt a + Real.sqrt b) := by
    have h1 : (Real.sqrt b - Real.sqrt a) / (Real.sqrt a + Real.sqrt b) = (b - a) / (a + b) := by
      linarith [show Real.sqrt b / (Real.sqrt a + Real.sqrt b) -
          Real.sqrt a / (Real.sqrt a + Real.sqrt b) =
          (Real.sqrt b - Real.sqrt a) / (Real.sqrt a + Real.sqrt b) by ring,
        show b / (a + b) - a / (a + b) = (b - a) / (a + b) by ring]
    exact (div_eq_div_iff (add_pos hsr_a hsr_b).ne' (add_pos ha_pos hb_pos).ne').mp h1
  have hdiff_sq : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) := by
    nlinarith [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
  have hsr_lt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha_pos.le hab_lt
  have hmul_eq : a + b = (Real.sqrt a + Real.sqrt b) ^ 2 := by
    apply mul_left_cancel₀ (sub_pos.mpr hsr_lt).ne'
    calc (Real.sqrt b - Real.sqrt a) * (a + b)
        = (b - a) * (Real.sqrt a + Real.sqrt b) := hcross
      _ = (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) ^ 2 := by
          rw [hdiff_sq]; ring
  nlinarith [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le, mul_pos hsr_a hsr_b]

/-- Inequality `limitingGibbsState ≠ literalLimitingGibbsState650` on the smooth degree-5
polynomial witness `counterexample650Potential`, refuting the literal `main.tex:650` formula. -/
theorem limitingGibbsState_ne_literal650 :
    limitingGibbsState counterexample650Potential counterexample650Maxima ≠
      literalLimitingGibbsState650 counterexample650Potential counterexample650Maxima := by
  intro heq
  exact integral_counterexample650Observable_ne (by rw [heq])

end Counterexample650

end Papers.arxiv_2310_02899
