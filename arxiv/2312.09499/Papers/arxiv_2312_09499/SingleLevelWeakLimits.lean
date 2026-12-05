module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09499.Defs

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2312_09499.IntervalMaximaCoupling
import Papers.arxiv_2312_09499.PointProcessCoupling
import Papers.arxiv_2312_09499.PointProcessSumBridge
import Papers.arxiv_2312_09499.WeakCoupling
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Single-Level Exceedance Process and `k`-th Maximum Weak Limits (Theorems 2.1 and 2.3)

Weak convergence and asymptotic independence with normalized partial sums `S_n / √n` for the
single-level exceedance point process `N_n^X` (Theorem 2.1) and the `k`-th largest order statistic
`M_n^{(k)}` (Theorem 2.3) from Li and Tan (`arXiv:2312.09499`), together with a non-degenerate
uniform witness inhabiting `IsStandardIIDMaxDomain` and a witness showing why `0 < cdf G x`
cannot be dropped from Theorem 2.1.

## Main declarations

- `Papers.«arxiv-2312.09499».exists_isStandardIIDMaxDomain_uniform`: non-degenerate witness on
  `Uniform(-√3, √3)` attracted to `reversedWeibullMeasure 1`.
- `Papers.«arxiv-2312.09499».theorem_2_1_exceedance_process_indep_sum`: Theorem 2.1
  (`\label{eq2.1}`) in `ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)` when `0 < cdf G x`.
- `Papers.«arxiv-2312.09499».theorem_2_1_exceedance_process_fidi`: Theorem 2.1 finite-dimensional
  rectangle independence formula on pairwise disjoint null-frontier Borel subsets of `(0, 1]`.
- `Papers.«arxiv-2312.09499».theorem_2_3_kth_max_sum`: Theorem 2.3 (`\label{eq2.2}`) for all
  `x, y : ℝ` and `1 ≤ k`.
- `Papers.«arxiv-2312.09499».exists_exceedance_not_tendsto_when_cdf_eq_zero`: witness showing that
  when `cdf G x = 0`, `N_n^X` fails to converge to `poissonIntervalLaw (-Real.log (cdf G x))`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Theorem 2.1 (`\label{eq2.1}`, lines 133–141, proof lines 379–408):
    `theorem_2_1_exceedance_process_indep_sum`, `theorem_2_1_exceedance_process_fidi`.
  - Theorem 2.3 (`\label{eq2.2}`, lines 147–152, proof lines 410–418): `theorem_2_3_kth_max_sum`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Nat Function

namespace Papers.arxiv_2312_09499

/-! ### 1. Non-Degenerate Witness Inhabiting `IsStandardIIDMaxDomain` -/

/-- The i.i.d. product law of `Uniform(-√3, √3)` satisfies `IsStandardIIDMaxDomain` with
reversed Weibull (`α = 1`) limit `reversedWeibullMeasure 1`, `a_n = n / (2 √3)`, and `b_n = √3`. -/
theorem exists_isStandardIIDMaxDomain_uniform :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ)
      (μ G : Measure ℝ) (a b : ℕ → ℝ),
      @IsStandardIIDMaxDomain Ω mΩ P X μ G a b := by
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hab : -s < s := by linarith
  let μ : Measure ℝ := uniformMeasure (-s) s
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure hab
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let _ : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hX_meas : ∀ n : ℕ, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hX_indep : iIndepFun X P := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hX_law : ∀ n : ℕ, HasLaw (X n) μ P := fun n ↦
    { aemeasurable := (hX_meas n).aemeasurable
      map_eq := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).map_eq }
  have hnondeg : IsNonDegenerateLaw μ := by
    refine isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨0, ?_, ?_⟩
    · rw [cdf_uniformMeasure hab 0, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      exact div_pos (by linarith) (by linarith)
    · rw [cdf_uniformMeasure hab 0, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith), div_lt_one (by linarith)]
      linarith
  have hmemLp : MemLp (X 0) 2 P := by
    have hid : IdentDistrib (X 0) id P μ :=
      ⟨(hX_meas 0).aemeasurable, aemeasurable_id, by rw [(hX_law 0).map_eq, Measure.map_id]⟩
    refine hid.memLp_iff.mpr ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_)
    exact integrable_uniformMeasure
      ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hint0 : ∫ ω, X 0 ω ∂P = 0 := by
    have h1 := (hX_law 0).integral_eq
    change ∫ ω, X 0 ω ∂P = ∫ y, y ∂(uniformMeasure (-s) s) at h1
    rw [h1, integral_id_uniformMeasure hab, neg_add_cancel, zero_div]
  have hint_sq : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    have hsq_meas : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
    have hsq_law : HasLaw (fun ω ↦ X 0 ω ^ 2) (μ.map (fun z : ℝ ↦ z ^ 2)) P :=
      { aemeasurable := ((hX_meas 0).pow_const 2).aemeasurable
        map_eq := by rw [← (hX_law 0).map_eq, Measure.map_map hsq_meas (hX_meas 0)]; rfl }
    have h1 := hsq_law.integral_eq
    change ∫ ω, X 0 ω ^ 2 ∂P = ∫ y, id y ∂(μ.map (fun z : ℝ ↦ z ^ 2)) at h1
    rw [integral_map hsq_meas.aemeasurable aestronglyMeasurable_id] at h1
    have hvar := variance_id_uniformMeasure hab
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq, integral_id_uniformMeasure hab, neg_add_cancel, zero_div, sub_zero] at hvar
    have hsq_s : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hval : (s - -s) ^ 2 / 12 = 1 := by
      have : (s - -s) ^ 2 = 4 * s ^ 2 := by ring
      rw [this, hsq_s]; norm_num
    rw [hval] at hvar; exact h1.trans hvar
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / (2 * s)
  let b : ℕ → ℝ := fun _ ↦ s
  have hmax : InMaxDomainOfAttractionAlong μ (reversedWeibullMeasure 1) (fun n ↦ (a n)⁻¹) b := by
    have h_eq : (fun n : ℕ ↦ (a n)⁻¹) = fun n : ℕ ↦ (s - -s) / (n : ℝ) := by
      ext n; dsimp only [a]; rw [inv_div]; ring
    rw [h_eq]; exact inMaxDomainOfAttractionAlong_uniformMeasure hab
  refine ⟨ℕ → ℝ, inferInstance, P, X, μ, reversedWeibullMeasure 1, a, b,
    ⟨inferInstance, hX_meas, hX_indep, hX_law, hnondeg, hmemLp, hint0, hint_sq,
      Or.inr (Or.inr ⟨1, zero_lt_one, rfl⟩), hmax⟩⟩

/-! ### 2. Single-Level Exceedance Process and `k`-th Maximum Weak Limits -/

private lemma exceedanceProcess_count_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ)
    (x : ℝ) (ω : Ω) {u v : ℝ} (_ : 0 ≤ u) (_ : u < v) (_ : v ≤ 1)
    [DecidablePred fun i : ℕ ↦
      (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v ∧ threshold a b n x < X i ω] :
    (exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc u v) =
      (((Finset.range n).filter (fun i : ℕ ↦
        (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v ∧ threshold a b n x < X i ω)).card : ℝ≥0∞) := by
  classical
  have h_eq : Finset.filter (fun i : ℕ ↦ threshold a b n x < X i ω ∧
      (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v) (Finset.range n) =
      Finset.filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v ∧
        threshold a b n x < X i ω) (Finset.range n) := by
    ext i; simp only [Finset.mem_filter]; tauto
  rw [coe_exceedanceProcess, exceedanceMeasure_apply, ← h_eq]

private lemma exceedanceProcess_supp {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ)
    (x : ℝ) (ω : Ω) :
    ((exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
  classical
  have hsum_apply : ∀ (s : Finset ℕ) (ν : ℕ → Measure ℝ) (B : Set ℝ),
      (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := fun s ν B ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  rw [coe_exceedanceProcess, exceedanceMeasure_def, hsum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
  have hmem : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hi))⟩
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]

private lemma integrable_finset_sum_sw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      ∫ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    obtain ⟨h2, h2_eq⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨h1.add h2, (integral_add h1 h2).trans (congrArg₂ (· + ·) rfl h2_eq)⟩

private lemma exceedanceProcess_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i : ℕ, Measurable (X i))
    (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) {u v : ℝ} :
    Integrable (fun ω ↦ ((exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc u v)).toReal) P := by
  classical
  have h_eq : ∀ ω : Ω, ((exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc u v)).toReal =
      ∑ i ∈ Finset.range n,
        {ω' : Ω | threshold a b n x < X i ω' ∧
          (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v}.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [coe_exceedanceProcess, exceedanceMeasure_apply, ENNReal.toReal_natCast,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : threshold a b n x < X i ω <;>
      by_cases h2 : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v <;>
      simp [h1, h2]
  simp_rw [h_eq]
  refine (integrable_finset_sum_sw (Finset.range n) _ fun i _ ↦ ?_).1
  by_cases hmem : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v
  · exact ((integrable_const (1 : ℝ)).indicator
      ((hX i) (measurableSet_Ioi : MeasurableSet (Set.Ioi (threshold a b n x))))).congr
      (ae_of_all _ fun ω ↦ by by_cases hXω : threshold a b n x < X i ω <;> simp [hXω, hmem])
  · exact (integrable_zero _ _ _).congr
      (ae_of_all _ fun ω ↦ by simp [hmem])

/-- Theorem 2.1 (`\label{eq2.1}`, lines 133–141, proof lines 379–408 of `arXiv:2312.09499`):
under `IsStandardIIDMaxDomain P X μ G a b` and `0 < cdf G x`, the pair
`(N_n^X, S_n / √n)` converges weakly in `ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)` to the
product of `poissonIntervalLaw (-Real.log (cdf G x))` and `gaussianReal 0 1`. -/
theorem theorem_2_1_exceedance_process_indep_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {x : ℝ} (hx : 0 < cdf G x) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩
        (fun ω ↦ (exceedanceProcess X a b n x ω, partialSum X n ω / Real.sqrt (n : ℝ))))
      atTop
      (𝓝 ((poissonIntervalLaw (-Real.log (cdf G x))).prod
        (gaussianReal 0 1).toProbabilityMeasure)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  let lam : ℝ := -Real.log (cdf G x)
  have hlam : 0 ≤ lam := neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg G x) (cdf_le_one G x))
  let ξ : ℕ → Ω → LocallyFiniteMeasure ℝ := fun n ↦ exceedanceProcess X a b n x
  let U : ℕ → Ω → ℝ := fun n ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)
  have hξ_meas : ∀ n : ℕ, Measurable (ξ n) := fun n ↦
    measurable_exceedanceProcess h.measurable a b n x
  have hU_meas : ∀ n : ℕ, Measurable (U n) := fun n ↦
    (Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _
  have h_supp : ∀ (n : ℕ) (ω : Ω), ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 :=
    fun n ω ↦ exceedanceProcess_supp X a b n x ω
  have h_nat : ∀ (n : ℕ) (ω : Ω) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      ∃ m : ℕ, (ξ n ω : Measure ℝ) (Set.Ioc u v) = (m : ℝ≥0∞) :=
    fun n ω _ _ hu huv hv ↦ ⟨_, exceedanceProcess_count_eq X a b n x ω hu huv hv⟩
  have h_int : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Integrable (fun ω ↦ ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal) P :=
    fun n _ _ _ _ _ ↦ exceedanceProcess_integrable h.measurable a b n x
  have h_exp : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal ∂P)
        atTop (𝓝 ((v - u) * lam)) := fun {u v} hu huv hv ↦ by
    have h_eq : ∀ n : ℕ, (∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal ∂P) =
        (((Finset.range n).filter (fun i : ℕ ↦
          (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v)).card : ℝ) *
          (1 - cdf μ (threshold a b n x)) := fun n ↦ by
      let I_uv := (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v)
      have h_sum_ind : ∀ ω : Ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal =
          ∑ i ∈ I_uv, {ω' : Ω | threshold a b n x < X i ω'}.indicator (fun _ ↦ (1 : ℝ)) ω :=
        fun ω ↦ by
          have hf_eq' : Finset.filter (fun i' : ℕ ↦ threshold a b n x < X i' ω ∧
              (((i' : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v) (Finset.range n) =
              I_uv.filter (fun i' : ℕ ↦ threshold a b n x < X i' ω) := by
            ext i'; simp only [I_uv, Finset.mem_filter]; tauto
          rw [coe_exceedanceProcess, exceedanceMeasure_apply, hf_eq', ENNReal.toReal_natCast,
            Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : threshold a b n x < X j ω <;> simp [hj]
      simp_rw [h_sum_ind]
      have hint_ind : ∀ i ∈ I_uv,
          Integrable (fun ω ↦ {ω' : Ω | threshold a b n x < X i ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
            P := fun i _ ↦ (integrable_const (1 : ℝ)).indicator
        ((h.measurable i) (measurableSet_Ioi : MeasurableSet (Set.Ioi (threshold a b n x))))
      rw [(integrable_finset_sum_sw I_uv _ hint_ind).2]
      have hterm : ∀ i ∈ I_uv,
          (∫ ω, {ω' : Ω | threshold a b n x < X i ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
            1 - cdf μ (threshold a b n x) := fun i _ ↦ by
        rw [show {ω' : Ω | threshold a b n x < X i ω'} =
            X i ⁻¹' Set.Ioi (threshold a b n x) from rfl,
          integral_indicator_const (1 : ℝ)
            ((h.measurable i) (measurableSet_Ioi : MeasurableSet (Set.Ioi (threshold a b n x)))),
          smul_eq_mul, mul_one,
          show X i ⁻¹' Set.Ioi (threshold a b n x) =
            (X i ⁻¹' Set.Iic (threshold a b n x))ᶜ by ext ω; simp [not_le],
          probReal_compl_eq_one_sub ((h.measurable i) measurableSet_Iic),
          Measure.real_def, ← Measure.map_apply (h.measurable i) measurableSet_Iic,
          (h.hasLaw i).map_eq, ← Measure.real_def, ← cdf_eq_real]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hlim := ((tendsto_card_filter_Ioc_div_nat hu huv.le hv).mul
      (tendsto_mul_one_sub_cdf_threshold h.maxDomain hx))
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    dsimp only
    rw [h_eq n]; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have h_exp_sum : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 → ∀ y : ℝ,
      Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P)
        atTop (𝓝 ((v - u) * lam * cdf (gaussianReal 0 1) y)) := fun {u v} hu huv hv y ↦ by
    let I_uv := fun n : ℕ ↦
      (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v)
    have h_diff_eq : ∀ n : ℕ,
        (∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal *
          ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P) =
        ((I_uv n).card : ℝ) * (1 - cdf μ (threshold a b n x)) *
          P.real {ω | U n ω ≤ y} +
        ∑ i ∈ I_uv n,
          ((1 - cdf μ (threshold a b n x)) * P.real {ω | y < U n ω} -
            P.real {ω | threshold a b n x < X i ω ∧ y < U n ω}) := fun n ↦ by
      have hU_split : ∀ i : ℕ, P.real {ω | threshold a b n x < X i ω} =
          P.real {ω | threshold a b n x < X i ω ∧ U n ω ≤ y} +
          P.real {ω | threshold a b n x < X i ω ∧ y < U n ω} := fun i ↦ by
        have hdisj : Disjoint {ω | threshold a b n x < X i ω ∧ U n ω ≤ y}
            {ω | threshold a b n x < X i ω ∧ y < U n ω} :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
        have hU_meas2 : MeasurableSet {ω | threshold a b n x < X i ω ∧ y < U n ω} :=
          ((h.measurable i) measurableSet_Ioi).inter ((hU_meas n) measurableSet_Ioi)
        rw [← measureReal_union hdisj hU_meas2 (measure_ne_top P _) (measure_ne_top P _)]
        congr 1; ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun hX ↦ (le_or_gt (U n ω) y).elim (fun h1 ↦ Or.inl ⟨hX, h1⟩)
          (fun h2 ↦ Or.inr ⟨hX, h2⟩), fun h1 ↦ h1.elim And.left And.left⟩
      have h_compl_U : P.real {ω | U n ω ≤ y} + P.real {ω | y < U n ω} = 1 := by
        have h1 : {ω | y < U n ω} = (U n ⁻¹' Set.Iic y)ᶜ := by ext ω; simp [not_le]
        have h2 : {ω | U n ω ≤ y} = U n ⁻¹' Set.Iic y := rfl
        rw [h1, h2, probReal_compl_eq_one_sub ((hU_meas n) measurableSet_Iic)]; ring
      have h_term : ∀ ω : Ω,
          ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal *
            ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) =
          ∑ i ∈ I_uv n, {ω' : Ω | threshold a b n x < X i ω' ∧ U n ω' ≤ y}.indicator
            (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
        have hf_eq' : Finset.filter (fun i' : ℕ ↦ threshold a b n x < X i' ω ∧
            (((i' : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc u v) (Finset.range n) =
            (I_uv n).filter (fun i' : ℕ ↦ threshold a b n x < X i' ω) := by
          ext i'; simp only [I_uv, Finset.mem_filter]; tauto
        rw [coe_exceedanceProcess, exceedanceMeasure_apply, hf_eq', ENNReal.toReal_natCast,
          Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hX : threshold a b n x < X i ω <;> by_cases hUy : U n ω ≤ y <;>
          simp [hX, hUy]
      simp_rw [h_term]
      have hint_ind : ∀ i ∈ I_uv n, Integrable (fun ω ↦
          {ω' : Ω | threshold a b n x < X i ω' ∧ U n ω' ≤ y}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
        fun i _ ↦ (integrable_const (1 : ℝ)).indicator
          (((h.measurable i)
            (measurableSet_Ioi : MeasurableSet (Set.Ioi (threshold a b n x)))).inter
            ((hU_meas n) measurableSet_Iic))
      rw [(integrable_finset_sum_sw (I_uv n) _ hint_ind).2]
      have h_int_eq : ∀ i ∈ I_uv n,
          (∫ ω, {ω' : Ω | threshold a b n x < X i ω' ∧ U n ω' ≤ y}.indicator
            (fun _ ↦ (1 : ℝ)) ω ∂P) =
          (1 - cdf μ (threshold a b n x)) * P.real {ω | U n ω ≤ y} +
            ((1 - cdf μ (threshold a b n x)) * P.real {ω | y < U n ω} -
              P.real {ω | threshold a b n x < X i ω ∧ y < U n ω}) := fun i _ ↦ by
        rw [show {ω' : Ω | threshold a b n x < X i ω' ∧ U n ω' ≤ y} =
            (X i ⁻¹' Set.Ioi (threshold a b n x)) ∩ (U n ⁻¹' Set.Iic y) from rfl,
          integral_indicator_const (1 : ℝ)
            (((h.measurable i)
              (measurableSet_Ioi : MeasurableSet (Set.Ioi (threshold a b n x)))).inter
              ((hU_meas n) measurableSet_Iic)),
          smul_eq_mul, mul_one]
        have hXi : P.real {ω | threshold a b n x < X i ω} = 1 - cdf μ (threshold a b n x) := by
          rw [show {ω | threshold a b n x < X i ω} =
              (X i ⁻¹' Set.Iic (threshold a b n x))ᶜ by ext ω; simp [not_le],
            probReal_compl_eq_one_sub ((h.measurable i) measurableSet_Iic),
            Measure.real_def, ← Measure.map_apply (h.measurable i) measurableSet_Iic,
            (h.hasLaw i).map_eq, ← Measure.real_def, ← cdf_eq_real]
        have h_add := hU_split i; rw [hXi] at h_add
        change P.real {ω | threshold a b n x < X i ω ∧ U n ω ≤ y} = _
        calc P.real {ω | threshold a b n x < X i ω ∧ U n ω ≤ y}
            = (1 - cdf μ (threshold a b n x)) -
                P.real {ω | threshold a b n x < X i ω ∧ y < U n ω} := by linarith [h_add]
          _ = (1 - cdf μ (threshold a b n x)) *
                (P.real {ω | U n ω ≤ y} + P.real {ω | y < U n ω}) -
                P.real {ω | threshold a b n x < X i ω ∧ y < U n ω} := by rw [h_compl_U, mul_one]
          _ = _ := by ring
      rw [Finset.sum_congr rfl h_int_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    have herr : Tendsto (fun n : ℕ ↦ ∑ i ∈ I_uv n,
        ((1 - cdf μ (threshold a b n x)) * P.real {ω | y < U n ω} -
          P.real {ω | threshold a b n x < X i ω ∧ y < U n ω})) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (lemma_2_7_single_exceedance_swap_decoupled h hx y u v)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
    have hmain : Tendsto (fun n : ℕ ↦
        ((I_uv n).card : ℝ) * (1 - cdf μ (threshold a b n x)) * P.real {ω | U n ω ≤ y})
        atTop (𝓝 ((v - u) * lam * cdf (gaussianReal 0 1) y)) := by
      have h1 := ((tendsto_card_filter_Ioc_div_nat hu huv.le hv).mul
        (tendsto_mul_one_sub_cdf_threshold h.maxDomain hx)).mul
        (tendsto_prob_partialSum_div_sqrt_le h y)
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; change _ = ((I_uv n).card : ℝ) * (1 - cdf μ (threshold a b n x)) *
        P.real {ω | U n ω ≤ y}
      congr 1; dsimp only [I_uv]
      field_simp [hn_ne]
    simpa using (hmain.add herr).congr fun n ↦ (h_diff_eq n).symm
  have h_avoid_sum : ∀ {k : ℕ} (_ : 1 ≤ k) {a_int b_int : Fin k → ℝ},
      0 ≤ a_int ⟨0, by omega⟩ → (∀ r : Fin k, a_int r < b_int r) →
      (∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩) →
      b_int ⟨k - 1, by omega⟩ ≤ 1 → ∀ y : ℝ,
      Tendsto (fun n : ℕ ↦
        P.real {ω | (∀ r : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_int r) (b_int r)) = 0) ∧
          U n ω ≤ y})
        atTop (𝓝 (Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam) *
          cdf (gaussianReal 0 1) y)) := by
    intro k hk a_int b_int ha0 hab hdisj hb1 y
    obtain ⟨_, ha_nn, hb_le1⟩ := interval_fin_order hk ha0 hab hdisj hb1
    have h_lim := lemma_2_8_disjoint_interval_max_sum h hk ha0 hab hdisj hb1 x y
    have h_rhs : (∏ r : Fin k, (cdf G x) ^ (b_int r - a_int r)) * cdf (gaussianReal 0 1) y =
        Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam) * cdf (gaussianReal 0 1) y := by
      congr 1; rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Real.rpow_def_of_pos hx]; dsimp only [lam]; ring_nf
    rw [← h_rhs]
    refine h_lim.congr' ?_
    filter_upwards [eventually_all.mpr fun r ↦
      eventually_filter_range_Ioc_nonempty (ha_nn r) (hab r) (hb_le1 r)] with n hne
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; refine and_congr_left' (forall_congr' fun r ↦ ?_)
    rw [exceedanceProcess_count_eq X a b n x ω (ha_nn r) (hab r) (hb_le1 r),
      Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      intervalMax_le_iff X (hne r) ω]
    exact ⟨fun h1 i hi1 ⟨hi2, hgt⟩ ↦ not_lt_of_ge (h1 i hi1 hi2) hgt,
      fun h1 i hi1 hi2 ↦ not_lt.mp fun hgt ↦ h1 hi1 ⟨hi2, hgt⟩⟩
  exact tendsto_prod_poissonIntervalLaw_gaussianReal hξ_meas hU_meas h_supp h_nat h_int
    hlam h_exp h_exp_sum h_avoid_sum (fun y ↦ tendsto_prob_partialSum_div_sqrt_le h y)

/-- Finite-dimensional product-Poisson and Gaussian factorization in Theorem 2.1
(`main.tex`, lines 139–141, 384–408): for pairwise disjoint
null-frontier Borel subsets `B 0, ..., B (m - 1)` of `(0, 1]` and `0 < cdf G x`,
`P(∀ r, N_n^X(B_r) = l_r, S_n / √n ≤ y)` converges to
`(∏ r, exp(-|B_r| (-log G(x))) (|B_r| (-log G(x)))^{l_r} / l_r!) * Φ(y)`. -/
theorem theorem_2_1_exceedance_process_fidi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {x : ℝ} (hx : 0 < cdf G x)
    {m : ℕ} {B : Fin m → Set ℝ} (hB_meas : ∀ r : Fin m, MeasurableSet (B r))
    (hB_sub : ∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1)
    (hB_fr : ∀ r : Fin m, volume (frontier (B r)) = 0)
    (hB_disj : Pairwise (Disjoint on B)) (l : Fin m → ℕ) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        (∀ r : Fin m, (exceedanceProcess X a b n x ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 ((∏ r : Fin m,
        Real.exp (-((volume.real (B r)) * (-Real.log (cdf G x)))) *
          ((volume.real (B r)) * (-Real.log (cdf G x))) ^ (l r) / ((l r)! : ℝ)) *
        cdf (gaussianReal 0 1) y)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  let lam : ℝ := -Real.log (cdf G x)
  have hlam : 0 ≤ lam := neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg G x) (cdf_le_one G x))
  let Ω₀ := ℕ → ℝ
  let P_copy : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let P_joint : Measure (Ω × Ω₀) := P.prod P_copy
  let _ : IsProbabilityMeasure P_joint := inferInstance
  let X' : ℕ → Ω × Ω₀ → ℝ := fun i p ↦ X i p.1
  let Y' : ℕ → Ω × Ω₀ → ℝ := fun i p ↦ p.2 i
  have hX'_meas : ∀ i : ℕ, Measurable (X' i) := fun i ↦ (h.measurable i).comp measurable_fst
  have hY'_meas : ∀ i : ℕ, Measurable (Y' i) := fun i ↦
    (measurable_pi_apply i).comp measurable_snd
  have hX'_law : ∀ i : ℕ, HasLaw (X' i) μ P_joint := fun i ↦
    { aemeasurable := (hX'_meas i).aemeasurable
      map_eq := by
        rw [show X' i = (X i) ∘ Prod.fst from rfl,
          ← Measure.map_map (h.measurable i) measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul, (h.hasLaw i).map_eq] }
  have hY'_law : ∀ i : ℕ, HasLaw (Y' i) μ P_joint := fun i ↦
    { aemeasurable := (hY'_meas i).aemeasurable
      map_eq := by
        rw [show Y' i = (fun ω₀ : Ω₀ ↦ ω₀ i) ∘ Prod.snd from rfl,
          ← Measure.map_map (measurable_pi_apply i) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq }
  have hX'_indep : iIndepFun X' P_joint := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    have hpre : (⋂ i ∈ s, X' i ⁻¹' f i) = Prod.fst ⁻¹' (⋂ i ∈ s, X i ⁻¹' f i) := by
      ext p; simp [X']
    have hmeas_inter : MeasurableSet (⋂ i ∈ s, X i ⁻¹' f i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi ↦ (h.measurable i) (hf i hi)
    rw [hpre, ← Measure.map_apply measurable_fst hmeas_inter, Measure.map_fst_prod,
      measure_univ, one_smul, iIndepFun_iff_measure_inter_preimage_eq_mul.mp h.indep s hf]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [show X' i ⁻¹' f i = Prod.fst ⁻¹' (X i ⁻¹' f i) from rfl,
      ← Measure.map_apply measurable_fst ((h.measurable i) (hf i hi)),
      Measure.map_fst_prod, measure_univ, one_smul]
  have hY'_indep : iIndepFun Y' P_joint := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    have hpre : (⋂ i ∈ s, Y' i ⁻¹' f i) = Prod.snd ⁻¹' (⋂ i ∈ s, (fun ω₀ : Ω₀ ↦ ω₀ i) ⁻¹' f i) := by
      ext p; simp [Y']
    have hmeas_inter : MeasurableSet (⋂ i ∈ s, (fun ω₀ : Ω₀ ↦ ω₀ i) ⁻¹' f i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hf i hi)
    have hpi_ind : iIndepFun (fun i (ω₀ : Ω₀) ↦ ω₀ i) P_copy :=
      iIndepFun_infinitePi (fun _ ↦ measurable_id)
    have hpi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi_ind s hf
    rw [hpre, ← Measure.map_apply measurable_snd hmeas_inter, Measure.map_snd_prod,
      measure_univ, one_smul, hpi]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [show Y' i ⁻¹' f i = Prod.snd ⁻¹' ((fun ω₀ : Ω₀ ↦ ω₀ i) ⁻¹' f i) from rfl,
      ← Measure.map_apply measurable_snd ((measurable_pi_apply i) (hf i hi)),
      Measure.map_snd_prod, measure_univ, one_smul]
  have h_fst_snd : IndepFun (Prod.fst : Ω × Ω₀ → Ω) Prod.snd P_joint := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [show (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t by ext p; simp,
      Measure.prod_prod, ← Measure.map_apply measurable_fst hs,
      ← Measure.map_apply measurable_snd ht, Measure.map_fst_prod, Measure.map_snd_prod]
    simp [measure_univ]
  have hXY'_indep : IndepFun (fun p i ↦ X' i p) (fun p i ↦ Y' i p) P_joint :=
    h_fst_snd.comp (Measurable.of_eval h.measurable) (Measurable.of_eval measurable_pi_apply)
  have h' : IsStandardIIDMaxDomain P_joint X' μ G a b :=
    ⟨inferInstance, hX'_meas, hX'_indep, hX'_law, h.nonDegenerate,
      by
        have hid : IdentDistrib (X' 0) (X 0) P_joint P :=
          ⟨(hX'_meas 0).aemeasurable, (h.measurable 0).aemeasurable, by
            rw [(hX'_law 0).map_eq, (h.hasLaw 0).map_eq]⟩
        exact hid.memLp_iff.mpr h.memLp_two,
      by
        have hid : IdentDistrib (X' 0) (X 0) P_joint P :=
          ⟨(hX'_meas 0).aemeasurable, (h.measurable 0).aemeasurable, by
            rw [(hX'_law 0).map_eq, (h.hasLaw 0).map_eq]⟩
        exact hid.integral_eq.trans h.integral_eq_zero,
      by
        have hid : IdentDistrib (fun p ↦ X' 0 p ^ 2) (fun ω ↦ X 0 ω ^ 2) P_joint P :=
          ⟨((hX'_meas 0).pow_const 2).aemeasurable,
            ((h.measurable 0).pow_const 2).aemeasurable, by
            rw [show (fun p ↦ X' 0 p ^ 2) = (fun z : ℝ ↦ z ^ 2) ∘ X' 0 from rfl,
              show (fun ω ↦ X 0 ω ^ 2) = (fun z : ℝ ↦ z ^ 2) ∘ X 0 from rfl,
              ← Measure.map_map (by fun_prop : Measurable (fun z : ℝ ↦ z ^ 2)) (hX'_meas 0),
              ← Measure.map_map (by fun_prop : Measurable (fun z : ℝ ↦ z ^ 2)) (h.measurable 0),
              (hX'_law 0).map_eq, (h.hasLaw 0).map_eq]⟩
        exact hid.integral_eq.trans h.integral_sq_eq_one,
      h.admissibleEVD, h.maxDomain⟩
  have hZ_lim := lemma_2_9_coupled_exceedance_process h' hY'_meas hY'_indep hY'_law hXY'_indep hx y
  have hY'_std : IsStandardIIDMaxDomain P_joint Y' μ G a b :=
    ⟨inferInstance, hY'_meas, hY'_indep, hY'_law, h.nonDegenerate,
      by
        have hid : IdentDistrib (Y' 0) (X 0) P_joint P :=
          ⟨(hY'_meas 0).aemeasurable, (h.measurable 0).aemeasurable, by
            rw [(hY'_law 0).map_eq, (h.hasLaw 0).map_eq]⟩
        exact hid.memLp_iff.mpr h.memLp_two,
      by
        have hid : IdentDistrib (Y' 0) (X 0) P_joint P :=
          ⟨(hY'_meas 0).aemeasurable, (h.measurable 0).aemeasurable, by
            rw [(hY'_law 0).map_eq, (h.hasLaw 0).map_eq]⟩
        exact hid.integral_eq.trans h.integral_eq_zero,
      by
        have hid : IdentDistrib (fun p ↦ Y' 0 p ^ 2) (fun ω ↦ X 0 ω ^ 2) P_joint P :=
          ⟨((hY'_meas 0).pow_const 2).aemeasurable,
            ((h.measurable 0).pow_const 2).aemeasurable, by
            rw [show (fun p ↦ Y' 0 p ^ 2) = (fun z : ℝ ↦ z ^ 2) ∘ Y' 0 from rfl,
              show (fun ω ↦ X 0 ω ^ 2) = (fun z : ℝ ↦ z ^ 2) ∘ X 0 from rfl,
              ← Measure.map_map (by fun_prop : Measurable (fun z : ℝ ↦ z ^ 2)) (hY'_meas 0),
              ← Measure.map_map (by fun_prop : Measurable (fun z : ℝ ↦ z ^ 2)) (h.measurable 0),
              (hY'_law 0).map_eq, (h.hasLaw 0).map_eq]⟩
        exact hid.integral_eq.trans h.integral_sq_eq_one,
      h.admissibleEVD, h.maxDomain⟩
  have hY_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P_joint, inferInstance⟩
      (fun p ↦ exceedanceProcess Y' a b n x p)) atTop (𝓝 (poissonIntervalLaw lam)) := by
    have hjoint := theorem_2_1_exceedance_process_indep_sum hY'_std hx
    have hfst := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hjoint
      measurable_fst (ae_of_all _ fun _ ↦ continuous_fst.continuousAt)
    have heq_target : ((poissonIntervalLaw lam).prod
        (gaussianReal 0 1).toProbabilityMeasure).map Prod.fst = poissonIntervalLaw lam := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [heq_target] at hfst
    refine hfst.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst ((measurable_exceedanceProcess hY'_meas a b n x).prodMk
        ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ hY'_meas i).div_const _))]; rfl
  have hZ_nat : ∀ (n : ℕ) (p : Ω × Ω₀) (r : Fin m),
      ∃ c : ℕ, (coupledExceedanceProcess X' Y' a b n x y p : Measure ℝ) (B r) = (c : ℝ≥0∞) := by
    intro n p r; rw [coupledExceedanceProcess_def, coe_exceedanceProcess, exceedanceMeasure_apply]
    exact ⟨_, rfl⟩
  have hY_nat : ∀ (n : ℕ) (p : Ω × Ω₀) (r : Fin m),
      ∃ c : ℕ, (exceedanceProcess Y' a b n x p : Measure ℝ) (B r) = (c : ℝ≥0∞) := by
    intro n p r; rw [coe_exceedanceProcess, exceedanceMeasure_apply]; exact ⟨_, rfl⟩
  have hZ_fidi := tendsto_probReal_forall_apply_eq_of_tendsto_poissonIntervalLaw
    (fun n ↦ measurable_exceedanceProcess (fun i ↦ measurable_coupledSeq hX'_meas hY'_meas n y i)
      a b n x) hlam hZ_lim hB_meas hB_sub hB_fr hB_disj hZ_nat l
  have hY_fidi := tendsto_probReal_forall_apply_eq_of_tendsto_poissonIntervalLaw
    (fun n ↦ measurable_exceedanceProcess hY'_meas a b n x) hlam hY_lim hB_meas hB_sub hB_fr
    hB_disj hY_nat l
  let p_prod : ℝ := ∏ r : Fin m,
    Real.exp (-((volume.real (B r)) * lam)) * ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ)
  have hS_gt_lim : Tendsto (fun n : ℕ ↦ P_joint.real
      {p : Ω × Ω₀ | y < partialSum X' n p / Real.sqrt (n : ℝ)})
      atTop (𝓝 (1 - cdf (gaussianReal 0 1) y)) := by
    refine (tendsto_prob_partialSum_div_sqrt_gt h y).congr fun n ↦ ?_
    have hm_set : MeasurableSet {ω : Ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} :=
      ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _)
        measurableSet_Ioi
    rw [show {p : Ω × Ω₀ | y < partialSum X' n p / Real.sqrt (n : ℝ)} =
        Prod.fst ⁻¹' {ω : Ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} by
          ext p; simp [X', partialSum_def],
      Measure.real_def, Measure.real_def, ← Measure.map_apply measurable_fst hm_set,
      Measure.map_fst_prod, measure_univ, one_smul]
  have h_sub_lim : Tendsto (fun n : ℕ ↦
      P_joint.real {p : Ω × Ω₀ | ∀ r : Fin m,
        (coupledExceedanceProcess X' Y' a b n x y p : Measure ℝ) (B r) = (l r : ℝ≥0∞)} -
      P_joint.real {p : Ω × Ω₀ | ∀ r : Fin m,
        (exceedanceProcess Y' a b n x p : Measure ℝ) (B r) = (l r : ℝ≥0∞)} *
      P_joint.real {p : Ω × Ω₀ | y < partialSum X' n p / Real.sqrt (n : ℝ)})
      atTop (𝓝 (p_prod - p_prod * (1 - cdf (gaussianReal 0 1) y))) :=
    hZ_fidi.sub (hY_fidi.mul hS_gt_lim)
  have h_ring : p_prod - p_prod * (1 - cdf (gaussianReal 0 1) y) =
      p_prod * cdf (gaussianReal 0 1) y := by ring
  rw [h_ring] at h_sub_lim
  refine h_sub_lim.congr fun n ↦ ?_
  let A_Z : Set (Ω × Ω₀) := {p | ∀ r : Fin m,
    (coupledExceedanceProcess X' Y' a b n x y p : Measure ℝ) (B r) = (l r : ℝ≥0∞)}
  let A_Y : Set (Ω × Ω₀) := {p | ∀ r : Fin m,
    (exceedanceProcess Y' a b n x p : Measure ℝ) (B r) = (l r : ℝ≥0∞)}
  let A_X : Set (Ω × Ω₀) := {p | ∀ r : Fin m,
    (exceedanceProcess X' a b n x p : Measure ℝ) (B r) = (l r : ℝ≥0∞)}
  let E_le : Set (Ω × Ω₀) := {p | partialSum X' n p / Real.sqrt (n : ℝ) ≤ y}
  let E_gt : Set (Ω × Ω₀) := {p | y < partialSum X' n p / Real.sqrt (n : ℝ)}
  have h_meas_apply : ∀ (ξ : Ω × Ω₀ → LocallyFiniteMeasure ℝ), Measurable ξ →
      MeasurableSet {p | ∀ r : Fin m, (ξ p : Measure ℝ) (B r) = (l r : ℝ≥0∞)} := by
    intro ξ hξ
    rw [show {p | ∀ r : Fin m, (ξ p : Measure ℝ) (B r) = (l r : ℝ≥0∞)} =
        ⋂ r : Fin m, {p | (ξ p : Measure ℝ) (B r) = (l r : ℝ≥0∞)} by ext; simp]
    exact MeasurableSet.iInter fun r ↦
      ((Measure.measurable_coe (hB_meas r)).comp
        (LocallyFiniteMeasure.measurable_toMeasure.comp hξ)) (measurableSet_singleton _)
  have hAZ_meas : MeasurableSet A_Z :=
    h_meas_apply _ (measurable_exceedanceProcess
      (fun i ↦ measurable_coupledSeq hX'_meas hY'_meas n y i) a b n x)
  have hEgt_meas : MeasurableSet E_gt :=
    ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ hX'_meas i).div_const _)
      measurableSet_Ioi
  have hAZ_split : P_joint.real A_Z = P_joint.real (A_Z ∩ E_le) + P_joint.real (A_Z ∩ E_gt) := by
    have hdisj : Disjoint (A_Z ∩ E_le) (A_Z ∩ E_gt) :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge
        (show partialSum X' n p / Real.sqrt (n : ℝ) ≤ y from h1.2)
        (show y < partialSum X' n p / Real.sqrt (n : ℝ) from h2.2)
    rw [← measureReal_union hdisj (hAZ_meas.inter hEgt_meas)
      (measure_ne_top _ _) (measure_ne_top _ _)]
    congr 1; ext p; simp only [Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun hA ↦ (le_or_gt (partialSum X' n p / Real.sqrt (n : ℝ)) y).elim
      (fun h1 ↦ Or.inl ⟨hA, h1⟩) (fun h2 ↦ Or.inr ⟨hA, h2⟩),
      fun h1 ↦ h1.elim And.left And.left⟩
  have h_eq_on_le : A_Z ∩ E_le = A_X ∩ E_le := by
    ext p; refine and_congr_left fun (hp_le : partialSum X' n p / Real.sqrt (n : ℝ) ≤ y) ↦
      forall_congr' fun r ↦ ?_
    have hcs : ∀ i, coupledSeq X' Y' n y i p = X' i p := fun i ↦ by
      simp [coupledSeq_def, hp_le]
    simp_rw [coupledExceedanceProcess_def, coe_exceedanceProcess, exceedanceMeasure_def, hcs]
  have h_eq_on_gt : A_Z ∩ E_gt = A_Y ∩ E_gt := by
    ext p; refine and_congr_left fun (hp_gt : y < partialSum X' n p / Real.sqrt (n : ℝ)) ↦
      forall_congr' fun r ↦ ?_
    have hcs : ∀ i, coupledSeq X' Y' n y i p = Y' i p := fun i ↦ by
      simp [coupledSeq_def, not_le.mpr hp_gt]
    simp_rw [coupledExceedanceProcess_def, coe_exceedanceProcess, exceedanceMeasure_def, hcs]
  have h_ind_Y_X : P_joint.real (A_Y ∩ E_gt) = P_joint.real A_Y * P_joint.real E_gt := by
    have hind : IndepFun (fun p : Ω × Ω₀ ↦ exceedanceProcess Y' a b n x p)
        (fun p : Ω × Ω₀ ↦ partialSum X' n p / Real.sqrt (n : ℝ)) P_joint :=
      h_fst_snd.symm.comp
        (measurable_exceedanceProcess (fun i ↦ measurable_pi_apply i) a b n x)
        ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _)
    have hSY_meas : MeasurableSet {ξ : LocallyFiniteMeasure ℝ |
        ∀ r : Fin m, (ξ : Measure ℝ) (B r) = (l r : ℝ≥0∞)} := by
      rw [show {ξ : LocallyFiniteMeasure ℝ |
          ∀ r : Fin m, (ξ : Measure ℝ) (B r) = (l r : ℝ≥0∞)} =
          ⋂ r : Fin m, {ξ : LocallyFiniteMeasure ℝ | (ξ : Measure ℝ) (B r) = (l r : ℝ≥0∞)} by
            ext; simp]
      exact MeasurableSet.iInter fun r ↦
        ((Measure.measurable_coe (hB_meas r)).comp LocallyFiniteMeasure.measurable_toMeasure)
          (measurableSet_singleton _)
    have hAY_eq : A_Y = (fun p : Ω × Ω₀ ↦ exceedanceProcess Y' a b n x p) ⁻¹'
        {ξ : LocallyFiniteMeasure ℝ | ∀ r : Fin m, (ξ : Measure ℝ) (B r) = (l r : ℝ≥0∞)} := rfl
    have hEgt_eq : E_gt = (fun p : Ω × Ω₀ ↦ partialSum X' n p / Real.sqrt (n : ℝ)) ⁻¹' Set.Ioi y :=
      rfl
    rw [Measure.real_def, hAY_eq, hEgt_eq,
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) _ _ hSY_meas measurableSet_Ioi,
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← hAY_eq, ← hEgt_eq]
  have h_proj_X : P_joint.real (A_X ∩ E_le) =
      P.real {ω | (∀ r : Fin m, (exceedanceProcess X a b n x ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := by
    rw [show A_X ∩ E_le = Prod.fst ⁻¹' {ω | (∀ r : Fin m,
        (exceedanceProcess X a b n x ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} by
        ext p; simp [A_X, E_le, X', partialSum_def, exceedanceProcess_def, exceedanceMeasure_def],
      Measure.real_def, Measure.real_def]
    have hm_set : MeasurableSet {ω : Ω | (∀ r : Fin m,
        (exceedanceProcess X a b n x ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := by
      rw [show {ω : Ω | (∀ r : Fin m,
          (exceedanceProcess X a b n x ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} =
          (⋂ r : Fin m, {ω | (exceedanceProcess X a b n x ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)}) ∩
          {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} by ext; simp]
      exact (MeasurableSet.iInter fun r ↦
          ((Measure.measurable_coe (hB_meas r)).comp
            (LocallyFiniteMeasure.measurable_toMeasure.comp
              (measurable_exceedanceProcess h.measurable a b n x)))
            (measurableSet_singleton _)).inter
        (((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _)
          measurableSet_Iic)
    rw [← Measure.map_apply measurable_fst hm_set, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hAZ_split, h_eq_on_le, h_eq_on_gt, h_ind_Y_X, h_proj_X]; ring

/-- Theorem 2.3 (`\label{eq2.2}`, lines 147–152, proof lines 410–418 of `arXiv:2312.09499`):
under `IsStandardIIDMaxDomain P X μ G a b`, for every `1 ≤ k` and every `x, y : ℝ`,
`P(a_n (M_n^{(k)} - b_n) ≤ x, S_n / √n ≤ y) → G(x) * (∑_{i=0}^{k-1} (-log G(x))^i / i!) * Φ(y)`. -/
theorem theorem_2_3_kth_max_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        a n * (kthMax X n k ω - b n) ≤ x ∧ partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 (cdf G x * (∑ i ∈ Finset.range k, (-Real.log (cdf G x)) ^ i / (i ! : ℝ)) *
        cdf (gaussianReal 0 1) y)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  obtain ⟨_, hG_prob, ha_pos_inv, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  let _ : IsProbabilityMeasure G := hG_prob
  by_cases hx_pos : 0 < cdf G x
  · have h_fidi := fun i : ℕ ↦
      theorem_2_1_exceedance_process_fidi h hx_pos
        (B := fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1) (fun _ ↦ measurableSet_Ioc)
        (fun _ _ hz ↦ hz) (fun _ ↦ by
          rw [frontier_Ioc zero_lt_one]
          exact measure_union_null (measure_singleton _) (measure_singleton _))
        (by intro r₁ r₂ hne; exact absurd (Subsingleton.elim r₁ r₂) hne)
        (fun _ ↦ i) y
    have h_sum_lim : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range k,
        P.real {ω | (exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (i : ℝ≥0∞) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
        atTop
        (𝓝 (∑ i ∈ Finset.range k,
          Real.exp (-((volume.real (Set.Ioc (0 : ℝ) 1)) * (-Real.log (cdf G x)))) *
            ((volume.real (Set.Ioc (0 : ℝ) 1)) * (-Real.log (cdf G x))) ^ i / (i ! : ℝ) *
            cdf (gaussianReal 0 1) y)) := by
      have hsum : ∀ (s_f : Finset ℕ) (f_t : ℕ → ℕ → ℝ) (l_t : ℕ → ℝ),
          (∀ i ∈ s_f, Tendsto (f_t i) atTop (𝓝 (l_t i))) →
          Tendsto (fun n : ℕ ↦ ∑ i ∈ s_f, f_t i n) atTop (𝓝 (∑ i ∈ s_f, l_t i)) := by
        intro s_f; induction s_f using Finset.induction_on with
        | empty => intro _ _ _; simp
        | @insert i s_f hi ih =>
          intro f_t l_t hf_t; simp only [Finset.sum_insert hi]
          exact (hf_t i (Finset.mem_insert_self i s_f)).add
            (ih f_t l_t fun j hj ↦ hf_t j (Finset.mem_insert_of_mem hj))
      refine hsum (Finset.range k) _ _ fun i _ ↦ ?_
      simpa using h_fidi i
    have h_rhs : (∑ i ∈ Finset.range k,
        Real.exp (-((volume.real (Set.Ioc (0 : ℝ) 1)) * (-Real.log (cdf G x)))) *
          ((volume.real (Set.Ioc (0 : ℝ) 1)) * (-Real.log (cdf G x))) ^ i / (i ! : ℝ) *
          cdf (gaussianReal 0 1) y) =
        cdf G x * (∑ i ∈ Finset.range k, (-Real.log (cdf G x)) ^ i / (i ! : ℝ)) *
          cdf (gaussianReal 0 1) y := by
      have hvol : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
        rw [Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
      simp_rw [hvol, one_mul, neg_neg, Real.exp_log hx_pos]
      rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h_rhs] at h_sum_lim
    refine h_sum_lim.congr' (eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩)
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hkn
    have ha_pos : 0 < a n := inv_pos.mp (ha_pos_inv n (by omega))
    have h_set_eq : {ω : Ω | a n * (kthMax X n k ω - b n) ≤ x ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} =
        ⋃ i ∈ Finset.range k, {ω : Ω |
          (exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (i : ℝ≥0∞) ∧
            partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      rw [mul_sub_le_iff_le_threshold ha_pos, kthMax_le_iff_card_gt_le X hk hkn]
      have hcard : (Finset.univ.filter (fun j : Fin n ↦ threshold a b n x < X j.1 ω)).card =
          ((Finset.range n).filter (fun j : ℕ ↦
            (((j : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 ∧
              threshold a b n x < X j ω)).card := by
        refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) (fun j hj ↦ ?_)
          (fun _ _ _ _ hj ↦ Fin.ext hj) (fun j hj ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2,
            ⟨by positivity, (div_le_one hn_r).mpr (by exact_mod_cast j.2)⟩, hj⟩
        · simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩, rfl⟩
      rw [hcard]
      constructor
      · rintro ⟨hle, hS⟩
        let c : ℕ := ((Finset.range n).filter (fun j : ℕ ↦
          (((j : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 ∧
            threshold a b n x < X j ω)).card
        have hc : (exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) =
            (c : ℝ≥0∞) :=
          exceedanceProcess_count_eq X a b n x ω le_rfl zero_lt_one le_rfl
        have hc_lt : c < k := by dsimp only [c]; omega
        exact ⟨c, hc_lt, hc, hS⟩
      · rintro ⟨i, hi_lt, hi_eq, hS⟩
        rw [exceedanceProcess_count_eq X a b n x ω le_rfl zero_lt_one le_rfl, Nat.cast_inj] at hi_eq
        exact ⟨by omega, hS⟩
    have h_meas_i : ∀ i : ℕ, MeasurableSet {ω : Ω |
        (exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (i : ℝ≥0∞) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := fun i ↦
      (((Measure.measurable_coe measurableSet_Ioc).comp
        (LocallyFiniteMeasure.measurable_toMeasure.comp
          (measurable_exceedanceProcess h.measurable a b n x)))
        (measurableSet_singleton _)).inter
        (((Finset.measurable_fun_sum (Finset.range n) fun j _ ↦ h.measurable j).div_const _)
          measurableSet_Iic)
    have h_disj : Pairwise (Disjoint on fun i : ℕ ↦ {ω : Ω |
        (exceedanceProcess X a b n x ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (i : ℝ≥0∞) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}) := by
      intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      exact hne (Nat.cast_injective (h1.1.symm.trans h2.1))
    dsimp only
    rw [h_set_eq, measureReal_biUnion_finset (fun i₁ _ i₂ _ hne ↦ h_disj hne)
      (fun i _ ↦ h_meas_i i)]
  · have hG0 : cdf G x = 0 := le_antisymm (not_lt.mp hx_pos) (cdf_nonneg G x)
    rw [hG0, zero_mul, zero_mul]
    have h_cdf_pow : Tendsto (fun n : ℕ ↦ (cdf μ (threshold a b n x)) ^ n) atTop (𝓝 0) := by
      have hm := (inMaxDomainOfAttractionAlong_iff.mp h.maxDomain).2.2.2 x
        h.admissibleEVD.continuous_cdf.continuousAt
      rw [hG0] at hm
      exact hm.congr fun n ↦ by rw [threshold_def, add_comm]
    have h_block_pow : Tendsto (fun n : ℕ ↦ (cdf μ (threshold a b n x)) ^ (n / k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let δ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_pow_pos : 0 < δ ^ (k + 1) := pow_pos hδ_pos (k + 1)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_cdf_pow.eventually (Iio_mem_nhds hδ_pow_pos))
      refine eventually_atTop.mpr ⟨max N₁ (k * k), fun n hn ↦ ?_⟩
      have hN₁n : N₁ ≤ n := (le_max_left _ _).trans hn
      have hkk : k * k ≤ n := (le_max_right _ _).trans hn
      have h_div_ge : k ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr hkk
      have h_exp_gt : n < (k + 1) * (n / k) := by
        have hlt := Nat.lt_mul_div_succ n hk
        nlinarith
      have hcdf_nn : 0 ≤ cdf μ (threshold a b n x) := cdf_nonneg μ _
      have hcdf_le1 : cdf μ (threshold a b n x) ≤ 1 := cdf_le_one μ _
      have h_pow_lt : ((cdf μ (threshold a b n x)) ^ (n / k)) ^ (k + 1) < δ ^ (k + 1) := by
        refine lt_of_le_of_lt ?_ (hN₁ n hN₁n)
        rw [← pow_mul, mul_comm (n / k) (k + 1)]
        exact pow_le_pow_of_le_one hcdf_nn hcdf_le1 h_exp_gt.le
      have hlt_δ : (cdf μ (threshold a b n x)) ^ (n / k) < δ :=
        lt_of_not_ge fun hge ↦
          not_le_of_gt h_pow_lt (pow_le_pow_left₀ hδ_pos.le hge (k + 1))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hcdf_nn _)]
      exact hlt_δ.trans_le (min_le_left _ _)
    have h_kth_zero : Tendsto (fun n : ℕ ↦ P.real {ω | a n * (kthMax X n k ω - b n) ≤ x})
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [mul_zero] using h_block_pow.const_mul (k : ℝ))
      filter_upwards [eventually_ge_atTop (max k 1)] with n hn
      have hkn : k ≤ n := (le_max_left _ _).trans hn
      have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
      have ha_pos : 0 < a n := inv_pos.mp (ha_pos_inv n hn1)
      let m := n / k
      let B : Fin k → Set Ω := fun r ↦
        ⋂ j : Fin m, (X (r.1 * m + j.1)) ⁻¹' Set.Iic (threshold a b n x)
      have hsub : {ω : Ω | a n * (kthMax X n k ω - b n) ≤ x} ⊆ ⋃ r : Fin k, B r := by
        intro ω hω; by_contra hnot
        simp only [Set.mem_iUnion, not_exists, B, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
          not_forall, not_le] at hnot
        choose j hj_gt using hnot
        have h_card : (Finset.univ.filter (fun i : Fin n ↦ threshold a b n x < X i.1 ω)).card ≤
            k - 1 := by
          have hle := hω
          dsimp only [Set.mem_ofPred_eq] at hle
          rwa [mul_sub_le_iff_le_threshold ha_pos, kthMax_le_iff_card_gt_le X hk hkn] at hle
        let inj : Fin k → Fin n := fun r ↦ ⟨r.1 * m + (j r).1, by
          have hkm : k * m ≤ n := Nat.mul_div_le n k
          have h1 : r.1 * m + (j r).1 < (r.1 + 1) * m := by
            have := (j r).2; nlinarith
          have h2 : (r.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m r.2
          omega⟩
        have hinj : Function.Injective inj := by
          intro r₁ r₂ heq
          have hv : r₁.1 * m + (j r₁).1 = r₂.1 * m + (j r₂).1 := congrArg Fin.val heq
          by_contra hne
          rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
          · have : r₁.1 * m + (j r₁).1 < r₂.1 * m := by
              have := (j r₁).2; nlinarith [Nat.succ_le_of_lt hlt]
            omega
          · have : r₂.1 * m + (j r₂).1 < r₁.1 * m := by
              have := (j r₂).2; nlinarith [Nat.succ_le_of_lt hgt]
            omega
        have hcard_ge : k ≤ (Finset.univ.filter (fun i : Fin n ↦
            threshold a b n x < X i.1 ω)).card := by
          have hsub_img : Finset.image inj Finset.univ ⊆
              Finset.univ.filter (fun i : Fin n ↦ threshold a b n x < X i.1 ω) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_gt r⟩
          calc k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
            _ = (Finset.image inj Finset.univ).card :=
                (Finset.card_image_of_injective Finset.univ hinj).symm
            _ ≤ _ := Finset.card_le_card hsub_img
        omega
      have hBr_prob : ∀ r : Fin k, P.real (B r) = (cdf μ (threshold a b n x)) ^ m := fun r ↦ by
        let idx : Fin m → ℕ := fun j ↦ r.1 * m + j.1
        have hidx_inj : Function.Injective idx := fun j₁ j₂ h_eq ↦ Fin.ext (by
          dsimp only [idx] at h_eq; omega)
        have hind_fin : iIndepFun (fun j : Fin m ↦ X (idx j)) P := h.indep.precomp hidx_inj
        have hB_eq : B r = ⋂ j ∈ (Finset.univ : Finset (Fin m)),
            (X (idx j)) ⁻¹' Set.Iic (threshold a b n x) := by
          ext ω; simp [B, idx]
        rw [Measure.real_def, hB_eq,
          iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_fin Finset.univ
            (fun _ _ ↦ measurableSet_Iic),
          ENNReal.toReal_prod]
        have hfac : ∀ j : Fin m, (P (X (idx j) ⁻¹' Set.Iic (threshold a b n x))).toReal =
            cdf μ (threshold a b n x) := fun j ↦ by
          rw [← Measure.map_apply (h.measurable (idx j)) measurableSet_Iic,
            (h.hasLaw (idx j)).map_eq, ← Measure.real_def, ← cdf_eq_real]
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc P.real {ω | a n * (kthMax X n k ω - b n) ≤ x}
          ≤ P.real (⋃ r : Fin k, B r) := measureReal_mono hsub
        _ ≤ ∑ r : Fin k, P.real (B r) := measureReal_iUnion_fintype_le B
        _ = (k : ℝ) * (cdf μ (threshold a b n x)) ^ m := by
            simp_rw [hBr_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_kth_zero
    exact Eventually.of_forall fun n ↦ measureReal_mono fun _ hω ↦ hω.1

/-- Boundary sharpness for Theorem 2.1: when `cdf G x = 0`, `poissonIntervalLaw (-log (cdf G x))`
totalizes in Lean to `poissonIntervalLaw 0` (unit mass at `0`), whereas `(N_n^X, S_n / √n)`
does not converge weakly to `(poissonIntervalLaw 0).prod (gaussianReal 0 1)` because
`P(N_n^X((0, 1]) = 0) = P(a_n(M_n - b_n) ≤ x) → cdf G x = 0 ≠ 1`. -/
theorem exists_exceedance_not_tendsto_when_cdf_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {x : ℝ} (hx0 : cdf G x = 0) :
    ¬ Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩
        (fun ω ↦ (exceedanceProcess X a b n x ω, partialSum X n ω / Real.sqrt (n : ℝ))))
      atTop
      (𝓝 ((poissonIntervalLaw (-Real.log (cdf G x))).prod
        (gaussianReal 0 1).toProbabilityMeasure)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let P_pm : ProbabilityMeasure Ω := ⟨P, h.isProbabilityMeasure⟩
  intro hlim
  have hfst := (ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hlim
    measurable_fst (ae_of_all _ fun _ ↦ continuous_fst.continuousAt)).comp tendsto_id
  have hfst_eq : (fun n : ℕ ↦ (ProbabilityMeasure.map P_pm
      (fun ω ↦ (exceedanceProcess X a b n x ω, partialSum X n ω / Real.sqrt (n : ℝ)))).map
      Prod.fst) =
      fun n : ℕ ↦ ProbabilityMeasure.map P_pm (exceedanceProcess X a b n x) := by
    funext n; apply ProbabilityMeasure.toMeasure_injective
    erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst ((measurable_exceedanceProcess h.measurable a b n x).prodMk
        ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _))]; rfl
  have htarget_eq : ((poissonIntervalLaw (-Real.log (cdf G x))).prod
      (gaussianReal 0 1).toProbabilityMeasure).map Prod.fst =
      poissonIntervalLaw (-Real.log (cdf G x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      Measure.map_fst_prod, measure_univ, one_smul]
  change Tendsto (fun n : ℕ ↦ (ProbabilityMeasure.map P_pm
      (fun ω ↦ (exceedanceProcess X a b n x ω, partialSum X n ω / Real.sqrt (n : ℝ)))).map
      Prod.fst) atTop _ at hfst
  rw [hfst_eq, htarget_eq, hx0, Real.log_zero, neg_zero] at hfst
  have h0_lim := tendsto_probReal_forall_apply_eq_of_tendsto_poissonIntervalLaw
    (fun n ↦ measurable_exceedanceProcess h.measurable a b n x) le_rfl hfst
    (B := fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1) (fun _ ↦ measurableSet_Ioc)
    (fun _ _ hz ↦ hz) (fun _ ↦ by
      rw [frontier_Ioc zero_lt_one]
      exact measure_union_null (measure_singleton _) (measure_singleton _))
    (by intro r₁ r₂ hne; exact absurd (Subsingleton.elim r₁ r₂) hne)
    (fun n ω _ ↦ by rw [coe_exceedanceProcess, exceedanceMeasure_apply]; exact ⟨_, rfl⟩)
    (fun _ ↦ 0)
  simp only [Fin.prod_univ_one, mul_zero, neg_zero, Real.exp_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero] at h0_lim
  have h0_ev : Tendsto (fun n : ℕ ↦ P.real {ω | a n * (kthMax X n 1 ω - b n) ≤ x})
      atTop (𝓝 1) := by
    refine h0_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    obtain ⟨_, _, ha_pos_inv, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
    have ha_pos : 0 < a n := inv_pos.mp (ha_pos_inv n hn1)
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Fin.forall_fin_one]
    rw [mul_sub_le_iff_le_threshold ha_pos, kthMax_le_iff_card_gt_le X le_rfl hn1,
      Nat.sub_self, Nat.le_zero, exceedanceProcess_count_eq X a b n x ω le_rfl zero_lt_one le_rfl,
      Nat.cast_eq_zero, Finset.card_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff]
    constructor
    · intro h1 i _
      have hi_mem := h1 (Finset.mem_range.mpr i.2)
      intro hlt; exact hi_mem ⟨⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn1)).mpr
        (by exact_mod_cast i.2)⟩, hlt⟩
    · intro h1 i hi ⟨_, hlt⟩
      exact h1 (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩) hlt
  have h_kth0 : Tendsto (fun n : ℕ ↦ P.real {ω | a n * (kthMax X n 1 ω - b n) ≤ x})
      atTop (𝓝 0) := by
    have hm := (inMaxDomainOfAttractionAlong_iff.mp h.maxDomain).2.2.2 x
      h.admissibleEVD.continuous_cdf.continuousAt
    rw [hx0] at hm
    obtain ⟨_, _, ha_pos_inv, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
    refine hm.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    have ha_pos : 0 < a n := inv_pos.mp (ha_pos_inv n hn1)
    have h_set_all : {ω : Ω | a n * (kthMax X n 1 ω - b n) ≤ x} =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (X i.1) ⁻¹' Set.Iic (threshold a b n x) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies,
        Set.mem_preimage, Set.mem_Iic]
      rw [mul_sub_le_iff_le_threshold ha_pos, kthMax_le_iff_card_gt_le X le_rfl hn1,
        Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact ⟨fun h1 i ↦ not_lt.mp fun hlt ↦ h1 (Finset.mem_univ i) hlt,
        fun h1 i _ ↦ not_lt.mpr (h1 i)⟩
    dsimp only
    rw [h_set_all, add_comm (b n), ← threshold_def, Measure.real_def]
    have hind_fin : iIndepFun (fun i : Fin n ↦ X i.1) P := h.indep.precomp Fin.val_injective
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_fin Finset.univ
        (fun _ _ ↦ measurableSet_Iic),
      ENNReal.toReal_prod]
    have hfac : ∀ i : Fin n, (P (X i.1 ⁻¹' Set.Iic (threshold a b n x))).toReal =
        cdf μ (threshold a b n x) := fun i ↦ by
      rw [← Measure.map_apply (h.measurable i.1) measurableSet_Iic,
        (h.hasLaw i.1).map_eq, ← Measure.real_def, ← cdf_eq_real]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact absurd (tendsto_nhds_unique h0_ev h_kth0) one_ne_zero

end Papers.arxiv_2312_09499
