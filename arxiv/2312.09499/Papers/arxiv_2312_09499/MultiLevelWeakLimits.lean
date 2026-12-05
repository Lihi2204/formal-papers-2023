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

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2312_09499.LevelBandProcess
import Papers.arxiv_2312_09499.MultiLevelCoupling
import Papers.arxiv_2312_09499.SingleLevelWeakLimits
import Papers.arxiv_2312_09499.WeakCoupling
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Multilevel Exceedance Process and Top Order Statistics Weak Limits (Theorems 2.4–2.5, Cor. 2.6)

Weak convergence and asymptotic independence with normalized partial sums `S_n / √n` for the
multilevel exceedance point process `\widetilde{N}_n^X` (Theorem 2.4), the joint `k` largest order
statistics `(M_n^{(1)}, ..., M_n^{(k)})` (Theorem 2.5), and the two-order-statistic bivariate law
`(M_n^{(k)}, M_n^{(l)})` (Corollary 2.6, with the required ordering hypothesis `x₂ ≤ x₁`, the
unordered limit when `x₁ < x₂`, and an explicit counterexample when `x₁ < x₂`). Also provides a
standardized Pareto(`3`) witness inhabiting `IsStandardIIDMaxDomain` in the Fréchet (`α > 2`)
regime with `cdf G 0 = 0`, confirming non-vacuity of
`exists_exceedance_not_tendsto_when_cdf_eq_zero`.

## Main declarations

- `Papers.«arxiv-2312.09499».antitoneEnvelope`,
  `Papers.«arxiv-2312.09499».jointOrderStatLimitAll`: prefix-minimum antitone threshold envelope
  and unconditional joint limit distribution `H(x_1, ..., x_k)` valid for all `x : Fin k → ℝ`.
- `Papers.«arxiv-2312.09499».theorem_2_4_multilevel_exceedance_process_indep_sum`,
  `Papers.«arxiv-2312.09499».theorem_2_4_multilevel_exceedance_process`: Theorem 2.4 for
  `\widetilde{N}_n^X` and `S_n / √n`.
- `Papers.«arxiv-2312.09499».theorem_2_5_k_largest_sum`,
  `Papers.«arxiv-2312.09499».theorem_2_5_k_largest_sum_of_antitone`: Theorem 2.5 (`\label{eq2.5}`)
  for arbitrary `x : Fin k → ℝ` and specialized to nested positive-CDF levels.
- `Papers.«arxiv-2312.09499».corollary_2_6_two_order_stats_sum`,
  `Papers.«arxiv-2312.09499».corollary_2_6_when_lt`,
  `Papers.«arxiv-2312.09499».corollary_2_6_counterexample`: Corollary 2.6 (`\label{eq2.4}`) under
  `x₂ ≤ x₁`, the true limit when `x₁ < x₂`, and an explicit counterexample to the unguarded formula.
- `Papers.«arxiv-2312.09499».exists_isStandardIIDMaxDomain_pareto_cdf_zero`: standardized
  Pareto(`3`) witness satisfying `IsStandardIIDMaxDomain` with `G = frechetMeasure 3` and
  `cdf G 0 = 0`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Theorem 2.4 (lines 169–173, proof lines 420–421):
    `theorem_2_4_multilevel_exceedance_process_indep_sum`.
  - Theorem 2.5 (`\label{eq2.5}`, lines 177–184, proof lines 423–429):
    `theorem_2_5_k_largest_sum`, `theorem_2_5_k_largest_sum_of_antitone`.
  - Corollary 2.6 (`\label{eq2.4}`, lines 189–195, proof lines 431–447):
    `corollary_2_6_two_order_stats_sum`, `corollary_2_6_when_lt`, `corollary_2_6_counterexample`.

## Formalization notes

- Corollary 2.6 (lines 189–195) omits the ordering condition `x₂ ≤ x₁` inherited from lines
  156–167; `corollary_2_6_counterexample` exhibits a counterexample on `Uniform(-√3, √3)` when
  `x₁ < x₂`, while `corollary_2_6_two_order_stats_sum` establishes the repaired statement under
  `x₂ ≤ x₁` and `corollary_2_6_when_lt` gives the limit for `x₁ < x₂`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set Topology TauCeti
  TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Nat

namespace Papers.arxiv_2312_09499

/-! ### 1. Antitone Threshold Envelope and Unconditional Joint Limit `H(x)` -/

/-- Prefix-minimum antitone envelope `x'_j = min_{i ≤ j} x_i` reducing arbitrary level tuples
`x : Fin k → ℝ` to nested thresholds without changing `{M_n^{(j+1)} ≤ u_n(x_j)}` events. -/
@[expose] def antitoneEnvelope {k : ℕ} (x : Fin k → ℝ) (j : Fin k) : ℝ :=
  (Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1)).inf'
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩ x

/-- Definitional unfolding of `antitoneEnvelope`. -/
theorem antitoneEnvelope_def {k : ℕ} (x : Fin k → ℝ) (j : Fin k) :
    antitoneEnvelope x j =
      (Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1)).inf'
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩ x := rfl

/-- `antitoneEnvelope x` is antitone on `Fin k`. -/
theorem antitone_antitoneEnvelope {k : ℕ} (x : Fin k → ℝ) : Antitone (antitoneEnvelope x) := by
  intro j₁ j₂ hj
  rw [antitoneEnvelope_def, antitoneEnvelope_def]
  refine Finset.le_inf' _ _ fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.trans hj⟩)

/-- `antitoneEnvelope x j ≤ x j` for all `j : Fin k`. -/
theorem antitoneEnvelope_le {k : ℕ} (x : Fin k → ℝ) (j : Fin k) : antitoneEnvelope x j ≤ x j := by
  rw [antitoneEnvelope_def]
  exact Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (le_rfl : j.1 ≤ j.1)⟩)

/-- `antitoneEnvelope x i ≤ x j` whenever `j ≤ i`. -/
theorem antitoneEnvelope_le_of_le {k : ℕ} (x : Fin k → ℝ) {i j : Fin k} (hji : j ≤ i) :
    antitoneEnvelope x i ≤ x j := by
  rw [antitoneEnvelope_def]
  exact Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)

/-- When `x` is already antitone, `antitoneEnvelope x = x`. -/
theorem antitoneEnvelope_eq_self {k : ℕ} {x : Fin k → ℝ} (hx : Antitone x) :
    antitoneEnvelope x = x := by
  ext j
  refine le_antisymm (antitoneEnvelope_le x j) ?_
  rw [antitoneEnvelope_def]
  refine Finset.le_inf' _ _ fun i hi ↦ ?_
  exact hx (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2)

/-- Replacing `x` by `antitoneEnvelope x` leaves the joint top-`k` order-statistic event unchanged
whenever `0 < a n` and `k ≤ n`. -/
theorem forall_mul_sub_kthMax_le_iff_antitoneEnvelope {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℕ → ℝ}
    {n k : ℕ} (ha : 0 < a n) (hkn : k ≤ n) (x : Fin k → ℝ) (ω : Ω) :
    (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ↔
      (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ antitoneEnvelope x j) := by
  constructor
  · intro hω j
    rw [antitoneEnvelope_def]
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hi).2
    have hj_lt : j.1 < k := j.2
    have hk_le := kthMax_anti_rank X (n := n) (k := i.1 + 1) (l := j.1 + 1)
      (by omega) (by omega) (by omega) ω
    have hmul : a n * (kthMax X n (j.1 + 1) ω - b n) ≤ a n * (kthMax X n (i.1 + 1) ω - b n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hk_le (b n)) ha.le
    exact hmul.trans (hω i)
  · intro hω j
    exact (hω j).trans (antitoneEnvelope_le x j)

/-- Joint limit distribution `H(x_1, ..., x_k)` of `(a_n(M_n^{(1)} - b_n), ...,
a_n(M_n^{(k)} - b_n))` for arbitrary `x : Fin k → ℝ`, returning `0` if `cdf G (min_j x_j) = 0` and
reducing to `jointOrderStatLimit G (antitoneEnvelope x)` otherwise. -/
@[expose] def jointOrderStatLimitAll (G : Measure ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  if hk : 1 ≤ k then
    if 0 < cdf G (antitoneEnvelope x ⟨k - 1, by omega⟩) then
      jointOrderStatLimit G (antitoneEnvelope x)
    else 0
  else 1

/-- Definitional unfolding of `jointOrderStatLimitAll`. -/
theorem jointOrderStatLimitAll_def (G : Measure ℝ) {k : ℕ} (x : Fin k → ℝ) :
    jointOrderStatLimitAll G x =
      if hk : 1 ≤ k then
        if 0 < cdf G (antitoneEnvelope x ⟨k - 1, by omega⟩) then
          jointOrderStatLimit G (antitoneEnvelope x)
        else 0
      else 1 := rfl

/-- When `1 ≤ k`, `Antitone x`, and `0 < cdf G (x ⟨k - 1, _⟩)`, `jointOrderStatLimitAll G x`
agrees with `jointOrderStatLimit G x`. -/
theorem jointOrderStatLimitAll_eq_jointOrderStatLimit_of_antitone (G : Measure ℝ) {k : ℕ}
    (hk : 1 ≤ k) {x : Fin k → ℝ} (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨k - 1, by omega⟩)) :
    jointOrderStatLimitAll G x = jointOrderStatLimit G x := by
  rw [jointOrderStatLimitAll_def, dite_eq_left hk, antitoneEnvelope_eq_self hx, ite_eq_left hx_pos]

/-! ### 2. Theorem 2.4: Multilevel Exceedance Process and Partial-Sum Joint Weak Limit -/

/-- Marginal weak convergence in Theorem 2.4 (`main.tex`, lines
169–173, proof lines 420–421): under `IsStandardIIDMaxDomain P X μ G a b`, `1 ≤ s`, antitone levels
`x : Fin s → ℝ`, and `0 < cdf G (x ⟨s - 1, _⟩)`, the multilevel exceedance process
`\widetilde{N}_n^X` converges weakly to `\widetilde{N}` (`thinnedMultilevelPoissonLaw G x`). -/
theorem theorem_2_4_multilevel_exceedance_process_indep_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩)) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩
        (fun ω ↦ (multilevelExceedanceProcess X a b s x n ω,
          partialSum X n ω / Real.sqrt (n : ℝ))))
      atTop
      (𝓝 ((thinnedMultilevelPoissonLaw G x).prod (gaussianReal 0 1).toProbabilityMeasure)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let P_pm : ProbabilityMeasure Ω := ⟨P, h.isProbabilityMeasure⟩
  let piPm : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ) :=
    ⟨Measure.pi (fun r : Fin s ↦
      (poissonIntervalLaw (levelIncrementIntensity G x r) :
        Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩
  let phiPm : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  obtain ⟨_, _, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  have hbase := tendsto_levelBandProcess_prod_gaussianReal h hs hx hx_pos
  change Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map P_pm
    (fun ω ↦ (fun r : Fin s ↦ levelBandProcess X a b s x n r ω,
      partialSum X n ω / Real.sqrt (n : ℝ)))) atTop (𝓝 (piPm.prod phiPm)) at hbase
  let liftProd : (Fin s → LocallyFiniteMeasure ℝ) × ℝ → LocallyFiniteMeasure (ℝ × ℝ) × ℝ :=
    Prod.map multilevelThinningLift id
  have hcont : Continuous liftProd := continuity_multilevelThinningLift.prodMap continuous_id
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hbase
    hcont.measurable (ae_of_all _ fun _ ↦ hcont.continuousAt)
  have htarget :
      (piPm.prod phiPm).map liftProd = (thinnedMultilevelPoissonLaw G x).prod phiPm := by
    apply ProbabilityMeasure.toMeasure_injective
    erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.toMeasure_prod, thinnedMultilevelPoissonLaw_def,
      ProbabilityMeasure.toMeasure_map]
    change ((piPm : Measure (Fin s → LocallyFiniteMeasure ℝ)).prod (phiPm : Measure ℝ)).map
        (Prod.map multilevelThinningLift id) =
      ((piPm : Measure (Fin s → LocallyFiniteMeasure ℝ)).map multilevelThinningLift).prod
        (phiPm : Measure ℝ)
    rw [← Measure.map_prod_map (μa := (piPm : Measure (Fin s → LocallyFiniteMeasure ℝ)))
        (μc := (phiPm : Measure ℝ)) continuity_multilevelThinningLift.measurable measurable_id,
      Measure.map_id]
  rw [htarget] at hmap
  refine hmap.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have ha_pos : 0 < a n := inv_pos.mp (ha_inv_pos n hn1)
  have hΞ_meas : Measurable (fun ω (r : Fin s) ↦ levelBandProcess X a b s x n r ω) :=
    Measurable.of_eval fun r ↦ measurable_levelBandProcess h.measurable a b s x n r
  have hT_meas : Measurable (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) :=
    (Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _
  apply ProbabilityMeasure.toMeasure_injective
  erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map hcont.measurable (hΞ_meas.prodMk hT_meas)]
  congr 1; funext ω
  exact Prod.ext (multilevelExceedanceProcess_eq_multilevelThinningLift X ha_pos hx ω).symm rfl

/-- Marginal convergence `\widetilde{N}_n^X → \widetilde{N}` in Theorem 2.4. -/
theorem theorem_2_4_multilevel_exceedance_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩)) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩
        (multilevelExceedanceProcess X a b s x n))
      atTop
      (𝓝 (thinnedMultilevelPoissonLaw G x)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let P_pm : ProbabilityMeasure Ω := ⟨P, h.isProbabilityMeasure⟩
  have hjoint := theorem_2_4_multilevel_exceedance_process_indep_sum h hs hx hx_pos
  have hfst := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hjoint
    measurable_fst (ae_of_all _ fun _ ↦ continuous_fst.continuousAt)
  have htarget : ((thinnedMultilevelPoissonLaw G x).prod
      (gaussianReal 0 1).toProbabilityMeasure).map Prod.fst =
      thinnedMultilevelPoissonLaw G x := by
    apply ProbabilityMeasure.toMeasure_injective
    erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [htarget] at hfst
  refine hfst.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst
      ((measurable_multilevelExceedanceProcess h.measurable a b s x n).prodMk
        ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _))]
  rfl

/-! ### 3. Level-Band Cylinder Weak Convergence Helper -/

private def bandCylinder {s : ℕ} (l : Fin s → ℕ) (y : ℝ) :
    Set ((Fin s → LocallyFiniteMeasure ℝ) × ℝ) :=
  {p | (∀ r : Fin s, (l r : ℝ) - 1 / 2 < (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
    (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2) ∧ p.2 ≤ y}

private lemma measurableSet_bandLeft {s : ℕ} (l : Fin s → ℕ) :
    MeasurableSet {Δ : Fin s → LocallyFiniteMeasure ℝ |
      ∀ r : Fin s, (l r : ℝ) - 1 / 2 < (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
        (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2} := by
  have h_eq : {Δ : Fin s → LocallyFiniteMeasure ℝ |
      ∀ r : Fin s, (l r : ℝ) - 1 / 2 < (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
        (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2} =
      ⋂ r : Fin s, {Δ : Fin s → LocallyFiniteMeasure ℝ |
        (l r : ℝ) - 1 / 2 < (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
          (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2} := by
    ext; simp
  rw [h_eq]
  refine MeasurableSet.iInter fun r ↦ ?_
  have hm : Measurable fun Δ : Fin s → LocallyFiniteMeasure ℝ ↦
      (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) :=
    ((Measure.measurable_coe measurableSet_Ioc).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (measurable_pi_apply r))).ennreal_toReal
  exact hm measurableSet_Ioo

private lemma measurableSet_bandCountEq {s : ℕ} (l : Fin s → ℕ) :
    MeasurableSet {Δ : Fin s → LocallyFiniteMeasure ℝ |
      ∀ r : Fin s, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞)} := by
  rw [show {Δ : Fin s → LocallyFiniteMeasure ℝ |
      ∀ r : Fin s, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞)} =
      ⋂ r : Fin s, {Δ : Fin s → LocallyFiniteMeasure ℝ |
        (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞)} by ext; simp]
  exact MeasurableSet.iInter fun r ↦
    ((Measure.measurable_coe measurableSet_Ioc).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (measurable_pi_apply r)))
      (measurableSet_singleton _)

private lemma natCast_mem_half_open_iff (c l : ℕ) :
    (l : ℝ) - 1 / 2 < (c : ℝ) ∧ (c : ℝ) < (l : ℝ) + 1 / 2 ↔ c = l := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (c : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hlt
      linarith
    · have hle : (l : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hgt
      linarith
  · rintro rfl; constructor <;> linarith

private lemma poissonIntervalLaw_frontier_null {lam : ℝ} :
    ∀ᵐ ν : LocallyFiniteMeasure ℝ ∂(poissonIntervalLaw lam : Measure (LocallyFiniteMeasure ℝ)),
      (ν : Measure ℝ) (frontier (Set.Ioc (0 : ℝ) 1)) = 0 := by
  have hpois : IsPoissonRandomMeasure
      (poissonIntervalLaw lam : Measure (LocallyFiniteMeasure ℝ))
      (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure ℝ → Measure ℝ)
      (poissonIntervalMeasure lam) :=
    Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (poissonIntervalMeasure lam)
  have hlam0 : poissonIntervalMeasure lam (frontier (Set.Ioc (0 : ℝ) 1)) = 0 := by
    rw [poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_frontier,
      frontier_Ioc zero_lt_one]
    have hnull : volume ({0, 1} : Set ℝ) = 0 := by
      rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} from by ext z; simp; tauto]
      exact measure_union_null (measure_singleton 0) (measure_singleton 1)
    rw [measure_mono_null Set.inter_subset_left hnull, smul_eq_mul, mul_zero]
  have hae := hpois.ae_natCast_natFloor_eq measurableSet_frontier
    (by rw [hlam0]; exact ENNReal.zero_lt_top)
  have hlaw := hpois.hasLaw_natFloor measurableSet_frontier
    (by rw [hlam0]; exact ENNReal.zero_lt_top)
  rw [hlam0, ENNReal.toNNReal_zero, poissonMeasure_zero] at hlaw
  let cnt : LocallyFiniteMeasure ℝ → ℕ :=
    fun ν ↦ ⌊((ν : Measure ℝ) (frontier (Set.Ioc 0 1))).toNNReal⌋₊
  have hcnt_m : Measurable cnt :=
    ((Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
      ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe measurableSet_frontier).comp
        LocallyFiniteMeasure.measurable_toMeasure)
  have h0 : ∀ᵐ ν ∂(poissonIntervalLaw lam : Measure (LocallyFiniteMeasure ℝ)), cnt ν = 0 := by
    rw [ae_iff, show {ν | ¬ cnt ν = 0} = cnt ⁻¹' ({0} : Set ℕ)ᶜ by ext; simp,
      ← Measure.map_apply hcnt_m (measurableSet_singleton 0).compl, hlaw.map_eq]
    simp
  filter_upwards [hae, h0] with ν h1 h2
  rw [← h1]; dsimp only [cnt] at h2; rw [h2, Nat.cast_zero]

private lemma poissonIntervalLaw_real_Ioc_eq {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    ((poissonIntervalLaw lam : ProbabilityMeasure (LocallyFiniteMeasure ℝ)) :
      Measure (LocallyFiniteMeasure ℝ)).real
        {ν : LocallyFiniteMeasure ℝ | (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (m : ℝ≥0∞)} =
      Real.exp (-lam) * lam ^ m / (m ! : ℝ) := by
  let μ₀ : Measure (LocallyFiniteMeasure ℝ) :=
    (poissonIntervalLaw lam : Measure (LocallyFiniteMeasure ℝ))
  have hpois : IsPoissonRandomMeasure μ₀
      (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure ℝ → Measure ℝ)
      (poissonIntervalMeasure lam) :=
    Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (poissonIntervalMeasure lam)
  have hlaw := hpois.hasLaw_natFloor (A := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc (measure_lt_top _ _)
  have hae := hpois.ae_natCast_natFloor_eq (A := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
    (measure_lt_top _ _)
  have hlam_eq : (poissonIntervalMeasure lam (Set.Ioc (0 : ℝ) 1)).toNNReal = lam.toNNReal := by
    rw [poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_self, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one,
      ENNReal.ofReal, ENNReal.toNNReal_coe]
  rw [hlam_eq] at hlaw
  have h_ae_set : μ₀ {ν : LocallyFiniteMeasure ℝ |
      (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (m : ℝ≥0∞)} =
      μ₀ {ν : LocallyFiniteMeasure ℝ |
        ⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊ = m} := by
    refine measure_congr (hae.mono fun ν hν ↦ ?_)
    change ((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (m : ℝ≥0∞)) ↔
      (⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊ = m)
    conv_lhs => rw [← hν]
    rw [Nat.cast_inj]
  rw [Measure.real_def, h_ae_set]
  let cnt : LocallyFiniteMeasure ℝ → ℕ := fun ν ↦ ⌊((ν : Measure ℝ) (Set.Ioc 0 1)).toNNReal⌋₊
  have hcnt_m : Measurable cnt :=
    ((Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
      ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe measurableSet_Ioc).comp LocallyFiniteMeasure.measurable_toMeasure)
  change (μ₀ (cnt ⁻¹' {m})).toReal = _
  rw [← Measure.map_apply hcnt_m (measurableSet_singleton m), hlaw.map_eq, ← Measure.real_def,
    poissonMeasure_real_singleton, Real.coe_toNNReal lam hlam]

private lemma tendsto_levelBandProcess_cylinder_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩)) (l : Fin s → ℕ) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        (∀ r : Fin s, (levelBandProcess X a b s x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) =
          (l r : ℝ≥0∞)) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 ((Measure.pi (fun r : Fin s ↦
        (poissonIntervalLaw (levelIncrementIntensity G x r) :
          Measure (LocallyFiniteMeasure ℝ)))).real
          {Δ : Fin s → LocallyFiniteMeasure ℝ |
            ∀ r : Fin s, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞)} *
        cdf (gaussianReal 0 1) y)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure G := h.admissibleEVD.isNonDegenerateLaw.toIsProbabilityMeasure
  let lam := levelIncrementIntensity G x
  let piLawPm : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ) :=
    ⟨Measure.pi (fun r : Fin s ↦
      (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩
  let phiPm : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  let ν₀ : ProbabilityMeasure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ) := piLawPm.prod phiPm
  have hjoint := tendsto_levelBandProcess_prod_gaussianReal h hs hx hx_pos
  change Tendsto _ atTop (𝓝 ν₀) at hjoint
  have hfr_null : (ν₀ : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))
      (frontier (bandCylinder l y)) = 0 := by
    let B₀ : Set ((Fin s → LocallyFiniteMeasure ℝ) × ℝ) :=
      {p | p.2 = y} ∪
        (⋃ r : Fin s, {p | (p.1 r : Measure ℝ) (frontier (Set.Ioc (0 : ℝ) 1)) ≠ 0}) ∪
        (⋃ r : Fin s, {p | ¬ ∃ c : ℕ, (p.1 r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞)})
    have hsub : frontier (bandCylinder l y) ⊆ B₀ := by
      intro p hp
      by_contra hnot
      simp only [B₀, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_not] at hnot
      rcases hnot with ⟨⟨hpy, hfr⟩, hnat⟩
      have hIoc_comp : IsCompact (closure (Set.Ioc (0 : ℝ) 1)) :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
          (isClosed_Icc.closure_subset_iff.mpr Set.Ioc_subset_Icc_self)
      have hcont : ∀ r : Fin s,
          ContinuousAt (fun q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ ↦
            (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)) p := fun r ↦
        (LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier tendsto_id measurableSet_Ioc
          hIoc_comp (hfr r)).comp ((continuous_apply r).comp continuous_fst).continuousAt
      rcases lt_or_gt_of_ne hpy with hlt_y | hgt_y
      · by_cases hmem : ∀ r : Fin s,
            (l r : ℝ) - 1 / 2 < (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
            (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2
        · have hnhds_r : ∀ r : Fin s,
              {q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ |
                (l r : ℝ) - 1 / 2 < (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
                (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2} ∈ 𝓝 p :=
            fun r ↦ (hcont r) (Ioo_mem_nhds (hmem r).1 (hmem r).2)
          have hnhds_all : bandCylinder l y ∈ 𝓝 p := by
            have h1 : {q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ | q.2 < y} ∈ 𝓝 p :=
              (isOpen_Iio.preimage continuous_snd).mem_nhds hlt_y
            have h2 : (⋂ r : Fin s, {q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ |
                (l r : ℝ) - 1 / 2 < (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
                (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2}) ∈ 𝓝 p :=
              Filter.iInter_mem.mpr hnhds_r
            exact Filter.mem_of_superset (Filter.inter_mem h2 h1) fun q ⟨hq1, hq2⟩ ↦
              ⟨fun r ↦ Set.mem_iInter.mp hq1 r, hq2.le⟩
          exact hp.2 (mem_interior_iff_mem_nhds.mpr hnhds_all)
        · push Not at hmem
          obtain ⟨r, hr⟩ := hmem
          have hEx : ∃ c : ℕ, (p.1 r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞) := by
            by_contra hc; exact hnat r fun c hc' ↦ hc ⟨c, hc'⟩
          obtain ⟨c, hc⟩ := hEx
          have hreal_c : (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) = (c : ℝ) := by
            rw [Measure.real_def, hc, ENNReal.toReal_natCast]
          have hne_c : c ≠ l r := fun hceq ↦ by
            have hlt1 : (l r : ℝ) - 1 / 2 < (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) := by
              rw [hreal_c, hceq]; linarith
            have hle2 := hr hlt1
            rw [hreal_c, hceq] at hle2; linarith
          rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
          · have hlt_r : (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) - 1 / 2 := by
              rw [hreal_c]; have : (c : ℝ) + 1 ≤ (l r : ℝ) := by exact_mod_cast hlt_c
              linarith
            have hU : {q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ |
                (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) - 1 / 2} ∈ 𝓝 p :=
              (hcont r) (Iio_mem_nhds hlt_r)
            obtain ⟨q, hqU, hqS⟩ := mem_closure_iff_nhds.mp hp.1 _ hU
            exact not_lt_of_gt hqU (hqS.1 r).1
          · have hgt_r : (l r : ℝ) + 1 / 2 < (p.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) := by
              rw [hreal_c]; have : (l r : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hgt_c
              linarith
            have hU : {q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ |
                (l r : ℝ) + 1 / 2 < (q.1 r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)} ∈ 𝓝 p :=
              (hcont r) (Ioi_mem_nhds hgt_r)
            obtain ⟨q, hqU, hqS⟩ := mem_closure_iff_nhds.mp hp.1 _ hU
            exact not_lt_of_gt hqU (hqS.1 r).2
      · have hU : {q : (Fin s → LocallyFiniteMeasure ℝ) × ℝ | y < q.2} ∈ 𝓝 p :=
          (isOpen_Ioi.preimage continuous_snd).mem_nhds hgt_y
        obtain ⟨q, hqU, hqS⟩ := mem_closure_iff_nhds.mp hp.1 _ hU
        exact not_lt_of_ge hqS.2 hqU
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · have : NullSingletonClass (gaussianReal 0 1 : Measure ℝ) :=
        nullSingletonClass_gaussianReal one_ne_zero
      rw [show {p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ | p.2 = y} =
          (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ ({y} : Set ℝ) by ext; simp,
        ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
      simp [phiPm]
    · refine measure_iUnion_null fun r ↦ ?_
      have h_eq : {p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ |
          (p.1 r : Measure ℝ) (frontier (Set.Ioc (0 : ℝ) 1)) ≠ 0} =
          Prod.fst ⁻¹' (Function.eval r ⁻¹' {ν : LocallyFiniteMeasure ℝ |
            (ν : Measure ℝ) (frontier (Set.Ioc (0 : ℝ) 1)) ≠ 0}) := rfl
      rw [h_eq, ProbabilityMeasure.toMeasure_prod, measurePreserving_fst.measure_preimage]
      · refine Measure.pi_eval_preimage_null _ ?_
        simpa [ae_iff] using (poissonIntervalLaw_frontier_null (lam := lam r))
      · exact ((measurable_pi_apply r) ((Measure.measurable_coe measurableSet_frontier).comp
          LocallyFiniteMeasure.measurable_toMeasure
            (measurableSet_singleton 0).compl)).nullMeasurableSet
    · refine measure_iUnion_null fun r ↦ ?_
      have h_eq : {p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ |
          ¬ ∃ c : ℕ, (p.1 r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞)} =
          Prod.fst ⁻¹' (Function.eval r ⁻¹' {ν : LocallyFiniteMeasure ℝ |
            ¬ ∃ c : ℕ, (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞)}) := rfl
      have hmeas_nat : MeasurableSet {ν : LocallyFiniteMeasure ℝ |
          ¬ ∃ c : ℕ, (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞)} := by
        rw [show {ν : LocallyFiniteMeasure ℝ |
            ¬ ∃ c : ℕ, (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞)} =
            (⋃ c : ℕ, {ν : LocallyFiniteMeasure ℝ |
              (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞)})ᶜ by ext; simp]
        exact (MeasurableSet.iUnion fun c ↦ ((Measure.measurable_coe measurableSet_Ioc).comp
          LocallyFiniteMeasure.measurable_toMeasure) (measurableSet_singleton _)).compl
      rw [h_eq, ProbabilityMeasure.toMeasure_prod, measurePreserving_fst.measure_preimage]
      · refine Measure.pi_eval_preimage_null _ ?_
        have hpois := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw
          (poissonIntervalMeasure (lam r))
        have h1 := hpois.ae_exists_eq_natCast (A := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
          (measure_lt_top _ _)
        rw [← poissonIntervalLaw_def] at h1
        simpa [ae_iff] using h1
      · exact ((measurable_pi_apply r) hmeas_nat).nullMeasurableSet
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hjoint
    (by simpa [ProbabilityMeasure.coe_mk] using hfr_null)
  have hport_r := (NNReal.continuous_coe.tendsto _).comp hport
  have htarget_eq : (ν₀ (bandCylinder l y) : ℝ) =
      (piLawPm : Measure (Fin s → LocallyFiniteMeasure ℝ)).real
        {Δ : Fin s → LocallyFiniteMeasure ℝ |
          ∀ r : Fin s, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞)} *
      cdf (gaussianReal 0 1) y := by
    have hcyl_prod : bandCylinder l y =
        {Δ : Fin s → LocallyFiniteMeasure ℝ |
          ∀ r : Fin s, (l r : ℝ) - 1 / 2 < (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
            (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2} ×ˢ Set.Iic y := rfl
    change ((ν₀ : Measure _) (bandCylinder l y)).toReal = _
    rw [hcyl_prod, ProbabilityMeasure.toMeasure_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, show (phiPm : Measure ℝ) = gaussianReal 0 1 from rfl,
      ← cdf_eq_real]
    congr 1
    have hae_pi : ∀ᵐ Δ ∂(piLawPm : Measure (Fin s → LocallyFiniteMeasure ℝ)),
        ∀ r : Fin s, ∃ c : ℕ, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞) := by
      rw [ae_all_iff]; intro r
      have hpois := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw
        (poissonIntervalMeasure (lam r))
      have h1 := hpois.ae_exists_eq_natCast (A := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
        (measure_lt_top _ _)
      rw [← poissonIntervalLaw_def] at h1
      dsimp only [piLawPm, ProbabilityMeasure.coe_mk]
      exact (measurePreserving_eval
        (fun q : Fin s ↦ (poissonIntervalLaw (lam q) : Measure (LocallyFiniteMeasure ℝ)))
        r).quasiMeasurePreserving.ae h1
    rw [Measure.real_def, Measure.real_def]; congr 1
    refine measure_congr (hae_pi.mono fun Δ hΔ ↦ ?_)
    change (∀ r : Fin s, (l r : ℝ) - 1 / 2 < (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∧
      (Δ r : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) < (l r : ℝ) + 1 / 2) ↔
      (∀ r : Fin s, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞))
    refine forall_congr' fun r ↦ ?_
    obtain ⟨c, hc⟩ := hΔ r
    rw [Measure.real_def, hc, ENNReal.toReal_natCast, natCast_mem_half_open_iff, Nat.cast_inj]
  rw [htarget_eq] at hport_r
  refine hport_r.congr fun n ↦ ?_
  let P_pm : ProbabilityMeasure Ω := ⟨P, h.isProbabilityMeasure⟩
  change ((P_pm.map (fun ω ↦ (fun r : Fin s ↦ levelBandProcess X a b s x n r ω,
      partialSum X n ω / Real.sqrt (n : ℝ)))).toMeasure (bandCylinder l y)).toReal = _
  have hband_meas : MeasurableSet (bandCylinder l y) :=
    (measurableSet_bandLeft l).prod measurableSet_Iic
  have hS_meas : Measurable (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) :=
    (Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _
  rw [ProbabilityMeasure.toMeasure_map P_pm,
    Measure.map_apply
      ((Measurable.of_eval fun r ↦ measurable_levelBandProcess h.measurable a b s x n r).prodMk
        hS_meas)
      hband_meas,
    ← Measure.real_def]
  congr 1; ext ω; simp only [Set.mem_preimage, bandCylinder, Set.mem_ofPred_eq]
  refine and_congr_left' (forall_congr' fun r ↦ ?_)
  have hnat_n : ∃ c : ℕ, (levelBandProcess X a b s x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) =
      (c : ℝ≥0∞) := by
    classical
    rw [coe_levelBandProcess, levelBandMeasure_apply]; exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hnat_n
  rw [Measure.real_def, hc, ENNReal.toReal_natCast, natCast_mem_half_open_iff, Nat.cast_inj]

/-! ### 4. Theorem 2.5: Joint `k` Largest Order Statistics and Partial Sum -/

private lemma tendsto_finset_sum_mw {α ι : Type*} {f : Filter α}
    (s : Finset ι) {g : ι → α → ℝ} {l : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) f (𝓝 (l i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) f (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- When `1 ≤ k`, `Antitone x`, and `0 < cdf G (x ⟨k - 1, _⟩)`, `(a_n(M_n^{(1)} - b_n), ...,
a_n(M_n^{(k)} - b_n), S_n / √n)` converges jointly at `(x, y)` to
`jointOrderStatLimit G x * Φ(y)`. -/
theorem theorem_2_5_k_largest_sum_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨k - 1, by omega⟩)) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 (jointOrderStatLimit G x * cdf (gaussianReal 0 1) y)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure G := h.admissibleEVD.isNonDegenerateLaw.toIsProbabilityMeasure
  obtain ⟨_, _, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  let lam := levelIncrementIntensity G x
  let piLaw : Measure (Fin k → LocallyFiniteMeasure ℝ) :=
    Measure.pi fun r : Fin k ↦ (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))
  let L_fin : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.range k).filter fun l ↦
      ∀ j : Fin k, (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ j.1), l r) ≤ j.1
  have hl_mem : ∀ l : Fin k → ℕ, l ∈ L_fin ↔
      ∀ j : Fin k, (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ j.1), l r) ≤ j.1 := by
    intro l; simp only [L_fin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨fun r ↦ ?_, h1⟩⟩
    have hr := h1 ⟨k - 1, by omega⟩
    dsimp only at hr
    have hsingle : l r ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin k ↦ q.1 ≤ k - 1), l q :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by have := r.2; omega⟩)
    omega
  have h_sum_cyl : Tendsto (fun n : ℕ ↦ ∑ l ∈ L_fin,
      P.real {ω | (∀ r : Fin k, (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc 0 1) =
        (l r : ℝ≥0∞)) ∧ partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 (∑ l ∈ L_fin, piLaw.real {Δ : Fin k → LocallyFiniteMeasure ℝ |
        ∀ r : Fin k, (Δ r : Measure ℝ) (Set.Ioc 0 1) = (l r : ℝ≥0∞)} *
        cdf (gaussianReal 0 1) y)) :=
    tendsto_finset_sum_mw L_fin fun l _ ↦ tendsto_levelBandProcess_cylinder_sum h hk hx hx_pos l y
  have hae_pi : ∀ᵐ Δ ∂piLaw,
      ∀ r : Fin k, ∃ c : ℕ, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (c : ℝ≥0∞) := by
    rw [ae_all_iff]; intro r
    have hpois := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw
      (poissonIntervalMeasure (lam r))
    have h1 := hpois.ae_exists_eq_natCast (A := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
      (measure_lt_top _ _)
    rw [← poissonIntervalLaw_def] at h1
    exact (measurePreserving_eval
      (fun q : Fin k ↦ (poissonIntervalLaw (lam q) : Measure (LocallyFiniteMeasure ℝ)))
      r).quasiMeasurePreserving.ae h1
  have hpi_sum : (∑ l ∈ L_fin, piLaw.real {Δ : Fin k → LocallyFiniteMeasure ℝ |
      ∀ r : Fin k, (Δ r : Measure ℝ) (Set.Ioc 0 1) = (l r : ℝ≥0∞)}) =
      jointOrderStatLimit G x := by
    let E_pi : Set (Fin k → LocallyFiniteMeasure ℝ) := {Δ |
      ∀ j : Fin k, (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ j.1),
        (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)) ≤ (j.1 : ℝ≥0∞)}
    let C_pi : (Fin k → ℕ) → Set (Fin k → LocallyFiniteMeasure ℝ) := fun l ↦
      {Δ | ∀ r : Fin k, (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = (l r : ℝ≥0∞)}
    have h_ae_eq : piLaw E_pi = piLaw (⋃ l ∈ L_fin, C_pi l) := by
      refine measure_congr (hae_pi.mono fun Δ hΔ ↦ ?_)
      choose c hc using hΔ
      change (Δ ∈ E_pi) ↔ (Δ ∈ ⋃ l ∈ L_fin, C_pi l)
      simp only [E_pi, C_pi, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      simp_rw [hc, ← Nat.cast_sum, Nat.cast_le]
      constructor
      · intro hle
        exact ⟨c, (hl_mem c).mpr hle, fun _ ↦ rfl⟩
      · rintro ⟨l, _, hl⟩ j
        have hcl : ∀ r, c r = l r := fun r ↦ Nat.cast_injective (hl r)
        simpa [hcl] using (hl_mem l).mp ‹_› j
    have hdisj : Pairwise (Disjoint on C_pi) := by
      intro l₁ l₂ hne; rw [Function.onFun, Set.disjoint_left]; intro Δ h1 h2
      apply hne; funext r; exact Nat.cast_injective ((h1 r).symm.trans (h2 r))
    rw [jointOrderStatLimit_def]; change (∑ l ∈ L_fin, piLaw.real (C_pi l)) = piLaw.real E_pi
    rw [← measureReal_biUnion_finset (fun l₁ _ l₂ _ hne ↦ hdisj hne)
      (fun l _ ↦ measurableSet_bandCountEq l), Measure.real_def, Measure.real_def, h_ae_eq]
  rw [← Finset.sum_mul, hpi_sum] at h_sum_cyl
  refine h_sum_cyl.congr' (eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩)
  have hn1 : 1 ≤ n := lt_of_lt_of_le (by omega) hkn
  have ha_pos : 0 < a n := inv_pos.mp (ha_inv_pos n hn1)
  let C_n : (Fin k → ℕ) → Set Ω := fun l ↦ {ω |
    (∀ r : Fin k, (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc 0 1) = (l r : ℝ≥0∞)) ∧
      partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
  have hC_meas : ∀ l : Fin k → ℕ, MeasurableSet (C_n l) := fun l ↦ by
    have h1 : MeasurableSet {ω : Ω | ∀ r : Fin k,
        (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc 0 1) = (l r : ℝ≥0∞)} := by
      rw [show {ω : Ω | ∀ r : Fin k,
          (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc 0 1) = (l r : ℝ≥0∞)} =
          ⋂ r : Fin k, {ω : Ω |
            (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc 0 1) = (l r : ℝ≥0∞)} by
          ext; simp]
      exact MeasurableSet.iInter fun r ↦
        ((Measure.measurable_coe measurableSet_Ioc).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_levelBandProcess h.measurable a b k x n r))) (measurableSet_singleton _)
    exact h1.inter (((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
      h.measurable i).div_const _) measurableSet_Iic)
  have hC_disj : Pairwise (Disjoint on C_n) := by
    intro l₁ l₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    apply hne; funext r; exact Nat.cast_injective ((h1.1 r).symm.trans (h2.1 r))
  have h_set_eq : {ω : Ω | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
      partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} = ⋃ l ∈ L_fin, C_n l := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, C_n]
    rw [forall_mul_sub_kthMax_le_iff_levelBandProcess X ha_pos hk hkn hx ω]
    have hc : ∀ r : Fin k, ∃ c : ℕ,
        (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc 0 1) = (c : ℝ≥0∞) := fun r ↦ by
      rw [coe_levelBandProcess, levelBandMeasure_apply]; exact ⟨_, rfl⟩
    choose c hc using hc
    simp_rw [hc, ← Nat.cast_sum, Nat.cast_le, Nat.cast_inj]
    constructor
    · rintro ⟨hle, hSy⟩
      exact ⟨c, (hl_mem c).mpr hle, fun _ ↦ rfl, hSy⟩
    · rintro ⟨l, hl, hcl, hSy⟩
      exact ⟨fun j ↦ by simpa [hcl] using (hl_mem l).mp hl j, hSy⟩
  dsimp only; rw [h_set_eq, measureReal_biUnion_finset (fun l₁ _ l₂ _ hne ↦ hC_disj hne)
    (fun l _ ↦ hC_meas l)]

/-- **Theorem 2.5** (`\label{eq2.5}`, `main.tex`, lines 177–184,
proof lines 423–429): for any `1 ≤ k` and arbitrary `x : Fin k → ℝ`, `y : ℝ`,
`P(a_n (M_n^{(1)} - b_n) ≤ x_0, ..., a_n (M_n^{(k)} - b_n) ≤ x_{k-1}, S_n / √n ≤ y)` converges to
`jointOrderStatLimitAll G x * Φ(y)`. -/
theorem theorem_2_5_k_largest_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 (jointOrderStatLimitAll G x * cdf (gaussianReal 0 1) y)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure G := h.admissibleEVD.isNonDegenerateLaw.toIsProbabilityMeasure
  obtain ⟨_, _, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  let x' := antitoneEnvelope x
  have hx' : Antitone x' := antitone_antitoneEnvelope x
  have hev : ∀ᶠ n : ℕ in atTop,
      P.real {ω | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} =
      P.real {ω | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x' j) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := by
    filter_upwards [eventually_ge_atTop k] with n hkn
    have ha_pos : 0 < a n := inv_pos.mp (ha_inv_pos n (by omega))
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    exact and_congr_left' (forall_mul_sub_kthMax_le_iff_antitoneEnvelope X ha_pos hkn x ω)
  by_cases hx_pos : 0 < cdf G (x' ⟨k - 1, by omega⟩)
  · rw [jointOrderStatLimitAll_def, dite_eq_left hk, ite_eq_left hx_pos]
    exact (theorem_2_5_k_largest_sum_of_antitone h hk hx' hx_pos y).congr'
      (hev.mono fun _ h1 ↦ h1.symm)
  · have hG0 : cdf G (x' ⟨k - 1, by omega⟩) = 0 :=
      le_antisymm (not_lt.mp hx_pos) (cdf_nonneg G _)
    rw [jointOrderStatLimitAll_def, dite_eq_left hk, ite_eq_right hx_pos, zero_mul]
    have h_kth := theorem_2_3_kth_max_sum h hk (x' ⟨k - 1, by omega⟩) y
    rw [hG0, zero_mul, zero_mul] at h_kth
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_kth
    filter_upwards [hev] with n hn_eq
    rw [hn_eq]
    refine measureReal_mono fun ω hω ↦ ?_
    have hlast := hω.1 ⟨k - 1, by omega⟩
    dsimp only at hlast
    rw [Nat.sub_add_cancel hk] at hlast
    exact ⟨hlast, hω.2⟩

private lemma measurable_kthMax_mw {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (r l : ℕ) : Measurable (kthMax X r l) := by
  change Measurable fun ω ↦ kthMax X r l ω; simp_rw [kthMax_def]; split_ifs with hl
  · exact (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ hX i.1)
  · exact measurable_const

/-- Marginal weak convergence in Theorem 2.5: `jointOrderStatLimitAll G x` is the joint limit
distribution `H(x_1, ..., x_k)` of `(a_n (M_n^{(1)} - b_n), ..., a_n (M_n^{(k)} - b_n))`. -/
theorem tendsto_k_largest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | ∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j})
      atTop
      (𝓝 (jointOrderStatLimitAll G x)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let A : ℕ → Set Ω := fun n ↦ {ω | ∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    rw [show A n = ⋂ j : Fin k, {ω | a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j} by
      ext; simp [A]]
    exact MeasurableSet.iInter fun j ↦
      (((measurable_kthMax_mw h.measurable n (j.1 + 1)).sub_const _).const_mul _) measurableSet_Iic
  have hS_meas : ∀ n : ℕ, Measurable (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) := fun n ↦
    (Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _
  rw [Metric.tendsto_nhds]; intro ε hε
  have hmin_pos : 0 < min (ε / 4) (1 / 2) := lt_min (by positivity) (by norm_num)
  obtain ⟨y, hy⟩ := eventually_atTop.mp ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (Ioi_mem_nhds (by linarith : 1 - min (ε / 4) (1 / 2) < 1)))
  have hΦy_le : cdf (gaussianReal 0 1) y ≤ 1 := cdf_le_one _ _
  have hy0 := hy y le_rfl
  have hΦy_ge : 1 - ε / 4 < cdf (gaussianReal 0 1) y := by linarith [min_le_left (ε / 4) (1 / 2)]
  have h_joint := Metric.tendsto_nhds.mp (theorem_2_5_k_largest_sum h hk x y)
    (ε / 4) (by positivity)
  have h_clt := Metric.tendsto_nhds.mp (tendsto_prob_partialSum_div_sqrt_gt h y)
    (ε / 4) (by positivity)
  filter_upwards [h_joint, h_clt] with n hn_j hn_gt
  have hcompl_S : P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} =
      1 - P.real {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := by
    have hset : {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} =
        ((fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) ⁻¹' Set.Iic y)ᶜ := by
      ext ω; simp [not_le]
    rw [hset, probReal_compl_eq_one_sub ((hS_meas n) measurableSet_Iic)]
    rfl
  have h_split : P.real (A n) =
      P.real (A n ∩ {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}) +
      P.real (A n ∩ {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}) := by
    have hdisj : Disjoint (A n ∩ {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
        (A n ∩ {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        not_lt_of_ge (show partialSum X n ω / Real.sqrt (n : ℝ) ≤ y from h1.2) h2.2
    rw [← measureReal_union hdisj ((hA_meas n).inter ((hS_meas n) measurableSet_Ioi))
      (measure_ne_top _ _) (measure_ne_top _ _)]
    congr 1; ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hA ↦ (le_or_gt (partialSum X n ω / Real.sqrt (n : ℝ)) y).elim
      (fun h1 ↦ Or.inl ⟨hA, h1⟩) (fun h2 ↦ Or.inr ⟨hA, h2⟩), fun h1 ↦ h1.elim And.left And.left⟩
  have hA_inter_eq : A n ∩ {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} =
      {ω | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := rfl
  rw [hA_inter_eq] at h_split
  have h_gt_le : P.real (A n ∩ {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}) ≤
      P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} :=
    measureReal_mono Set.inter_subset_right
  have hH_le1 : jointOrderStatLimitAll G x ≤ 1 := by
    rw [jointOrderStatLimitAll_def, dite_eq_left hk]
    split_ifs
    · rw [jointOrderStatLimit_def, Measure.real_def]
      calc ((Measure.pi fun r : Fin k ↦ (poissonIntervalLaw _ :
              Measure (LocallyFiniteMeasure ℝ))) _).toReal
          ≤ ((Measure.pi fun r : Fin k ↦ (poissonIntervalLaw _ :
              Measure (LocallyFiniteMeasure ℝ))) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
    · exact zero_le_one
  have hH_nn : 0 ≤ jointOrderStatLimitAll G x := by
    rw [jointOrderStatLimitAll_def, dite_eq_left hk]
    split_ifs
    · rw [jointOrderStatLimit_def]; exact measureReal_nonneg
    · exact le_rfl
  rw [Real.dist_eq] at hn_j hn_gt ⊢
  obtain ⟨h1, h2⟩ := abs_lt.mp hn_j
  obtain ⟨_, h4⟩ := abs_lt.mp hn_gt
  have htail_nn : 0 ≤ P.real (A n ∩ {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}) :=
    measureReal_nonneg
  have hH_gap : jointOrderStatLimitAll G x * (1 - cdf (gaussianReal 0 1) y) < ε / 4 := by
    nlinarith
  rw [mul_sub, mul_one] at hH_gap
  have hH_mul_le : jointOrderStatLimitAll G x * cdf (gaussianReal 0 1) y ≤
      jointOrderStatLimitAll G x := mul_le_of_le_one_right hH_nn hΦy_le
  change |P.real (A n) - jointOrderStatLimitAll G x| < ε
  rw [abs_lt]; constructor <;> linarith

/-! ### 5. Corollary 2.6: Bivariate Order Statistics, Repair, and Counterexample -/

/-- **Corollary 2.6 (repaired with `x₂ ≤ x₁`)** (`\label{eq2.4}`,
`main.tex`, lines 189–195, proof lines 431–447): for fixed
`1 ≤ k < l` and `x₂ ≤ x₁`, `y : ℝ`,
`P(a_n (M_n^{(k)} - b_n) ≤ x₁, a_n (M_n^{(l)} - b_n) ≤ x₂, S_n / √n ≤ y)` converges to
`∑_{i=0}^{k-1} ∑_{j=i}^{l-1} G(x₂) (-log G(x₁))^i (-log G(x₂) + log G(x₁))^{j-i}`
`/ (i! (j-i)!) Φ(y)`. -/
theorem corollary_2_6_two_order_stats_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l)
    {x₁ x₂ : ℝ} (hx : x₂ ≤ x₁) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        a n * (kthMax X n k ω - b n) ≤ x₁ ∧
        a n * (kthMax X n l ω - b n) ≤ x₂ ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 ((∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico i l,
        cdf G x₂ * ((-Real.log (cdf G x₁)) ^ i *
          (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) /
          ((i ! : ℝ) * ((j - i)! : ℝ)))) * cdf (gaussianReal 0 1) y)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure G := h.admissibleEVD.isNonDegenerateLaw.toIsProbabilityMeasure
  obtain ⟨_, _, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  by_cases hx2_pos : 0 < cdf G x₂
  · let x : Fin 2 → ℝ := ![x₁, x₂]
    have hx_anti : Antitone x := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [x]
      · exact le_rfl
      · exact hx
      · exact absurd (show (1 : ℕ) ≤ 0 from hij) (by decide)
      · exact le_rfl
    have hx_pos : 0 < cdf G (x ⟨2 - 1, by omega⟩) := by simpa [x] using hx2_pos
    have hx1_pos : 0 < cdf G x₁ := hx2_pos.trans_le (monotone_cdf G hx)
    let lam := levelIncrementIntensity G x
    have hlam0 : lam 0 = -Real.log (cdf G x₁) := by simp [lam, levelIncrementIntensity_def, x]
    have hlam1 : lam 1 = -Real.log (cdf G x₂) - (-Real.log (cdf G x₁)) := by
      simp [lam, levelIncrementIntensity_def, x]
    have hlam_nn : ∀ r : Fin 2, 0 ≤ lam r :=
      levelIncrementIntensity_nonneg (by omega) hx_anti hx_pos
    let P_pairs : Finset (ℕ × ℕ) :=
      (Finset.range k).biUnion fun i ↦ (Finset.Ico i l).image fun j ↦ (i, j - i)
    let pairFin : ℕ × ℕ → Fin 2 → ℕ := fun q ↦ ![q.1, q.2]
    have hpairs_eq : (∑ p ∈ P_pairs,
        (Measure.pi (fun r : Fin 2 ↦
          (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ)))).real
          {Δ : Fin 2 → LocallyFiniteMeasure ℝ |
            ∀ r : Fin 2, (Δ r : Measure ℝ) (Set.Ioc 0 1) = (pairFin p r : ℝ≥0∞)} *
          cdf (gaussianReal 0 1) y) =
        (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico i l,
          cdf G x₂ * ((-Real.log (cdf G x₁)) ^ i *
            (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) /
            ((i ! : ℝ) * ((j - i)! : ℝ)))) * cdf (gaussianReal 0 1) y := by
      rw [← Finset.sum_mul]; congr 1
      dsimp only [P_pairs]
      rw [Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
        rcases Finset.mem_image.mp hq1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hq2 with ⟨_, _, hqeq⟩
        exact hne (Prod.ext_iff.mp hqeq).1.symm)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have hj1 := (Finset.mem_Ico.mp hj₁).1
        have hj2 := (Finset.mem_Ico.mp hj₂).1
        have hsub := (Prod.ext_iff.mp heq).2
        omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hset_pi : {Δ : Fin 2 → LocallyFiniteMeasure ℝ |
          ∀ r : Fin 2, (Δ r : Measure ℝ) (Set.Ioc 0 1) = (pairFin (i, j - i) r : ℝ≥0∞)} =
          Set.univ.pi fun r : Fin 2 ↦ {ν : LocallyFiniteMeasure ℝ |
            (ν : Measure ℝ) (Set.Ioc 0 1) = (pairFin (i, j - i) r : ℝ≥0∞)} := by
        ext Δ; simp
      rw [hset_pi, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
      have hf0 := poissonIntervalLaw_real_Ioc_eq (hlam_nn 0) i
      have hf1 := poissonIntervalLaw_real_Ioc_eq (hlam_nn 1) (j - i)
      simp only [pairFin, Matrix.cons_val_zero, Matrix.cons_val_one, ← Measure.real_def]
        at hf0 hf1 ⊢
      rw [hf0, hf1, hlam0, hlam1]
      have hexp : Real.exp (-(-Real.log (cdf G x₁))) *
          Real.exp (-(-Real.log (cdf G x₂) - (-Real.log (cdf G x₁)))) = cdf G x₂ := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_log hx2_pos
      calc (Real.exp (-(-Real.log (cdf G x₁))) * (-Real.log (cdf G x₁)) ^ i / (i ! : ℝ)) *
            (Real.exp (-(-Real.log (cdf G x₂) - (-Real.log (cdf G x₁)))) *
              (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) / ((j - i)! : ℝ))
          = (Real.exp (-(-Real.log (cdf G x₁))) *
              Real.exp (-(-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))))) *
              ((-Real.log (cdf G x₁)) ^ i *
                (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) /
                ((i ! : ℝ) * ((j - i)! : ℝ))) := by ring
        _ = cdf G x₂ * ((-Real.log (cdf G x₁)) ^ i *
              (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) /
              ((i ! : ℝ) * ((j - i)! : ℝ))) := by rw [hexp]
    have h_sum := tendsto_finset_sum_mw P_pairs fun p _ ↦
      tendsto_levelBandProcess_cylinder_sum h (by omega) hx_anti hx_pos (pairFin p) y
    rw [hpairs_eq] at h_sum
    refine h_sum.congr' (eventually_atTop.mpr ⟨l, fun n hln ↦ ?_⟩)
    have hn1 : 1 ≤ n := lt_of_lt_of_le (by omega) hln
    have ha_pos : 0 < a n := inv_pos.mp (ha_inv_pos n hn1)
    let C_n : ℕ × ℕ → Set Ω := fun p ↦ {ω |
      (∀ r : Fin 2, (levelBandProcess X a b 2 x n r ω : Measure ℝ) (Set.Ioc 0 1) =
        (pairFin p r : ℝ≥0∞)) ∧ partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
    have hC_meas : ∀ p : ℕ × ℕ, MeasurableSet (C_n p) := fun p ↦ by
      have h1 : MeasurableSet {ω : Ω | ∀ r : Fin 2,
          (levelBandProcess X a b 2 x n r ω : Measure ℝ) (Set.Ioc 0 1) =
            (pairFin p r : ℝ≥0∞)} := by
        rw [show {ω : Ω | ∀ r : Fin 2,
            (levelBandProcess X a b 2 x n r ω : Measure ℝ) (Set.Ioc 0 1) =
              (pairFin p r : ℝ≥0∞)} =
            ⋂ r : Fin 2, {ω : Ω |
              (levelBandProcess X a b 2 x n r ω : Measure ℝ) (Set.Ioc 0 1) =
                (pairFin p r : ℝ≥0∞)} by ext; simp]
        exact MeasurableSet.iInter fun r ↦
          ((Measure.measurable_coe measurableSet_Ioc).comp
            (LocallyFiniteMeasure.measurable_toMeasure.comp
              (measurable_levelBandProcess h.measurable a b 2 x n r)))
            (measurableSet_singleton _)
      exact h1.inter (((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
        h.measurable i).div_const _) measurableSet_Iic)
    have hC_disj : Pairwise (Disjoint on C_n) := by
      intro p₁ p₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      apply hne; ext
      · simpa [pairFin] using (h1.1 0).symm.trans (h2.1 0)
      · simpa [pairFin] using (h1.1 1).symm.trans (h2.1 1)
    have h_set_eq : {ω : Ω | a n * (kthMax X n k ω - b n) ≤ x₁ ∧
        a n * (kthMax X n l ω - b n) ≤ x₂ ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} = ⋃ p ∈ P_pairs, C_n p := by
      ext ω
      have hcard_eq : ∀ (r : Fin 2),
          (Finset.univ.filter (fun i : Fin n ↦ threshold a b n (x r) < X i.1 ω)).card =
          ((Finset.range n).filter (fun i : ℕ ↦
            threshold a b n (x r) < X i ω ∧ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc 0 1)).card :=
        fun r ↦ Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi, by positivity,
            (div_le_one hn_r).mpr (by exact_mod_cast i.2)⟩)
          (fun _ _ _ _ heq ↦ Fin.ext heq) (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hi
            exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩, rfl⟩)
      have hc0 : ∃ c₀ : ℕ,
          (levelBandProcess X a b 2 x n 0 ω : Measure ℝ) (Set.Ioc 0 1) = (c₀ : ℝ≥0∞) := by
        rw [coe_levelBandProcess, levelBandMeasure_apply]; exact ⟨_, rfl⟩
      have hc1 : ∃ c₁ : ℕ,
          (levelBandProcess X a b 2 x n 1 ω : Measure ℝ) (Set.Ioc 0 1) = (c₁ : ℝ≥0∞) := by
        rw [coe_levelBandProcess, levelBandMeasure_apply]; exact ⟨_, rfl⟩
      obtain ⟨c₀, hc₀⟩ := hc0
      obtain ⟨c₁, hc₁⟩ := hc1
      have hsum_apply : ∀ (s_f : Finset (Fin 2)) (m_f : Fin 2 → Measure ℝ) (B : Set ℝ),
          (∑ r ∈ s_f, m_f r) B = ∑ r ∈ s_f, m_f r B := fun s_f m_f B ↦ by
        induction s_f using Finset.induction_on with
        | empty => simp
        | insert r s_f hr ih => simp [Finset.sum_insert hr, ih]
      have hN0 : (exceedanceMeasure X a b n x₁ ω) (Set.Ioc 0 1) = (c₀ : ℝ≥0∞) := by
        have hx0_eq : x₁ = x 0 := rfl
        rw [hx0_eq, exceedanceMeasure_eq_sum_levelBandMeasure X ha_pos hx_anti 0 ω, hsum_apply]
        have hf0 : Finset.univ.filter (fun r : Fin 2 ↦ r.1 ≤ (0 : Fin 2).1) = {0} := by
          ext r; fin_cases r <;> simp
        rw [hf0, Finset.sum_singleton, ← coe_levelBandProcess, hc₀]
      have hN1 : (exceedanceMeasure X a b n x₂ ω) (Set.Ioc 0 1) = ((c₀ + c₁ : ℕ) : ℝ≥0∞) := by
        have hx1_eq : x₂ = x 1 := rfl
        rw [hx1_eq, exceedanceMeasure_eq_sum_levelBandMeasure X ha_pos hx_anti 1 ω, hsum_apply]
        have hf1 : Finset.univ.filter (fun r : Fin 2 ↦ r.1 ≤ (1 : Fin 2).1) = Finset.univ := by
          ext r; fin_cases r <;> simp
        rw [hf1, Fin.sum_univ_two, ← coe_levelBandProcess, ← coe_levelBandProcess, hc₀, hc₁,
          Nat.cast_add]
      have hk_iff : a n * (kthMax X n k ω - b n) ≤ x₁ ↔ c₀ ≤ k - 1 := by
        rw [mul_sub_le_iff_le_threshold ha_pos, kthMax_le_iff_card_gt_le X hk (by omega),
          show threshold a b n x₁ = threshold a b n (x 0) from rfl, hcard_eq 0,
          ← Nat.cast_le (α := ℝ≥0∞), ← exceedanceMeasure_apply X a b n (x 0) ω (Set.Ioc 0 1)]
        change (exceedanceMeasure X a b n x₁ ω) (Set.Ioc 0 1) ≤ ((k - 1 : ℕ) : ℝ≥0∞) ↔ _
        rw [hN0, Nat.cast_le]
      have hl_iff : a n * (kthMax X n l ω - b n) ≤ x₂ ↔ c₀ + c₁ ≤ l - 1 := by
        rw [mul_sub_le_iff_le_threshold ha_pos, kthMax_le_iff_card_gt_le X (by omega) hln,
          show threshold a b n x₂ = threshold a b n (x 1) from rfl, hcard_eq 1,
          ← Nat.cast_le (α := ℝ≥0∞), ← exceedanceMeasure_apply X a b n (x 1) ω (Set.Ioc 0 1)]
        change (exceedanceMeasure X a b n x₂ ω) (Set.Ioc 0 1) ≤ ((l - 1 : ℕ) : ℝ≥0∞) ↔ _
        rw [hN1, Nat.cast_le]
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, C_n, Fin.forall_fin_two,
        pairFin, Matrix.cons_val_zero, Matrix.cons_val_one, hc₀, hc₁, Nat.cast_inj, hk_iff, hl_iff]
      constructor
      · rintro ⟨hc0_le, hc01_le, hSy⟩
        refine ⟨(c₀, c₁), Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_range.mpr (by omega),
          Finset.mem_image.mpr ⟨c₀ + c₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            Prod.ext rfl (by omega)⟩⟩, ⟨rfl, rfl⟩, hSy⟩
      · rintro ⟨⟨i, d⟩, hp_mem, ⟨hi0, hd1⟩, hSy⟩
        rcases Finset.mem_biUnion.mp hp_mem with ⟨i', hi', h_img⟩
        rcases Finset.mem_image.mp h_img with ⟨j, hj_mem, hij_eq⟩
        have h1 : i' = i := (Prod.ext_iff.mp hij_eq).1
        have h2 : j - i' = d := (Prod.ext_iff.mp hij_eq).2
        rw [Finset.mem_range] at hi'
        rw [Finset.mem_Ico] at hj_mem
        refine ⟨by omega, by omega, hSy⟩
    dsimp only; rw [h_set_eq, measureReal_biUnion_finset (fun p₁ _ p₂ _ hne ↦ hC_disj hne)
      (fun p _ ↦ hC_meas p)]
  · have hG0 : cdf G x₂ = 0 := le_antisymm (not_lt.mp hx2_pos) (cdf_nonneg G x₂)
    have h_rhs0 : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico i l,
        cdf G x₂ * ((-Real.log (cdf G x₁)) ^ i *
          (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) /
          ((i ! : ℝ) * ((j - i)! : ℝ)))) * cdf (gaussianReal 0 1) y = 0 := by
      simp [hG0]
    rw [h_rhs0]
    have h_kth := theorem_2_3_kth_max_sum h (by omega : 1 ≤ l) x₂ y
    rw [hG0, zero_mul, zero_mul] at h_kth
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h_kth
    exact measureReal_mono fun ω hω ↦ ⟨hω.2.1, hω.2.2⟩

/-- True limit of Corollary 2.6 when `x₁ < x₂` (outside the `x₂ ≤ x₁` regime): since
`M_n^{(l)} ≤ M_n^{(k)}`, the second order-statistic bound is redundant and the event reduces to
Theorem 2.3 at `(k, x₁, y)`. -/
theorem corollary_2_6_when_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        a n * (kthMax X n k ω - b n) ≤ x₁ ∧
        a n * (kthMax X n l ω - b n) ≤ x₂ ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop
      (𝓝 (cdf G x₁ * (∑ i ∈ Finset.range k, (-Real.log (cdf G x₁)) ^ i / (i ! : ℝ)) *
        cdf (gaussianReal 0 1) y)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨_, _, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  refine (theorem_2_3_kth_max_sum h hk x₁ y).congr' (eventually_atTop.mpr ⟨l, fun n hln ↦ ?_⟩)
  have ha_pos : 0 < a n := inv_pos.mp (ha_inv_pos n (by omega))
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hk_le, hSy⟩
    have hl_le_k : kthMax X n l ω ≤ kthMax X n k ω :=
      kthMax_anti_rank X hk (by omega) hln ω
    have hmul : a n * (kthMax X n l ω - b n) ≤ a n * (kthMax X n k ω - b n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hl_le_k (b n)) ha_pos.le
    exact ⟨hk_le, hmul.trans (hk_le.trans hx), hSy⟩
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩

/-- Counterexample to the unguarded Corollary 2.6 (`\label{eq2.4}`, lines 189–195) when
`x₁ < x₂`: on `Uniform(-√3, √3)` (`G = reversedWeibullMeasure 1`) with `k = 1`, `l = 2`,
`x₁ = -3`, `x₂ = -1`, `y = 0`, the LHS converges to `exp (-3) / 2 > 0` while the unguarded RHS
formula equals `-exp (-1) / 2 < 0`. -/
theorem corollary_2_6_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ)
      (μ G : Measure ℝ) (a b : ℕ → ℝ) (k l : ℕ) (x₁ x₂ y : ℝ),
      @IsStandardIIDMaxDomain Ω mΩ P X μ G a b ∧ 1 ≤ k ∧ k < l ∧
      ¬ Tendsto
        (fun n : ℕ ↦ P.real {ω |
          a n * (kthMax X n k ω - b n) ≤ x₁ ∧
          a n * (kthMax X n l ω - b n) ≤ x₂ ∧
          partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
        atTop
        (𝓝 ((∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico i l,
          cdf G x₂ * ((-Real.log (cdf G x₁)) ^ i *
            (-Real.log (cdf G x₂) - (-Real.log (cdf G x₁))) ^ (j - i) /
            ((i ! : ℝ) * ((j - i)! : ℝ)))) * cdf (gaussianReal 0 1) y)) := by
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
  let hstd : IsStandardIIDMaxDomain P X μ (reversedWeibullMeasure 1) a b :=
    ⟨inferInstance, hX_meas, hX_indep, hX_law, hnondeg, hmemLp, hint0, hint_sq,
      Or.inr (Or.inr ⟨1, zero_lt_one, rfl⟩), hmax⟩
  refine ⟨ℕ → ℝ, inferInstance, P, X, μ, reversedWeibullMeasure 1, a, b, 1, 2, -3, -1, 0,
    hstd, le_rfl, by norm_num, ?_⟩
  intro hlim_bad
  have hlim_good := corollary_2_6_when_lt hstd le_rfl (by norm_num : (1 : ℕ) < 2)
    (by norm_num : (-3 : ℝ) ≤ -1) 0
  have heq := tendsto_nhds_unique hlim_good hlim_bad
  have hcdf3 : cdf (reversedWeibullMeasure 1) (-3) = Real.exp (-3) := by
    rw [cdf_reversedWeibullMeasure zero_lt_one]; simp [show (-3 : ℝ) < 0 by norm_num]
  have hcdf1 : cdf (reversedWeibullMeasure 1) (-1) = Real.exp (-1) := by
    rw [cdf_reversedWeibullMeasure zero_lt_one]; simp [show (-1 : ℝ) < 0 by norm_num]
  have hPhi0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hIco02 : Finset.Ico 0 2 = {0, 1} := by decide
  rw [Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, hIco02,
    Finset.sum_pair (by decide), hcdf3, hcdf1, hPhi0] at heq
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_mul, Real.log_exp,
    neg_neg, Nat.sub_zero, pow_one, Nat.factorial_one, Nat.sub_self] at heq
  have hlhs_pos : 0 < Real.exp (-3) * (1 / 2 : ℝ) := by positivity
  have hrhs_neg : (Real.exp (-1) * 1 + Real.exp (-1) * (1 - 3)) * (1 / 2 : ℝ) < 0 := by
    linarith [Real.exp_pos (-1)]
  linarith

/-! ### 6. Standardized Pareto(`3`) Witness for `cdf G 0 = 0` -/

/-- Explicit standardized i.i.d. Fréchet (`α = 3`) witness inhabiting `IsStandardIIDMaxDomain`
with `G = frechetMeasure 3` and `cdf G 0 = 0`, confirming non-vacuity of
`exists_exceedance_not_tendsto_when_cdf_eq_zero`. -/
theorem exists_isStandardIIDMaxDomain_pareto_cdf_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ)
      (μ G : Measure ℝ) (a b : ℕ → ℝ)
      (hstd : @IsStandardIIDMaxDomain Ω mΩ P X μ G a b),
      cdf G 0 = 0 ∧
      ¬ Tendsto
        (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, hstd.isProbabilityMeasure⟩
          (fun ω ↦ (exceedanceProcess X a b n 0 ω, partialSum X n ω / Real.sqrt (n : ℝ))))
        atTop
        (𝓝 ((poissonIntervalLaw (-Real.log (cdf G 0))).prod
          (gaussianReal 0 1).toProbabilityMeasure)) := by
  let m : ℝ := 3 / 2
  let σ : ℝ := Real.sqrt 3 / 2
  have hσ_pos : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = 3 / 4 := by
    dsimp only [σ]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let μ₀ : Measure ℝ := paretoMeasure 1 3
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let stdMap : ℝ → ℝ := fun z ↦ (z - m) / σ
  have hstd_meas : Measurable stdMap := (measurable_id.sub_const m).div_const σ
  let μ : Measure ℝ := μ₀.map stdMap
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hstd_meas.aemeasurable).mpr inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let _ : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ stdMap (ω n)
  have hX_meas : ∀ n : ℕ, Measurable (X n) := fun n ↦ hstd_meas.comp (measurable_pi_apply n)
  have hX_indep : iIndepFun X P := iIndepFun_infinitePi (fun _ ↦ hstd_meas)
  have hX_law : ∀ n : ℕ, HasLaw (X n) μ P := fun n ↦
    { aemeasurable := (hX_meas n).aemeasurable
      map_eq := by
        rw [show X n = stdMap ∘ (fun ω : ℕ → ℝ ↦ ω n) from rfl,
          ← Measure.map_map hstd_meas (measurable_pi_apply n),
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) n).map_eq] }
  have hcdf_mu : ∀ u : ℝ, cdf μ u = cdf μ₀ (σ * u + m) := fun u ↦ by
    rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
      Measure.map_apply hstd_meas measurableSet_Iic]
    congr 2; ext z; simp only [Set.mem_preimage, Set.mem_Iic, stdMap]
    rw [div_le_iff₀ hσ_pos]; constructor <;> intro hz <;> linarith
  have hnondeg : IsNonDegenerateLaw μ := by
    refine isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨0, ?_, ?_⟩
    · rw [hcdf_mu 0, mul_zero, zero_add, cdf_paretoMeasure_eq zero_lt_one (by norm_num)]
      rw [ite_eq_right (by norm_num : ¬ (m < 1))]; norm_num [m]
    · rw [hcdf_mu 0, mul_zero, zero_add, cdf_paretoMeasure_eq zero_lt_one (by norm_num)]
      rw [ite_eq_right (by norm_num : ¬ (m < 1))]; norm_num [m]
  have hid_int0 : Integrable id μ₀ :=
    (integrable_id_paretoMeasure_iff zero_lt_one (by norm_num)).mpr (by norm_num)
  have hsq_int0 : Integrable (fun z : ℝ ↦ z ^ 2) μ₀ :=
    (integrable_sq_paretoMeasure_iff zero_lt_one (by norm_num)).mpr (by norm_num)
  have hmean0 : ∫ z : ℝ, z ∂μ₀ = m := by
    change ∫ z : ℝ, z ∂paretoMeasure 1 3 = m
    rw [integral_id_paretoMeasure (t := (1 : ℝ)) (r := (3 : ℝ)) zero_lt_one (by norm_num)]
    norm_num [m]
  have hmemLp : MemLp (X 0) 2 P := by
    have hid : IdentDistrib (X 0) stdMap P μ₀ :=
      ⟨(hX_meas 0).aemeasurable, hstd_meas.aemeasurable, by rw [(hX_law 0).map_eq]⟩
    refine hid.memLp_iff.mpr ((memLp_two_iff_integrable_sq hstd_meas.aestronglyMeasurable).mpr ?_)
    have hsq_rw : (fun z : ℝ ↦ stdMap z ^ 2) =
        fun z ↦ σ⁻¹ ^ 2 * z ^ 2 + (-2 * m / σ ^ 2) * z + (m / σ) ^ 2 := by
      ext z; dsimp only [stdMap]; ring
    rw [hsq_rw]
    exact ((hsq_int0.const_mul _).add (hid_int0.const_mul _)).add (integrable_const _)
  have hint0 : ∫ ω, X 0 ω ∂P = 0 := by
    have h1 := (hX_law 0).integral_eq
    change ∫ ω, X 0 ω ∂P = ∫ y, id y ∂(μ₀.map stdMap) at h1
    rw [integral_map hstd_meas.aemeasurable aestronglyMeasurable_id] at h1
    have hrw : (fun z : ℝ ↦ stdMap z) = fun z ↦ σ⁻¹ * id z + (-(m / σ)) := by
      ext z; dsimp only [stdMap, id_eq]; ring
    rw [h1]; dsimp only [id_eq]; rw [hrw, integral_add (hid_int0.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [id_eq]; rw [hmean0]; ring
  have hint_sq : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    have hsq_meas : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
    have hsq_law : HasLaw (fun ω ↦ X 0 ω ^ 2) (μ.map (fun z : ℝ ↦ z ^ 2)) P :=
      { aemeasurable := ((hX_meas 0).pow_const 2).aemeasurable
        map_eq := by rw [← (hX_law 0).map_eq, Measure.map_map hsq_meas (hX_meas 0)]; rfl }
    have h1 := hsq_law.integral_eq
    change ∫ ω, X 0 ω ^ 2 ∂P = ∫ y, id y ∂((μ₀.map stdMap).map (fun z : ℝ ↦ z ^ 2)) at h1
    rw [Measure.map_map hsq_meas hstd_meas,
      integral_map (hsq_meas.comp hstd_meas).aemeasurable aestronglyMeasurable_id] at h1
    have hrw : (fun z : ℝ ↦ stdMap z ^ 2) = fun z ↦ σ⁻¹ ^ 2 * (z - m) ^ 2 := by
      ext z; dsimp only [stdMap]; ring
    have hvar : variance id μ₀ = 3 / 4 := by
      have hv := variance_id_paretoMeasure (t := (1 : ℝ)) (r := (3 : ℝ)) zero_lt_one (by norm_num)
      norm_num at hv; exact hv
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq, hmean0] at hvar
    rw [h1]; dsimp only [Function.comp_apply, id_eq]
    rw [hrw, integral_const_mul, hvar, inv_pow, hσ_sq]; norm_num
  let a : ℕ → ℝ := fun n ↦ σ / ((n : ℝ) ^ (3 : ℝ)⁻¹)
  let b : ℕ → ℝ := fun _ ↦ -(m / σ)
  have hmax : InMaxDomainOfAttractionAlong μ (frechetMeasure 3) (fun n ↦ (a n)⁻¹) b := by
    let _ := isProbabilityMeasure_frechetMeasure (by norm_num : (0 : ℝ) < 3)
    refine inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
      fun n hn ↦ ?_, fun x hcont ↦ ?_⟩
    · dsimp only [a]; rw [inv_div]
      exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hσ_pos
    · have hpareto := (inMaxDomainOfAttractionAlong_iff.mp
        (inMaxDomainOfAttractionAlong_paretoMeasure (x₀ := 1) (α := 3)
          zero_lt_one (by norm_num))).2.2.2 x hcont
      refine hpareto.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
      congr 1; rw [hcdf_mu]
      have harg : σ * (b n + (a n)⁻¹ * x) + m = (0 : ℕ → ℝ) n + 1 * (n : ℝ) ^ (3 : ℝ)⁻¹ * x := by
        dsimp only [a, b]; rw [inv_div]
        change σ * (-(m / σ) + ((n : ℝ) ^ (3 : ℝ)⁻¹ / σ) * x) + m =
          0 + 1 * (n : ℝ) ^ (3 : ℝ)⁻¹ * x
        field_simp [hσ_pos.ne']; ring
      rw [harg]
  let hstd : IsStandardIIDMaxDomain P X μ (frechetMeasure 3) a b :=
    ⟨inferInstance, hX_meas, hX_indep, hX_law, hnondeg, hmemLp, hint0, hint_sq,
      Or.inr (Or.inl ⟨3, by norm_num, rfl⟩), hmax⟩
  have hcdf0 : cdf (frechetMeasure 3) 0 = 0 := by
    rw [cdf_frechetMeasure (by norm_num)]; simp
  exact ⟨ℕ → ℝ, inferInstance, P, X, μ, frechetMeasure 3, a, b, hstd, hcdf0,
    exists_exceedance_not_tendsto_when_cdf_eq_zero hstd hcdf0⟩

end Papers.arxiv_2312_09499
