module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2310_02899.Defs
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Large Deviations Concentration and Weak-Limit Corollaries

Weak-limit concentration theorems for sequences of probability measures satisfying a large
deviations principle (`TauCeti.Probability.HasLDP`) with a good rate function
(`TauCeti.Probability.IsGoodRateFunction`), proved under standard Lean axioms.

## Main declarations

- Zero-set and closed-set decay: `zeroSet`, `isCompact_zeroSet`, `isClosed_zeroSet`,
  `nonempty_zeroSet_of_hasLDP`, `sInf_image_pos_of_isClosed_disjoint_zeroSet`,
  `tendsto_measure_zero_of_isClosed_disjoint_zeroSet`.
- Uniform tightness: `isTightMeasureSet_of_hasLDP`, `isTightMeasureSet_of_hasLDP_polish`.
- Weak limit points: `weakLimitPoints`, `support_subset_zeroSet_of_mem_weakLimitPoints`,
  `mem_zeroSet_of_mem_weakLimitPoints`, `measure_zeroSet_eq_one_of_mem_weakLimitPoints`,
  `weakLimitPoints_subset_support_zeroSet`, `nonempty_weakLimitPoints_of_hasLDP`.
- Unique-zero convergence: `tendsto_dirac_of_hasLDP_of_unique_zero`.
- Finite-zero weight split: `unionClosedBall`, `tendsto_measure_unionClosedBall_one`,
  `tendsto_integral_sub_weight_split`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `thm:limiting points large deviations` (`main.tex:1056-1094`):
  `zeroSet`, `isCompact_zeroSet`, `nonempty_zeroSet_of_hasLDP`,
  `sInf_image_pos_of_isClosed_disjoint_zeroSet`,
  `tendsto_measure_zero_of_isClosed_disjoint_zeroSet`, `isTightMeasureSet_of_hasLDP`,
  `weakLimitPoints`, `support_subset_zeroSet_of_mem_weakLimitPoints`,
  `mem_zeroSet_of_mem_weakLimitPoints`, `weakLimitPoints_subset_support_zeroSet`,
  `nonempty_weakLimitPoints_of_hasLDP`.
- Unique-zero corollary (`main.tex:1097-1105`): `tendsto_dirac_of_hasLDP_of_unique_zero`.
- `thm:weight split` (`main.tex:1111-1145`): `unionClosedBall`,
  `tendsto_measure_unionClosedBall_one`, `tendsto_integral_sub_weight_split`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Zero Set and Closed-Set Exponential Decay -/

section ZeroSetAndDecay

variable {X : Type*}

/-- The zero set `I⁻¹({0})` of an extended-nonnegative rate function `I`. -/
def zeroSet (I : X → ℝ≥0∞) : Set X :=
  {x | I x = 0}

/-- Definitional expansion of `zeroSet`. -/
theorem zeroSet_def (I : X → ℝ≥0∞) : zeroSet I = {x | I x = 0} := by rfl

/-- Membership characterization of `zeroSet`. -/
@[simp]
theorem mem_zeroSet_iff {I : X → ℝ≥0∞} {x : X} : x ∈ zeroSet I ↔ I x = 0 := by rfl

/-- The zero set of a good rate function is compact. -/
theorem isCompact_zeroSet [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : TauCeti.Probability.IsGoodRateFunction I) : IsCompact (zeroSet I) := by
  have heq : zeroSet I = {x | I x ≤ 0} := by
    ext x
    simp [mem_zeroSet_iff]
  rw [heq]
  exact hI.isCompact_sublevel 0 (by simp)

/-- The zero set of a good rate function is closed. -/
theorem isClosed_zeroSet [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : TauCeti.Probability.IsGoodRateFunction I) : IsClosed (zeroSet I) := by
  have heq : zeroSet I = {x | 0 < I x}ᶜ := by
    ext x
    simp [mem_zeroSet_iff]
  rw [heq]
  exact (hI.lowerSemicontinuous.isOpen_preimage 0).isClosed_compl

/-- Every good rate function governing an LDP of probability measures has a nonempty zero set. -/
theorem nonempty_zeroSet_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    {ε : ℕ → ℝ≥0} {μ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (μ n)] {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε μ I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) :
    (zeroSet I).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hLDP.exists_eq_zero hI
  exact ⟨x₀, mem_zeroSet_iff.mpr hx₀⟩

/-- A good rate function has strictly positive infimum on any closed set disjoint from its
zero set. -/
theorem sInf_image_pos_of_isClosed_disjoint_zeroSet [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : TauCeti.Probability.IsGoodRateFunction I) {F : Set X} (hF : IsClosed F)
    (hdisj : Disjoint F (zeroSet I)) :
    0 < sInf (I '' F) := by
  by_contra hnot
  have h0 : sInf (I '' F) = 0 := le_antisymm (not_lt.1 hnot) bot_le
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_lt⟩ :=
    sInf_lt_iff.1 (by simp [h0] : sInf (I '' F) < 1)
  set K : Set X := {y : X | I y ≤ 1} ∩ F
  have hKcpt : IsCompact K := (hI.isCompact_sublevel 1 (by simp)).inter_right hF
  have hKne : K.Nonempty := ⟨y₁, ⟨hy₁_lt.le, hy₁⟩⟩
  obtain ⟨y₀, ⟨-, hy₀F⟩, hmin⟩ :=
    (hI.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hKne hKcpt
  have hy₀_zero : I y₀ = 0 := by
    refine le_antisymm (h0 ▸ le_sInf ?_) bot_le
    rintro _ ⟨y, hy, rfl⟩
    exact if hy1 : I y ≤ 1 then hmin ⟨hy1, hy⟩
      else (hmin ⟨hy₁_lt.le, hy₁⟩).trans (hy₁_lt.le.trans (not_le.1 hy1).le)
  exact Set.disjoint_left.1 hdisj hy₀F (mem_zeroSet_iff.mpr hy₀_zero)

/-- Under a large deviations principle with a good rate function, the measure of any closed set
disjoint from the zero set decays exponentially and therefore tends to zero. -/
theorem tendsto_measure_zero_of_isClosed_disjoint_zeroSet [TopologicalSpace X] [MeasurableSpace X]
    {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)] {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε μ I)
    (hI : TauCeti.Probability.IsGoodRateFunction I)
    {F : Set X} (hF : IsClosed F) (hdisj : Disjoint F (zeroSet I)) :
    Tendsto (fun n ↦ μ n F) atTop (𝓝 0) := by
  have hc : 0 < sInf (I '' F) := sInf_image_pos_of_isClosed_disjoint_zeroSet hI hF hdisj
  obtain ⟨γ, h0γ, hγc⟩ := EReal.exists_between_coe_real (EReal.coe_ennreal_pos.2 hc)
  have hγ_pos : 0 < γ := EReal.coe_pos.1 h0γ
  have hup : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n F)) atTop < (-γ : EReal) :=
    lt_of_le_of_lt (sInf_image (f := I) (s := F) ▸ hLDP.upper_bound F hF)
      (by simpa using EReal.neg_lt_neg_iff.2 hγc)
  have hle : ∀ᶠ n in atTop, μ n F ≤ ENNReal.ofReal (Real.exp (-γ / (ε n : ℝ))) := by
    filter_upwards [eventually_lt_of_limsup_lt hup, hε_pos] with n hn hεn
    rcases eq_or_ne (μ n F) 0 with h0 | h0
    · simp [h0]
    · have htop : μ n F ≠ ∞ := measure_ne_top (μ n) F
      have hpos : 0 < (μ n F).toReal := ENNReal.toReal_pos h0 htop
      rw [ENNReal.log_pos_real h0 htop] at hn
      norm_cast at hn
      have hεn_real : (0 : ℝ) < (ε n : ℝ) := NNReal.coe_pos.2 hεn
      have hlog : Real.log (μ n F).toReal ≤ -γ / (ε n : ℝ) := by
        rw [le_div_iff₀ hεn_real]
        linarith
      have htoReal : (μ n F).toReal ≤ Real.exp (-γ / (ε n : ℝ)) :=
        (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.2 hlog)
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal htoReal
  have hε_real : Tendsto (fun n ↦ (ε n : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨NNReal.continuous_coe.continuousAt.tendsto.comp hε, ?_⟩
    filter_upwards [hε_pos] with n hn
    exact NNReal.coe_pos.2 hn
  have hdiv_atTop : Tendsto (fun n ↦ γ / (ε n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hγ_pos (tendsto_inv_nhdsGT_zero.comp hε_real)
  have hneg_atBot : Tendsto (fun n ↦ -γ / (ε n : ℝ)) atTop atBot := by
    simpa only [neg_div, Function.comp_def] using tendsto_neg_atTop_atBot.comp hdiv_atTop
  have hexp_zero : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-γ / (ε n : ℝ)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hneg_atBot)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ bot_le) hle

end ZeroSetAndDecay

/-! ### Uniform Tightness from a Large Deviations Principle -/

section Tightness

variable {X : Type*}

/-- A sequence of finite Borel measures on a complete separable metric space satisfying an LDP
with a good rate function is uniformly tight. -/
theorem isTightMeasureSet_of_hasLDP [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)]
    {I : X → ℝ≥0∞} (hLDP : TauCeti.Probability.HasLDP atTop ε μ I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro η hη
  set δ : ℝ≥0∞ := min η 1
  have hδ_pos : 0 < δ := lt_min hη zero_lt_one
  have hδ_le : δ ≤ η := min_le_left η 1
  set K₀ : Set X := {x | I x ≤ 1}
  have hK₀ : IsCompact K₀ := hI.isCompact_sublevel 1 (by simp)
  have hstep : ∀ k : ℕ, ∃ C : Set X, IsCompact C ∧
      ∀ n : ℕ, μ n (Metric.cthickening (1 / (k + 1 : ℝ)) (K₀ ∪ C))ᶜ ≤ δ / 2 ^ (k + 2) := by
    intro k
    set r : ℝ := 1 / (k + 1 : ℝ)
    have hr_pos : 0 < r := by positivity
    set U : Set X := Metric.thickening r K₀
    have hUc_closed : IsClosed Uᶜ := Metric.isOpen_thickening.isClosed_compl
    have hUc_disj : Disjoint Uᶜ (zeroSet I) := by
      rw [Set.disjoint_left]
      intro x hxUc hx0
      apply hxUc
      refine Metric.self_subset_thickening hr_pos K₀ ?_
      change I x ≤ 1
      rw [mem_zeroSet_iff.mp hx0]
      exact zero_le_one
    have htend : Tendsto (fun n ↦ μ n Uᶜ) atTop (𝓝 0) :=
      tendsto_measure_zero_of_isClosed_disjoint_zeroSet hε hε_pos hLDP hI hUc_closed hUc_disj
    have hbudget_pos : (0 : ℝ≥0∞) < δ / 2 ^ (k + 2) :=
      ENNReal.div_pos_iff.mpr ⟨hδ_pos.ne', ENNReal.pow_ne_top (by simp)⟩
    have hev : ∀ᶠ n in atTop, μ n Uᶜ < δ / 2 ^ (k + 2) :=
      htend.eventually (gt_mem_nhds hbudget_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hfin_tight : IsTightMeasureSet (Set.range fun i : Fin N ↦ μ i.1) :=
      TauCeti.isTightMeasureSet_range_of_finite (fun i : Fin N ↦ μ i.1)
    obtain ⟨C, hC_cpt, hC_bound⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hfin_tight _ hbudget_pos
    refine ⟨C, hC_cpt, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hsub : U ⊆ Metric.cthickening r (K₀ ∪ C) :=
        (Metric.thickening_subset_of_subset r subset_union_left).trans
          (Metric.thickening_subset_cthickening r (K₀ ∪ C))
      exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hN n hn).le
    · have hlt : n < N := not_le.mp hn
      have hsub : C ⊆ Metric.cthickening r (K₀ ∪ C) :=
        subset_union_right.trans (Metric.self_subset_cthickening (K₀ ∪ C))
      exact (measure_mono (compl_subset_compl.mpr hsub)).trans
        (hC_bound (μ n) ⟨⟨n, hlt⟩, rfl⟩)
  choose C hC_cpt hC_bound using hstep
  let V : ℕ → Set X := fun k ↦ Metric.cthickening (1 / (k + 1 : ℝ)) (K₀ ∪ C k)
  let K : Set X := ⋂ k : ℕ, V k
  have hK_closed : IsClosed K := isClosed_iInter fun k ↦ Metric.isClosed_cthickening
  have hK_tb : TotallyBounded K := by
    rw [Metric.totallyBounded_iff]
    intro ε' hε'
    have hhalf : 0 < ε' / 2 := half_pos hε'
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hhalf
    have hLk_tb : TotallyBounded (K₀ ∪ C k) := (hK₀.union (hC_cpt k)).totallyBounded
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hLk_tb (ε' / 2) hhalf
    refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
    have hxV : x ∈ V k := mem_iInter.mp hx k
    have hx_thick : x ∈ Metric.thickening (ε' / 2) (K₀ ∪ C k) :=
      Metric.cthickening_subset_thickening' hhalf hk (K₀ ∪ C k) hxV
    obtain ⟨y, hyLk, hxy⟩ := Metric.mem_thickening_iff.mp hx_thick
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (ht_cov hyLk)
    refine mem_iUnion₂.mpr ⟨z, hzt, ?_⟩
    rw [Metric.mem_ball] at hyz ⊢
    calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
      _ < ε' / 2 + ε' / 2 := add_lt_add hxy hyz
      _ = ε' := add_halves ε'
  have hK_cpt : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩
  refine ⟨K, hK_cpt, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hcompl : Kᶜ = ⋃ k : ℕ, (V k)ᶜ := by simp [K]
  rw [hcompl]
  calc μ n (⋃ k : ℕ, (V k)ᶜ)
      ≤ ∑' k : ℕ, μ n (V k)ᶜ := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, δ / 2 ^ (k + 2) := tsum_le_tsum fun k ↦ hC_bound k n
    _ = ∑' k : ℕ, (δ / 4) * (2⁻¹ : ℝ≥0∞) ^ k := by
        congr 1 with k
        rw [div_eq_mul_inv, div_eq_mul_inv, pow_add, ENNReal.mul_inv (Or.inl (by simp))
          (Or.inl (by simp)), mul_assoc, ENNReal.inv_pow, mul_comm ((2⁻¹ : ℝ≥0∞) ^ k)]
        norm_num
    _ = (δ / 4) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
    _ = (δ / 4) * 2 := by rw [ENNReal.tsum_geometric_two]
    _ ≤ δ := by
        rw [div_eq_mul_inv, mul_assoc]
        calc δ * ((4 : ℝ≥0∞)⁻¹ * 2) ≤ δ * 1 := by
              gcongr
              rw [ENNReal.inv_mul_le_iff (by simp) (by simp)]
              norm_num
          _ = δ := mul_one δ
    _ ≤ η := hδ_le

/-- Uniform tightness from an LDP with a good rate function on an arbitrary Polish Borel space. -/
theorem isTightMeasureSet_of_hasLDP_polish [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)]
    {I : X → ℝ≥0∞} (hLDP : TauCeti.Probability.HasLDP atTop ε μ I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) :
    IsTightMeasureSet (Set.range μ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact isTightMeasureSet_of_hasLDP hε hε_pos hLDP hI

end Tightness

/-! ### Weak Limit Points of LDP Sequences -/

section WeakLimitPoints

variable {X : Type*}

/-- The set `L({P_n})` of weak subsequential limit points of a sequence of probability
measures. -/
def weakLimitPoints [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : ℕ → ProbabilityMeasure X) : Set (ProbabilityMeasure X) :=
  {ν | ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k ↦ P (ns k)) atTop (𝓝 ν)}

/-- Definitional expansion of `weakLimitPoints`. -/
theorem weakLimitPoints_def [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : ℕ → ProbabilityMeasure X) :
    weakLimitPoints P =
      {ν | ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k ↦ P (ns k)) atTop (𝓝 ν)} := by rfl

/-- Membership characterization of `weakLimitPoints`. -/
@[simp]
theorem mem_weakLimitPoints_iff [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    ν ∈ weakLimitPoints P ↔
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k ↦ P (ns k)) atTop (𝓝 ν) := by rfl

/-- Every weak limit point of an LDP sequence with a good rate function has support contained
in the zero set of the rate function. -/
theorem support_subset_zeroSet_of_mem_weakLimitPoints [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {ν : ProbabilityMeasure X}
    (hν : ν ∈ weakLimitPoints P) :
    (ν : Measure X).support ⊆ zeroSet I := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨ns, hns_mono, hns_lim⟩ := mem_weakLimitPoints_iff.mp hν
  intro y hy_supp
  by_contra hy_not
  have hopen : IsOpen (zeroSet I)ᶜ := (isClosed_zeroSet hI).isOpen_compl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y hy_not
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hcb_disj : Disjoint (Metric.closedBall y δ) (zeroSet I) := by
    rw [Set.disjoint_left]
    intro z hz_cb hz_zero
    have hz_ball : z ∈ Metric.ball y r :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos) hz_cb
    exact hr_sub hz_ball hz_zero
  have hcb_zero : Tendsto (fun n ↦ (P n : Measure X) (Metric.closedBall y δ)) atTop (𝓝 0) :=
    tendsto_measure_zero_of_isClosed_disjoint_zeroSet hε hε_pos hLDP hI
      Metric.isClosed_closedBall hcb_disj
  have hball_zero : Tendsto (fun n ↦ (P n : Measure X) (Metric.ball y δ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcb_zero
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun n ↦ measure_mono Metric.ball_subset_closedBall)
  have hsub_zero : Tendsto (fun k ↦ (P (ns k) : Measure X) (Metric.ball y δ)) atTop (𝓝 0) :=
    hball_zero.comp hns_mono.tendsto_atTop
  have hport : (ν : Measure X) (Metric.ball y δ) ≤
      liminf (fun k ↦ (P (ns k) : Measure X) (Metric.ball y δ)) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hns_lim Metric.isOpen_ball
  rw [hsub_zero.liminf_eq] at hport
  have hν_zero : (ν : Measure X) (Metric.ball y δ) = 0 := le_antisymm hport bot_le
  have hν_pos : 0 < (ν : Measure X) (Metric.ball y δ) :=
    (Measure.support_eq_forall_isOpen.subset hy_supp) (Metric.ball y δ)
      (Metric.mem_ball_self hδ_pos) Metric.isOpen_ball
  exact (hν_zero ▸ hν_pos).false

/-- Every weak limit point of an LDP sequence with a good rate function assigns zero measure
to the complement of the zero set. -/
theorem mem_zeroSet_of_mem_weakLimitPoints [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {ν : ProbabilityMeasure X}
    (hν : ν ∈ weakLimitPoints P) :
    (ν : Measure X) (zeroSet I)ᶜ = 0 := by
  have hsupp : (ν : Measure X).support ⊆ zeroSet I :=
    support_subset_zeroSet_of_mem_weakLimitPoints hε hε_pos hLDP hI hν
  have hae : (ν : Measure X) ((ν : Measure X).support)ᶜ = 0 :=
    ae_iff.mp Measure.support_mem_ae
  exact measure_mono_null (compl_subset_compl.mpr hsupp) hae

/-- Every weak limit point of an LDP sequence with a good rate function assigns full mass `1`
to the zero set. -/
theorem measure_zeroSet_eq_one_of_mem_weakLimitPoints [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {ν : ProbabilityMeasure X}
    (hν : ν ∈ weakLimitPoints P) :
    (ν : Measure X) (zeroSet I) = 1 := by
  have hcompl : (ν : Measure X) (zeroSet I)ᶜ = 0 :=
    mem_zeroSet_of_mem_weakLimitPoints hε hε_pos hLDP hI hν
  have hadd := measure_add_measure_compl (μ := (ν : Measure X))
    (isClosed_zeroSet hI).measurableSet
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

/-- Set inclusion form of the weak-limit concentration theorem: all weak limit points of an LDP
sequence with a good rate function have support inside `zeroSet I`. -/
theorem weakLimitPoints_subset_support_zeroSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) :
    weakLimitPoints P ⊆ {ν : ProbabilityMeasure X | (ν : Measure X).support ⊆ zeroSet I} :=
  fun _ hν ↦ support_subset_zeroSet_of_mem_weakLimitPoints hε hε_pos hLDP hI hν

/-- Every subsequence of an LDP sequence with a good rate function on a Polish space admits a
further weakly convergent subsequence. -/
theorem exists_subseq_tendsto_of_hasLDP [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ν ∈ weakLimitPoints P, ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (fun k ↦ P (φ (ψ k))) atTop (𝓝 ν) := by
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (P n : Measure X)) :=
    isTightMeasureSet_of_hasLDP_polish hε hε_pos hLDP hI
  have hcomp : IsCompact (closure (Set.range P)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine hTight.subset ?_
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, -, ψ, hψ_mono, hlim⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self (φ k))
  exact ⟨ν, mem_weakLimitPoints_iff.mpr ⟨φ ∘ ψ, hφ.comp hψ_mono, hlim⟩, ψ, hψ_mono, hlim⟩

/-- An LDP sequence with a good rate function on a Polish space has at least one weak limit
point. -/
theorem nonempty_weakLimitPoints_of_hasLDP [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) :
    (weakLimitPoints P).Nonempty := by
  obtain ⟨ν, hν, -⟩ := exists_subseq_tendsto_of_hasLDP hε hε_pos hLDP hI strictMono_id
  exact ⟨ν, hν⟩

end WeakLimitPoints

/-! ### Unique-Zero Weak Convergence Corollary -/

section UniqueZero

variable {X : Type*}

private lemma eq_diracProba_of_measure_compl_singleton_eq_zero
    [MeasurableSpace X] {ν : ProbabilityMeasure X} {x₀ : X}
    (hcompl : (ν : Measure X) {x₀}ᶜ = 0) :
    ν = diracProba x₀ := by
  ext s hs
  by_cases hx : x₀ ∈ s
  · have hsc : sᶜ ⊆ ({x₀} : Set X)ᶜ := fun y hy hmem ↦ hy (by rwa [Set.mem_singleton_iff.mp hmem])
    have hsc0 : (ν : Measure X) sᶜ = 0 := measure_mono_null hsc hcompl
    have hadd := measure_add_measure_compl (μ := (ν : Measure X)) hs
    rw [hsc0, add_zero, measure_univ] at hadd
    rw [hadd, diracProba_toMeasure_apply_of_mem hx]
  · have hs_sub : s ⊆ ({x₀} : Set X)ᶜ := fun y hy hmem ↦
      hx (by rwa [← Set.mem_singleton_iff.mp hmem])
    have hs0 : (ν : Measure X) s = 0 := measure_mono_null hs_sub hcompl
    rw [hs0, diracProba_toMeasure_apply' x₀ hs, Set.indicator_of_notMem hx]

/-- If a good rate function governing an LDP on a Polish space has a unique zero `x₀`, then the
sequence of probability measures converges weakly to `diracProba x₀`. -/
theorem tendsto_dirac_of_hasLDP_of_unique_zero [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {x₀ : X} (hzero : zeroSet I = {x₀}) :
    Tendsto P atTop (𝓝 (diracProba x₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto]
  refine ⟨isTightMeasureSet_of_hasLDP_polish hε hε_pos hLDP hI, fun φ ν hφ hlim ↦ ?_⟩
  have hν : ν ∈ weakLimitPoints P := mem_weakLimitPoints_iff.mpr ⟨φ, hφ, hlim⟩
  have hcompl : (ν : Measure X) {x₀}ᶜ = 0 := by
    rw [← hzero]
    exact mem_zeroSet_of_mem_weakLimitPoints hε hε_pos hLDP hI hν
  exact eq_diracProba_of_measure_compl_singleton_eq_zero hcompl

end UniqueZero

/-! ### Finite-Zero Weight-Split Corollary -/

section WeightSplit

variable {X : Type*}

/-- Union of closed `δ`-balls centered at points of a finite set `M_star`. -/
def unionClosedBall [PseudoMetricSpace X] (M_star : Finset X) (δ : ℝ) : Set X :=
  ⋃ x ∈ M_star, Metric.closedBall x δ

/-- Definitional expansion of `unionClosedBall`. -/
theorem unionClosedBall_def [PseudoMetricSpace X] (M_star : Finset X) (δ : ℝ) :
    unionClosedBall M_star δ = ⋃ x ∈ M_star, Metric.closedBall x δ := by rfl

/-- Membership characterization of `unionClosedBall`. -/
@[simp]
theorem mem_unionClosedBall_iff [PseudoMetricSpace X] {M_star : Finset X} {δ : ℝ} {y : X} :
    y ∈ unionClosedBall M_star δ ↔ ∃ x ∈ M_star, y ∈ Metric.closedBall x δ := by
  simp [unionClosedBall_def]

/-- `unionClosedBall M_star δ` is closed. -/
theorem isClosed_unionClosedBall [PseudoMetricSpace X] (M_star : Finset X) (δ : ℝ) :
    IsClosed (unionClosedBall M_star δ) := by
  rw [unionClosedBall_def]
  exact M_star.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall

/-- `unionClosedBall M_star δ` is Borel measurable. -/
theorem measurableSet_unionClosedBall [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (M_star : Finset X) (δ : ℝ) :
    MeasurableSet (unionClosedBall M_star δ) :=
  (isClosed_unionClosedBall M_star δ).measurableSet

/-- When the zero set of a good rate function equals a finite set `M_star`, the union of closed
`δ`-balls around `M_star` (`δ > 0`) carries asymptotic probability mass `1`. -/
theorem tendsto_measure_unionClosedBall_one [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {M_star : Finset X}
    (hM : (M_star : Set X) = zeroSet I) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (P n : Measure X) (unionClosedBall M_star δ)) atTop (𝓝 1) := by
  set U : Set X := ⋃ x ∈ M_star, Metric.ball x δ
  have hUc_disj : Disjoint Uᶜ (zeroSet I) := Set.disjoint_left.mpr fun x hxUc hx0 ↦
    hxUc (mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mp (hM.symm ▸ hx0), Metric.mem_ball_self hδ⟩)
  have hU_zero : Tendsto (fun n ↦ (P n : Measure X) Uᶜ) atTop (𝓝 0) :=
    tendsto_measure_zero_of_isClosed_disjoint_zeroSet hε hε_pos hLDP hI
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl hUc_disj
  have hU_sub : U ⊆ unionClosedBall M_star δ := fun _ hy ↦ by
    obtain ⟨x, hxM, hyx⟩ := mem_iUnion₂.mp hy
    exact mem_unionClosedBall_iff.mpr ⟨x, hxM, Metric.ball_subset_closedBall hyx⟩
  have hAc_zero :
      Tendsto (fun n ↦ (P n : Measure X) (unionClosedBall M_star δ)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_zero
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun n ↦ measure_mono (compl_subset_compl.mpr hU_sub))
  have heq : (fun n ↦ (P n : Measure X) (unionClosedBall M_star δ)) =
      fun n ↦ 1 - (P n : Measure X) (unionClosedBall M_star δ)ᶜ := funext fun n ↦ by
    have hadd := measure_add_measure_compl (μ := (P n : Measure X))
      (measurableSet_unionClosedBall M_star δ)
    rw [measure_univ] at hadd
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hadd
  rw [heq]
  simpa using (ENNReal.Tendsto.sub tendsto_const_nhds hAc_zero (Or.inl ENNReal.one_ne_top))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hat] using h1.add h2

/-- Weight-splitting asymptotic formula when the zero set `zeroSet I` is finite: for every
bounded continuous observable `f : X →ᵇ ℝ` and every `0 < δ < min_{x ≠ y} dist x y`, the
expectation of `f` under `P n` is asymptotically the weighted sum of `f x` over `x ∈ M_star`
with weights `(P n).real (closedBall x δ) / (P n).real (unionClosedBall M_star δ)`. -/
theorem tendsto_integral_sub_weight_split [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {P : ℕ → ProbabilityMeasure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε (fun n ↦ (P n : Measure X)) I)
    (hI : TauCeti.Probability.IsGoodRateFunction I) {M_star : Finset X}
    (hM : (M_star : Set X) = zeroSet I) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_sep : ∀ x ∈ M_star, ∀ y ∈ M_star, x ≠ y → δ < dist x y) (f : X →ᵇ ℝ) :
    Tendsto
      (fun n ↦ |(∫ x, f x ∂(P n : Measure X)) -
        ∑ x ∈ M_star,
          ((P n : Measure X).real (Metric.closedBall x δ) /
            (P n : Measure X).real (unionClosedBall M_star δ)) * f x|)
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε' : ℝ := η / 2
  have hε'_pos : 0 < ε' := half_pos hη
  have hcont : ∀ x : X, ∃ rx > 0, ∀ z, dist z x < rx → |f z - f x| < ε' := fun x ↦ by
    obtain ⟨rx, hrx, hball⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε' hε'_pos
    exact ⟨rx, hrx, fun z hz ↦ by simpa [Real.dist_eq] using hball hz⟩
  choose rf hrf_pos hrf_bound using hcont
  let pairDists : Finset ℝ :=
    ((M_star ×ˢ M_star).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ dist p.1 p.2 / 4
  let radii : Finset ℝ := insert (δ / 2) (M_star.image rf ∪ pairDists)
  set r : ℝ := radii.min' (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r := (Finset.lt_min'_iff _ _).mpr fun s hs ↦ by
    simp only [radii, Finset.mem_insert, Finset.mem_union, Finset.mem_image, pairDists,
      Finset.mem_filter, Finset.mem_product] at hs
    rcases hs with rfl | ⟨x, -, rfl⟩ | ⟨p, ⟨⟨-, -⟩, hne⟩, rfl⟩
    · exact half_pos hδ_pos
    · exact hrf_pos x
    · exact div_pos (dist_pos.mpr hne) (by norm_num)
  have hr_lt_δ : r < δ := by
    linarith [Finset.min'_le radii (δ / 2) (Finset.mem_insert_self _ _)]
  have hr_rf : ∀ x ∈ M_star, r ≤ rf x := fun x hx ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)))
  have hdisj_balls : (M_star : Set X).PairwiseDisjoint (fun x ↦ Metric.ball x r) := by
    intro x hx y hy hxy
    have hle : r ≤ dist x y / 4 := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩)))
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm x z, dist_pos.mpr hxy]
  set U : Set X := ⋃ x ∈ M_star, Metric.ball x r
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hUc_disj : Disjoint Uᶜ (zeroSet I) := Set.disjoint_left.mpr fun x hxUc hx0 ↦
    hxUc (mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mp (hM.symm ▸ hx0), Metric.mem_ball_self hr_pos⟩)
  have hUc_tendsto : Tendsto (fun n ↦ (P n : Measure X).real Uᶜ) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_measure_zero_of_isClosed_disjoint_zeroSet hε hε_pos hLDP hI
          hU_open.isClosed_compl hUc_disj)
  let D : X → Set X := fun x ↦ Metric.closedBall x δ \ Metric.ball x r
  have hD_tendsto : ∀ x ∈ M_star, Tendsto (fun n ↦ (P n : Measure X).real (D x)) atTop (𝓝 0) := by
    intro x hxM
    have hD_disj : Disjoint (D x) (zeroSet I) := Set.disjoint_left.mpr fun y hyD hy0 ↦ by
      have hyM : y ∈ M_star := Finset.mem_coe.mp (hM.symm ▸ hy0)
      by_cases hyx : y = x
      · exact hyD.2 (hyx ▸ Metric.mem_ball_self hr_pos)
      · exact not_le.mpr (dist_comm x y ▸ hδ_sep x hxM y hyM (Ne.symm hyx))
          (Metric.mem_closedBall.mp hyD.1)
    have hD_closed : IsClosed (D x) :=
      Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_measure_zero_of_isClosed_disjoint_zeroSet hε hε_pos hLDP hI hD_closed hD_disj)
  have hA_tendsto :
      Tendsto (fun n ↦ (P n : Measure X).real (unionClosedBall M_star δ)) atTop (𝓝 1) := by
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (tendsto_measure_unionClosedBall_one hε hε_pos hLDP hI hM hδ_pos)
  have hinv_tendsto :
      Tendsto (fun n ↦ |1 - ((P n : Measure X).real (unionClosedBall M_star δ))⁻¹|)
        atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hA_tendsto.inv₀ one_ne_zero)).abs
  set B : ℝ := ‖f‖
  let err : ℕ → ℝ := fun n ↦
    (P n : Measure X).real Uᶜ * B + ∑ x ∈ M_star,
      ((P n : Measure X).real (D x) +
        |1 - ((P n : Measure X).real (unionClosedBall M_star δ))⁻¹|) * B
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (P n : Measure X).real Uᶜ * B) atTop (𝓝 0) := by
      simpa using hUc_tendsto.mul_const B
    have h2 := tendsto_finset_sum_zero M_star fun x hx ↦
      (by simpa using ((hD_tendsto x hx).add hinv_tendsto).mul_const B :
        Tendsto (fun n ↦ ((P n : Measure X).real (D x) +
          |1 - ((P n : Measure X).real (unionClosedBall M_star δ))⁻¹|) * B) atTop (𝓝 0))
    simpa [err] using h1.add h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (herr_tendsto.eventually (gt_mem_nhds hε'_pos))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  set μ : Measure X := (P n : Measure X)
  set a : ℝ := μ.real (unionClosedBall M_star δ)
  have hf_int : Integrable f μ := f.integrable μ
  have hdecomp :
      ∫ z, f z ∂μ = (∑ x ∈ M_star, ∫ z in Metric.ball x r, f z ∂μ) + ∫ z in Uᶜ, f z ∂μ := by
    rw [← integral_add_compl hU_open.measurableSet hf_int]
    congr 1
    exact integral_biUnion_finset M_star (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
      hdisj_balls (fun _ _ ↦ hf_int.integrableOn)
  have hpiece1 :
      |(∫ z, f z ∂μ) - ∑ x ∈ M_star, μ.real (Metric.ball x r) * f x| ≤ ε' + μ.real Uᶜ * B := by
    have hdiff : (∫ z, f z ∂μ) - ∑ x ∈ M_star, μ.real (Metric.ball x r) * f x =
        (∑ x ∈ M_star, ∫ z in Metric.ball x r, (f z - f x) ∂μ) + ∫ z in Uᶜ, f z ∂μ := by
      rw [hdecomp, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show μ.real (Metric.ball x r) * f x = ∫ _ in Metric.ball x r, f x ∂μ by
            rw [setIntegral_const, smul_eq_mul],
          ← integral_sub hf_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))]
    rw [hdiff]
    have h1 : |∑ x ∈ M_star, ∫ z in Metric.ball x r, (f z - f x) ∂μ| ≤ ε' := by
      calc |∑ x ∈ M_star, ∫ z in Metric.ball x r, (f z - f x) ∂μ|
          ≤ ∑ x ∈ M_star, |∫ z in Metric.ball x r, (f z - f x) ∂μ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ M_star, μ.real (Metric.ball x r) * ε' := Finset.sum_le_sum fun x hx ↦ by
            calc |∫ z in Metric.ball x r, (f z - f x) ∂μ|
                ≤ ∫ z in Metric.ball x r, |f z - f x| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ _ in Metric.ball x r, ε' ∂μ :=
                  setIntegral_mono_on (hf_int.sub (integrable_const (f x))).norm.integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _))
                    Metric.isOpen_ball.measurableSet fun z hz ↦
                    (hrf_bound x z (lt_of_lt_of_le (Metric.mem_ball.mp hz) (hr_rf x hx))).le
              _ = μ.real (Metric.ball x r) * ε' := by rw [setIntegral_const, smul_eq_mul]
        _ = μ.real U * ε' := by
            rw [← Finset.sum_mul, measureReal_biUnion_finset hdisj_balls
              (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right (by simp) hε'_pos.le
        _ = ε' := one_mul ε'
    have h2 : |∫ z in Uᶜ, f z ∂μ| ≤ μ.real Uᶜ * B := by
      calc |∫ z in Uᶜ, f z ∂μ|
          ≤ ∫ z in Uᶜ, |f z| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Uᶜ, B ∂μ :=
            setIntegral_mono_on hf_int.norm.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _))
              hU_open.isClosed_compl.measurableSet fun z _ ↦
              Real.norm_eq_abs (f z) ▸ f.norm_coe_le_norm z
        _ = μ.real Uᶜ * B := by rw [setIntegral_const, smul_eq_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hpiece2 :
      |(∑ x ∈ M_star, μ.real (Metric.ball x r) * f x) -
          ∑ x ∈ M_star, (μ.real (Metric.closedBall x δ) / a) * f x| ≤
        ∑ x ∈ M_star, (μ.real (D x) + |1 - a⁻¹|) * B := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    have hcb_split :
        μ.real (Metric.closedBall x δ) = μ.real (Metric.ball x r) + μ.real (D x) := by
      have hsub : Metric.ball x r ⊆ Metric.closedBall x δ :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr_lt_δ.le)
      rw [← Set.union_sdiff_cancel hsub, measureReal_union disjoint_sdiff_self_right
        (Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet)]
    have hcoeff :
        |μ.real (Metric.ball x r) - μ.real (Metric.closedBall x δ) / a| ≤
          μ.real (D x) + |1 - a⁻¹| := by
      have halg : μ.real (Metric.ball x r) - μ.real (Metric.closedBall x δ) / a =
          -μ.real (D x) + μ.real (Metric.closedBall x δ) * (1 - a⁻¹) := by
        rw [hcb_split, div_eq_mul_inv]; ring
      rw [halg]
      calc |-μ.real (D x) + μ.real (Metric.closedBall x δ) * (1 - a⁻¹)|
          ≤ |-μ.real (D x)| + |μ.real (Metric.closedBall x δ) * (1 - a⁻¹)| := abs_add_le _ _
        _ = μ.real (D x) + μ.real (Metric.closedBall x δ) * |1 - a⁻¹| := by
            rw [abs_neg, abs_of_nonneg measureReal_nonneg, abs_mul,
              abs_of_nonneg measureReal_nonneg]
        _ ≤ μ.real (D x) + 1 * |1 - a⁻¹| := by gcongr; simp
        _ = μ.real (D x) + |1 - a⁻¹| := by rw [one_mul]
    exact mul_le_mul hcoeff (Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x) (abs_nonneg _)
      (add_nonneg measureReal_nonneg (abs_nonneg _))
  have hsplit : (∫ z, f z ∂μ) - ∑ x ∈ M_star, (μ.real (Metric.closedBall x δ) / a) * f x =
      ((∫ z, f z ∂μ) - ∑ x ∈ M_star, μ.real (Metric.ball x r) * f x) +
        ((∑ x ∈ M_star, μ.real (Metric.ball x r) * f x) -
          ∑ x ∈ M_star, (μ.real (Metric.closedBall x δ) / a) * f x) := by ring
  have htri : |(∫ z, f z ∂μ) - ∑ x ∈ M_star, (μ.real (Metric.closedBall x δ) / a) * f x| ≤
      ε' + err n := by
    rw [hsplit]
    calc _ ≤ (ε' + μ.real Uᶜ * B) + ∑ x ∈ M_star, (μ.real (D x) + |1 - a⁻¹|) * B :=
            (abs_add_le _ _).trans (add_le_add hpiece1 hpiece2)
      _ = ε' + err n := by simp [err, μ, a, add_assoc]
  calc |(∫ z, f z ∂μ) - ∑ x ∈ M_star, (μ.real (Metric.closedBall x δ) / a) * f x|
      ≤ ε' + err n := htri
    _ < ε' + ε' := by linarith [hN n hn]
    _ = η := add_halves η

end WeightSplit

end Papers.arxiv_2310_02899
