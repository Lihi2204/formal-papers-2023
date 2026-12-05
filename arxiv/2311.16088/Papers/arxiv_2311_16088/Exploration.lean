module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2311_16088.Model
public import TauCeti.Probability.Distributions.Gumbel.Basic

import PaperLib.Probability.WeakConvergence.MultivariateCdf
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Long-Range First-Passage Percolation on the Torus: Exploration Foundations

This module formalizes in Lean with standard Lean axioms the foundational exploration tools for
long-range first-passage percolation on the discrete torus from Remco van der Hofstad and Bas
Lodewijks, *Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Convergence in probability across indexed spaces and univariate Helly–Bray helpers**:
   `TendstoInProbabilityConst`, two-sided tail criterion, equivalence with
   `MeasureTheory.TendstoInMeasure`, and univariate Helly–Bray / Slutsky distribution-limit
   lemmas.
2. **Exploration rates and almost-sure distinctness**: `explorationRate`, decomposition into
   `torusRateSum` minus internal rates, deterministic upper and spatial lower bounds, canonical
   product edge-space law transfer, and almost-sure injectivity of transmission times.
3. **Stopping characterizations and shifted exponential scaling**: fixed-time and discovery-time
   stopping characterizations `fppBall_eq_iff`, `fppBall_discoveryTime_eq_iff_of_injective`,
   one-step discovery-time increment formulas, and shifted exponential restriction identities.

## Main declarations

* `Papers.«arxiv-2311.16088».TendstoInProbabilityConst`,
  `Papers.«arxiv-2311.16088».tendstoInProbabilityConst_of_upper_lower`,
  `Papers.«arxiv-2311.16088».tendstoInProbabilityConst_iff_tendstoInMeasure`
* `Papers.«arxiv-2311.16088».explorationRate`,
  `Papers.«arxiv-2311.16088».explorationRate_eq_sum_torusRateSum_sub`,
  `Papers.«arxiv-2311.16088».exists_explorationRate_lower_bound`,
  `Papers.«arxiv-2311.16088».ae_injective_transmissionTime`,
  `Papers.«arxiv-2311.16088».ae_injective_subsetTransmissionTime`
* `Papers.«arxiv-2311.16088».fppBall_eq_iff`,
  `Papers.«arxiv-2311.16088».fppBall_discoveryTime_eq_iff_of_injective`,
  `Papers.«arxiv-2311.16088».subsetDiscoveryTime_next_sub_eq_of_subsetFppBall_eq`,
  `Papers.«arxiv-2311.16088».pi_restrict_Ioi_map_sub_expMeasure`

## Source correspondence

* Section 2.1 (`sec:birth`, eqs. `eq:lambdaj`, `eq:Lambdabounds`, `bounds-Gamma-j`):
  `explorationRate`, `explorationRate_eq_sum_torusRateSum_sub`, `explorationRate_le`,
  `exists_explorationRate_lower_bound`.
* Section 2.2 (`sec-growth-rate-CTBP`): `TendstoInProbabilityConst`,
  `tendstoInDistribution_real_of_tendsto_cdf`,
  `tendstoInDistribution_of_tendstoInProbability_sub_zero`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2311_16088

namespace Papers.arxiv_2311_16088

/-! ### 1. Convergence in Probability Across Indexed Spaces and Weak-Convergence Helpers -/

/-- Convergence in probability of real random variables `X i : Ω i → ℝ` on an indexed family of
measure spaces `(Ω i, P i)` toward a deterministic constant `c` along a filter `l`. -/
def TendstoInProbabilityConst {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, MeasureTheory.Measure (Ω i))
    (X : ∀ i, Ω i → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ i in l, AEMeasurable (X i) (P i)) ∧
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0)

theorem tendstoInProbabilityConst_def {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (c : ℝ) :
    TendstoInProbabilityConst l P X c =
      ((∀ᶠ i in l, AEMeasurable (X i) (P i)) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0)) := by
  rfl

theorem tendstoInProbabilityConst_iff {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℝ} {c : ℝ} :
    TendstoInProbabilityConst l P X c ↔
      (∀ᶠ i in l, AEMeasurable (X i) (P i)) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0) := by
  rfl

/-- Upper and lower tail probabilities vanishing for every `ε > 0` imply convergence in probability
to `c`. -/
theorem tendstoInProbabilityConst_of_upper_lower {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} {c : ℝ} (hX : ∀ᶠ i in l, AEMeasurable (X i) (P i))
    (hupper : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | c + ε ≤ X i ω}) l (𝓝 0))
    (hlower : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | X i ω ≤ c - ε}) l (𝓝 0)) :
    TendstoInProbabilityConst l P X c := by
  rw [tendstoInProbabilityConst_iff]
  refine ⟨hX, fun ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hupper ε hε).add (hlower ε hε)) (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
  have hsub : {ω | ε ≤ |X i ω - c|} ⊆ {ω | c + ε ≤ X i ω} ∪ {ω | X i ω ≤ c - ε} := fun ω hω ↦ by
    change ε ≤ |X i ω - c| at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by change c + ε ≤ X i ω; linarith)
    · exact Or.inr (by change X i ω ≤ c - ε; linarith)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- On a fixed finite measure space `(Ω₀, P₀)`, `TendstoInProbabilityConst` coincides with
`MeasureTheory.TendstoInMeasure` toward the constant function `fun _ ↦ c`. -/
theorem tendstoInProbabilityConst_iff_tendstoInMeasure {ι Ω₀ : Type*} {l : Filter ι}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {X : ι → Ω₀ → ℝ} {c : ℝ} (hX : ∀ i, AEMeasurable (X i) P₀) :
    TendstoInProbabilityConst l (fun _ ↦ P₀) X c ↔
      MeasureTheory.TendstoInMeasure P₀ X l (fun _ ↦ c) := by
  rw [tendstoInProbabilityConst_iff, tendstoInMeasure_iff_measureReal_norm]
  simp [Eventually.of_forall hX, Real.norm_eq_abs]

private noncomputable abbrev finOneEmb (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ t

private theorem continuous_finOneEmb : Continuous finOneEmb := by
  fun_prop

private theorem finOneEmb_eta (x : EuclideanSpace ℝ (Fin 1)) : finOneEmb (x 0) = x := by
  ext i; fin_cases i; rfl

/-- Univariate Helly–Bray criterion: pointwise convergence of cumulative distribution functions on
`ℝ` implies convergence in distribution across an indexed family of probability spaces. -/
theorem tendstoInDistribution_real_of_tendsto_cdf {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} (hX : ∀ i, AEMeasurable (X i) (P i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcdf : ∀ t : ℝ, Tendsto (fun i ↦ (P i).real {ω | X i ω ≤ t}) l (𝓝 (cdf ν t))) :
    TendstoInDistribution X l (id : ℝ → ℝ) P ν := by
  have hvec : TendstoInDistribution (fun i ω ↦ finOneEmb (X i ω)) l finOneEmb P ν := by
    refine TendstoInDistribution.of_tendsto_multivariateCdf_of_forall_dense
      (fun i ↦ continuous_finOneEmb.measurable.comp_aemeasurable (hX i))
      continuous_finOneEmb.measurable.aemeasurable (D := fun _ ↦ Set.univ)
      (fun _ ↦ dense_univ) fun x _ ↦ ?_
    have hmap_i (i : ι) :
        multivariateCdf ((P i).map (fun ω ↦ finOneEmb (X i ω))) x =
          (P i).real {ω | X i ω ≤ x 0} := by
      have : IsProbabilityMeasure ((P i).map (X i)) :=
        (hasLaw_map (hX i)).isProbabilityMeasure_iff.mp inferInstance
      have hcomp : (P i).map (fun ω ↦ finOneEmb (X i ω)) =
          ((P i).map (X i)).map finOneEmb :=
        (AEMeasurable.map_map_of_aemeasurable continuous_finOneEmb.measurable.aemeasurable
          (hX i)).symm
      rw [hcomp, ← finOneEmb_eta x, multivariateCdf_map_fin_one_eq_cdf,
        Measure.cdf_map _ _ (hX i)]
      rfl
    have hmap_ν : multivariateCdf (ν.map finOneEmb) x = cdf ν (x 0) := by
      rw [← finOneEmb_eta x, multivariateCdf_map_fin_one_eq_cdf]
      rfl
    simp_rw [hmap_i, hmap_ν]
    exact hcdf (x 0)
  have hproj : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    PiLp.continuous_apply 2 _ 0
  exact hvec.continuous_comp hproj

/-- Converse univariate Helly–Bray evaluation at continuity points of the limiting CDF. -/
theorem tendsto_cdf_of_tendstoInDistribution_real {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution X l (id : ℝ → ℝ) P ν) {t : ℝ} (ht : ContinuousAt (cdf ν) t) :
    Tendsto (fun i ↦ (P i).real {ω | X i ω ≤ t}) l (𝓝 (cdf ν t)) := by
  have hvec : TendstoInDistribution (fun i ↦ finOneEmb ∘ X i) l (finOneEmb ∘ id) P ν :=
    h.continuous_comp continuous_finOneEmb
  have hnull : ν {t} = 0 := (Measure.continuousAt_cdf_iff ν t).mp ht
  have hcoord : ∀ j : Fin 1, (ν.map finOneEmb) {y | y j = finOneEmb t j} = 0 := fun j ↦ by
    fin_cases j
    have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 = finOneEmb t 0} :=
      (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
    change (ν.map finOneEmb) {y : EuclideanSpace ℝ (Fin 1) | y 0 = finOneEmb t 0} = 0
    rw [Measure.map_apply continuous_finOneEmb.measurable hm]
    have hpre : finOneEmb ⁻¹' {y : EuclideanSpace ℝ (Fin 1) | y 0 = finOneEmb t 0} = {t} := by
      ext s; simp [finOneEmb]
    rw [hpre, hnull]
  have hcont : ContinuousAt (multivariateCdf (ν.map (finOneEmb ∘ id))) (finOneEmb t) :=
    continuousAt_multivariateCdf_of_forall_coord_null _ hcoord
  have hlim := hvec.tendsto_multivariateCdf_of_continuousAt hcont
  have hmap_i (i : ι) :
      multivariateCdf ((P i).map (finOneEmb ∘ X i)) (finOneEmb t) =
        (P i).real {ω | X i ω ≤ t} := by
    have : IsProbabilityMeasure ((P i).map (X i)) :=
      (hasLaw_map (h.forall_aemeasurable i)).isProbabilityMeasure_iff.mp inferInstance
    have hcomp : (P i).map (finOneEmb ∘ X i) = ((P i).map (X i)).map finOneEmb :=
      (AEMeasurable.map_map_of_aemeasurable continuous_finOneEmb.measurable.aemeasurable
        (h.forall_aemeasurable i)).symm
    rw [hcomp, multivariateCdf_map_fin_one_eq_cdf, Measure.cdf_map _ _ (h.forall_aemeasurable i)]
    rfl
  have hmap_ν : multivariateCdf (ν.map (finOneEmb ∘ id)) (finOneEmb t) = cdf ν t :=
    multivariateCdf_map_fin_one_eq_cdf ν t
  simpa only [hmap_i, hmap_ν] using hlim

/-- Slutsky perturbation across indexed probability spaces for a continuous limiting CDF: if `X i`
converges in distribution to `ν` with continuous CDF and `|Y i - X i| → 0` in probability, then
`Y i` also converges in distribution to `ν`. -/
theorem tendstoInDistribution_of_tendstoInProbability_sub_zero {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {X Y : ∀ i, Ω i → ℝ} (hY : ∀ i, AEMeasurable (Y i) (P i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν))
    (hX : TendstoInDistribution X l (id : ℝ → ℝ) P ν)
    (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Y i ω - X i ω|}) l (𝓝 0)) :
    TendstoInDistribution Y l (id : ℝ → ℝ) P ν := by
  refine tendstoInDistribution_real_of_tendsto_cdf P hY ν fun t ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) (ε / 2)
    (half_pos hε)
  have hδ_hi : |cdf ν (t + δ / 2) - cdf ν t| < ε / 2 :=
    hδ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith)
  have hδ_lo : |cdf ν (t - δ / 2) - cdf ν t| < ε / 2 :=
    hδ (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith)
  have hlim_hi := (tendsto_cdf_of_tendstoInDistribution_real P hX hcont.continuousAt
    (t := t + δ / 2)).add (hdiff (δ / 2) (half_pos hδ_pos))
  have hlim_lo := (tendsto_cdf_of_tendstoInDistribution_real P hX hcont.continuousAt
    (t := t - δ / 2)).sub (hdiff (δ / 2) (half_pos hδ_pos))
  have hev_hi := (Metric.tendsto_nhds.mp hlim_hi) (ε / 2 - |cdf ν (t + δ / 2) - cdf ν t|)
    (sub_pos.mpr hδ_hi)
  have hev_lo := (Metric.tendsto_nhds.mp hlim_lo) (ε / 2 - |cdf ν (t - δ / 2) - cdf ν t|)
    (sub_pos.mpr hδ_lo)
  filter_upwards [hev_hi, hev_lo] with i hi_up hi_lo
  have hle_up : (P i).real {ω | Y i ω ≤ t} ≤
      (P i).real {ω | X i ω ≤ t + δ / 2} + (P i).real {ω | δ / 2 ≤ |Y i ω - X i ω|} := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    change Y i ω ≤ t at hω
    by_cases h1 : X i ω ≤ t + δ / 2
    · exact Or.inl h1
    · refine Or.inr ?_
      change δ / 2 ≤ |Y i ω - X i ω|
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self (X i ω - Y i ω))
  have hle_lo : (P i).real {ω | X i ω ≤ t - δ / 2} ≤
      (P i).real {ω | Y i ω ≤ t} + (P i).real {ω | δ / 2 ≤ |Y i ω - X i ω|} := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    change X i ω ≤ t - δ / 2 at hω
    by_cases h1 : Y i ω ≤ t
    · exact Or.inl h1
    · refine Or.inr ?_
      change δ / 2 ≤ |Y i ω - X i ω|
      exact le_trans (by linarith) (le_abs_self (Y i ω - X i ω))
  rw [Real.dist_eq, add_zero] at hi_up
  rw [Real.dist_eq, sub_zero] at hi_lo
  have h1 := (abs_lt.mp hi_up).2
  have h2 := (abs_lt.mp hi_lo).1
  have h3 := (abs_lt.mp hδ_hi).2
  have h4 := (abs_lt.mp hδ_lo).1
  have h5 := le_abs_self (cdf ν (t + δ / 2) - cdf ν t)
  have h6 := neg_le_abs (cdf ν (t - δ / 2) - cdf ν t)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Exploration Rate `explorationRate`, Edge Product Law, and Almost-Sure Distinctness -/

/-- Translation invariance of the scaling rate sum around any torus vertex `x`. -/
theorem torusRateSum_eq_sum_erase {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (x : DiscreteTorus d m) :
    torusRateSum d m p α = ∑ y ∈ Finset.univ.erase x, torusNorm p (x - y) ^ (-α) := by
  rw [torusRateSum_def]
  refine Finset.sum_bij (fun u _ ↦ x - u) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_erase.mpr ⟨sub_eq_self.not.mpr (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h
    exact sub_right_injective h
  · intro y hy
    exact ⟨x - y, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm,
      Finset.mem_univ _⟩, sub_sub_cancel x y⟩
  · intro u _
    rw [sub_sub_cancel]

/-- Total birth rate `Λ(S) = ∑_{x ∈ S} ∑_{y ∉ S} ‖x - y‖_p^{-α}` at which the exploration ball `S`
discovers a new vertex (`0` when `m = 0`). -/
noncomputable def explorationRate {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) : ℝ :=
  if hm : m = 0 then 0
  else
    let _ : NeZero m := ⟨hm⟩
    ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, torusNorm p (x - y) ^ (-α)

theorem explorationRate_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) :
    explorationRate p α S =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, torusNorm p (x - y) ^ (-α) := by
  simp [explorationRate, NeZero.ne m]

/-- Decomposition of the exploration rate into `∑_{x ∈ S} (R_n - ∑_{y ∈ S \ {x}} ‖x - y‖_p^{-α})`.
-/
theorem explorationRate_eq_sum_torusRateSum_sub {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) :
    explorationRate p α S =
      ∑ x ∈ S, (torusRateSum d m p α - ∑ y ∈ S.erase x, torusNorm p (x - y) ^ (-α)) := by
  rw [explorationRate_def]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [torusRateSum_eq_sum_erase p α x]
  have hunion : Finset.univ \ S ∪ S.erase x = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (hyS | ⟨hyx, _⟩)
      · exact ⟨fun hxy ↦ hyS (hxy ▸ hx), trivial⟩
      · exact ⟨hyx, trivial⟩
    · rintro ⟨hyx, -⟩
      exact if hyS : y ∈ S then Or.inr ⟨hyx, hyS⟩ else Or.inl hyS
  have hdisj : Disjoint (Finset.univ \ S) (S.erase x) :=
    Finset.disjoint_left.mpr fun _ hy1 hy2 ↦
      (Finset.mem_sdiff.mp hy1).2 (Finset.mem_of_mem_erase hy2)
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_right]

/-- Strict positivity of `explorationRate p α S` whenever `S` is nonempty and proper. -/
theorem explorationRate_pos {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {S : Finset (DiscreteTorus d m)} (hS : S.Nonempty) (hlt : S.card < m ^ d) :
    0 < explorationRate p α S := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hcompl_ne : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, card_discreteTorus]
    omega
  obtain ⟨y₀, hy₀⟩ := hcompl_ne
  have hxy₀ : x₀ - y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ (Finset.mem_sdiff.mp hy₀).2 (h ▸ hx₀)
  rw [explorationRate_def]
  refine Finset.sum_pos' (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      Real.rpow_nonneg (torusNorm_nonneg hp _) _) ⟨x₀, hx₀, ?_⟩
  exact Finset.sum_pos' (fun y _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp _) _)
    ⟨y₀, hy₀, Real.rpow_pos_of_pos (torusNorm_pos_of_ne_zero hp hxy₀) _⟩

/-- Deterministic Yule upper bound `explorationRate p α S ≤ |S| * torusRateSum d m p α`. -/
theorem explorationRate_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) :
    explorationRate p α S ≤ (S.card : ℝ) * torusRateSum d m p α := by
  rw [explorationRate_eq_sum_torusRateSum_sub]
  refine (Finset.sum_le_sum fun x _ ↦ sub_le_self _ ?_).trans (by simp)
  exact Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp _) _

/-- Uniform spatial lower bound on `explorationRate p α S` for all nonempty subsets `S`. -/
theorem exists_explorationRate_lower_bound {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (S : Finset (DiscreteTorus d m)),
      (S.card : ℝ) * (torusRateSum d m p α - C * ((S.card - 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ))) ≤
        explorationRate p α S := by
  obtain ⟨C, hC_pos, hC⟩ := exists_subset_rate_sum_bound hd hp hα₀ hαd
  refine ⟨C, hC_pos, fun m _ S ↦ ?_⟩
  rw [explorationRate_eq_sum_torusRateSum_sub]
  have hterm : ∀ x ∈ S,
      torusRateSum d m p α - C * ((S.card - 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ)) ≤
        torusRateSum d m p α - ∑ y ∈ S.erase x, torusNorm p (x - y) ^ (-α) := fun x hx ↦ by
    let emb : DiscreteTorus d m ↪ DiscreteTorus d m := ⟨fun y ↦ x - y, sub_right_injective⟩
    let W : Finset (DiscreteTorus d m) := (S.erase x).map emb
    have h0W : (0 : DiscreteTorus d m) ∉ W := by
      intro h0
      obtain ⟨y, hy, hy0⟩ := Finset.mem_map.mp h0
      exact (Finset.mem_erase.mp hy).1 (sub_eq_zero.mp hy0).symm
    have hcard : W.card = S.card - 1 := by
      rw [Finset.card_map, Finset.card_erase_of_mem hx]
    have hsum_eq : ∑ y ∈ S.erase x, torusNorm p (x - y) ^ (-α) =
        ∑ u ∈ W, torusNorm p u ^ (-α) :=
      (Finset.sum_map (S.erase x) emb fun u ↦ torusNorm p u ^ (-α)).symm
    linarith [hsum_eq ▸ hcard ▸ hC m W h0W]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Product measure of rate-one exponentials over all undirected torus edges. -/
noncomputable def edgeSpaceMeasure (d m : ℕ) [NeZero m] : Measure (TorusEdge d m → ℝ) :=
  Measure.pi fun _ : TorusEdge d m ↦ ProbabilityTheory.expMeasure 1

theorem edgeSpaceMeasure_def (d m : ℕ) [NeZero m] :
    edgeSpaceMeasure d m = Measure.pi fun _ : TorusEdge d m ↦ ProbabilityTheory.expMeasure 1 := by
  rfl

/-- Canonical edge-weight product measure `edgeSpaceMeasure d m` is a probability measure. -/
instance instIsProbabilityMeasureEdgeSpaceMeasure (d m : ℕ) [NeZero m] :
    IsProbabilityMeasure (edgeSpaceMeasure d m) := by
  rw [edgeSpaceMeasure_def]; infer_instance

/-- Law-transfer theorem: on a probability space `(Ω, P)`, any i.i.d. rate-one exponential edge
family `(E e)_{e}` maps with exact law `edgeSpaceMeasure d m` to the canonical edge space. -/
theorem IsIidRateOneExp.hasLaw_edgeSpaceMeasure {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E) :
    HasLaw (fun ω e ↦ E e ω) (edgeSpaceMeasure d m) P where
  aemeasurable := AEMeasurable.of_eval fun e ↦ hE.aemeasurable e
  map_eq := by
    obtain ⟨hind, hlaw⟩ := (isIidRateOneExp_iff P E).mp hE
    have hiff := ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun e ↦ hE.aemeasurable e
    rw [edgeSpaceMeasure_def, hiff.mp hind]
    exact congrArg Measure.pi (funext fun e ↦ (hlaw e).map_eq)

private theorem odd_countP_mem_edges_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (hw : w.IsPath) (z : V) :
    Odd (w.edges.countP fun e ↦ decide (z ∈ e)) ↔ (z = a ↔ z ≠ b) := by
  induction w with
  | nil => simp
  | @cons a c b hadj q ih =>
    have hq_path : q.IsPath := hw.of_cons
    have ha_not_mem : a ∉ q.support := (List.nodup_cons.mp hw.support_nodup).1
    have hab : a ≠ b := fun h ↦ ha_not_mem (h ▸ q.end_mem_support)
    have hac : a ≠ c := hadj.ne
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    by_cases hza : z = a
    · subst hza
      simp [Sym2.mem_iff, Nat.odd_add_one, ih hq_path, hac, hab]
    · by_cases hzc : z = c
      · subst hzc
        simp [Sym2.mem_iff, Nat.odd_add_one, ih hq_path, hza]
      · simp [Sym2.mem_iff, hza, hzc, ih hq_path]

private noncomputable def pathEdgeFinset {d m : ℕ} {u v : DiscreteTorus d m}
    (π : (TorusGraph d m).Path u v) : Finset (TorusEdge d m) :=
  (π.1.darts.map fun δ ↦ (⟨δ.edge, δ.edge_mem⟩ : TorusEdge d m)).toFinset

private theorem pathEdgeFinset_nodup_map {d m : ℕ} {u v : DiscreteTorus d m}
    (π : (TorusGraph d m).Path u v) :
    (π.1.darts.map fun δ ↦ (⟨δ.edge, δ.edge_mem⟩ : TorusEdge d m)).Nodup := by
  have hedges : π.1.edges.Nodup := π.2.edges_nodup
  rw [SimpleGraph.Walk.edges] at hedges
  exact List.Nodup.of_map Subtype.val (by rwa [List.map_map])

private theorem pathWeight_eq_sum_pathEdgeFinset {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) {u v : DiscreteTorus d m} (π : (TorusGraph d m).Path u v) :
    pathWeight p α E π = ∑ e ∈ pathEdgeFinset π, edgeNorm p e ^ α * E e := by
  rw [pathWeight_def]
  have hmap : (π.1.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩) =
      (π.1.darts.map fun δ ↦ (⟨δ.edge, δ.edge_mem⟩ : TorusEdge d m)).map
        (fun e ↦ edgeNorm p e ^ α * E e) := by
    simp [List.map_map, edgeWeight_def]
  rw [hmap, ← List.sum_toFinset _ (pathEdgeFinset_nodup_map π), pathEdgeFinset]

private theorem pathEdgeFinset_ne_of_ne {d m : ℕ} {v u₁ u₂ : DiscreteTorus d m}
    (hu : u₁ ≠ u₂) (π₁ : (TorusGraph d m).Path v u₁) (π₂ : (TorusGraph d m).Path v u₂) :
    pathEdgeFinset π₁ ≠ pathEdgeFinset π₂ := by
  intro heq
  have hmap_eq (u : DiscreteTorus d m) (π : (TorusGraph d m).Path v u) :
      π.1.edges.countP (fun e ↦ decide (u₁ ∈ e)) =
        ((pathEdgeFinset π).filter fun e ↦ u₁ ∈ e.1).card := by
    have h1 : π.1.edges = (π.1.darts.map fun δ ↦ (⟨δ.edge, δ.edge_mem⟩ : TorusEdge d m)).map
        Subtype.val := by simp [SimpleGraph.Walk.edges, List.map_map]
    rw [h1, List.countP_map]
    have hnodup := pathEdgeFinset_nodup_map π
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _),
      List.toFinset_filter]
    rfl
  have hcnt : π₁.1.edges.countP (fun e ↦ decide (u₁ ∈ e)) =
      π₂.1.edges.countP (fun e ↦ decide (u₁ ∈ e)) := by
    rw [hmap_eq u₁ π₁, hmap_eq u₂ π₂, heq]
  have hodd₁ := odd_countP_mem_edges_iff π₁.1 π₁.2 u₁
  have hodd₂ := odd_countP_mem_edges_iff π₂.1 π₂.2 u₁
  rw [hcnt, hodd₂] at hodd₁
  simp [hu] at hodd₁

private theorem measure_pathWeight_eq_zero {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {v u₁ u₂ : DiscreteTorus d m} (hu : u₁ ≠ u₂)
    (π₁ : (TorusGraph d m).Path v u₁) (π₂ : (TorusGraph d m).Path v u₂) :
    edgeSpaceMeasure d m {E | pathWeight p α E π₁ = pathWeight p α E π₂} = 0 := by
  have hne := pathEdgeFinset_ne_of_ne hu π₁ π₂
  have hsymm : ¬(pathEdgeFinset π₁ ⊆ pathEdgeFinset π₂ ∧ pathEdgeFinset π₂ ⊆ pathEdgeFinset π₁) :=
    fun ⟨h1, h2⟩ ↦ hne (Finset.Subset.antisymm h1 h2)
  suffices haux : ∀ {w₁ w₂ : DiscreteTorus d m} (q₁ : (TorusGraph d m).Path v w₁)
      (q₂ : (TorusGraph d m).Path v w₂), ¬(pathEdgeFinset q₁ ⊆ pathEdgeFinset q₂) →
      edgeSpaceMeasure d m {E | pathWeight p α E q₁ = pathWeight p α E q₂} = 0 by
    rcases not_and_or.mp hsymm with h1 | h2
    · exact haux π₁ π₂ h1
    · have hset : {E | pathWeight p α E π₁ = pathWeight p α E π₂} =
          {E | pathWeight p α E π₂ = pathWeight p α E π₁} := by ext E; exact eq_comm
      rw [hset]; exact haux π₂ π₁ h2
  intro w₁ w₂ q₁ q₂ hnot_sub
  obtain ⟨e₀, he₀₁, he₀₂⟩ := Finset.not_subset.mp hnot_sub
  let c₀ : ℝ := edgeNorm p e₀ ^ α
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (edgeNorm_pos hp e₀) α
  let p₀ : TorusEdge d m → Prop := fun e ↦ e.1 = e₀.1
  let e₀Sub : {e : TorusEdge d m // p₀ e} := ⟨e₀, rfl⟩
  let g : ({e : TorusEdge d m // ¬p₀ e} → ℝ) → ℝ := fun f ↦
    ((∑ e ∈ (pathEdgeFinset q₂).attach,
        if h : p₀ e.1 then 0 else edgeNorm p e.1 ^ α * f ⟨e.1, h⟩) -
      (∑ e ∈ ((pathEdgeFinset q₁).erase e₀).attach,
        if h : p₀ e.1 then 0 else edgeNorm p e.1 ^ α * f ⟨e.1, h⟩)) / c₀
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusEdge d m ↦ ℝ) p₀
  have hmp : MeasurePreserving eqv (edgeSpaceMeasure d m)
      ((Measure.pi fun _ : {e // p₀ e} ↦ expMeasure 1).prod
        (Measure.pi fun _ : {e // ¬p₀ e} ↦ expMeasure 1)) := by
    rw [edgeSpaceMeasure_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : TorusEdge d m ↦ expMeasure 1) p₀
  let A : Set (({e : TorusEdge d m // p₀ e} → ℝ) × ({e : TorusEdge d m // ¬p₀ e} → ℝ)) :=
    {ab | ab.1 e₀Sub = g ab.2}
  have hg_cont : Continuous g := by
    have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ({e : TorusEdge d m // ¬p₀ e} → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous fun x ↦ ∑ i ∈ s, f i x := by
      intro ι s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
          ext x; exact Finset.sum_insert ha
        rw [hsum]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    unfold g
    refine Continuous.div_const (Continuous.sub ?_ ?_) c₀
    · refine hcont_sum _ _ fun e _ ↦ ?_
      split_ifs with h
      · exact continuous_const
      · exact continuous_const.mul
          (continuous_apply (⟨e.1, h⟩ : {x : TorusEdge d m // ¬p₀ x}))
    · refine hcont_sum _ _ fun e _ ↦ ?_
      split_ifs with h
      · exact continuous_const
      · exact continuous_const.mul
          (continuous_apply (⟨e.1, h⟩ : {x : TorusEdge d m // ¬p₀ x}))
  have hA_meas : MeasurableSet A :=
    (isClosed_eq ((continuous_apply e₀Sub).comp continuous_fst)
      (hg_cont.comp continuous_snd)).measurableSet
  have hsub : {E | pathWeight p α E q₁ = pathWeight p α E q₂} ⊆ eqv ⁻¹' A := fun E hE ↦ by
    change pathWeight p α E q₁ = pathWeight p α E q₂ at hE
    rw [pathWeight_eq_sum_pathEdgeFinset, pathWeight_eq_sum_pathEdgeFinset,
      ← Finset.add_sum_erase _ _ he₀₁] at hE
    have hsum₁ : ∑ e ∈ (pathEdgeFinset q₁).erase e₀, edgeNorm p e ^ α * E e =
        ∑ e ∈ ((pathEdgeFinset q₁).erase e₀).attach,
          if h : p₀ e.1 then 0 else edgeNorm p e.1 ^ α * E e.1 := by
      rw [← Finset.sum_attach ((pathEdgeFinset q₁).erase e₀)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hne₀ : ¬p₀ e.1 := fun h ↦ (Finset.mem_erase.mp e.2).1 (Subtype.ext h)
      rw [dite_eq_right hne₀]
    have hsum₂ : ∑ e ∈ pathEdgeFinset q₂, edgeNorm p e ^ α * E e =
        ∑ e ∈ (pathEdgeFinset q₂).attach,
          if h : p₀ e.1 then 0 else edgeNorm p e.1 ^ α * E e.1 := by
      rw [← Finset.sum_attach (pathEdgeFinset q₂)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hne₀ : ¬p₀ e.1 := fun h ↦ he₀₂ (Subtype.ext h ▸ e.2)
      rw [dite_eq_right hne₀]
    rw [hsum₁, hsum₂] at hE
    change E e₀ =
      ((∑ e ∈ (pathEdgeFinset q₂).attach,
          if h : p₀ e.1 then 0 else edgeNorm p e.1 ^ α * E e.1) -
        (∑ e ∈ ((pathEdgeFinset q₁).erase e₀).attach,
          if h : p₀ e.1 then 0 else edgeNorm p e.1 ^ α * E e.1)) / c₀
    rw [eq_div_iff hc₀_pos.ne']
    dsimp only [c₀]
    linarith
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage hA_meas.nullMeasurableSet, Measure.prod_apply_symm hA_meas]
  have hslice : ∀ f : {e // ¬p₀ e} → ℝ,
      (Measure.pi fun _ : {e // p₀ e} ↦ expMeasure 1) ((Prod.mk · f) ⁻¹' A) = 0 := fun f ↦ by
    change (Measure.pi fun _ : {e // p₀ e} ↦ expMeasure 1) {a | a e₀Sub = g f} = 0
    exact Measure.pi_hyperplane (fun _ : {e // p₀ e} ↦ expMeasure 1) e₀Sub (g f)
  simp [hslice]

private theorem ae_forall_pathWeight_ne_edgeSpaceMeasure {d m : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α : ℝ) :
    ∀ᵐ E ∂edgeSpaceMeasure d m, ∀ (v u₁ u₂ : DiscreteTorus d m), u₁ ≠ u₂ →
      ∀ (π₁ : (TorusGraph d m).Path v u₁) (π₂ : (TorusGraph d m).Path v u₂),
        pathWeight p α E π₁ ≠ pathWeight p α E π₂ := by
  rw [ae_all_iff]; intro v
  rw [ae_all_iff]; intro u₁
  rw [ae_all_iff]; intro u₂
  by_cases hu : u₁ = u₂
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hu).elim
  · refine Filter.Eventually.mono ?_ fun _ h _ ↦ h
    rw [ae_all_iff]; intro π₁
    rw [ae_all_iff]; intro π₂
    rw [ae_iff]
    refine measure_mono_null (fun E hE ↦ ?_) (measure_pathWeight_eq_zero hp α hu π₁ π₂)
    change ¬pathWeight p α E π₁ ≠ pathWeight p α E π₂ at hE
    exact not_ne_iff.mp hE

/-- Almost surely under i.i.d. rate-one exponential edge weights, `subsetTransmissionTime` from `v`
is injective on `S` for every subset `S` containing `v`. -/
theorem ae_injective_subsetTransmissionTime {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E) :
    ∀ᵐ ω ∂P, ∀ (S : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m), v ∈ S →
      Set.InjOn (subsetTransmissionTime p α (E · ω) S v) (S : Set (DiscreteTorus d m)) := by
  rcases isEmpty_or_nonempty (TorusEdge d m) with h_empty | h_ne
  · refine Filter.Eventually.of_forall fun ω S v _ u₁ _ u₂ _ _ ↦ ?_
    by_contra hne
    exact h_empty.false (mkTorusEdge hne)
  · obtain ⟨e₀⟩ := h_ne
    have : IsProbabilityMeasure P := (((isIidRateOneExp_iff P E).mp hE).2 e₀).isProbabilityMeasure
    have hm_pred : Measurable fun f : TorusEdge d m → ℝ ↦
        ∀ (S : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m), v ∈ S →
          Set.InjOn (subsetTransmissionTime p α f S v) (S : Set (DiscreteTorus d m)) := by
      classical
      have hset : {f : TorusEdge d m → ℝ |
          ∀ (S : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m), v ∈ S →
            Set.InjOn (subsetTransmissionTime p α f S v) (S : Set (DiscreteTorus d m))} =
          ⋂ S : Finset (DiscreteTorus d m), ⋂ v ∈ S, ⋂ u₁ ∈ S, ⋂ u₂ ∈ S.erase u₁,
            {f | subsetTransmissionTime p α f S v u₁ ≠ subsetTransmissionTime p α f S v u₂} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, ne_eq]
        refine ⟨fun h S v hv u₁ hu₁ u₂ ⟨hu₂₁, hu₂⟩ h_eq ↦ hu₂₁ (h S v hv hu₁ hu₂ h_eq).symm,
          fun h S v hv u₁ hu₁ u₂ hu₂ h_eq ↦ ?_⟩
        by_contra hne
        exact h S v hv u₁ hu₁ u₂ ⟨Ne.symm hne, hu₂⟩ h_eq
      refine measurableSet_setOfPred.mp ?_
      rw [hset]
      exact MeasurableSet.iInter fun S ↦ MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun u₁ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun u₂ ↦
        MeasurableSet.iInter fun _ ↦ (isClosed_eq (continuous_subsetTransmissionTime p α S v u₁)
          (continuous_subsetTransmissionTime p α S v u₂)).measurableSet.compl
    rw [hE.hasLaw_edgeSpaceMeasure.ae_iff hm_pred]
    filter_upwards [ae_forall_pathWeight_ne_edgeSpaceMeasure hp α] with f hf S v hv u₁ hu₁ u₂ hu₂ h
    by_contra hne
    obtain ⟨π₁, _, hπ₁⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α f hv hu₁
    obtain ⟨π₂, _, hπ₂⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α f hv hu₂
    exact hf v u₁ u₂ hne π₁ π₂ (hπ₁.trans (h.trans hπ₂.symm))

/-- Almost surely under i.i.d. rate-one exponential edge weights, `transmissionTime` from every
source vertex `v` is injective on `DiscreteTorus d m`. -/
theorem ae_injective_transmissionTime {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E) :
    ∀ᵐ ω ∂P, ∀ v : DiscreteTorus d m,
      Function.Injective (transmissionTime p α (E · ω) v) := by
  filter_upwards [ae_injective_subsetTransmissionTime hp α hE] with ω hω v u₁ u₂ heq
  have hinj := hω Finset.univ v (Finset.mem_univ v)
  exact hinj (Finset.mem_coe.mpr (Finset.mem_univ u₁)) (Finset.mem_coe.mpr (Finset.mem_univ u₂))
    (by simpa only [subsetTransmissionTime_univ] using heq)

/-! ### 3. Stopping Characterizations, 3-Way Edge Partition, and Competing Exponentials -/

private theorem mem_support_of_mem_dart_edge {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) {δ : G.Dart} (hδ : δ ∈ w.darts) {u : V} (hu : u ∈ δ.edge) :
    u ∈ w.support := by
  induction w with
  | nil => simp at hδ
  | @cons x y z hadj q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hδ
    rcases hδ with rfl | hδ'
    · rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
    · exact Or.inr (ih hδ')

theorem subsetTransmissionTime_congr_edges {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    {E₁ E₂ : TorusEdge d m → ℝ} {U : Finset (DiscreteTorus d m)}
    (hE : ∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ U) → E₁ e = E₂ e)
    (x y : DiscreteTorus d m) :
    subsetTransmissionTime p α E₁ U x y = subsetTransmissionTime p α E₂ U x y := by
  by_cases hxy : x ∈ U ∧ y ∈ U
  · have hle : ∀ {F₁ F₂ : TorusEdge d m → ℝ},
        (∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ U) → F₁ e = F₂ e) →
        subsetTransmissionTime p α F₁ U x y ≤ subsetTransmissionTime p α F₂ U x y := by
      intro F₁ F₂ hF
      obtain ⟨π, hπ, hπ_eq⟩ :=
        exists_path_subset_pathWeight_eq_subsetTransmissionTime p α F₂ hxy.1 hxy.2
      rw [← hπ_eq]
      refine (subsetTransmissionTime_le_pathWeight p α F₁ U hπ).trans_eq ?_
      rw [pathWeight_def, pathWeight_def]
      congr 1
      refine List.map_congr_left fun δ hδ ↦ ?_
      rw [edgeWeight_def, edgeWeight_def, hF ⟨δ.edge, δ.edge_mem⟩ fun u hu ↦
        hπ u (mem_support_of_mem_dart_edge π.1 hδ hu)]
    exact le_antisymm (hle hE) (hle fun e he ↦ (hE e he).symm)
  · simp [subsetTransmissionTime_def, hxy]

private theorem subset_first_exit_or_stay {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S U : Finset (DiscreteTorus d m)}
    {a b : DiscreteTorus d m} (ha : a ∈ S)
    {w : (TorusGraph d m).Walk a b} (hw : w.IsPath) (hwU : ∀ z ∈ w.support, z ∈ U) :
    (∀ z ∈ w.support, z ∈ S) ∨
      ∃ x ∈ S, ∃ y ∈ U \ S,
        subsetTransmissionTime p α E S a x + pairWeight p α E x y +
          subsetTransmissionTime p α E U y b ≤ pathWeight p α E ⟨w, hw⟩ := by
  induction w with
  | nil =>
    exact Or.inl (by simp [ha])
  | @cons a c b hadj q ih =>
    have hq : q.IsPath := hw.of_cons
    have hqU : ∀ z ∈ q.support, z ∈ U := fun z hz ↦ hwU z (List.mem_cons_of_mem a hz)
    have hcU : c ∈ U := hqU c q.start_mem_support
    have hp_cons : pathWeight p α E ⟨SimpleGraph.Walk.cons hadj q, hw⟩ =
        pairWeight p α E a c + pathWeight p α E ⟨q, hq⟩ := by
      rw [pathWeight_cons, pairWeight_of_ne p α E hadj.ne]
    by_cases hcS : c ∈ S
    · rcases ih hcS hq hqU with hstay | ⟨x, hxS, y, hyUS, hle⟩
      · exact Or.inl fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ ha) (hstay z)
      · refine Or.inr ⟨x, hxS, y, hyUS, ?_⟩
        have hac_le : subsetTransmissionTime p α E S a c ≤ pairWeight p α E a c := by
          rw [pairWeight_of_ne p α E hadj.ne, ← pathWeight_singleton p α E hadj]
          exact subsetTransmissionTime_le_pathWeight p α E S (by
            simp [SimpleGraph.Path.singleton, ha, hcS])
        have htri := subsetTransmissionTime_triangle (p := p) (α := α) hE ha hcS hxS
        rw [hp_cons]
        linarith
    · refine Or.inr ⟨a, ha, c, Finset.mem_sdiff.mpr ⟨hcU, hcS⟩, ?_⟩
      rw [hp_cons, subsetTransmissionTime_self hE S a, zero_add]
      linarith [subsetTransmissionTime_le_pathWeight p α E U hqU (π := ⟨q, hq⟩)]

theorem exists_last_exit_of_mem_sdiff {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S U : Finset (DiscreteTorus d m)}
    (hSU : S ⊆ U) {a b : DiscreteTorus d m} (ha : a ∈ S) (hb : b ∈ U \ S) :
    ∃ x ∈ S, ∃ y ∈ U \ S,
      subsetTransmissionTime p α E U a x + pairWeight p α E x y +
        subsetTransmissionTime p α E (U \ S) y b ≤ subsetTransmissionTime p α E U a b := by
  have haU : a ∈ U := hSU ha
  have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
  obtain ⟨π, hπU, hπ_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E haU hbU
  have hrevU : ∀ z ∈ π.reverse.1.support, z ∈ U := fun z hz ↦ by
    simpa using hπU z (by simpa using hz)
  rcases subset_first_exit_or_stay hE hb π.reverse.2 hrevU with
    hstay | ⟨y, hyUS, x, hxS', hle⟩
  · exfalso
    exact (Finset.mem_sdiff.mp (hstay a π.reverse.1.end_mem_support)).2 ha
  · have hxS : x ∈ S := by
      rcases Finset.mem_sdiff.mp hxS' with ⟨hxU, hx_not⟩
      by_contra hnx
      exact hx_not (Finset.mem_sdiff.mpr ⟨hxU, hnx⟩)
    refine ⟨x, hxS, y, hyUS, ?_⟩
    have hrev_wt : pathWeight p α E ⟨π.reverse.1, π.reverse.2⟩ =
        subsetTransmissionTime p α E U a b := by
      change pathWeight p α E π.reverse = _
      rw [pathWeight_reverse, hπ_eq]
    rw [subsetTransmissionTime_symm p α E U a x, pairWeight_comm p α E x y,
      subsetTransmissionTime_symm p α E (U \ S) y b]
    linarith

/-- Subset-restricted first-passage percolation ball `{u ∈ U : X^U_{v,u} ≤ t}`. -/
noncomputable def subsetFppBall {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m)
    (t : ℝ) : Finset (DiscreteTorus d m) :=
  let _ := Classical.propDecidable
  U.filter fun u ↦ subsetTransmissionTime p α E U v u ≤ t

theorem mem_subsetFppBall {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} {U : Finset (DiscreteTorus d m)} {v u : DiscreteTorus d m}
    {t : ℝ} :
    u ∈ subsetFppBall p α E U v t ↔ u ∈ U ∧ subsetTransmissionTime p α E U v u ≤ t := by
  classical simp [subsetFppBall]

theorem subsetFppBall_univ {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (t : ℝ) :
    subsetFppBall p α E Finset.univ v t = fppBall p α E v t := by
  ext u; simp [mem_subsetFppBall, mem_fppBall, subsetTransmissionTime_univ]

theorem subsetFppBall_mono {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} {U : Finset (DiscreteTorus d m)} {v : DiscreteTorus d m}
    {s t : ℝ} (hst : s ≤ t) :
    subsetFppBall p α E U v s ⊆ subsetFppBall p α E U v t := fun _ hu ↦
  mem_subsetFppBall.mpr ⟨(mem_subsetFppBall.mp hu).1, (mem_subsetFppBall.mp hu).2.trans hst⟩

theorem subsetFppBall_eq_iff {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S U : Finset (DiscreteTorus d m)}
    (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S) {t : ℝ} :
    subsetFppBall p α E U v t = S ↔
      (∀ x ∈ S, subsetTransmissionTime p α E S v x ≤ t) ∧
        ∀ x ∈ S, ∀ y ∈ U \ S,
          t < subsetTransmissionTime p α E S v x + pairWeight p α E x y := by
  constructor
  · intro hball
    have hexit : ∀ x ∈ S, ∀ y ∈ U \ S,
        t < subsetTransmissionTime p α E S v x + pairWeight p α E x y := fun x hx y hy ↦ by
      have hy_not : y ∉ subsetFppBall p α E U v t := by rw [hball]; exact (Finset.mem_sdiff.mp hy).2
      have hgt : t < subsetTransmissionTime p α E U v y :=
        not_le.mp fun hle ↦ hy_not (mem_subsetFppBall.mpr ⟨(Finset.mem_sdiff.mp hy).1, hle⟩)
      have hxy_le : subsetTransmissionTime p α E U x y ≤ pairWeight p α E x y := by
        have hxy : x ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hx)
        have hadj : (TorusGraph d m).Adj x y := hxy
        rw [pairWeight_of_ne p α E hxy, ← pathWeight_singleton p α E hadj]
        exact subsetTransmissionTime_le_pathWeight p α E U
          (by simp [SimpleGraph.Path.singleton, hSU hx, (Finset.mem_sdiff.mp hy).1])
      have htri := subsetTransmissionTime_triangle (p := p) (α := α) hE
        (hSU hv) (hSU hx) (Finset.mem_sdiff.mp hy).1
      have hmono := subsetTransmissionTime_mono p α E hv hx hSU
      linarith
    refine ⟨fun x hx ↦ ?_, hexit⟩
    have hx_mem : x ∈ subsetFppBall p α E U v t := hball ▸ hx
    have hx_le : subsetTransmissionTime p α E U v x ≤ t := (mem_subsetFppBall.mp hx_mem).2
    obtain ⟨π, hπU, hπ_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E
      (hSU hv) (hSU hx)
    rcases subset_first_exit_or_stay hE hv π.2 hπU with hstay | ⟨x', hx', y', hy', hle⟩
    · exact (subsetTransmissionTime_le_pathWeight p α E S hstay).trans (hπ_eq.le.trans hx_le)
    · exfalso
      have h1 := hexit x' hx' y' hy'
      have h2 := subsetTransmissionTime_nonneg (p := p) (α := α) hE U y' x
      linarith
  · rintro ⟨hin, hout⟩
    ext u
    rw [mem_subsetFppBall]
    constructor
    · rintro ⟨huU, hle⟩
      by_contra huS
      obtain ⟨π, hπU, hπ_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E
        (hSU hv) huU
      rcases subset_first_exit_or_stay hE hv π.2 hπU with hstay | ⟨x, hx, y, hy, hcut⟩
      · exact huS (hstay u π.1.end_mem_support)
      · have h1 := hout x hx y hy
        have h2 := subsetTransmissionTime_nonneg (p := p) (α := α) hE U y u
        linarith
    · intro huS
      exact ⟨hSU huS, (subsetTransmissionTime_mono p α E hv huS hSU).trans (hin u huS)⟩

theorem subsetTransmissionTime_eq_of_subsetFppBall_eq {d m : ℕ} [NeZero m] {p : ℝ≥0∞}
    {α : ℝ} {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S U : Finset (DiscreteTorus d m)}
    (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S) {t : ℝ}
    (hball : subsetFppBall p α E U v t = S) {x : DiscreteTorus d m} (hx : x ∈ S) :
    subsetTransmissionTime p α E U v x = subsetTransmissionTime p α E S v x := by
  refine le_antisymm (subsetTransmissionTime_mono p α E hv hx hSU) ?_
  have hout := ((subsetFppBall_eq_iff hE hSU hv).mp hball).2
  obtain ⟨π, hπU, hπ_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E
    (hSU hv) (hSU hx)
  rcases subset_first_exit_or_stay hE hv π.2 hπU with hstay | ⟨x', hx', y', hy', hle⟩
  · exact hπ_eq ▸ subsetTransmissionTime_le_pathWeight p α E S hstay
  · exfalso
    have hx_le : subsetTransmissionTime p α E U v x ≤ t :=
      (mem_subsetFppBall.mp (hball ▸ hx)).2
    have h1 := hout x' hx' y' hy'
    have h2 := subsetTransmissionTime_nonneg (p := p) (α := α) hE U y' x
    linarith

/-- Fixed-time stopping characterization: for `v ∈ S`, `fppBall p α E v t = S` holds if and only
if all `S`-restricted transmission times from `v` are at most `t` and every boundary edge exiting
`S` arrives strictly after time `t`. -/
theorem fppBall_eq_iff {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S : Finset (DiscreteTorus d m)}
    {v : DiscreteTorus d m} (hv : v ∈ S) {t : ℝ} :
    fppBall p α E v t = S ↔
      (∀ x ∈ S, subsetTransmissionTime p α E S v x ≤ t) ∧
        ∀ x ∈ S, ∀ y ∈ Finset.univ \ S,
          t < subsetTransmissionTime p α E S v x + pairWeight p α E x y := by
  rw [← subsetFppBall_univ]
  exact subsetFppBall_eq_iff hE (Finset.subset_univ S) hv

/-- Discovery time `inf {t ≥ 0 : |B_v^U(t)| ≥ k + 1}` of the `k`-th vertex from `v` inside `U`. -/
noncomputable def subsetDiscoveryTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m)
    (k : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (subsetFppBall p α E U v t).card}

theorem subsetDiscoveryTime_univ {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (k : ℕ) :
    subsetDiscoveryTime p α E Finset.univ v k = discoveryTime p α E v k := by
  rw [subsetDiscoveryTime, discoveryTime_def]
  simp_rw [subsetFppBall_univ]

theorem subsetDiscoveryTime_nonneg {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m) (k : ℕ) :
    0 ≤ subsetDiscoveryTime p α E U v k := by
  rw [subsetDiscoveryTime]
  rcases Set.eq_empty_or_nonempty {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (subsetFppBall p α E U v t).card} with
    he | hne
  · rw [he, Real.sInf_empty]
  · exact le_csInf hne fun _ ht ↦ ht.1

private theorem exists_subset_U_card_eq_iff {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} {U : Finset (DiscreteTorus d m)} {v : DiscreteTorus d m}
    {t : ℝ} {r : ℕ} :
    r ≤ (subsetFppBall p α E U v t).card ↔
      ∃ S ⊆ U, S.card = r ∧ ∀ u ∈ S, subsetTransmissionTime p α E U v u ≤ t := by
  constructor
  · intro hr
    obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hr
    exact ⟨S, fun u hu ↦ (mem_subsetFppBall.mp (hsub hu)).1, hcard,
      fun u hu ↦ (mem_subsetFppBall.mp (hsub hu)).2⟩
  · rintro ⟨S, hSU, hcard, hle⟩
    rw [← hcard]
    exact Finset.card_le_card fun u hu ↦ mem_subsetFppBall.mpr ⟨hSU hu, hle u hu⟩

private theorem subsetDiscoveryTime_eq_inf'_powersetCard {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) {U : Finset (DiscreteTorus d m)} (v : DiscreteTorus d m)
    {k : ℕ} (hk : k < U.card) :
    subsetDiscoveryTime p α E U v k =
      (U.powersetCard (k + 1)).inf' (Finset.powersetCard_nonempty.mpr (by omega)) fun S ↦
        if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (subsetTransmissionTime p α E U v u)
        else 0 := by
  let F := U.powersetCard (k + 1)
  have hF_ne : F.Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  have hS_ne : ∀ S ∈ F, S.Nonempty := fun S hS ↦ by
    rw [← Finset.card_pos, (Finset.mem_powersetCard.mp hS).2]; omega
  let rhs := F.inf' hF_ne fun S ↦
    if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (subsetTransmissionTime p α E U v u) else 0
  have hrhs_nonneg : 0 ≤ rhs := by
    rw [Finset.le_inf'_iff]; intro S hS; rw [dite_eq_left (hS_ne S hS)]
    obtain ⟨u, hu⟩ := hS_ne S hS
    exact (le_max_left 0 _).trans
      (Finset.le_sup' (fun w ↦ max 0 (subsetTransmissionTime p α E U v w)) hu)
  have hrhs_mem : rhs ∈ {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (subsetFppBall p α E U v t).card} := by
    obtain ⟨S, hSF, hS_eq⟩ := Finset.exists_mem_eq_inf' hF_ne fun S ↦
      if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (subsetTransmissionTime p α E U v u) else 0
    refine ⟨hrhs_nonneg, exists_subset_U_card_eq_iff.mpr
      ⟨S, (Finset.mem_powersetCard.mp hSF).1, (Finset.mem_powersetCard.mp hSF).2, fun u hu ↦ ?_⟩⟩
    have hle : max 0 (subsetTransmissionTime p α E U v u) ≤ rhs := by
      change _ ≤ F.inf' hF_ne _; rw [hS_eq, dite_eq_left (hS_ne S hSF)]
      exact Finset.le_sup' (fun w ↦ max 0 (subsetTransmissionTime p α E U v w)) hu
    exact (le_max_right 0 _).trans hle
  exact le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ hrhs_mem)
    (le_csInf ⟨rhs, hrhs_mem⟩ fun t ⟨ht0, htk⟩ ↦ by
      obtain ⟨S, hSU, hS_card, hS_le⟩ := exists_subset_U_card_eq_iff.mp htk
      have hSF : S ∈ F := Finset.mem_powersetCard.mpr ⟨hSU, hS_card⟩
      refine (Finset.inf'_le _ hSF).trans ?_
      rw [dite_eq_left (hS_ne S hSF), Finset.sup'_le_iff]
      exact fun u hu ↦ max_le ht0 (hS_le u hu))

theorem continuous_subsetDiscoveryTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m) (k : ℕ) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ subsetDiscoveryTime p α E U v k) := by
  by_cases hk : k < U.card
  · have hS_ne : ∀ S ∈ U.powersetCard (k + 1), S.Nonempty := fun S hS ↦ by
      rw [← Finset.card_pos, (Finset.mem_powersetCard.mp hS).2]; omega
    simp_rw [subsetDiscoveryTime_eq_inf'_powersetCard p α _ v hk]
    refine Continuous.finset_inf'_apply (Finset.powersetCard_nonempty.mpr (by omega))
      fun S hSF ↦ ?_
    simp_rw [dite_eq_left (hS_ne S hSF)]
    exact Continuous.finset_sup'_apply (hS_ne S hSF) fun u _ ↦
      continuous_const.max (continuous_subsetTransmissionTime p α U v u)
  · have hconst : (fun E : TorusEdge d m → ℝ ↦ subsetDiscoveryTime p α E U v k) = fun _ ↦ 0 := by
      ext E
      have hempty : {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (subsetFppBall p α E U v t).card} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _
        have hle : (subsetFppBall p α E U v t).card ≤ U.card := by
          classical exact Finset.card_filter_le U _
        omega
      rw [subsetDiscoveryTime, hempty, Real.sInf_empty]
    rw [hconst]; exact continuous_const

theorem subsetDiscoveryTime_congr_edges {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    {E₁ E₂ : TorusEdge d m → ℝ} {U : Finset (DiscreteTorus d m)}
    (hE : ∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ U) → E₁ e = E₂ e)
    (v : DiscreteTorus d m) (k : ℕ) :
    subsetDiscoveryTime p α E₁ U v k = subsetDiscoveryTime p α E₂ U v k := by
  have hball : ∀ t, subsetFppBall p α E₁ U v t = subsetFppBall p α E₂ U v t := fun t ↦ by
    ext u
    simp only [mem_subsetFppBall, subsetTransmissionTime_congr_edges p α hE v u]
  simp_rw [subsetDiscoveryTime, hball]

private theorem card_subsetFppBall_ge {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {U : Finset (DiscreteTorus d m)}
    (v : DiscreteTorus d m) {k : ℕ} (hk : k < U.card) :
    k + 1 ≤ (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k)).card := by
  let F := U.powersetCard (k + 1)
  have hF_ne : F.Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  have hS_ne : ∀ S ∈ F, S.Nonempty := fun S hS ↦ by
    rw [← Finset.card_pos, (Finset.mem_powersetCard.mp hS).2]; omega
  obtain ⟨S, hSF, hS_eq⟩ := Finset.exists_mem_eq_inf' hF_ne fun S ↦
    if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (subsetTransmissionTime p α E U v u) else 0
  refine exists_subset_U_card_eq_iff.mpr
    ⟨S, (Finset.mem_powersetCard.mp hSF).1, (Finset.mem_powersetCard.mp hSF).2, fun u hu ↦ ?_⟩
  have h0 : max 0 (subsetTransmissionTime p α E U v u) = subsetTransmissionTime p α E U v u :=
    max_eq_right (subsetTransmissionTime_nonneg hE U v u)
  rw [subsetDiscoveryTime_eq_inf'_powersetCard p α E v hk, ← h0]
  change _ ≤ F.inf' _ _; rw [hS_eq, dite_eq_left (hS_ne S hSF)]
  exact Finset.le_sup' (fun w ↦ max 0 (subsetTransmissionTime p α E U v w)) hu

theorem subsetDiscoveryTime_le_iff {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {U : Finset (DiscreteTorus d m)}
    (v : DiscreteTorus d m) {k : ℕ} (hk : k < U.card) {t : ℝ} (ht : 0 ≤ t) :
    subsetDiscoveryTime p α E U v k ≤ t ↔ k + 1 ≤ (subsetFppBall p α E U v t).card :=
  ⟨fun hle ↦ (card_subsetFppBall_ge hE v hk).trans (Finset.card_le_card (subsetFppBall_mono hle)),
   fun hcard ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht, hcard⟩⟩

theorem subsetDiscoveryTime_zero {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {U : Finset (DiscreteTorus d m)}
    {v : DiscreteTorus d m} (hv : v ∈ U) :
    subsetDiscoveryTime p α E U v 0 = 0 := by
  have hk : 0 < U.card := Finset.card_pos.mpr ⟨v, hv⟩
  refine le_antisymm ?_ (subsetDiscoveryTime_nonneg p α E U v 0)
  rw [subsetDiscoveryTime_le_iff hE v hk le_rfl]
  exact Finset.one_le_card.mpr ⟨v, mem_subsetFppBall.mpr ⟨hv,
    (subsetTransmissionTime_self hE U v).le⟩⟩

theorem card_subsetFppBall_eq_of_injOn {d m : ℕ} {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {U : Finset (DiscreteTorus d m)}
    {v : DiscreteTorus d m} (hinj : Set.InjOn (subsetTransmissionTime p α E U v) U)
    {k : ℕ} (hk : k < U.card) :
    (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k)).card = k + 1 := by
  classical
  refine le_antisymm ?_ (card_subsetFppBall_ge hE v hk)
  by_contra! hgt
  obtain ⟨T, hTU, hT_card, hT_le⟩ := exists_subset_U_card_eq_iff.mp hgt
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀T, hu₀_max⟩ := T.exists_mem_eq_sup' hT_ne (subsetTransmissionTime p α E U v)
  let S := T.erase u₀
  have hS_card : S.card = k + 1 := by rw [Finset.card_erase_of_mem hu₀T, hT_card]; omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨w, hwS⟩ := hS_ne
  have hw_lt : subsetTransmissionTime p α E U v w < subsetTransmissionTime p α E U v u₀ :=
    lt_of_le_of_ne (hu₀_max ▸ Finset.le_sup' (subsetTransmissionTime p α E U v)
      (Finset.mem_of_mem_erase hwS)) fun heq ↦ (Finset.mem_erase.mp hwS).1
      (hinj (hTU (Finset.mem_of_mem_erase hwS)) (hTU hu₀T) heq)
  have hτ_pos : 0 < subsetDiscoveryTime p α E U v k :=
    ((subsetTransmissionTime_nonneg hE U v w).trans_lt hw_lt).trans_le (hT_le u₀ hu₀T)
  have hSF : S ∈ U.powersetCard (k + 1) :=
    Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset u₀ T).trans hTU, hS_card⟩
  have hlt_self : subsetDiscoveryTime p α E U v k < subsetDiscoveryTime p α E U v k := by
    conv_lhs => rw [subsetDiscoveryTime_eq_inf'_powersetCard p α E v hk]
    refine (Finset.inf'_le _ hSF).trans_lt ?_
    rw [dite_eq_left hS_ne]
    exact (Finset.sup'_lt_iff hS_ne).mpr fun u huS ↦
      max_lt hτ_pos (lt_of_lt_of_le (lt_of_le_of_ne
        (hu₀_max ▸ Finset.le_sup' (subsetTransmissionTime p α E U v) (Finset.mem_of_mem_erase huS))
        fun heq ↦ (Finset.mem_erase.mp huS).1
          (hinj (hTU (Finset.mem_of_mem_erase huS)) (hTU hu₀T) heq))
        (hT_le u₀ hu₀T))
  exact hlt_self.false

theorem subsetFppBall_subsetDiscoveryTime_eq_iff {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S U : Finset (DiscreteTorus d m)}
    (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S)
    (hinj : Set.InjOn (subsetTransmissionTime p α E U v) U) :
    subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S ↔
      ∀ x ∈ S, ∀ y ∈ U \ S,
        S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v) <
          subsetTransmissionTime p α E S v x + pairWeight p α E x y := by
  let k := S.card - 1
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hk_add : k + 1 = S.card := Nat.sub_add_cancel hS_pos
  have hk_lt : k < U.card := by have := Finset.card_le_card hSU; omega
  let t_S := S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v)
  have ht_S_nonneg : 0 ≤ t_S :=
    (subsetTransmissionTime_nonneg hE S v v).trans
      (Finset.le_sup' (subsetTransmissionTime p α E S v) hv)
  constructor
  · intro hball
    obtain ⟨hin, hout⟩ := (subsetFppBall_eq_iff hE hSU hv).mp hball
    have ht_le_τ : t_S ≤ subsetDiscoveryTime p α E U v k :=
      Finset.sup'_le ⟨v, hv⟩ _ hin
    have hS_sub : S ⊆ subsetFppBall p α E U v t_S := fun x hx ↦
      mem_subsetFppBall.mpr ⟨hSU hx,
        (subsetTransmissionTime_mono p α E hv hx hSU).trans
          (Finset.le_sup' (subsetTransmissionTime p α E S v) hx)⟩
    have hτ_le_t : subsetDiscoveryTime p α E U v k ≤ t_S :=
      (subsetDiscoveryTime_le_iff hE v hk_lt ht_S_nonneg).mpr
        (hk_add ▸ Finset.card_le_card hS_sub)
    have hτ_eq : subsetDiscoveryTime p α E U v k = t_S := le_antisymm hτ_le_t ht_le_τ
    change ∀ x ∈ S, ∀ y ∈ U \ S, t_S < subsetTransmissionTime p α E S v x + pairWeight p α E x y
    rw [← hτ_eq]
    exact hout
  · intro hout
    have hball_tS : subsetFppBall p α E U v t_S = S :=
      (subsetFppBall_eq_iff hE hSU hv).mpr
        ⟨fun x hx ↦ Finset.le_sup' (subsetTransmissionTime p α E S v) hx, hout⟩
    have hτ_le_t : subsetDiscoveryTime p α E U v k ≤ t_S :=
      (subsetDiscoveryTime_le_iff hE v hk_lt ht_S_nonneg).mpr
        (by rw [hball_tS, hk_add])
    have hsub : subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) ⊆ S :=
      hball_tS ▸ subsetFppBall_mono hτ_le_t
    have hcard := card_subsetFppBall_eq_of_injOn hE hinj hk_lt
    refine Finset.eq_of_subset_of_card_le hsub ?_
    change S.card ≤ (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k)).card
    omega

theorem subsetDiscoveryTime_eq_sup'_of_subsetFppBall_eq {d m : ℕ} [NeZero m] {p : ℝ≥0∞}
    {α : ℝ} {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S U : Finset (DiscreteTorus d m)}
    (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S)
    (hball : subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S) :
    subsetDiscoveryTime p α E U v (S.card - 1) =
      S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v) := by
  let k := S.card - 1
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hk_add : k + 1 = S.card := Nat.sub_add_cancel hS_pos
  have hk_lt : k < U.card := by have := Finset.card_le_card hSU; omega
  obtain ⟨hin, _⟩ := (subsetFppBall_eq_iff hE hSU hv).mp hball
  let t_S := S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v)
  have ht_S_nonneg : 0 ≤ t_S :=
    (subsetTransmissionTime_nonneg hE S v v).trans
      (Finset.le_sup' (subsetTransmissionTime p α E S v) hv)
  refine le_antisymm ?_ (Finset.sup'_le ⟨v, hv⟩ _ hin)
  refine (subsetDiscoveryTime_le_iff hE v hk_lt ht_S_nonneg).mpr ?_
  rw [hk_add]
  exact Finset.card_le_card fun x hx ↦ mem_subsetFppBall.mpr ⟨hSU hx,
    (subsetTransmissionTime_mono p α E hv hx hSU).trans
      (Finset.le_sup' (subsetTransmissionTime p α E S v) hx)⟩

/-- Size-stopping characterization on the full torus: under distinct transmission times from `v`,
`fppBall p α E v (discoveryTime p α E v (S.card - 1)) = S` holds if and only if every boundary edge
from `S` to `Finset.univ \ S` arrives strictly after `sup_{z ∈ S} subsetTransmissionTime S v z`,
and on this event `discoveryTime p α E v (S.card - 1)` equals that `S`-internal maximum. -/
theorem fppBall_discoveryTime_eq_iff_of_injective {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {S : Finset (DiscreteTorus d m)}
    {v : DiscreteTorus d m} (hv : v ∈ S)
    (hinj : Function.Injective (transmissionTime p α E v)) :
    fppBall p α E v (discoveryTime p α E v (S.card - 1)) = S ↔
      ∀ x ∈ S, ∀ y ∈ Finset.univ \ S,
        S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v) <
          subsetTransmissionTime p α E S v x + pairWeight p α E x y := by
  have hinj' : Set.InjOn (subsetTransmissionTime p α E Finset.univ v)
      (Finset.univ : Finset (DiscreteTorus d m)) := by
    intro u₁ _ u₂ _ h
    exact hinj (by simpa only [subsetTransmissionTime_univ] using h)
  rw [← subsetFppBall_univ, ← subsetDiscoveryTime_univ]
  exact subsetFppBall_subsetDiscoveryTime_eq_iff hE (Finset.subset_univ S) hv hinj'

theorem subsetDiscoveryTime_next_sub_eq_of_subsetFppBall_eq {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    {S U : Finset (DiscreteTorus d m)} (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S)
    (hlt : S.card < U.card) (hinj : Set.InjOn (subsetTransmissionTime p α E U v) U)
    (hball : subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S) :
    let hUS : (U \ S).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset hSU]; omega)
    subsetDiscoveryTime p α E U v S.card - subsetDiscoveryTime p α E U v (S.card - 1) =
      (S ×ˢ (U \ S)).inf' (Finset.Nonempty.product ⟨v, hv⟩ hUS) fun xy ↦
        pairWeight p α E xy.1 xy.2 -
          (S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v) -
            subsetTransmissionTime p α E S v xy.1) := by
  intro hUS
  have hτ_prev := subsetDiscoveryTime_eq_sup'_of_subsetFppBall_eq hE hSU hv hball
  let t_S := S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v)
  let hprod := Finset.Nonempty.product ⟨v, hv⟩ hUS
  let t_next := (S ×ˢ (U \ S)).inf' hprod fun xy ↦
    subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2
  have ht_gt : t_S < t_next := by
    rw [Finset.lt_inf'_iff]
    rintro ⟨x, y⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact (subsetFppBall_subsetDiscoveryTime_eq_iff hE hSU hv hinj).mp hball x hx y hy
  have ht_next_nonneg : 0 ≤ t_next :=
    ((subsetDiscoveryTime_nonneg p α E U v (S.card - 1)).trans_eq hτ_prev).trans ht_gt.le
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hmin_eq⟩ := Finset.exists_mem_eq_inf' hprod fun xy ↦
    subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2
  rcases Finset.mem_product.mp hxy₀ with ⟨hx₀, hy₀⟩
  have hy₀_le : subsetTransmissionTime p α E U v y₀ ≤ t_next := by
    have htri := subsetTransmissionTime_triangle (p := p) (α := α) hE
      (hSU hv) (hSU hx₀) (Finset.mem_sdiff.mp hy₀).1
    have hx₀_eq := subsetTransmissionTime_eq_of_subsetFppBall_eq hE hSU hv hball hx₀
    have hxy_le : subsetTransmissionTime p α E U x₀ y₀ ≤ pairWeight p α E x₀ y₀ := by
      have hne : x₀ ≠ y₀ := fun h ↦ (Finset.mem_sdiff.mp hy₀).2 (h ▸ hx₀)
      have hadj : (TorusGraph d m).Adj x₀ y₀ := hne
      rw [pairWeight_of_ne p α E hne, ← pathWeight_singleton p α E hadj]
      exact subsetTransmissionTime_le_pathWeight p α E U
        (by simp [SimpleGraph.Path.singleton, hSU hx₀, (Finset.mem_sdiff.mp hy₀).1])
    change _ ≤ t_next
    rw [show t_next = subsetTransmissionTime p α E S v x₀ + pairWeight p α E x₀ y₀ from hmin_eq]
    linarith
  have hall_ge : ∀ z ∈ U \ S, t_next ≤ subsetTransmissionTime p α E U v z := fun z hz ↦ by
    obtain ⟨π, hπU, hπ_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E
      (hSU hv) (Finset.mem_sdiff.mp hz).1
    rcases subset_first_exit_or_stay hE hv π.2 hπU with hstay | ⟨x, hx, y, hy, hcut⟩
    · exfalso; exact (Finset.mem_sdiff.mp hz).2 (hstay z π.1.end_mem_support)
    · have hmem : (x, y) ∈ S ×ˢ (U \ S) := Finset.mem_product.mpr ⟨hx, hy⟩
      have hmin_le : t_next ≤ subsetTransmissionTime p α E S v x + pairWeight p α E x y := by
        change (S ×ˢ (U \ S)).inf' hprod _ ≤ _
        exact Finset.inf'_le (fun xy : DiscreteTorus d m × DiscreteTorus d m ↦
          subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2) hmem
      have hnonneg := subsetTransmissionTime_nonneg (p := p) (α := α) hE U y z
      linarith
  have hball_next : subsetFppBall p α E U v t_next = insert y₀ S := by
    ext u
    rw [mem_subsetFppBall, Finset.mem_insert]
    constructor
    · rintro ⟨huU, hle⟩
      by_cases huS : u ∈ S
      · exact Or.inr huS
      · have hge := hall_ge u (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
        have heq_u : subsetTransmissionTime p α E U v u = subsetTransmissionTime p α E U v y₀ :=
          le_antisymm (hle.trans (hall_ge y₀ hy₀)) (hy₀_le.trans hge)
        exact Or.inl (hinj huU (Finset.mem_sdiff.mp hy₀).1 heq_u)
    · rintro (rfl | huS)
      · exact ⟨(Finset.mem_sdiff.mp hy₀).1, hy₀_le⟩
      · have hx_mem : u ∈ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) :=
          by rw [hball]; exact huS
        exact ⟨hSU huS, ((mem_subsetFppBall.mp hx_mem).2.trans_eq hτ_prev).trans ht_gt.le⟩
  have hτ_next_eq : subsetDiscoveryTime p α E U v S.card = t_next := by
    refine le_antisymm ?_ ?_
    · rw [subsetDiscoveryTime_le_iff hE v hlt ht_next_nonneg, hball_next,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy₀).2]
    · refine le_csInf ⟨t_next, ht_next_nonneg, by
        rw [hball_next, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy₀).2]⟩ ?_
      rintro t ⟨_, hcard⟩
      by_contra! hlt_t
      have hsub : subsetFppBall p α E U v t ⊆ S := fun u hu ↦ by
        rcases mem_subsetFppBall.mp hu with ⟨huU, hle⟩
        by_contra huS
        have := hall_ge u (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
        linarith
      have := Finset.card_le_card hsub
      omega
  have hshift : t_next - t_S = (S ×ˢ (U \ S)).inf' hprod fun xy ↦
      (subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2) - t_S := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro xy hxy
      have hle : t_next ≤
          subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2 :=
        Finset.inf'_le (fun xy : DiscreteTorus d m × DiscreteTorus d m ↦
          subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2) hxy
      linarith
    · refine (Finset.inf'_le (fun xy : DiscreteTorus d m × DiscreteTorus d m ↦
          (subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2) - t_S)
        hxy₀).trans_eq ?_
      rw [← hmin_eq]
  have hcongr : ((S ×ˢ (U \ S)).inf' hprod fun xy ↦
      (subsetTransmissionTime p α E S v xy.1 + pairWeight p α E xy.1 xy.2) - t_S) =
      (S ×ˢ (U \ S)).inf' (Finset.Nonempty.product ⟨v, hv⟩ hUS) fun xy ↦
        pairWeight p α E xy.1 xy.2 - (t_S - subsetTransmissionTime p α E S v xy.1) :=
    Finset.inf'_congr hprod rfl fun xy _ ↦ by ring
  change subsetDiscoveryTime p α E U v S.card - subsetDiscoveryTime p α E U v (S.card - 1) = _
  rw [hτ_next_eq, hτ_prev]
  exact hshift.trans hcongr

theorem restrict_Ioi_map_sub_expMeasure {c : ℝ} (hc : 0 ≤ c) :
    ((expMeasure 1).restrict (Ioi c)).map (fun x ↦ x - c) =
      ENNReal.ofReal (Real.exp (-c)) • expMeasure 1 := by
  have hcond := TauCeti.Probability.map_sub_cond_expMeasure zero_lt_one hc
  rw [ProbabilityTheory.cond, Measure.map_smul] at hcond
  · have hmeas : expMeasure 1 (Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one c, ite_eq_left hc, one_mul]
    have hpos : 0 < ENNReal.ofReal (Real.exp (-c)) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hne_top : ENNReal.ofReal (Real.exp (-c)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hmeas] at hcond
    have hstep : ENNReal.ofReal (Real.exp (-c)) •
        ((ENNReal.ofReal (Real.exp (-c)))⁻¹ •
          ((expMeasure 1).restrict (Ioi c)).map (fun x ↦ x - c)) =
        ((expMeasure 1).restrict (Ioi c)).map (fun x ↦ x - c) := by
      rw [← mul_smul, ENNReal.mul_inv_cancel hpos.ne' hne_top, one_smul]
    rw [← hstep, hcond]
  · exact (measurable_id.sub measurable_const).aemeasurable

theorem pi_smul_measure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤) :
    Measure.pi (fun i ↦ a i • μ i) = (∏ i, a i) • Measure.pi μ := by
  have hsf : ∀ i, SigmaFinite (a i • μ i) := fun i ↦ by
    refine ⟨⟨⟨fun n ↦ (μ i).toFiniteSpanningSetsIn.set n,
      fun _ ↦ trivial, fun n ↦ ?_, (μ i).toFiniteSpanningSetsIn.spanning⟩⟩⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ha i))
      ((μ i).toFiniteSpanningSetsIn.finite n)
  exact Measure.pi_eq fun s _ ↦ by
    simp_rw [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

theorem pi_restrict_Ioi_map_sub_expMeasure {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) :
    (((Measure.pi fun _ : ι ↦ expMeasure 1).restrict {w | ∀ i, c i < w i}).map
      fun w i ↦ w i - c i) =
      ENNReal.ofReal (Real.exp (-∑ i, c i)) • Measure.pi fun _ : ι ↦ expMeasure 1 := by
  have hset : {w : ι → ℝ | ∀ i, c i < w i} = Set.univ.pi fun i ↦ Ioi (c i) := by
    ext w; simp
  rw [hset, Measure.restrict_pi_pi]
  have hf : ∀ i : ι, AEMeasurable (fun x : ℝ ↦ x - c i) ((expMeasure 1).restrict (Ioi (c i))) :=
    fun i ↦ (measurable_id.sub measurable_const).aemeasurable
  have hmap_i : ∀ i : ι,
      (((expMeasure 1).restrict (Ioi (c i))).map fun x ↦ x - c i) =
        ENNReal.ofReal (Real.exp (-c i)) • expMeasure 1 := fun i ↦
    restrict_Ioi_map_sub_expMeasure (hc i)
  have hsf_i : ∀ i : ι, SigmaFinite (((expMeasure 1).restrict (Ioi (c i))).map fun x ↦ x - c i) :=
    fun i ↦ by
      rw [hmap_i i]
      refine ⟨⟨⟨fun n ↦ (expMeasure 1).toFiniteSpanningSetsIn.set n,
        fun _ ↦ trivial, fun n ↦ ?_, (expMeasure 1).toFiniteSpanningSetsIn.spanning⟩⟩⟩
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
        ((expMeasure 1).toFiniteSpanningSetsIn.finite n)
  rw [Measure.pi_map_pi hf]
  simp_rw [hmap_i]
  rw [pi_smul_measure _ _ fun _ ↦ ENNReal.ofReal_ne_top]
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _, ← Real.exp_sum,
    Finset.sum_neg_distrib]

end Papers.arxiv_2311_16088
