module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2306_16553.LocalError

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Empirical Macro-Scale Influence Concentration and Glivenko--Cantelli

This module develops the one-dimensional threshold reduction for `empiricalInfluenceSupNorm`
($\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|$) in Section 3 (`\label{sec-Estimate}`) of
`arXiv:2306.16553v1` under standard Lean axioms. It proves exact Borel measurability and Bochner
integrability of `empiricalInfluenceSupNorm` without auxiliary hypotheses, almost-sure and $L^1$
Glivenko--Cantelli convergence as $N \to \infty$, a universal exponential tail inequality via
quantile-grid bracketing and Hoeffding's inequality, and the polynomial expectation rate
$O(N^{-(1/2 - \alpha)})$ for every $\alpha > 0$. Genuine canonical-model counterexamples for
Section 3 are formalized in `Papers.«arxiv-2306.16553».Section3Counterexamples`.

## Main declarations

* `Papers.«arxiv-2306.16553».shiftedThreshold`: one-dimensional reduction converting the
  community-restricted exceedance event into a strict lower-ray event on `ℝ`.
* `Papers.«arxiv-2306.16553».empiricalInfluenceSupNorm_le_sum_sup_kolmogorovSmirnovDist`:
  pointwise domination of $\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|$ by a finite sum of
  maxima of empirical Kolmogorov--Smirnov distances.
* `Papers.«arxiv-2306.16553».measurable_empiricalInfluenceSupNorm`,
  `Papers.«arxiv-2306.16553».integrable_empiricalInfluenceSupNorm`: Borel measurability and
  Bochner integrability of $\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|$.
* `Papers.«arxiv-2306.16553».ae_tendsto_empiricalInfluenceSupNorm_zero`,
  `Papers.«arxiv-2306.16553».tendsto_integral_empiricalInfluenceSupNorm_zero`:
  Glivenko--Cantelli almost-sure and $L^1$ convergence of
  $\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|$ to `0`.
* `Papers.«arxiv-2306.16553».measureReal_empiricalInfluenceSupNorm_gt_le`: repaired universal
  exponential tail bound for
  $\mathbb{P}(\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\| > \varepsilon)$.
* `Papers.«arxiv-2306.16553».integral_empiricalInfluenceSupNorm_lt_rpow`: polynomial
  expectation rate $\mathbb{E}[\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|] <
  C_\alpha / N^{1/2 - \alpha}$ for every $\alpha > 0$.

## Source correspondence

* Section 3 (`\label{sec-Estimate}`, lines 772--782): Glivenko--Cantelli convergence,
  exponential tail concentration, and polynomial expectation rate for
  $\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|$.

## Formalization notes

* On line 777 of `arXiv:2306.16553v1`, the Dvoretzky--Kiefer--Wolfowitz bound for the uniform
  $\ell_1$ norm across $K$ communities and $\{0, 1\}^{M_0}$ influencer configurations is
  written as $\mathbb{P}(\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\| > \varepsilon) <
  2 K e^{-2 N \varepsilon^2}$, without rescaling $\varepsilon$ by $K$ (or accounting for the
  $2^{M_0}$ influencer states). The repaired universal exponential tail bound and the resulting
  $O(N^{-(1/2 - \alpha)})$ expectation rate (line 781) are proved below; the matching canonical
  counterexample is proved in `Papers.«arxiv-2306.16553».Section3Counterexamples`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### One-dimensional threshold reduction and Kolmogorov--Smirnov domination -/

section OneDimReduction

/-- One-dimensional shifted threshold random variable for community `k` and influencer state
`x0`: for agents in community `k`, equals
`a.threshold - ∑ m, a.influencerWeight m * opinionVal (x0 m)`, and for agents outside community
`k`, equals the strict upper cap `1 + ∑ l, |c k l|`. -/
def shiftedThreshold {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ) (k : Fin K)
    (x0 : Fin M₀ → Fin 2) (a : AgentFeatures K M₀) : ℝ :=
  if a.community = k then
    a.threshold - ∑ m : Fin M₀, a.influencerWeight m * opinionVal (x0 m)
  else 1 + ∑ l : Fin K, |c k l|

lemma shiftedThreshold_def {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ) (k : Fin K)
    (x0 : Fin M₀ → Fin 2) (a : AgentFeatures K M₀) :
    shiftedThreshold c k x0 a =
      if a.community = k then
        a.threshold - ∑ m : Fin M₀, a.influencerWeight m * opinionVal (x0 m)
      else 1 + ∑ l : Fin K, |c k l| := by rfl

@[fun_prop] theorem measurable_shiftedThreshold {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (k : Fin K) (x0 : Fin M₀ → Fin 2) : Measurable (shiftedThreshold c k x0) :=
  Measurable.ite (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
    (AgentFeatures.measurable_threshold.sub (Finset.measurable_sum _ fun m _ ↦
      ((measurable_pi_apply m).comp
        AgentFeatures.measurable_influencerWeight).mul measurable_const))
    measurable_const

private lemma dot_lt_cap_of_mem_communitySimplex {K : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (k : Fin K) {p : Fin K → ℝ} (hp : p ∈ communitySimplex K) :
    ∑ l : Fin K, c k l * p l < 1 + ∑ l : Fin K, |c k l| := by
  have hle : ∑ l : Fin K, c k l * p l ≤ ∑ l : Fin K, |c k l| := Finset.sum_le_sum fun l _ ↦ by
    calc c k l * p l ≤ |c k l * p l| := le_abs_self _
      _ = |c k l| * p l := by rw [abs_mul, abs_of_nonneg (hp.1 l)]
      _ ≤ |c k l| * 1 := mul_le_mul_of_nonneg_left
            (coord_le_one_of_mem_communitySimplex hp l) (abs_nonneg _)
      _ = |c k l| := mul_one _
  linarith

/-- On `communitySimplex K`, the community-restricted opinion exceedance condition is equivalent
to `shiftedThreshold c k x0 a < ∑ l, c k l * p l`. -/
theorem opinionScore_gt_and_community_iff_shiftedThreshold_lt {K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (k : Fin K) (x0 : Fin M₀ → Fin 2)
    {p : Fin K → ℝ} (hp : p ∈ communitySimplex K) (a : AgentFeatures K M₀) :
    (opinionScore c a p x0 > a.threshold ∧ a.community = k) ↔
      shiftedThreshold c k x0 a < ∑ l : Fin K, c k l * p l := by
  have hcap := dot_lt_cap_of_mem_communitySimplex c k hp
  rw [shiftedThreshold_def, opinionScore_def]
  by_cases hk : a.community = k
  · simp only [hk, ↓reduceIte, and_true, gt_iff_lt]; constructor <;> intro h <;> linarith
  · simp only [hk, ↓reduceIte, and_false, false_iff]; linarith

/-- For any two Borel probability measures on `ℝ` and any `t : ℝ`, the strict lower-ray
discrepancy `|μ.real (Set.Iio t) - ν.real (Set.Iio t)|` is bounded by
`kolmogorovSmirnovDist μ ν`. -/
theorem abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    |μ.real (Set.Iio t) - ν.real (Set.Iio t)| ≤ kolmogorovSmirnovDist μ ν := by
  let s : ℕ → Set ℝ := fun m ↦ Set.Iic (t - ((m + 1 : ℕ) : ℝ)⁻¹)
  have hmono : Monotone s := fun m₁ m₂ hle x hx ↦ by
    have h1 : (0 : ℝ) < (m₁ + 1 : ℕ) := by positivity
    have h2 : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ + 1 : ℕ) := by exact_mod_cast Nat.add_le_add_right hle 1
    have hinv : ((m₂ + 1 : ℕ) : ℝ)⁻¹ ≤ ((m₁ + 1 : ℕ) : ℝ)⁻¹ :=
      (inv_le_inv₀ (h1.trans_le h2) h1).mpr h2
    exact le_trans hx (by linarith)
  have hunion : (⋃ m : ℕ, s m) = Set.Iio t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio, s]
    constructor
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_gt (t - x)⁻¹
      refine ⟨m, ?_⟩
      have htx : 0 < t - x := sub_pos.mpr hlt
      have h1 : (t - x)⁻¹ < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hm (by push_cast; linarith)
      have h2 : ((m + 1 : ℕ) : ℝ)⁻¹ < t - x := by
        rw [inv_lt_comm₀ (by positivity) htx]; exact h1
      linarith
  have hlim (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Tendsto (fun m : ℕ ↦ cdf ρ (t - ((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (ρ.real (Set.Iio t))) := by
    have h1 : Tendsto (fun m : ℕ ↦ ρ (s m)) atTop (𝓝 (ρ (Set.Iio t))) :=
      hunion ▸ tendsto_measure_iUnion_atTop hmono
    have h2 := (ENNReal.continuousAt_toReal (measure_ne_top ρ _)).tendsto.comp h1
    simpa only [Function.comp_def, ← measureReal_def, s, ← cdf_eq_real] using h2
  exact le_of_tendsto ((hlim μ).sub (hlim ν)).abs (Filter.Eventually.of_forall fun m ↦
    abs_cdf_sub_le_kolmogorovSmirnovDist μ ν _)

private lemma empiricalInfluence_eq_empiricalMeasure_Iio {Ω : Type*} {N K M₀ : ℕ} [NeZero N]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    {p : Fin K → ℝ} (hp : p ∈ communitySimplex K) (x0 : Fin M₀ → Fin 2) (ω : Ω) (k : Fin K) :
    empiricalInfluence c χ p x0 ω k =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun n : Fin N ↦ shiftedThreshold c k x0 (χ n ω)) : Measure ℝ).real
        (Set.Iio (∑ l : Fin K, c k l * p l)) := by
  rw [empiricalInfluence_def, measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iio,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
    ENNReal.toReal_sum fun i _ ↦ by
      by_cases hi : shiftedThreshold c k x0 (χ i ω) < ∑ l : Fin K, c k l * p l <;>
        simp [Set.mem_Iio, hi]]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hiff := opinionScore_gt_and_community_iff_shiftedThreshold_lt c k x0 hp (χ n ω)
  by_cases hi : shiftedThreshold c k x0 (χ n ω) < ∑ l : Fin K, c k l * p l
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hi) h]
    simp [Set.mem_Iio, hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hi]
    simp [Set.mem_Iio, hi]

private lemma meanInfluence_eq_map_Iio {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) {f₀ : Ω → AgentFeatures K M₀}
    (hf₀ : Measurable f₀) {p : Fin K → ℝ} (hp : p ∈ communitySimplex K)
    (x0 : Fin M₀ → Fin 2) (k : Fin K) :
    meanInfluence P c f₀ p x0 k =
      (P.map (shiftedThreshold c k x0 ∘ f₀)).real (Set.Iio (∑ l : Fin K, c k l * p l)) := by
  rw [meanInfluence_def, map_measureReal_apply ((measurable_shiftedThreshold c k x0).comp hf₀)
    measurableSet_Iio]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Set.mem_Iio]
  exact opinionScore_gt_and_community_iff_shiftedThreshold_lt c k x0 hp (f₀ ω)

/-- Pointwise Kolmogorov--Smirnov domination of `empiricalInfluenceSupNorm`:
$\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|(\omega) \le \sum_{k=1}^K \max_{x^0}
D_{\mathrm{KS}}(\hat{P}_{k, x^0}(\omega), Q_{k, x^0})$. -/
theorem empiricalInfluenceSupNorm_le_sum_sup_kolmogorovSmirnovDist {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (hχ0 : Measurable (χ 0)) (ω : Ω) :
    empiricalInfluenceSupNorm P c χ ω ≤
      ∑ k : Fin K, Finset.univ.sup' Finset.univ_nonempty fun x0 : Fin M₀ → Fin 2 ↦
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun n : Fin N ↦ shiftedThreshold c k x0 (χ n ω)) : Measure ℝ)
          (P.map (shiftedThreshold c k x0 ∘ χ 0)) := by
  rw [empiricalInfluenceSupNorm_def]
  refine csSup_le (empiricalInfluenceSupNorm_nonempty P c χ ω) ?_
  rintro _ ⟨p, hp, x0, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have _ : IsProbabilityMeasure (P.map (shiftedThreshold c k x0 ∘ χ 0)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_shiftedThreshold c k x0).comp hχ0).aemeasurable).mpr inferInstance
  rw [empiricalInfluence_eq_empiricalMeasure_Iio c χ hp x0 ω k,
    meanInfluence_eq_map_Iio P c hχ0 hp x0 k]
  exact (abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist _ _ _).trans
    (Finset.le_sup' (fun x0' : Fin M₀ → Fin 2 ↦ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun n : Fin N ↦ shiftedThreshold c k x0' (χ n ω)) : Measure ℝ)
      (P.map (shiftedThreshold c k x0' ∘ χ 0))) (Finset.mem_univ x0))

/-- When `K = 0`, `empiricalInfluenceSupNorm` vanishes identically. -/
@[simp] theorem empiricalInfluenceSupNorm_fin_zero {Ω : Type*} [MeasurableSpace Ω]
    {N M₀ : ℕ} [NeZero N] (P : Measure Ω) (c : Matrix (Fin 0) (Fin 0) ℝ)
    (χ : Fin N → Ω → AgentFeatures 0 M₀) (ω : Ω) :
    empiricalInfluenceSupNorm P c χ ω = 0 := by
  rw [empiricalInfluenceSupNorm_def]
  have hset : {r : ℝ | ∃ p ∈ communitySimplex 0, ∃ x0 : Fin M₀ → Fin 2,
      r = ∑ k : Fin 0, |empiricalInfluence c χ p x0 ω k -
        meanInfluence P c (χ 0) p x0 k|} = {0} := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, zero_mem_communitySimplex 0, 0, hr⟩⟩
  rw [hset, csSup_singleton]

end OneDimReduction

/-! ### Exact Borel measurability and Bochner integrability -/

section MeasurabilityAndIntegrability

private abbrev OrdClosedIdx : Type := Bool ⊕ (ℚ × ℚ)

private lemma ordConnected_eq_iUnion_isClosed {I : Set ℝ} (hI : I.OrdConnected) :
    ∃ F : OrdClosedIdx → Set ℝ, (∀ i, IsClosed (F i)) ∧ I = ⋃ i, F i := by
  classical
  let F : OrdClosedIdx → Set ℝ := fun i ↦ match i with
    | Sum.inl false => {x : ℝ | IsLeast I x}
    | Sum.inl true => {x : ℝ | IsGreatest I x}
    | Sum.inr q => if (q.1 : ℝ) ∈ I ∧ (q.2 : ℝ) ∈ I then Set.Icc (q.1 : ℝ) (q.2 : ℝ) else ∅
  refine ⟨F, fun i ↦ ?_, ?_⟩
  · rcases i with (_ | _) | q
    · exact (show ({x : ℝ | IsLeast I x}).Subsingleton from fun _ hx _ hy ↦ hx.unique hy).isClosed
    · exact (show ({x : ℝ | IsGreatest I x}).Subsingleton from
        fun _ hx _ hy ↦ hx.unique hy).isClosed
    · dsimp only [F]; split_ifs <;> [exact isClosed_Icc; exact isClosed_empty]
  · ext x; simp only [Set.mem_iUnion]
    constructor
    · intro hx
      by_cases hleast : IsLeast I x
      · exact ⟨Sum.inl false, hleast⟩
      · by_cases hgreat : IsGreatest I x
        · exact ⟨Sum.inl true, hgreat⟩
        · have hnot_lb : ¬ x ∈ lowerBounds I := fun hlb ↦ hleast ⟨hx, hlb⟩
          have hnot_ub : ¬ x ∈ upperBounds I := fun hub ↦ hgreat ⟨hx, hub⟩
          rw [mem_lowerBounds] at hnot_lb; push Not at hnot_lb
          rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
          obtain ⟨u, huI, hux⟩ := hnot_lb
          obtain ⟨v, hvI, hxv⟩ := hnot_ub
          obtain ⟨q₁, huq₁, hq₁x⟩ := exists_rat_btwn hux
          obtain ⟨q₂, hxq₂, hq₂v⟩ := exists_rat_btwn hxv
          have hq₁I : (q₁ : ℝ) ∈ I := hI.out huI hvI ⟨huq₁.le, (hq₁x.trans hxv).le⟩
          have hq₂I : (q₂ : ℝ) ∈ I := hI.out huI hvI ⟨(hux.trans hxq₂).le, hq₂v.le⟩
          refine ⟨Sum.inr (q₁, q₂), ?_⟩
          simp only [F, hq₁I, hq₂I, and_self, ↓reduceIte, Set.mem_Icc]
          exact ⟨hq₁x.le, hxq₂.le⟩
    · rintro ⟨(_ | _) | q, hmem⟩
      · exact hmem.1
      · exact hmem.1
      · dsimp only [F] at hmem
        split_ifs at hmem with hq
        · exact hI.out hq.1 hq.2 hmem
        · exact False.elim hmem

private abbrev MonoDevIdx : Type := Bool × OrdClosedIdx

private lemma monotone_abs_sub_gt_eq_iUnion_isClosed {g : ℝ → ℝ} (hg : Monotone g) (v a : ℝ) :
    ∃ F : MonoDevIdx → Set ℝ, (∀ i, IsClosed (F i)) ∧
      {t : ℝ | a < |v - g t|} = ⋃ i, F i := by
  have hord₁ : ({t : ℝ | g t < v - a}).OrdConnected :=
    ⟨fun x hx y hy z hz ↦ lt_of_le_of_lt (hg hz.2) hy⟩
  have hord₂ : ({t : ℝ | v + a < g t}).OrdConnected :=
    ⟨fun x hx y _ z hz ↦ lt_of_lt_of_le hx (hg hz.1)⟩
  obtain ⟨F₁, hF₁c, hF₁eq⟩ := ordConnected_eq_iUnion_isClosed hord₁
  obtain ⟨F₂, hF₂c, hF₂eq⟩ := ordConnected_eq_iUnion_isClosed hord₂
  refine ⟨fun i ↦ if i.1 then F₂ i.2 else F₁ i.2, ?_, ?_⟩
  · rintro ⟨_ | _, j⟩
    · exact hF₁c j
    · exact hF₂c j
  · ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists, Bool.exists_bool]
    have habs : a < |v - g t| ↔ g t < v - a ∨ v + a < g t := by
      rw [lt_abs]; constructor
      · rintro (h | h) <;> [left; right] <;> linarith
      · rintro (h | h) <;> [left; right] <;> linarith
    rw [habs]
    have hm₁ := Set.ext_iff.mp hF₁eq t
    have hm₂ := Set.ext_iff.mp hF₂eq t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hm₁ hm₂
    simp only [↓reduceIte, Bool.false_eq_true, hm₁, hm₂]

private lemma lt_sum_iff_exists_rat {K : ℕ} (r : ℝ) (w : Fin K → ℝ) :
    r < ∑ k : Fin K, w k ↔
      ∃ q : Fin K → ℚ, r < ∑ k : Fin K, (q k : ℝ) ∧ ∀ k : Fin K, (q k : ℝ) < w k := by
  constructor
  · intro hr
    by_cases hK : K = 0
    · subst hK
      refine ⟨0, ?_, fun k ↦ k.elim0⟩
      simpa using hr
    · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      let δ : ℝ := ((∑ k : Fin K, w k) - r) / (K : ℝ)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hr) hKpos
      have hex (k : Fin K) : ∃ q : ℚ, w k - δ < (q : ℝ) ∧ (q : ℝ) < w k :=
        exists_rat_btwn (by linarith)
      choose q hq₁ hq₂ using hex
      refine ⟨q, ?_, hq₂⟩
      have hsum_lt : ∑ k : Fin K, (w k - δ) < ∑ k : Fin K, (q k : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩)
          fun k _ ↦ hq₁ k
      have hsum_eq : ∑ k : Fin K, (w k - δ) = r := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp only [δ]; field_simp [hKpos.ne']; ring
      linarith
  · rintro ⟨q, hqr, hqw⟩
    exact hqr.trans_le (Finset.sum_le_sum fun k _ ↦ (hqw k).le)

private lemma forall_lt_iff_exists_inv_le {N : ℕ} (b : Fin N → Bool)
    (θ : Fin N → ℝ) (u : Fin N → ℝ) :
    (∀ n : Fin N, b n = true → θ n < u n) ↔
      ∃ j : ℕ, ∀ n : Fin N, b n = true → θ n + ((j + 1 : ℕ) : ℝ)⁻¹ ≤ u n := by
  constructor
  · intro hlt
    let S : Finset (Fin N) := Finset.univ.filter fun n ↦ b n = true
    by_cases hS : S.Nonempty
    · let δ : ℝ := S.inf' hS fun n ↦ u n - θ n
      have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun n hn ↦
        sub_pos.mpr (hlt n (Finset.mem_filter.mp hn).2)
      obtain ⟨j, hj⟩ := exists_nat_gt δ⁻¹
      refine ⟨j, fun n hn ↦ ?_⟩
      have hj1 : δ⁻¹ < ((j + 1 : ℕ) : ℝ) := lt_of_lt_of_le hj (by push_cast; linarith)
      have hinv : ((j + 1 : ℕ) : ℝ)⁻¹ < δ := (inv_lt_comm₀ (by positivity) hδ).mpr hj1
      have hle : δ ≤ u n - θ n :=
        Finset.inf'_le (fun m ↦ u m - θ m) (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩)
      linarith
    · refine ⟨0, fun n hn ↦ ?_⟩
      exact False.elim (hS ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩)
  · rintro ⟨j, hj⟩ n hn
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith [hj n hn]

/-- Exact Borel measurability of `empiricalInfluenceSupNorm` without auxiliary hypotheses: proved
by projecting compact $F_\sigma$ slices of the linearly mapped simplex
`{p ↦ c.mulVec p} '' communitySimplex K`. -/
@[fun_prop] theorem measurable_empiricalInfluenceSupNorm {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    (hχ : ∀ n, Measurable (χ n)) :
    Measurable (empiricalInfluenceSupNorm P c χ) := by
  classical
  refine measurable_of_Ioi fun r ↦ ?_
  let M_lin : (Fin K → ℝ) → (Fin K → ℝ) := fun p k ↦ ∑ l : Fin K, c k l * p l
  have hM_cont : Continuous M_lin := continuous_pi fun k ↦
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)
  let C : Set (Fin K → ℝ) := M_lin '' communitySimplex K
  have hC_compact : IsCompact C := (isCompact_communitySimplex K).image hM_cont
  let g : (Fin M₀ → Fin 2) → Fin K → ℝ → ℝ :=
    fun x0 k t ↦ (P.map (shiftedThreshold c k x0 ∘ χ 0)).real (Set.Iio t)
  have hg_mono (x0 : Fin M₀ → Fin 2) (k : Fin K) : Monotone (g x0 k) :=
    fun t₁ t₂ hle ↦ measureReal_mono (Set.Iio_subset_Iio hle)
  let vVec (κ : Fin N → Fin K) (b : Fin N → Bool) (k : Fin K) : ℝ :=
    (N : ℝ)⁻¹ * ∑ n : Fin N, if b n = true ∧ κ n = k then 1 else 0
  have h_emp_eq (κ : Fin N → Fin K) (b : Fin N → Bool) (x0 : Fin M₀ → Fin 2)
      {p : Fin K → ℝ} (hp : p ∈ communitySimplex K) {ω : Ω}
      (hκ : ∀ n, (χ n ω).community = κ n)
      (hb : ∀ n, (shiftedThreshold c (κ n) x0 (χ n ω) < M_lin p (κ n)) ↔ b n = true)
      (k : Fin K) :
      empiricalInfluence c χ p x0 ω k = vVec κ b k := by
    rw [empiricalInfluence_def]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hiff := opinionScore_gt_and_community_iff_shiftedThreshold_lt c k x0 hp (χ n ω)
    simp only [hiff]
    by_cases hkn : κ n = k
    · subst hkn
      have hbn : (shiftedThreshold c (κ n) x0 (χ n ω) < ∑ l, c (κ n) l * p l) ↔ b n = true := hb n
      simp [hbn]
    · have hne : (χ n ω).community ≠ k := by rw [hκ n]; exact hkn
      have hcap := dot_lt_cap_of_mem_communitySimplex c k hp
      have hle : ∑ l, c k l * p l ≤ shiftedThreshold c k x0 (χ n ω) := by
        rw [shiftedThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; linarith
      simp [hkn, not_lt.mpr hle]
  have h_slice_meas (κ : Fin N → Fin K) (x0 : Fin M₀ → Fin 2) (b : Fin N → Bool) :
      MeasurableSet {ω : Ω | (∀ n, (χ n ω).community = κ n) ∧
        ∃ y ∈ C,
          (∀ n, (shiftedThreshold c (κ n) x0 (χ n ω) < y (κ n)) ↔ b n = true) ∧
          r < ∑ k : Fin K, |vVec κ b k - g x0 k (y k)|} := by
    have hex_F (q : ℚ) (k : Fin K) :=
      monotone_abs_sub_gt_eq_iUnion_isClosed (hg_mono x0 k) (vVec κ b k) (q : ℝ)
    choose F hFc hFeq using hex_F
    let Kset (q : Fin K → ℚ) (idx : Fin K → MonoDevIdx) : Set (Fin K → ℝ) :=
      C ∩ {y : Fin K → ℝ | ∀ k : Fin K, y k ∈ F (q k) k (idx k)}
    have hK_compact (q : Fin K → ℚ) (idx : Fin K → MonoDevIdx) : IsCompact (Kset q idx) := by
      have hcl : IsClosed {y : Fin K → ℝ | ∀ k : Fin K, y k ∈ F (q k) k (idx k)} := by
        rw [show {y : Fin K → ℝ | ∀ k : Fin K, y k ∈ F (q k) k (idx k)} =
            ⋂ k : Fin K, (fun y : Fin K → ℝ ↦ y k) ⁻¹' F (q k) k (idx k) by ext; simp]
        exact isClosed_iInter fun k ↦ (hFc (q k) k (idx k)).preimage (continuous_apply k)
      exact hC_compact.inter_right hcl
    let Θ : Ω → Fin N → ℝ := fun ω n ↦ shiftedThreshold c (κ n) x0 (χ n ω)
    have hΘm : Measurable Θ := measurable_pi_iff.mpr fun n ↦
      (measurable_shiftedThreshold c (κ n) x0).comp (hχ n)
    let projSet (q : Fin K → ℚ) (idx : Fin K → MonoDevIdx) (j : ℕ) : Set (Fin N → ℝ) :=
      Prod.fst '' {p : (Fin N → ℝ) × Kset q idx |
        (∀ n : Fin N, b n = true → p.1 n + ((j + 1 : ℕ) : ℝ)⁻¹ ≤ p.2.1 (κ n)) ∧
        (∀ n : Fin N, b n = false → p.2.1 (κ n) ≤ p.1 n)}
    have hproj_closed (q : Fin K → ℚ) (idx : Fin K → MonoDevIdx) (j : ℕ) :
        IsClosed (projSet q idx j) := by
      let _ : CompactSpace (Kset q idx) := isCompact_iff_compactSpace.mp (hK_compact q idx)
      refine isClosedMap_fst_of_compactSpace _ ?_
      rw [show {p : (Fin N → ℝ) × Kset q idx |
            (∀ n : Fin N, b n = true → p.1 n + ((j + 1 : ℕ) : ℝ)⁻¹ ≤ p.2.1 (κ n)) ∧
            (∀ n : Fin N, b n = false → p.2.1 (κ n) ≤ p.1 n)} =
          (⋂ n : Fin N, {p | b n = true → p.1 n + ((j + 1 : ℕ) : ℝ)⁻¹ ≤ p.2.1 (κ n)}) ∩
          (⋂ n : Fin N, {p | b n = false → p.2.1 (κ n) ≤ p.1 n}) by ext; simp]
      refine IsClosed.inter (isClosed_iInter fun n ↦ ?_) (isClosed_iInter fun n ↦ ?_)
      · by_cases hbn : b n = true
        · simp only [hbn, forall_const]
          exact isClosed_le (((continuous_apply n).comp continuous_fst).add continuous_const)
            ((continuous_apply (κ n)).comp (continuous_subtype_val.comp continuous_snd))
        · simp [hbn]
      · by_cases hbn : b n = false
        · simp only [hbn, forall_const]
          exact isClosed_le
            ((continuous_apply (κ n)).comp (continuous_subtype_val.comp continuous_snd))
            ((continuous_apply n).comp continuous_fst)
        · simp [hbn]
    have hκ_meas : MeasurableSet {ω : Ω | ∀ n : Fin N, (χ n ω).community = κ n} := by
      rw [show {ω : Ω | ∀ n : Fin N, (χ n ω).community = κ n} =
          ⋂ n : Fin N, {ω | (χ n ω).community = κ n} by ext; simp]
      exact MeasurableSet.iInter fun n ↦
        measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hχ n)) measurable_const
    let U : Set Ω := ⋃ (q : {q : Fin K → ℚ // r < ∑ k : Fin K, (q k : ℝ)})
      (idx : Fin K → MonoDevIdx) (j : ℕ), Θ ⁻¹' projSet q.1 idx j
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun idx ↦ MeasurableSet.iUnion fun j ↦
        (hproj_closed q.1 idx j).measurableSet.preimage hΘm
    suffices heq : {ω : Ω | (∀ n, (χ n ω).community = κ n) ∧
        ∃ y ∈ C,
          (∀ n, (shiftedThreshold c (κ n) x0 (χ n ω) < y (κ n)) ↔ b n = true) ∧
          r < ∑ k : Fin K, |vVec κ b k - g x0 k (y k)|} =
        {ω : Ω | ∀ n : Fin N, (χ n ω).community = κ n} ∩ U by
      rw [heq]; exact hκ_meas.inter hU_meas
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [U, Set.mem_iUnion, Set.mem_preimage, projSet, Set.mem_image, Prod.exists,
      Subtype.exists]
    constructor
    · rintro ⟨y, hyC, hby, hry⟩
      have hb_split : (∀ n : Fin N, b n = true → Θ ω n < y (κ n)) ∧
          (∀ n : Fin N, b n = false → y (κ n) ≤ Θ ω n) := by
        refine ⟨fun n hn ↦ (hby n).mpr hn, fun n hn ↦ not_lt.mp fun hlt ↦ ?_⟩
        rw [(hby n).mp hlt] at hn; exact Bool.false_ne_true hn.symm
      rw [forall_lt_iff_exists_inv_le] at hb_split
      obtain ⟨j, hj⟩ := hb_split.1
      rw [lt_sum_iff_exists_rat] at hry
      obtain ⟨q, hqr, hqy⟩ := hry
      have hidx_ex (k : Fin K) : ∃ i : MonoDevIdx, y k ∈ F (q k) k i := by
        have hm := hqy k
        change y k ∈ {t : ℝ | (q k : ℝ) < |vVec κ b k - g x0 k t|} at hm
        rw [hFeq (q k) k, Set.mem_iUnion] at hm
        exact hm
      choose idx hidx using hidx_ex
      exact ⟨q, hqr, idx, j, Θ ω, y, ⟨hyC, hidx⟩, ⟨hj, hb_split.2⟩, rfl⟩
    · rintro ⟨q, hqr, idx, j, _, y, ⟨hyC, hidx⟩, ⟨hj₁, hj₂⟩, rfl⟩
      refine ⟨y, hyC, fun n ↦ ?_, ?_⟩
      · cases hbn : b n
        · simp only [Bool.false_eq_true, iff_false, not_lt]; exact hj₂ n hbn
        · simp only [iff_true]
          exact (forall_lt_iff_exists_inv_le b (Θ ω) (fun m ↦ y (κ m))).mpr ⟨j, hj₁⟩ n hbn
      · refine (lt_sum_iff_exists_rat r _).mpr ⟨q, hqr, fun k ↦ ?_⟩
        change y k ∈ {t : ℝ | (q k : ℝ) < |vVec κ b k - g x0 k t|}
        rw [hFeq (q k) k, Set.mem_iUnion]
        exact ⟨idx k, hidx k⟩
  have htot : empiricalInfluenceSupNorm P c χ ⁻¹' Set.Ioi r =
      ⋃ (κ : Fin N → Fin K) (x0 : Fin M₀ → Fin 2) (b : Fin N → Bool),
        {ω : Ω | (∀ n, (χ n ω).community = κ n) ∧
          ∃ y ∈ C,
            (∀ n, (shiftedThreshold c (κ n) x0 (χ n ω) < y (κ n)) ↔ b n = true) ∧
            r < ∑ k : Fin K, |vVec κ b k - g x0 k (y k)|} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [empiricalInfluenceSupNorm_def, lt_csSup_iff (empiricalInfluenceSupNorm_bddAbove P c χ
      (hχ 0) ω) (empiricalInfluenceSupNorm_nonempty P c χ ω)]
    constructor
    · rintro ⟨_, ⟨p, hp, x0, rfl⟩, hr⟩
      let κ : Fin N → Fin K := fun n ↦ (χ n ω).community
      let b : Fin N → Bool := fun n ↦ decide (shiftedThreshold c (κ n) x0 (χ n ω) < M_lin p (κ n))
      have hb (n : Fin N) :
          (shiftedThreshold c (κ n) x0 (χ n ω) < M_lin p (κ n)) ↔ b n = true := by
        simp [b]
      refine ⟨κ, x0, b, fun _ ↦ rfl, M_lin p, ⟨p, hp, rfl⟩, hb, ?_⟩
      refine hr.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [h_emp_eq κ b x0 hp (fun _ ↦ rfl) hb k, meanInfluence_eq_map_Iio P c (hχ 0) hp x0 k]
    · rintro ⟨κ, x0, b, hκ, _, ⟨p, hp, rfl⟩, hb, hr⟩
      refine ⟨_, ⟨p, hp, x0, rfl⟩, hr.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
      rw [h_emp_eq κ b x0 hp hκ hb k, meanInfluence_eq_map_Iio P c (hχ 0) hp x0 k]
  rw [htot]
  exact MeasurableSet.iUnion fun κ ↦ MeasurableSet.iUnion fun x0 ↦
    MeasurableSet.iUnion fun b ↦ h_slice_meas κ x0 b

/-- Bochner integrability of `empiricalInfluenceSupNorm` on any probability space. -/
theorem integrable_empiricalInfluenceSupNorm {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    (hχ : ∀ n, Measurable (χ n)) :
    Integrable (empiricalInfluenceSupNorm P c χ) P :=
  Integrable.of_bound (measurable_empiricalInfluenceSupNorm P c hχ).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (empiricalInfluenceSupNorm_nonneg P c χ (hχ 0) ω)]
      exact empiricalInfluenceSupNorm_le_two P c χ (hχ 0) ω)

end MeasurabilityAndIntegrability

/-! ### Glivenko--Cantelli convergence -/

section GlivenkoCantelli

private lemma empiricalMeasureOfFintype_fin_succ_eq {α : Type*} [MeasurableSpace α]
    (x : ℕ → α) (N : ℕ) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (N + 1) ↦ x i.1) : Measure α) =
      (TauCeti.Probability.empiricalMeasure x N : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    TauCeti.Probability.empiricalMeasure_toMeasure, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (N + 1)

/-- Almost-sure Glivenko--Cantelli convergence: for a pairwise independent, identically
distributed sequence of measurable feature vectors `χ : ℕ → Ω → AgentFeatures K M₀`,
`empiricalInfluenceSupNorm` along the prefix `Fin (N + 1)` converges almost surely to `0` as
`N → ∞`. -/
theorem ae_tendsto_empiricalInfluenceSupNorm_zero {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : ℕ → Ω → AgentFeatures K M₀) (hχ_meas : ∀ i, Measurable (χ i))
    (hχ_indep : Pairwise fun i j ↦ IndepFun (χ i) (χ j) P)
    (hχ_ident : ∀ i, IdentDistrib (χ i) (χ 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      empiricalInfluenceSupNorm P c (fun i : Fin (N + 1) ↦ χ i.1) ω) atTop (𝓝 0) := by
  have hks (k : Fin K) (x0 : Fin M₀ → Fin 2) : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun n : Fin (N + 1) ↦ shiftedThreshold c k x0 (χ n.1 ω)) : Measure ℝ)
        (P.map (shiftedThreshold c k x0 ∘ χ 0))) atTop (𝓝 0) := by
    let Y : ℕ → Ω → ℝ := fun i ↦ shiftedThreshold c k x0 ∘ χ i
    let Q : Measure ℝ := P.map (Y 0)
    have hYm (i : ℕ) : Measurable (Y i) := (measurable_shiftedThreshold c k x0).comp (hχ_meas i)
    have _ : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).mpr inferInstance
    have hmap (i : ℕ) : P.map (Y i) = Q := by
      dsimp only [Y, Q]
      rw [← Measure.map_map (measurable_shiftedThreshold c k x0) (hχ_meas i),
        ← Measure.map_map (measurable_shiftedThreshold c k x0) (hχ_meas 0), (hχ_ident i).map_eq]
    have hindY : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
      fun i j hij ↦ (hχ_indep hij).comp (measurable_shiftedThreshold c k x0)
        (measurable_shiftedThreshold c k x0)
    filter_upwards [ProbabilityTheory.tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae
      hYm hmap hindY] with ω hω
    refine hω.congr fun N ↦ ?_
    dsimp only [Y, Q, Function.comp_apply]
    rw [← empiricalMeasureOfFintype_fin_succ_eq (fun i ↦ shiftedThreshold c k x0 (χ i ω)) N]
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hks k)] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / ((K : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev (k : Fin K) (x0 : Fin M₀ → Fin 2) :
      ∀ᶠ N in atTop, kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun n : Fin (N + 1) ↦ shiftedThreshold c k x0 (χ n.1 ω)) : Measure ℝ)
        (P.map (shiftedThreshold c k x0 ∘ χ 0)) < δ :=
    (tendsto_order.mp (hω k x0)).2 δ hδ
  have hall : ∀ᶠ N in atTop, ∀ (k : Fin K) (x0 : Fin M₀ → Fin 2),
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun n : Fin (N + 1) ↦ shiftedThreshold c k x0 (χ n.1 ω)) : Measure ℝ)
        (P.map (shiftedThreshold c k x0 ∘ χ 0)) < δ :=
    eventually_all.mpr fun k ↦ eventually_all.mpr (hev k)
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (empiricalInfluenceSupNorm_nonneg P c (fun i : Fin (N + 1) ↦ χ i.1) (hχ_meas 0) ω)]
  calc empiricalInfluenceSupNorm P c (fun i : Fin (N + 1) ↦ χ i.1) ω
      ≤ ∑ k : Fin K, Finset.univ.sup' Finset.univ_nonempty fun x0 : Fin M₀ → Fin 2 ↦
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun n : Fin (N + 1) ↦ shiftedThreshold c k x0 (χ n.1 ω)) : Measure ℝ)
            (P.map (shiftedThreshold c k x0 ∘ χ 0)) :=
          empiricalInfluenceSupNorm_le_sum_sup_kolmogorovSmirnovDist P c
            (fun i : Fin (N + 1) ↦ χ i.1) (hχ_meas 0) ω
    _ ≤ ∑ _k : Fin K, δ := Finset.sum_le_sum fun k _ ↦
          (Finset.sup'_le_iff _ _).mpr fun x0 _ ↦ (hN₀ N hN k x0).le
    _ = (K : ℝ) * (ε / ((K : ℝ) + 1)) := by simp [δ]
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- $L^1$ Glivenko--Cantelli convergence (Section 3, line 772):
$\mathbb{E}[\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|] \to 0$ as $N \to \infty$. -/
theorem tendsto_integral_empiricalInfluenceSupNorm_zero {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : ℕ → Ω → AgentFeatures K M₀) (hχ_meas : ∀ i, Measurable (χ i))
    (hχ_indep : Pairwise fun i j ↦ IndepFun (χ i) (χ j) P)
    (hχ_ident : ∀ i, IdentDistrib (χ i) (χ 0) P P) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, empiricalInfluenceSupNorm P c (fun i : Fin (N + 1) ↦ χ i.1) ω ∂P) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (2 : ℝ))
    (fun N ↦ (measurable_empiricalInfluenceSupNorm P c
      (fun i : Fin (N + 1) ↦ hχ_meas i.1)).aestronglyMeasurable)
    (integrable_const 2)
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (empiricalInfluenceSupNorm_nonneg P c (fun i : Fin (N + 1) ↦ χ i.1) (hχ_meas 0) ω)]
      exact empiricalInfluenceSupNorm_le_two P c (fun i : Fin (N + 1) ↦ χ i.1) (hχ_meas 0) ω)
    (ae_tendsto_empiricalInfluenceSupNorm_zero P c χ hχ_meas hχ_indep hχ_ident)

end GlivenkoCantelli

/-! ### Quantile-Hoeffding tail concentration and polynomial expectation rate -/

section ExponentialConcentration

/-- Universal exponential tail bound for the empirical Kolmogorov--Smirnov distance of an i.i.d.
real sample via interior quantile bracketing and Hoeffding's inequality. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Fin N → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) P P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ)
        (P.map (Y 0))} ≤
      4 * (1 + 2 / δ) * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
  let Q : Measure ℝ := P.map (Y 0)
  have _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hY_meas 0).aemeasurable).mpr inferInstance
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let r : ℕ := Nat.ceil (2 / δ)
  have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  let m : ℕ := r + 1
  have hm2 : 2 ≤ m := by omega
  have hm_gt : 2 / δ < (m : ℝ) := by
    have hle : 2 / δ ≤ (r : ℝ) := Nat.le_ceil (2 / δ)
    have hcast : (m : ℝ) = (r : ℝ) + 1 := by push_cast [m]; ring
    linarith
  have hinv_lt : 1 / (m : ℝ) < δ / 2 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_lt_div_iff₀ hm_pos two_pos]
    have := (div_lt_iff₀ hδ).mp hm_gt
    linarith
  have hray_tail {B : Set ℝ} (hB : MeasurableSet B) :
      P.real {ω | δ / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real B -
            Q.real B|} ≤
        2 * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
    let Z : Fin N → Ω → ℝ := fun i ω ↦ B.indicator 1 (Y i ω)
    have hBm : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hB
    have hZm (i : Fin N) : Measurable (Z i) := hBm.comp (hY_meas i)
    have hZi : iIndepFun Z P := hY_indep.comp _ fun _ ↦ hBm
    have hZbd (i : Fin N) : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Z]; by_cases h : Y i ω ∈ B <;> simp [h]
    have hZmean (i : Fin N) : ∫ ω', Z i ω' ∂P = Q.real B := by
      have hpre : Z i = (Y i ⁻¹' B).indicator (1 : Ω → ℝ) := by
        ext ω; dsimp only [Z]; by_cases h : Y i ω ∈ B <;> simp [h]
      rw [hpre, integral_indicator_one (hY_meas i hB), ← map_measureReal_apply (hY_meas i) hB,
        (hY_ident i).map_eq]
    have hhoef := ProbabilityTheory.measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding
      hNpos hZi hZm (a := fun _ ↦ 0) (b := fun _ ↦ 1) hZbd
      (by simp [hNpos] : (0 : ℝ) < ∑ _ : Fin N, ((1 : ℝ) - 0) ^ 2) (by positivity : 0 ≤ δ / 2)
    have hemp_eq (ω : Ω) :
        (TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real B =
          (N : ℝ)⁻¹ * ∑ i : Fin N, Z i ω := by
      rw [measureReal_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hB,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
        ENNReal.toReal_sum (s := Finset.univ) fun i _ ↦ by by_cases h : Y i ω ∈ B <;> simp [h]]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Z]; by_cases h : Y i ω ∈ B <;> simp [h]
    have hset_eq : {ω | δ / 2 ≤
          |(TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real B -
            Q.real B|} =
        {ω | δ / 2 ≤ |((N : ℝ)⁻¹ * ∑ i : Fin N, Z i ω) -
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω', Z i ω' ∂P)|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hemp_eq, hZmean, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, inv_mul_cancel_left₀ hN0]
    rw [hset_eq]
    refine hhoef.trans_eq ?_
    congr 2; simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [hN0]
  let q : ℕ → ℝ := fun k ↦ Q.quantile ((k : ℝ) / (m : ℝ))
  let E_k (k : ℕ) : Set Ω :=
    {ω | δ / 2 ≤
        |(TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real
          (Set.Iic (q k)) - Q.real (Set.Iic (q k))|} ∪
    {ω | δ / 2 ≤
        |(TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real
          (Set.Iio (q k)) - Q.real (Set.Iio (q k))|}
  have hsub : {ω | δ < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ) Q} ⊆
      ⋃ k ∈ Finset.Ico 1 m, E_k k := by
    intro ω hω
    have hlt := lt_of_lt_of_le hω (ProbabilityTheory.kolmogorovSmirnovDist_le_inv_add_sup_quantile
      (TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ) Q hm2)
    have hsup_gt : δ / 2 < (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun k ↦
        max |(TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real
              (Set.Iic (q k)) - Q.real (Set.Iic (q k))|
            |(TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ).real
              (Set.Iio (q k)) - Q.real (Set.Iio (q k))| := by linarith
    rw [Finset.lt_sup'_iff] at hsup_gt
    obtain ⟨k, hk, hk_gt⟩ := hsup_gt
    rw [lt_max_iff] at hk_gt
    refine Set.mem_biUnion hk ?_
    rcases hk_gt with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  have hr_le : (r : ℝ) ≤ 1 + 2 / δ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / δ)
    linarith
  calc P.real {ω | δ < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun n ↦ Y n ω) : Measure ℝ) Q}
      ≤ P.real (⋃ k ∈ Finset.Ico 1 m, E_k k) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ k ∈ Finset.Ico 1 m, P.real (E_k k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico 1 m, (4 * Real.exp (-(N : ℝ) * δ ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc P.real (E_k k)
              ≤ P.real _ + P.real _ := measureReal_union_le _ _
            _ ≤ 2 * Real.exp (-(N : ℝ) * δ ^ 2 / 2) + 2 * Real.exp (-(N : ℝ) * δ ^ 2 / 2) :=
                  add_le_add (hray_tail measurableSet_Iic) (hray_tail measurableSet_Iio)
            _ = 4 * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by ring
    _ = (r : ℝ) * (4 * Real.exp (-(N : ℝ) * δ ^ 2 / 2)) := by
          rw [Finset.sum_const, Nat.card_Ico, show m - 1 = r by omega, nsmul_eq_mul]
    _ ≤ (1 + 2 / δ) * (4 * Real.exp (-(N : ℝ) * δ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
    _ = 4 * (1 + 2 / δ) * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by ring

/-- Repaired universal exponential tail inequality for `empiricalInfluenceSupNorm` across `K ≥ 1`
communities and `M₀` binary major influencers (repairing Section 3, line 777). -/
theorem measureReal_empiricalInfluenceSupNorm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (hK : 0 < K) (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    (hχ_meas : ∀ n, Measurable (χ n)) (hχ_indep : iIndepFun χ P)
    (hχ_ident : ∀ n, IdentDistrib (χ n) (χ 0) P P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < empiricalInfluenceSupNorm P c χ ω} ≤
      4 * (K : ℝ) * (2 : ℝ) ^ M₀ * (1 + 2 * (K : ℝ) / ε) *
        Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let δ : ℝ := ε / (K : ℝ)
  have hδ : 0 < δ := div_pos hε hKpos
  let S (p : Fin K × (Fin M₀ → Fin 2)) : Set Ω :=
    {ω | δ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun n : Fin N ↦ shiftedThreshold c p.1 p.2 (χ n ω)) : Measure ℝ)
      (P.map (shiftedThreshold c p.1 p.2 ∘ χ 0))}
  have hsub : {ω | ε < empiricalInfluenceSupNorm P c χ ω} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin K × (Fin M₀ → Fin 2))), S p := by
    intro ω hω
    have hdom := lt_of_lt_of_le hω
      (empiricalInfluenceSupNorm_le_sum_sup_kolmogorovSmirnovDist P c χ (hχ_meas 0) ω)
    by_contra hnot
    have hle_all (k : Fin K) (x0 : Fin M₀ → Fin 2) :
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun n : Fin N ↦ shiftedThreshold c k x0 (χ n ω)) : Measure ℝ)
          (P.map (shiftedThreshold c k x0 ∘ χ 0)) ≤ δ := by
      by_contra hgt
      exact hnot (Set.mem_biUnion (Finset.mem_univ (k, x0)) (not_le.mp hgt))
    have hle : (∑ k : Fin K, Finset.univ.sup' Finset.univ_nonempty fun x0 : Fin M₀ → Fin 2 ↦
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun n : Fin N ↦ shiftedThreshold c k x0 (χ n ω)) : Measure ℝ)
          (P.map (shiftedThreshold c k x0 ∘ χ 0))) ≤ ε := by
      calc _ ≤ ∑ _k : Fin K, δ := Finset.sum_le_sum fun k _ ↦
              (Finset.sup'_le_iff _ _).mpr fun x0 _ ↦ hle_all k x0
        _ = (K : ℝ) * (ε / (K : ℝ)) := by simp [δ]
        _ = ε := mul_div_cancel₀ ε hKpos.ne'
    linarith
  have hterm (p : Fin K × (Fin M₀ → Fin 2)) :
      P.real (S p) ≤
        4 * (1 + 2 * (K : ℝ) / ε) * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
    have h1 := measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le P
      (Y := fun n ω ↦ shiftedThreshold c p.1 p.2 (χ n ω))
      (fun n ↦ (measurable_shiftedThreshold c p.1 p.2).comp (hχ_meas n))
      (hχ_indep.comp _ fun _ ↦ measurable_shiftedThreshold c p.1 p.2)
      (fun n ↦ (hχ_ident n).comp (measurable_shiftedThreshold c p.1 p.2)) hδ
    refine h1.trans_eq ?_
    dsimp only [δ]
    have hdiv : 2 / (ε / (K : ℝ)) = 2 * (K : ℝ) / ε := by field_simp [hKpos.ne', hε.ne']
    have hexp : -(N : ℝ) * (ε / (K : ℝ)) ^ 2 / 2 =
        -(N : ℝ) * ε ^ 2 / (2 * (K : ℝ) ^ 2) := by field_simp [hKpos.ne']
    rw [hdiv, hexp]
  calc P.real {ω | ε < empiricalInfluenceSupNorm P c χ ω}
      ≤ P.real (⋃ p ∈ (Finset.univ : Finset (Fin K × (Fin M₀ → Fin 2))), S p) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin K × (Fin M₀ → Fin 2))), P.real (S p) :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p : Fin K × (Fin M₀ → Fin 2),
          (4 * (1 + 2 * (K : ℝ) / ε) * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (K : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
    _ = 4 * (K : ℝ) * (2 : ℝ) ^ M₀ * (1 + 2 * (K : ℝ) / ε) *
          Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

private lemma integral_le_threshold_add_two_mul_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ2 : ∀ ω, Z ω ≤ 2) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∫ ω, Z ω ∂P ≤ ε₀ + 2 * P.real {ω | ε₀ < Z ω} := by
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hZm.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 ω)]; exact hZ2 ω)
  have hset : MeasurableSet {ω | ε₀ < Z ω} := measurableSet_lt measurable_const hZm
  have hind_int : Integrable ({ω | ε₀ < Z ω}.indicator fun _ ↦ (2 : ℝ)) P :=
    (integrable_const 2).indicator hset
  calc ∫ ω, Z ω ∂P
      ≤ ∫ ω, (ε₀ + {ω' | ε₀ < Z ω'}.indicator (fun _ ↦ (2 : ℝ)) ω) ∂P := by
          refine integral_mono hZ_int ((integrable_const ε₀).add hind_int) fun ω ↦ ?_
          by_cases hgt : ε₀ < Z ω
          · rw [Set.indicator_of_mem hgt]; linarith [hZ2 ω]
          · rw [Set.indicator_of_notMem hgt]; linarith [not_lt.mp hgt]
    _ = (∫ _ω, ε₀ ∂P) + ∫ ω, {ω' | ε₀ < Z ω'}.indicator (fun _ ↦ (2 : ℝ)) ω ∂P :=
          integral_add (integrable_const ε₀) hind_int
    _ = ε₀ + 2 * P.real {ω | ε₀ < Z ω} := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator_const 2 hset,
            smul_eq_mul, mul_comm]

/-- Polynomial expectation rate $O(N^{-(1/2 - \alpha)})$ for `empiricalInfluenceSupNorm`
(Section 3, line 781): for every $K, M_0 \in \mathbb{N}$ and $\alpha > 0$, there exists a universal
constant $C_\alpha > 0$ depending only on $(K, M_0, \alpha)$ such that
$\mathbb{E}[\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|] < C_\alpha / N^{1/2 - \alpha}$ for every
$N \ge 1$ and every i.i.d. feature family. -/
theorem integral_empiricalInfluenceSupNorm_lt_rpow.{u} (K M₀ : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C_α : ℝ, 0 < C_α ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (c : Matrix (Fin K) (Fin K) ℝ) (N : ℕ) [NeZero N]
        (χ : Fin N → Ω → AgentFeatures K M₀),
        (∀ n, Measurable (χ n)) → iIndepFun χ P → (∀ n, IdentDistrib (χ n) (χ 0) P P) →
        ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P <
          C_α / (N : ℝ) ^ ((1 : ℝ) / 2 - α) := by
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨1, one_pos, ?_⟩
    intro Ω _ P _ c N _ χ _ _ _
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    simp only [empiricalInfluenceSupNorm_fin_zero, integral_zero]
    exact div_pos one_pos (Real.rpow_pos_of_pos hNpos _)
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    let β : ℝ := min α (1 / 4)
    have hβ_pos : 0 < β := lt_min hα (by norm_num)
    have hβ_le_quarter : β ≤ 1 / 4 := min_le_right _ _
    have hβ_le_α : β ≤ α := min_le_left _ _
    let m : ℕ := Nat.ceil (1 / β) + 1
    let C_α : ℝ :=
      (K : ℝ) + 24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m + 1
    refine ⟨C_α, by positivity, ?_⟩
    intro Ω _ P _ c N _ χ hχ_meas hχ_indep hχ_ident
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
    let γ : ℝ := (1 : ℝ) / 2 - β
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
    have hγ_le_half : γ ≤ 1 / 2 := by dsimp only [γ]; linarith
    let ε₀ : ℝ := (K : ℝ) / (N : ℝ) ^ γ
    have hε₀_pos : 0 < ε₀ := div_pos hKpos (Real.rpow_pos_of_pos hNpos γ)
    have hsplit := integral_le_threshold_add_two_mul_measureReal P
      (measurable_empiricalInfluenceSupNorm P c hχ_meas)
      (empiricalInfluenceSupNorm_nonneg P c χ (hχ_meas 0))
      (empiricalInfluenceSupNorm_le_two P c χ (hχ_meas 0)) hε₀_pos.le
    have htail := measureReal_empiricalInfluenceSupNorm_gt_le hK P c hχ_meas hχ_indep
      hχ_ident hε₀_pos
    have hdiv_ε : 2 * (K : ℝ) / ε₀ = 2 * (N : ℝ) ^ γ := by
      dsimp only [ε₀]; field_simp [hKpos.ne', (Real.rpow_pos_of_pos hNpos γ).ne']
    have hNrpow_le : (N : ℝ) ^ γ ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1
        (hγ_le_half.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    have h1_add_le : 1 + 2 * (K : ℝ) / ε₀ ≤ 3 * (N : ℝ) := by
      rw [hdiv_ε]; linarith
    have hexp_arg : -(N : ℝ) * ε₀ ^ 2 / (2 * (K : ℝ) ^ 2) = -((N : ℝ) ^ (2 * β) / 2) := by
      dsimp only [ε₀, γ]
      have hrp : (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 2 - β)) ^ 2 = (N : ℝ) ^ (2 * β) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), Nat.cast_ofNat, ← Real.rpow_mul hNpos.le,
          show (N : ℝ) / (N : ℝ) ^ (((1 : ℝ) / 2 - β) * 2) =
            (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (((1 : ℝ) / 2 - β) * 2) by rw [Real.rpow_one],
          ← Real.rpow_sub hNpos]
        congr 1; ring
      calc -(N : ℝ) * ((K : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 2 - β)) ^ 2 / (2 * (K : ℝ) ^ 2)
          = -(((N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 2 - β)) ^ 2) / 2) := by
              rw [div_pow]; field_simp [hKpos.ne']
        _ = -((N : ℝ) ^ (2 * β) / 2) := by rw [hrp]
    let x : ℝ := (N : ℝ) ^ (2 * β) / 2
    have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos hNpos _) two_pos
    have hm_gt : 2 < 2 * β * (m : ℝ) := by
      have hceil : 1 / β ≤ (Nat.ceil (1 / β) : ℝ) := Nat.le_ceil _
      have hm_cast : (1 / β) < (m : ℝ) := lt_of_le_of_lt hceil (by push_cast [m]; linarith)
      have hbm := (div_lt_iff₀ hβ_pos).mp hm_cast
      linarith
    have hxm_ge : (N : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ m ≤ x ^ m := by
      dsimp only [x]
      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (2 * β)), ← Real.rpow_mul hNpos.le]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 hm_gt.le)
        (by positivity)
    have hexp_le :
        Real.exp (-x) ≤ (Nat.factorial m : ℝ) * (2 : ℝ) ^ m / (N : ℝ) ^ (2 : ℝ) := by
      rw [Real.exp_neg]
      have hfac := Real.pow_div_factorial_le_exp x hx_pos.le m
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ m := by positivity
      have hle_exp :
          ((N : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ m) / (Nat.factorial m : ℝ) ≤ Real.exp x :=
        (div_le_div_of_nonneg_right hxm_ge hfac_pos.le).trans hfac
      have hinv := (inv_le_inv₀ (Real.exp_pos x) (div_pos hpow_pos hfac_pos)).mpr hle_exp
      refine hinv.trans_eq ?_
      field_simp [hfac_pos.ne', (Real.rpow_pos_of_pos hNpos 2).ne']
    have hN_div_le : (N : ℝ) / (N : ℝ) ^ (2 : ℝ) ≤ 1 / (N : ℝ) ^ γ := by
      have h1 : (N : ℝ) / (N : ℝ) ^ (2 : ℝ) = 1 / (N : ℝ) ^ (1 : ℝ) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hNpos, Real.rpow_one,
          div_mul_eq_div_div, div_self hNpos.ne']
      rw [h1]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hNpos γ)
        (Real.rpow_le_rpow_of_exponent_le hN1 (hγ_le_half.trans (by norm_num)))
    have h2tail_le : 2 * P.real {ω | ε₀ < empiricalInfluenceSupNorm P c χ ω} ≤
        (24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) /
          (N : ℝ) ^ γ := by
      calc 2 * P.real {ω | ε₀ < empiricalInfluenceSupNorm P c χ ω}
          ≤ 2 * (4 * (K : ℝ) * (2 : ℝ) ^ M₀ * (1 + 2 * (K : ℝ) / ε₀) * Real.exp (-x)) := by
              rw [← hexp_arg]; exact mul_le_mul_of_nonneg_left htail zero_le_two
        _ ≤ 2 * (4 * (K : ℝ) * (2 : ℝ) ^ M₀ * (3 * (N : ℝ)) *
              ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m / (N : ℝ) ^ (2 : ℝ))) := by
              gcongr
        _ = (24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) *
              ((N : ℝ) / (N : ℝ) ^ (2 : ℝ)) := by ring
        _ ≤ (24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) *
              (1 / (N : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hN_div_le (by positivity)
        _ = (24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) /
              (N : ℝ) ^ γ := by ring
    have hlt_γ : ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P < C_α / (N : ℝ) ^ γ := by
      have h1_pos : 0 < 1 / (N : ℝ) ^ γ := div_pos one_pos (Real.rpow_pos_of_pos hNpos γ)
      calc ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P
          ≤ ε₀ + 2 * P.real {ω | ε₀ < empiricalInfluenceSupNorm P c χ ω} := hsplit
        _ ≤ (K : ℝ) / (N : ℝ) ^ γ +
              (24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) /
                (N : ℝ) ^ γ := add_le_add le_rfl h2tail_le
        _ < (K : ℝ) / (N : ℝ) ^ γ +
              (24 * (K : ℝ) * (2 : ℝ) ^ M₀ * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) /
                (N : ℝ) ^ γ + 1 / (N : ℝ) ^ γ := lt_add_of_pos_right _ h1_pos
        _ = C_α / (N : ℝ) ^ γ := by dsimp only [C_α]; ring
    refine hlt_γ.trans_le ?_
    exact div_le_div_of_nonneg_left (by positivity : 0 ≤ C_α)
      (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2 - α))
      (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ]; linarith))

end ExponentialConcentration

end Papers.arxiv_2306_16553
