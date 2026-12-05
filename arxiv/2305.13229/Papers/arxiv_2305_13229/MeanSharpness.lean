module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import Papers.arxiv_2305_13229.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Renewal.ElementaryTheorem

import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sharpness of the Mean-Rate Moment Condition (`arXiv:2305.13229`, Example 5.7)

This module formalizes Example 5.7 of Svante Janson, *On a central limit theorem in renewal theory*
(`main.tex`, `arXiv:2305.13229v1`, lines 1688–1744), showing that
condition `\eqref{pqr}` ($p(1 - 1/q) \ge 1 - r$) in Theorem 5.4(ii) is best possible.

Given $\alpha > 1$ and $\beta > 0$, we define the nonnegative Pareto interarrival law
`paretoRenewalLaw α` on $\mathbb{R}_{\ge 0}$ with tail $\mathbb{P}(\xi_n > t) = t^{-\alpha}$ for
$t \ge 1$, the i.i.d. product space `paretoRenewalSpace = ℕ → ℝ≥0` with product measure
`paretoRenewalMeasure α`, the everywhere-$\ge 1$ interarrivals
`paretoInterarrival n ω = max (ω n) 1`, and the càdlàg regenerative process
$Z(t) = \xi_{N(t)}^\beta \cdot \mathbf{1}_{\{t \ge T_{N(t)} + 1\}}$ (`paretoExampleProcess β`).
We show that $Z$ has regenerative increments with drift $a = 0$, compute the exact tail
$\mathbb{P}(Z(t) > t^\beta) = U(t - 1) t^{-\alpha}$ for $t \ge 1$, deduce
the lower bound $\mathbb{E}[Z(t)] > c t^{1 + \beta - \alpha}$ for $0 < \beta < \alpha$ using
the elementary renewal theorem, and conclude (`exists_counterexample_mean_rpow_sharpness`) that
whenever $p, q \ge 1$, $0 < r < 1$, and $p(1 - 1/q) < 1 - r$, choosing $\beta = p/q$ and
$\alpha = \beta + 1 - r$ produces a process with regenerative increments satisfying
$\mathbb{E}[\xi_0^p] < \infty$ and $\mathbb{E}[M_0^q] < \infty$ for which
$(\mathbb{E}[Z(t)] - a t) / t^r$ fails to converge to $0$.

## Main declarations

* **Pareto renewal law and canonical product space** (in `Papers.«arxiv-2305.13229»`):
  `paretoRenewalLaw`, `paretoRenewalLaw_def`, `isProbabilityMeasure_paretoRenewalLaw`,
  `paretoRenewalLaw_Ioi`, `integrable_rpow_paretoRenewalLaw_iff`, `paretoRenewalSpace`,
  `paretoRenewalMeasure`, `paretoRenewalMeasure_def`, `paretoInterarrival`,
  `paretoInterarrival_def`, `paretoInterarrival_apply`.
* **Counterexample process and regenerative structure**:
  `paretoExampleProcess`, `paretoExampleProcess_def`, `paretoExampleProcess_apply`,
  `hasRegenerativeIncrements_paretoExampleProcess`, `regenDrift_paretoExampleProcess_eq_zero`.
* **Tail identity, expectation lower bound, and sharpness theorem**:
  `measureReal_paretoExampleProcess_gt_eq`, `exists_pos_integral_paretoExampleProcess_gt`,
  `exists_counterexample_mean_rpow_sharpness`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Example 5.7, Pareto interarrivals and process definition (lines 1689–1701): `paretoRenewalLaw`,
  `paretoRenewalMeasure`, `paretoInterarrival`, `paretoExampleProcess`,
  `hasRegenerativeIncrements_paretoExampleProcess`, `regenDrift_paretoExampleProcess_eq_zero`.
* Tail identity $\mathbb{P}[Z(t) > t^\beta] = U(t - 1) t^{-\alpha}$ (lines 1702–1713):
  `measureReal_paretoExampleProcess_gt_eq`.
* Lower bound $\mathbb{E}[Z(t)] > c t^{1 + \beta - \alpha}$ via the elementary renewal theorem
  (lines 1714–1725): `exists_pos_integral_paretoExampleProcess_gt`.
* Parameter choice $\beta = p/q$, $\alpha = \beta + 1 - r$ and sharpness of condition `\label{pqr}`
  (lines 1727–1744): `exists_counterexample_mean_rpow_sharpness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Nonnegative Pareto renewal law and canonical i.i.d. product space -/

section ParetoLaw

/-- The Pareto$(1, \alpha)$ distribution on $\mathbb{R}_{\ge 0}$, obtained as the pushforward of
Mathlib's `paretoMeasure 1 α` along `Real.toNNReal`. For $\alpha > 0$ and $t \ge 1$, its tail is
$t^{-\alpha}$. -/
def paretoRenewalLaw (α : ℝ) : Measure ℝ≥0 :=
  (paretoMeasure 1 α).map Real.toNNReal

theorem paretoRenewalLaw_def (α : ℝ) :
    paretoRenewalLaw α = (paretoMeasure 1 α).map Real.toNNReal := (rfl)

/-- For $\alpha > 0$, `paretoRenewalLaw α` is a probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_paretoRenewalLaw {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (paretoRenewalLaw α) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hα
  rw [paretoRenewalLaw_def]
  exact ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ]; simp⟩

private lemma paretoRenewalLaw_map_coe {α : ℝ} :
    (paretoRenewalLaw α).map ((↑) : ℝ≥0 → ℝ) = paretoMeasure 1 α := by
  rw [paretoRenewalLaw_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_paretoMeasure_mem_Ici 1 α] with x hx
  exact Real.coe_toNNReal x (zero_le_one.trans hx)

private lemma ae_one_le_paretoRenewalLaw (α : ℝ) :
    ∀ᵐ x : ℝ≥0 ∂paretoRenewalLaw α, 1 ≤ x := by
  rw [paretoRenewalLaw_def, ae_map_iff measurable_real_toNNReal.aemeasurable
    (measurableSet_Ici (a := (1 : ℝ≥0)))]
  filter_upwards [ae_paretoMeasure_mem_Ici 1 α] with x hx
  exact (Real.le_toNNReal_iff_coe_le (zero_le_one.trans hx)).mpr hx

private lemma paretoRenewalLaw_singleton_zero_lt_one {α : ℝ} (hα : 0 < α) :
    paretoRenewalLaw α {0} < 1 := by
  have := isProbabilityMeasure_paretoRenewalLaw hα
  have hzero : paretoRenewalLaw α {0} = 0 :=
    measure_mono_null (fun x (hx : x = 0) ↦ by simp [hx])
      (ae_iff.mp (ae_one_le_paretoRenewalLaw α))
  rw [hzero]; exact zero_lt_one

/-- Tail probability of `paretoRenewalLaw α`: for $\alpha > 0$ and $t \ge 1$,
$\mathrm{paretoRenewalLaw}\ \alpha\ (t, \infty) = \mathrm{ENNReal.ofReal}\ (t^{-\alpha})$. -/
theorem paretoRenewalLaw_Ioi {α : ℝ} (hα : 0 < α) {t : ℝ≥0} (ht : 1 ≤ t) :
    paretoRenewalLaw α (Ioi t) = ENNReal.ofReal ((t : ℝ) ^ (-α)) := by
  have := isProbabilityMeasure_paretoRenewalLaw hα
  have := isProbabilityMeasure_paretoMeasure one_pos hα
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le ht_r
  have hmeas_eq : paretoRenewalLaw α (Ioi t) = paretoMeasure 1 α (Ioi (t : ℝ)) := by
    rw [← paretoRenewalLaw_map_coe, Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi]
    rfl
  have hcdf : (paretoMeasure 1 α).real (Iic (t : ℝ)) = 1 - (t : ℝ) ^ (-α) := by
    have h1 := cdf_paretoMeasure_eq one_pos hα (t : ℝ)
    rw [ite_eq_right (not_lt.mpr ht_r), one_div, Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le] at h1
    rw [← h1, cdf_eq_real]
  have hreal : (paretoMeasure 1 α).real (Ioi (t : ℝ)) = (t : ℝ) ^ (-α) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hcdf]; ring
  rw [hmeas_eq, ← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Real-power integrability criterion for `paretoRenewalLaw α`: for $\alpha > 0$, $x \mapsto x^q$
is integrable under `paretoRenewalLaw α` if and only if $q < \alpha$. -/
theorem integrable_rpow_paretoRenewalLaw_iff {α : ℝ} (hα : 0 < α) (q : ℝ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ q) (paretoRenewalLaw α) ↔ q < α := by
  have hcomp := integrable_map_measure (μ := paretoRenewalLaw α) (f := ((↑) : ℝ≥0 → ℝ))
    (g := fun x : ℝ ↦ x ^ q) (measurable_id.pow_const q).aestronglyMeasurable
    measurable_coe_nnreal_real.aemeasurable
  rw [paretoRenewalLaw_map_coe] at hcomp
  exact hcomp.symm.trans (integrable_rpow_paretoMeasure_iff one_pos hα q)

/-- Canonical sample space $\mathbb{N} \to \mathbb{R}_{\ge 0}$ for the Pareto renewal example. -/
abbrev paretoRenewalSpace : Type := ℕ → ℝ≥0

/-- Product probability measure $\bigotimes_{n \in \mathbb{N}} \mathrm{paretoRenewalLaw}\ \alpha$
on `paretoRenewalSpace`. -/
def paretoRenewalMeasure (α : ℝ) : Measure paretoRenewalSpace :=
  Measure.infinitePi fun _ : ℕ ↦ paretoRenewalLaw α

theorem paretoRenewalMeasure_def (α : ℝ) :
    paretoRenewalMeasure α = Measure.infinitePi fun _ : ℕ ↦ paretoRenewalLaw α := (rfl)

/-- Everywhere-$\ge 1$ Pareto interarrival times $\xi_n(\omega) = \max(\omega(n), 1)$ on
`paretoRenewalSpace`. Since $\omega(n) \ge 1$ almost surely under `paretoRenewalMeasure α`,
$\xi_n$ has exact law `paretoRenewalLaw α` while guaranteeing strict positivity and nonexplosion
for every sample path $\omega$. -/
def paretoInterarrival (n : ℕ) (ω : paretoRenewalSpace) : ℝ≥0 :=
  max (ω n) 1

theorem paretoInterarrival_def (n : ℕ) (ω : paretoRenewalSpace) :
    paretoInterarrival n ω = max (ω n) 1 := (rfl)

@[simp, grind =]
theorem paretoInterarrival_apply (n : ℕ) (ω : paretoRenewalSpace) :
    paretoInterarrival n ω = max (ω n) 1 := (rfl)

private lemma pos_paretoInterarrival (n : ℕ) (ω : paretoRenewalSpace) :
    0 < paretoInterarrival n ω := zero_lt_one.trans_le (le_max_right _ _)

private lemma measurable_paretoInterarrival (n : ℕ) : Measurable (paretoInterarrival n) :=
  (measurable_pi_apply n).max measurable_const

private lemma tendsto_arrival_paretoInterarrival (ω : paretoRenewalSpace) :
    Tendsto (fun n ↦ arrival paretoInterarrival n ω) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by
    rw [arrival_def]
    calc (n : ℝ≥0) = ∑ _i ∈ Finset.range n, (1 : ℝ≥0) := by simp
      _ ≤ ∑ i ∈ Finset.range n, paretoInterarrival i ω :=
        Finset.sum_le_sum fun i _ ↦ le_max_right _ _)
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))

private lemma map_paretoInterarrival {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (paretoRenewalMeasure α).map (paretoInterarrival n) = paretoRenewalLaw α := by
  have := isProbabilityMeasure_paretoRenewalLaw hα
  have hmap : (paretoRenewalMeasure α).map (fun ω : paretoRenewalSpace ↦ ω n) =
      paretoRenewalLaw α :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ paretoRenewalLaw α) n
  have hae : ∀ᵐ ω ∂paretoRenewalMeasure α, paretoInterarrival n ω = ω n := by
    have h1 : ∀ᵐ x : ℝ≥0 ∂(paretoRenewalMeasure α).map (fun ω : paretoRenewalSpace ↦ ω n),
        1 ≤ x := hmap.symm ▸ ae_one_le_paretoRenewalLaw α
    filter_upwards [(ae_map_iff (measurable_pi_apply n).aemeasurable
      (measurableSet_Ici (a := (1 : ℝ≥0)))).mp h1] with ω hω
    exact max_eq_left hω
  exact (Measure.map_congr hae).trans hmap

private lemma iIndepFun_paretoInterarrival {α : ℝ} (hα : 0 < α) :
    iIndepFun paretoInterarrival (paretoRenewalMeasure α) := by
  have := isProbabilityMeasure_paretoRenewalLaw hα
  exact (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ paretoRenewalLaw α)).comp
    (fun _ x ↦ max x 1) (fun _ ↦ measurable_id.max measurable_const)

private lemma identDistrib_paretoInterarrival {α : ℝ} (hα : 0 < α) (n : ℕ) :
    IdentDistrib (paretoInterarrival n) (paretoInterarrival 0)
      (paretoRenewalMeasure α) (paretoRenewalMeasure α) :=
  ⟨(measurable_paretoInterarrival n).aemeasurable,
    (measurable_paretoInterarrival 0).aemeasurable,
    by rw [map_paretoInterarrival hα n, map_paretoInterarrival hα 0]⟩

private lemma indepFun_arrival_paretoInterarrival {α : ℝ} (hα : 0 < α) (n : ℕ) :
    IndepFun (arrival paretoInterarrival n) (paretoInterarrival n) (paretoRenewalMeasure α) := by
  have := isProbabilityMeasure_paretoRenewalLaw hα
  have hdisj : Disjoint (Iio n) ({n} : Set ℕ) := by rw [Set.disjoint_singleton_right]; simp
  let f : (↥(Iio n) → ℝ≥0) → ℝ≥0 := fun y ↦
    ∑ i ∈ (Finset.range n).attach, max (y ⟨i.1, Finset.mem_range.mp i.2⟩) 1
  let g : (↥({n} : Set ℕ) → ℝ≥0) → ℝ≥0 := fun y ↦ max (y ⟨n, mem_singleton n⟩) 1
  have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_pi_apply (⟨i.1, Finset.mem_range.mp i.2⟩ : ↥(Iio n))).max measurable_const
  have hg : Measurable g :=
    (measurable_pi_apply (⟨n, mem_singleton n⟩ : ↥({n} : Set ℕ))).max measurable_const
  have hcomp1 : arrival paretoInterarrival n = f ∘ (Iio n).domRestrict := by
    ext ω; simp only [Function.comp_apply, f, arrival_def, paretoInterarrival_def,
      Set.domRestrict_apply]
    exact congrArg NNReal.toReal (Finset.sum_attach (Finset.range n) fun i ↦ max (ω i) 1).symm
  have hcomp2 : paretoInterarrival n = g ∘ ({n} : Set ℕ).domRestrict := by ext ω; simp [g]
  rw [hcomp1, hcomp2]
  exact (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ paretoRenewalLaw α) hdisj).comp hf hg

end ParetoLaw

/-! ### 2. Janson's Example 5.7 process and its regenerative structure -/

section ExampleProcess

/-- Janson's Example 5.7 process
$Z(t, \omega) = \xi_{N(t, \omega)}(\omega)^\beta \mathbf{1}_{T_{N(t, \omega)}(\omega) + 1 \le t}$,
where $\xi_n = \mathrm{paretoInterarrival}\ n$, $T_n = \mathrm{arrival}\ \xi\ n$, and
$N(t) = \mathrm{renewalCountNat}\ \xi\ t$. -/
def paretoExampleProcess (β : ℝ) (t : ℝ≥0) (ω : paretoRenewalSpace) : ℝ :=
  if arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω + 1 ≤ t then
    (paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω : ℝ) ^ β else 0

theorem paretoExampleProcess_def (β : ℝ) (t : ℝ≥0) (ω : paretoRenewalSpace) :
    paretoExampleProcess β t ω =
      if arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω + 1 ≤ t then
        (paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω : ℝ) ^ β else 0 := (rfl)

@[simp, grind =]
theorem paretoExampleProcess_apply (β : ℝ) (t : ℝ≥0) (ω : paretoRenewalSpace) :
    paretoExampleProcess β t ω =
      if arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω + 1 ≤ t then
        (paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω : ℝ) ^ β else 0 := (rfl)

private lemma paretoExampleProcess_nonneg (β : ℝ) (t : ℝ≥0) (ω : paretoRenewalSpace) :
    0 ≤ paretoExampleProcess β t ω := by
  rw [paretoExampleProcess_apply]; split_ifs
  · exact Real.rpow_nonneg (NNReal.coe_nonneg _) β
  · exact le_rfl

private lemma paretoExampleProcess_arrival_eq_zero (β : ℝ) (n : ℕ) (ω : paretoRenewalSpace) :
    paretoExampleProcess β (arrival paretoInterarrival n ω) ω = 0 := by
  have hN : renewalCountNat paretoInterarrival (arrival paretoInterarrival n ω) ω = n :=
    (renewalCountNat_eq_iff (tendsto_arrival_paretoInterarrival ω)).mpr
      ⟨le_rfl, by simp [arrival_succ]⟩
  rw [paretoExampleProcess_apply, hN, ite_eq_right]; exact not_le.mpr (lt_add_one _)

private lemma paretoExampleProcess_zero (β : ℝ) (ω : paretoRenewalSpace) :
    paretoExampleProcess β 0 ω = 0 := by
  rw [← arrival_zero paretoInterarrival ω]; exact paretoExampleProcess_arrival_eq_zero β 0 ω

private lemma paretoExampleProcess_eq_on_Ico (β : ℝ) {n : ℕ} {t : ℝ≥0} {ω : paretoRenewalSpace}
    (ht1 : arrival paretoInterarrival n ω ≤ t)
    (ht2 : t < arrival paretoInterarrival (n + 1) ω) :
    paretoExampleProcess β t ω =
      if arrival paretoInterarrival n ω + 1 ≤ t then
        (paretoInterarrival n ω : ℝ) ^ β
      else 0 := by
  rw [paretoExampleProcess_apply,
    (renewalCountNat_eq_iff (tendsto_arrival_paretoInterarrival ω)).mpr ⟨ht1, ht2⟩]

private lemma isCadlag_paretoExampleProcess (β : ℝ) (ω : paretoRenewalSpace) :
    IsCadlag (fun t ↦ paretoExampleProcess β t ω) := by
  have hω := tendsto_arrival_paretoInterarrival ω
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · set n := renewalCountNat paretoInterarrival t ω
    have hTn_le := arrival_renewalCountNat_le hω t
    have ht_lt := lt_arrival_renewalCountNat_succ hω t
    by_cases h1 : arrival paretoInterarrival n ω + 1 ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht_lt] with s hs
      rw [paretoExampleProcess_eq_on_Ico β (hTn_le.trans hs.1.le) hs.2,
        paretoExampleProcess_eq_on_Ico β hTn_le ht_lt,
        ite_eq_left h1, ite_eq_left (h1.trans hs.1.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_of_not_ge h1) ht_lt)] with s hs
      rw [paretoExampleProcess_eq_on_Ico β (hTn_le.trans hs.1.le)
          (lt_of_lt_of_le hs.2 (min_le_right _ _)),
        paretoExampleProcess_eq_on_Ico β hTn_le ht_lt,
        ite_eq_right h1, ite_eq_right (not_le.mpr (lt_of_lt_of_le hs.2 (min_le_left _ _)))]
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · refine ⟨0, ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot
    · have hloc : ∃ k : ℕ, arrival paretoInterarrival k ω < t ∧
          t ≤ arrival paretoInterarrival (k + 1) ω := by
        have hTn_le := arrival_renewalCountNat_le hω t
        have ht_lt := lt_arrival_renewalCountNat_succ hω t
        rcases eq_or_lt_of_le hTn_le with hEq | hTn_lt
        · cases hn : renewalCountNat paretoInterarrival t ω with
          | zero => rw [hn, arrival_zero] at hEq; exact absurd hEq.symm ht0.ne'
          | succ m =>
            rw [hn] at hEq; refine ⟨m, ?_, hEq.ge⟩
            rw [← hEq, arrival_succ]; exact lt_add_of_pos_right _ (pos_paretoInterarrival m ω)
        · exact ⟨_, hTn_lt, ht_lt.le⟩
      rcases hloc with ⟨k, hTk_lt, ht_le_succ⟩
      by_cases h1 : arrival paretoInterarrival k ω + 1 < t
      · refine ⟨(paretoInterarrival k ω : ℝ) ^ β, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT h1] with s hs
        rw [paretoExampleProcess_eq_on_Ico β ((le_add_right le_rfl).trans hs.1.le)
            (hs.2.trans_le ht_le_succ), ite_eq_left hs.1.le]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hTk_lt] with s hs
        rw [paretoExampleProcess_eq_on_Ico β hs.1.le (hs.2.trans_le ht_le_succ),
          ite_eq_right (not_le.mpr (hs.2.trans_le (le_of_not_gt h1)))]

private lemma measurable_paretoExampleProcess (β : ℝ) (t : ℝ≥0) :
    Measurable (paretoExampleProcess β t) := by
  have hN := measurable_renewalCountNat measurable_paretoInterarrival t
  have hArr : Measurable (fun ω ↦
      arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω) :=
    (measurable_pi_iff.mpr fun k ↦ measurable_arrival measurable_paretoInterarrival k).eval_index hN
  have hXi : Measurable (fun ω ↦
      paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω) :=
    (measurable_pi_iff.mpr measurable_paretoInterarrival).eval_index hN
  exact Measurable.ite (measurableSet_le (hArr.add measurable_const) measurable_const)
    (hXi.coe_nnreal_real.pow_const β) measurable_const

private def paretoCyclePath (β : ℝ) (u : ℝ≥0) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ if 1 ≤ t ∧ t < u then (u : ℝ) ^ β else 0, by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases htu : t < u
      · by_cases h1 : 1 ≤ t
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT htu] with s hs
          rw [ite_eq_left ⟨h1, htu⟩, ite_eq_left ⟨h1.trans hs.1.le, hs.2⟩]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_of_not_ge h1) htu)] with s hs
          have hs1 : ¬ (1 : ℝ≥0) ≤ s := not_le.mpr (lt_of_lt_of_le hs.2 (min_le_left _ _))
          rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ hs1 h.1)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        have hsu : ¬ s < u := not_lt.mpr ((le_of_not_gt htu).trans hs.le)
        rw [ite_eq_right (fun h ↦ htu h.2), ite_eq_right (fun h ↦ hsu h.2)]
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
      · refine ⟨0, ?_⟩
        rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot
      · by_cases h1 : (1 : ℝ≥0) < t
        · by_cases htu : t ≤ u
          · refine ⟨(u : ℝ) ^ β, tendsto_const_nhds.congr' ?_⟩
            filter_upwards [Ioo_mem_nhdsLT h1] with s hs
            rw [ite_eq_left ⟨hs.1.le, hs.2.trans_le htu⟩]
          · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
            filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge htu)] with s hs
            rw [ite_eq_right (fun h ↦ not_lt.mpr hs.1.le h.2)]
        · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
          rw [ite_eq_right (fun h ↦ (hs.2.trans_le (le_of_not_gt h1)).not_ge h.1)]⟩

private lemma measurable_paretoCyclePath (β : ℝ) : Measurable (paretoCyclePath β) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (paretoCyclePath β)
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun u : ℝ≥0 ↦ if 1 ≤ t ∧ t < u then (u : ℝ) ^ β else 0)
  exact Measurable.ite
    ((measurableSet_le (measurable_const : Measurable fun _ : ℝ≥0 ↦ (1 : ℝ≥0))
      measurable_const).inter (measurableSet_lt measurable_const measurable_id))
    (measurable_coe_nnreal_real.pow_const β) measurable_const

private lemma regenCyclePath_paretoExampleProcess_eq (β : ℝ) (n : ℕ) (ω : paretoRenewalSpace) :
    regenCyclePath (paretoExampleProcess β) paretoInterarrival
      (isCadlag_paretoExampleProcess β) n ω =
      paretoCyclePath β (paretoInterarrival n ω) := by
  refine SkorokhodSpace.ext fun t ↦ ?_
  rw [regenCyclePath_apply, paretoExampleProcess_arrival_eq_zero, sub_zero]
  change paretoExampleProcess β (min t (paretoInterarrival n ω) +
      arrival paretoInterarrival n ω) ω =
    if 1 ≤ t ∧ t < paretoInterarrival n ω then (paretoInterarrival n ω : ℝ) ^ β else 0
  by_cases hlt : t < paretoInterarrival n ω
  · rw [min_eq_left hlt.le,
      paretoExampleProcess_eq_on_Ico β le_add_self (by
        rw [arrival_succ, add_comm (arrival paretoInterarrival n ω)]
        exact add_lt_add_left hlt _)]
    have hcond : arrival paretoInterarrival n ω + 1 ≤ t + arrival paretoInterarrival n ω ↔
        1 ≤ t := by
      rw [add_comm (arrival paretoInterarrival n ω) 1]; exact add_le_add_iff_right _
    by_cases h1 : 1 ≤ t
    · rw [ite_eq_left (hcond.mpr h1), ite_eq_left ⟨h1, hlt⟩]
    · rw [ite_eq_right (mt hcond.mp h1), ite_eq_right (fun h ↦ h1 h.1)]
  · rw [min_eq_right (le_of_not_gt hlt), add_comm, ← arrival_succ,
      paretoExampleProcess_arrival_eq_zero, ite_eq_right (fun h ↦ hlt h.2)]

/-- Janson's Example 5.7 process `paretoExampleProcess β` has regenerative increments over
`paretoInterarrival` under `paretoRenewalMeasure α` for every $\alpha > 1$ and
$\beta \in \mathbb{R}$. -/
theorem hasRegenerativeIncrements_paretoExampleProcess {α : ℝ} (β : ℝ) (hα : 1 < α) :
    HasRegenerativeIncrements (paretoExampleProcess β) paretoInterarrival
      (paretoRenewalMeasure α) where
  zero_eq := paretoExampleProcess_zero β
  cadlag := isCadlag_paretoExampleProcess β
  measurable_Z := measurable_paretoExampleProcess β
  measurable_ξ := measurable_paretoInterarrival
  ae_pos_ξ := Eventually.of_forall fun ω ↦ pos_paretoInterarrival 0 ω
  iIndepFun_cycle := by
    have hcomp : (fun n ω ↦ (paretoInterarrival n ω,
        regenCyclePath (paretoExampleProcess β) paretoInterarrival
          (isCadlag_paretoExampleProcess β) n ω)) =
        fun n ↦ (fun u : ℝ≥0 ↦ (u, paretoCyclePath β u)) ∘ paretoInterarrival n := by
      ext n ω : 2; exact Prod.ext rfl (regenCyclePath_paretoExampleProcess_eq β n ω)
    rw [hcomp]
    exact (iIndepFun_paretoInterarrival (zero_lt_one.trans hα)).comp _ fun _ ↦
      measurable_id.prodMk (measurable_paretoCyclePath β)
  identDistrib_cycle n := by
    have hcomp : ∀ k, (fun ω ↦ (paretoInterarrival k ω,
        regenCyclePath (paretoExampleProcess β) paretoInterarrival
          (isCadlag_paretoExampleProcess β) k ω)) =
        (fun u : ℝ≥0 ↦ (u, paretoCyclePath β u)) ∘ paretoInterarrival k := fun k ↦ by
      ext ω : 1; exact Prod.ext rfl (regenCyclePath_paretoExampleProcess_eq β k ω)
    rw [hcomp n, hcomp 0]
    exact (identDistrib_paretoInterarrival (zero_lt_one.trans hα) n).comp
      (measurable_id.prodMk (measurable_paretoCyclePath β))

/-- Because $Z(T_1) = Z(\xi_0) = 0$ identically, the asymptotic drift of `paretoExampleProcess β`
vanishes for all $\alpha, \beta \in \mathbb{R}$: $\mathrm{regenDrift} = 0$. -/
theorem regenDrift_paretoExampleProcess_eq_zero (α β : ℝ) :
    regenDrift (paretoExampleProcess β) paretoInterarrival (paretoRenewalMeasure α) = 0 := by
  have hZ1 : (fun ω ↦ paretoExampleProcess β (paretoInterarrival 0 ω) ω) = fun _ ↦ 0 := by
    ext ω; simpa [arrival_succ] using paretoExampleProcess_arrival_eq_zero β 1 ω
  rw [regenDrift_def, hZ1, integral_zero, zero_div]

private lemma regenCycleSup_paretoExampleProcess_le (β : ℝ) (n : ℕ) (ω : paretoRenewalSpace) :
    regenCycleSup (paretoExampleProcess β) paretoInterarrival n ω ≤
      (paretoInterarrival n ω : ℝ) ^ β := by
  rw [regenCycleSup_eq_skorokhodSupIcc _ _ (isCadlag_paretoExampleProcess β),
    regenCyclePath_paretoExampleProcess_eq]
  refine skorokhodSupIcc_le fun s _ ↦ ?_
  change |if 1 ≤ s ∧ s < paretoInterarrival n ω then (paretoInterarrival n ω : ℝ) ^ β else 0| ≤ _
  split_ifs
  · rw [abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) β)]
  · rw [abs_zero]; exact Real.rpow_nonneg (NNReal.coe_nonneg _) β

end ExampleProcess

/-! ### 3. Tail identity, expectation lower bound, and Example 5.7 sharpness theorem -/

section TailAndSharpness

private lemma paretoExampleProcess_gt_iff {β : ℝ} (hβ : 0 < β) {t : ℝ≥0} (ht : 1 ≤ t)
    (ω : paretoRenewalSpace) :
    (t : ℝ) ^ β < paretoExampleProcess β t ω ↔
      ∃ n : ℕ, arrival paretoInterarrival n ω + 1 ≤ t ∧ t < paretoInterarrival n ω := by
  have hω := tendsto_arrival_paretoInterarrival ω
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
  constructor
  · intro hgt
    set n := renewalCountNat paretoInterarrival t ω
    rw [paretoExampleProcess_eq_on_Ico β (arrival_renewalCountNat_le hω t)
      (lt_arrival_renewalCountNat_succ hω t)] at hgt
    by_cases h1 : arrival paretoInterarrival n ω + 1 ≤ t
    · rw [ite_eq_left h1] at hgt
      have hξ_gt : (t : ℝ) < (paretoInterarrival n ω : ℝ) := by
        by_contra! hle
        exact hgt.not_ge (Real.rpow_le_rpow (NNReal.coe_nonneg _) hle hβ.le)
      exact ⟨n, h1, NNReal.coe_lt_coe.mp hξ_gt⟩
    · rw [ite_eq_right h1] at hgt
      exact absurd hgt (Real.rpow_pos_of_pos ht_pos β).not_gt
  · rintro ⟨n, h1, hξ_gt⟩
    rw [paretoExampleProcess_eq_on_Ico β ((le_add_right le_rfl).trans h1)
        (by rw [arrival_succ]; exact hξ_gt.trans_le le_add_self), ite_eq_left h1]
    exact Real.rpow_lt_rpow ht_pos.le (NNReal.coe_lt_coe.mpr hξ_gt) hβ

private lemma paretoExampleProcess_event_disjoint (t : ℝ≥0) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {ω : paretoRenewalSpace |
        arrival paretoInterarrival n ω + 1 ≤ t ∧ t < paretoInterarrival n ω}) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨hm1, hm2⟩ ⟨hn1, hn2⟩
  have hω := tendsto_arrival_paretoInterarrival ω
  have hNm : renewalCountNat paretoInterarrival t ω = m :=
    (renewalCountNat_eq_iff hω).mpr
      ⟨(le_add_right le_rfl).trans hm1, by rw [arrival_succ]; exact hm2.trans_le le_add_self⟩
  have hNn : renewalCountNat paretoInterarrival t ω = n :=
    (renewalCountNat_eq_iff hω).mpr
      ⟨(le_add_right le_rfl).trans hn1, by rw [arrival_succ]; exact hn2.trans_le le_add_self⟩
  exact hmn (hNm.symm.trans hNn)

/-- Exact tail probability in Example 5.7 (`main.tex` lines 1703–1713): for $\alpha > 1$,
$\beta > 0$, and $t \ge 1$,
$\mathbb{P}(Z(t) > t^\beta) = U([0, t - 1]) \cdot t^{-\alpha}$, where
$U = (\mathrm{paretoRenewalLaw}\ \alpha).\mathrm{renewalMeasure}$. -/
theorem measureReal_paretoExampleProcess_gt_eq {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {t : ℝ≥0} (ht : 1 ≤ t) :
    (paretoRenewalMeasure α).real {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω} =
      (paretoRenewalLaw α).renewalMeasure.real (Iic (t - 1)) * (t : ℝ) ^ (-α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have := isProbabilityMeasure_paretoRenewalLaw hα0
  let E : ℕ → Set paretoRenewalSpace := fun n ↦
    {ω | arrival paretoInterarrival n ω + 1 ≤ t ∧ t < paretoInterarrival n ω}
  have hset : {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω} = ⋃ n : ℕ, E n := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, E]; exact paretoExampleProcess_gt_iff hβ ht ω
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le ((measurable_arrival measurable_paretoInterarrival n).add measurable_const)
      measurable_const).inter (measurableSet_lt measurable_const (measurable_paretoInterarrival n))
  have hE_eq : ∀ n, paretoRenewalMeasure α (E n) =
      (paretoRenewalLaw α).convolutionPower n (Iic (t - 1)) *
        ENNReal.ofReal ((t : ℝ) ^ (-α)) := fun n ↦ by
    have hsplit : E n =
        (arrival paretoInterarrival n ⁻¹' Iic (t - 1)) ∩ (paretoInterarrival n ⁻¹' Ioi t) := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi]
      exact and_congr_left fun _ ↦ ⟨le_tsub_of_add_le_right, fun h ↦ by
        have := add_le_add_left h 1; rwa [tsub_add_cancel_of_le ht] at this⟩
    rw [hsplit, (indepFun_arrival_paretoInterarrival hα0 n).measure_inter_preimage_eq_mul
      _ _ measurableSet_Iic measurableSet_Ioi]
    have hlaw_arr := hasLaw_arrival (iIndepFun_paretoInterarrival hα0)
      (identDistrib_paretoInterarrival hα0) n
    rw [← Measure.map_apply (measurable_arrival measurable_paretoInterarrival n) measurableSet_Iic,
      hlaw_arr.map_eq, map_paretoInterarrival hα0 0,
      ← Measure.map_apply (measurable_paretoInterarrival n) measurableSet_Ioi,
      map_paretoInterarrival hα0 n, paretoRenewalLaw_Ioi hα0 ht]
  have hmeas_enn : paretoRenewalMeasure α {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω} =
      (paretoRenewalLaw α).renewalMeasure (Iic (t - 1)) * ENNReal.ofReal ((t : ℝ) ^ (-α)) := by
    rw [hset, measure_iUnion (paretoExampleProcess_event_disjoint t) hE_meas]
    calc ∑' n, paretoRenewalMeasure α (E n)
        = ∑' n, (paretoRenewalLaw α).convolutionPower n (Iic (t - 1)) *
            ENNReal.ofReal ((t : ℝ) ^ (-α)) := tsum_congr hE_eq
      _ = (∑' n, (paretoRenewalLaw α).convolutionPower n (Iic (t - 1))) *
            ENNReal.ofReal ((t : ℝ) ^ (-α)) := ENNReal.tsum_mul_right
      _ = (paretoRenewalLaw α).renewalMeasure (Iic (t - 1)) *
            ENNReal.ofReal ((t : ℝ) ^ (-α)) := by rw [Measure.renewalMeasure_apply]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
  rw [measureReal_def, hmeas_enn, ENNReal.toReal_mul, measureReal_def,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht_pos.le _)]

private lemma integrable_paretoExampleProcess {α β : ℝ} (hα : 1 < α) (hβα : β < α) (t : ℝ≥0) :
    Integrable (paretoExampleProcess β t) (paretoRenewalMeasure α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have := isProbabilityMeasure_paretoRenewalLaw hα0
  have hP_prob : IsProbabilityMeasure (paretoRenewalMeasure α) := by
    rw [paretoRenewalMeasure_def]; infer_instance
  refine ⟨(measurable_paretoExampleProcess β t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (paretoExampleProcess_nonneg β t))]
  let F : ℕ → paretoRenewalSpace → ℝ≥0∞ := fun n ↦
    (arrival paretoInterarrival n ⁻¹' Iic t).indicator
      (fun ω ↦ ENNReal.ofReal ((paretoInterarrival n ω : ℝ) ^ β))
  have hpt : ∀ ω, ENNReal.ofReal (paretoExampleProcess β t ω) ≤ ∑' n, F n ω := fun ω ↦ by
    set n := renewalCountNat paretoInterarrival t ω
    have hle : ENNReal.ofReal (paretoExampleProcess β t ω) ≤ F n ω := by
      dsimp only [F]
      rw [indicator_of_mem (show arrival paretoInterarrival n ω ≤ t from
        arrival_renewalCountNat_le (tendsto_arrival_paretoInterarrival ω) t),
        paretoExampleProcess_apply]
      split_ifs
      · exact le_rfl
      · simp
    exact hle.trans (le_tsum (fun k ↦ F k ω) n)
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_tsum fun n ↦
    (((measurable_paretoInterarrival n).coe_nnreal_real.pow_const β).ennreal_ofReal.indicator
      ((measurable_arrival measurable_paretoInterarrival n) measurableSet_Iic)).aemeasurable]
  have hterm : ∀ n, ∫⁻ ω, F n ω ∂paretoRenewalMeasure α =
      (paretoRenewalLaw α).convolutionPower n (Iic t) *
        ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ β) ∂paretoRenewalLaw α := fun n ↦ by
    let g₁ : ℝ≥0 → ℝ≥0∞ := (Iic t).indicator (fun _ ↦ 1)
    let g₂ : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((x : ℝ) ^ β)
    have hg₁ : Measurable g₁ := measurable_const.indicator measurableSet_Iic
    have hg₂ : Measurable g₂ := (measurable_coe_nnreal_real.pow_const β).ennreal_ofReal
    have hlaw_arr := hasLaw_arrival (iIndepFun_paretoInterarrival hα0)
      (identDistrib_paretoInterarrival hα0) n
    have hprod_map : (paretoRenewalMeasure α).map
          (fun ω ↦ (arrival paretoInterarrival n ω, paretoInterarrival n ω)) =
        ((paretoRenewalLaw α).convolutionPower n).prod (paretoRenewalLaw α) := by
      rw [(indepFun_arrival_paretoInterarrival hα0 n).map_prod_eq_prod_map_map
          (measurable_arrival measurable_paretoInterarrival n).aemeasurable
          (measurable_paretoInterarrival n).aemeasurable,
        hlaw_arr.map_eq, map_paretoInterarrival hα0 0, map_paretoInterarrival hα0 n]
    have hrew : F n = fun ω ↦ (fun p : ℝ≥0 × ℝ≥0 ↦ g₁ p.1 * g₂ p.2)
        (arrival paretoInterarrival n ω, paretoInterarrival n ω) := by
      ext ω; by_cases h : arrival paretoInterarrival n ω ≤ t <;> simp [F, g₁, g₂, h]
    have hmap_int : ∫⁻ p : ℝ≥0 × ℝ≥0, g₁ p.1 * g₂ p.2 ∂(paretoRenewalMeasure α).map
          (fun ω ↦ (arrival paretoInterarrival n ω, paretoInterarrival n ω)) =
        ∫⁻ ω, (fun p : ℝ≥0 × ℝ≥0 ↦ g₁ p.1 * g₂ p.2)
          (arrival paretoInterarrival n ω, paretoInterarrival n ω) ∂paretoRenewalMeasure α :=
      lintegral_map ((hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd))
        ((measurable_arrival measurable_paretoInterarrival n).prodMk
          (measurable_paretoInterarrival n))
    rw [hrew, ← hmap_int, hprod_map, lintegral_prod_mul hg₁.aemeasurable hg₂.aemeasurable]
    congr 1; rw [lintegral_indicator measurableSet_Iic, lintegral_const, one_mul,
      Measure.restrict_apply_univ]
  rw [tsum_congr hterm, ENNReal.tsum_mul_right, ← Measure.renewalMeasure_apply]
  exact ENNReal.mul_lt_top
    (Measure.renewalMeasure_Iic_lt_top (paretoRenewalLaw α)
      (paretoRenewalLaw_singleton_zero_lt_one hα0) t)
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x : ℝ≥0 ↦
      Real.rpow_nonneg (NNReal.coe_nonneg x) β)).mp
      ((integrable_rpow_paretoRenewalLaw_iff hα0 β).mpr hβα).2)

private lemma exists_pos_renewalMeasure_pareto_gt {α : ℝ} (hα : 1 < α) :
    ∃ c > 0, ∀ t : ℝ≥0, 1 ≤ t →
      c * (t : ℝ) < (paretoRenewalLaw α).renewalMeasure.real (Iic (t - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have := isProbabilityMeasure_paretoRenewalLaw hα0
  have h0 : paretoRenewalLaw α {0} < 1 := paretoRenewalLaw_singleton_zero_lt_one hα0
  have hERT := Measure.tendsto_renewalFunction_div (paretoRenewalLaw α) h0
  set r : ℝ := (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂paretoRenewalLaw α)⁻¹.toReal
  have hr_pos : 0 < r := by
    have hint1 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (paretoRenewalLaw α) := by
      simpa [Real.rpow_one] using (integrable_rpow_paretoRenewalLaw_iff hα0 1).mpr hα
    have hfin : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂paretoRenewalLaw α < ∞ := by
      simpa [ENNReal.ofReal_coe_nnreal] using (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun x : ℝ≥0 ↦ NNReal.coe_nonneg x)).mp hint1.2
    have hpos : 0 < ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂paretoRenewalLaw α := zero_lt_one.trans_le <|
      (by simp : (1 : ℝ≥0∞) = ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂paretoRenewalLaw α).le.trans <|
        lintegral_mono_ae ((ae_one_le_paretoRenewalLaw α).mono fun x hx ↦ by exact_mod_cast hx)
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfin.ne) (ENNReal.inv_ne_top.mpr hpos.ne')
  have hsub : Tendsto (fun t : ℝ≥0 ↦ t - 1) atTop atTop := tendsto_atTop.mpr fun b ↦ by
    filter_upwards [eventually_ge_atTop (b + 1)] with t ht; exact le_tsub_of_add_le_right ht
  have h2 : Tendsto (fun t : ℝ≥0 ↦ ((t - 1 : ℝ≥0) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    have hcoe_top : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := tendsto_atTop.mpr fun b ↦ by
      filter_upwards [eventually_ge_atTop (Real.toNNReal b)] with t ht
      exact (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)
    have hinv : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) - 1 / (t : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcoe_top)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
    rw [NNReal.coe_sub ht, NNReal.coe_one, sub_div, div_self ht_pos.ne']
  have hprod : Tendsto (fun t : ℝ≥0 ↦
      ((paretoRenewalLaw α).renewalFunction (t - 1)).toReal / (t : ℝ)) atTop (𝓝 r) := by
    have hmul : Tendsto (fun t : ℝ≥0 ↦
        ((paretoRenewalLaw α).renewalFunction (t - 1)).toReal / ((t - 1 : ℝ≥0) : ℝ) *
          (((t - 1 : ℝ≥0) : ℝ) / (t : ℝ))) atTop (𝓝 r) := by simpa using (hERT.comp hsub).mul h2
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ≥0)] with t ht
    exact div_mul_div_cancel₀ (by exact_mod_cast (tsub_pos_of_lt ht).ne')
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hprod.eventually (Ioi_mem_nhds (half_lt_self hr_pos)))
  let T₀ : ℝ≥0 := max T 1
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast zero_lt_one.trans_le (le_max_right T 1)
  refine ⟨min (r / 2) (1 / (2 * (T₀ : ℝ))), lt_min (half_pos hr_pos) (by positivity), fun t ht ↦ ?_⟩
  have hU_eq : (paretoRenewalLaw α).renewalMeasure.real (Iic (t - 1)) =
      1 + ((paretoRenewalLaw α).renewalFunction (t - 1)).toReal := by
    rw [measureReal_def, Measure.renewalMeasure_Iic, ENNReal.toReal_add ENNReal.one_ne_top
      (Measure.renewalFunction_lt_top (paretoRenewalLaw α) h0 (t - 1)).ne, ENNReal.toReal_one]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
  rw [hU_eq]
  by_cases htT : T₀ ≤ t
  · have hm_gt := (lt_div_iff₀ ht_pos).mp (hT t ((le_max_left T 1).trans htT))
    have hc_le := mul_le_mul_of_nonneg_right (min_le_left (r / 2) (1 / (2 * (T₀ : ℝ)))) ht_pos.le
    linarith
  · have ht_le : (t : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (lt_of_not_ge htT).le
    have hc_le := mul_le_mul (min_le_right (r / 2) (1 / (2 * (T₀ : ℝ)))) ht_le ht_pos.le
      (by positivity)
    have hhalf : 1 / (2 * (T₀ : ℝ)) * (T₀ : ℝ) = 1 / 2 := by field_simp [hT₀_pos.ne']
    have hnn : 0 ≤ ((paretoRenewalLaw α).renewalFunction (t - 1)).toReal := ENNReal.toReal_nonneg
    linarith

/-- Expectation integrability and lower bound in Example 5.7 (`main.tex` lines 1714–1723):
for $\alpha > 1$ and $0 < \beta < \alpha$, `paretoExampleProcess β t` is integrable for every
$t \in \mathbb{R}_{\ge 0}$, and there exists $c > 0$ such that
$c \, t^{1 + \beta - \alpha} < \mathbb{E}[Z(t)]$ for all $t \ge 1$. -/
theorem exists_pos_integral_paretoExampleProcess_gt {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hβα : β < α) :
    (∀ t : ℝ≥0, Integrable (paretoExampleProcess β t) (paretoRenewalMeasure α)) ∧
      ∃ c > 0, ∀ t : ℝ≥0, 1 ≤ t →
        c * (t : ℝ) ^ (1 + β - α) <
          ∫ ω, paretoExampleProcess β t ω ∂paretoRenewalMeasure α := by
  have := isProbabilityMeasure_paretoRenewalLaw (zero_lt_one.trans hα)
  have hP_prob : IsProbabilityMeasure (paretoRenewalMeasure α) := by
    rw [paretoRenewalMeasure_def]; infer_instance
  refine ⟨integrable_paretoExampleProcess hα hβα, ?_⟩
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_renewalMeasure_pareto_gt hα
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
  have htail : c * (t : ℝ) ^ (1 - α) <
      (paretoRenewalMeasure α).real {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω} := by
    rw [measureReal_paretoExampleProcess_gt_eq hα hβ ht,
      show (t : ℝ) ^ (1 - α) = (t : ℝ) * (t : ℝ) ^ (-α) by
        rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_one], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (hc t ht) (Real.rpow_pos_of_pos ht_pos (-α))
  have hmarkov :
      (t : ℝ) ^ β * (paretoRenewalMeasure α).real {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω} ≤
        ∫ ω, paretoExampleProcess β t ω ∂paretoRenewalMeasure α := by
    have hint := integrable_paretoExampleProcess hα hβα t
    calc (t : ℝ) ^ β *
            (paretoRenewalMeasure α).real {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω}
        = ∫ _ω in {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω}, (t : ℝ) ^ β
            ∂paretoRenewalMeasure α := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | (t : ℝ) ^ β < paretoExampleProcess β t ω},
            paretoExampleProcess β t ω ∂paretoRenewalMeasure α :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
            (measurableSet_lt measurable_const (measurable_paretoExampleProcess β t))
            fun _ hω ↦ le_of_lt hω
      _ ≤ ∫ ω, paretoExampleProcess β t ω ∂paretoRenewalMeasure α :=
          setIntegral_le_integral hint (Eventually.of_forall (paretoExampleProcess_nonneg β t))
  rw [show c * (t : ℝ) ^ (1 + β - α) = (t : ℝ) ^ β * (c * (t : ℝ) ^ (1 - α)) by
    rw [show 1 + β - α = β + (1 - α) by ring, Real.rpow_add ht_pos]; ring]
  exact (mul_lt_mul_of_pos_left htail (Real.rpow_pos_of_pos ht_pos β)).trans_le hmarkov

/-- **Sharpness of the moment-exponent condition** (`arXiv:2305.13229`, Example 5.7,
`main.tex` lines 1727–1744). For every $p, q \ge 1$ and $r < 1$ with
$p(1 - 1/q) < 1 - r$ (in particular for $0 < r < 1$), there exists a probability space
$(\Omega, P)$, interarrivals $\xi$, and a càdlàg process $Z$ with regenerative increments over
$\xi$ satisfying $\mathbb{E}[\xi_0^p] < \infty$, $\mathbb{E}[M_0^q] < \infty$, integrability of
every $Z(t)$, and failure of $(\mathbb{E}[Z(t)] - a t) / t^r \to 0$ as $t \to \infty$. -/
theorem exists_counterexample_mean_rpow_sharpness {p q r : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr1 : r < 1)
    (hfail : p * (1 - 1 / q) < 1 - r) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : ℕ → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ),
      HasRegenerativeIncrements Z ξ P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ p) P ∧
      Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ q) P ∧
      (∀ t : ℝ≥0, Integrable (Z t) P) ∧
      ¬ Tendsto (fun t : ℝ≥0 ↦
          (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ) ^ r)
        atTop (𝓝 0) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let β : ℝ := p / q
  let α : ℝ := β + 1 - r
  have hβ_pos : 0 < β := div_pos (zero_lt_one.trans_le hp) hq_pos
  have hβα : β < α := by dsimp only [α]; linarith
  have hpα : p < α := by
    have hmul : p * (1 - 1 / q) = p - β := by dsimp only [β]; field_simp [hq_pos.ne']
    dsimp only [α]; linarith
  have hα : 1 < α := hp.trans_lt hpα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hreg := hasRegenerativeIncrements_paretoExampleProcess β hα
  have hdrift := regenDrift_paretoExampleProcess_eq_zero α β
  have ⟨hint_Z, c, hc_pos, hc⟩ := exists_pos_integral_paretoExampleProcess_gt hα hβ_pos hβα
  have hint_ξp :
      Integrable (fun ω ↦ (paretoInterarrival 0 ω : ℝ) ^ p) (paretoRenewalMeasure α) := by
    have hcomp := (integrable_map_measure (μ := paretoRenewalMeasure α)
      (f := paretoInterarrival 0) (g := fun x : ℝ≥0 ↦ (x : ℝ) ^ p)
      (measurable_coe_nnreal_real.pow_const p).aestronglyMeasurable
      (measurable_paretoInterarrival 0).aemeasurable).mp
    rw [map_paretoInterarrival hα0 0] at hcomp
    exact hcomp ((integrable_rpow_paretoRenewalLaw_iff hα0 p).mpr hpα)
  have hint_Mq : Integrable
      (fun ω ↦ (regenCycleSup (paretoExampleProcess β) paretoInterarrival 0 ω) ^ q)
      (paretoRenewalMeasure α) := by
    refine hint_ξp.mono' ((hreg.measurable_regenCycleSup 0).pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hM_nn := hreg.regenCycleSup_nonneg 0 ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hM_nn q)]
    calc (regenCycleSup (paretoExampleProcess β) paretoInterarrival 0 ω) ^ q
        ≤ ((paretoInterarrival 0 ω : ℝ) ^ β) ^ q :=
          Real.rpow_le_rpow hM_nn (regenCycleSup_paretoExampleProcess_le β 0 ω) hq_pos.le
      _ = (paretoInterarrival 0 ω : ℝ) ^ p := by
          rw [← Real.rpow_mul (NNReal.coe_nonneg _)]
          congr 1; dsimp only [β]; exact div_mul_cancel₀ p hq_pos.ne'
  have hnot_tendsto : ¬ Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, paretoExampleProcess β t ω ∂paretoRenewalMeasure α -
        regenDrift (paretoExampleProcess β) paretoInterarrival (paretoRenewalMeasure α) * (t : ℝ)) /
        (t : ℝ) ^ r) atTop (𝓝 0) := by
    intro hlim
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hc_pos))
    let t₀ : ℝ≥0 := max T 1
    have ht₀_1 : (1 : ℝ≥0) ≤ t₀ := le_max_right T 1
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast zero_lt_one.trans_le ht₀_1
    have hlt : (∫ ω, paretoExampleProcess β t₀ ω ∂paretoRenewalMeasure α) / (t₀ : ℝ) ^ r < c := by
      simpa [hdrift] using hT t₀ (le_max_left T 1)
    have hgt : c * (t₀ : ℝ) ^ r < ∫ ω, paretoExampleProcess β t₀ ω ∂paretoRenewalMeasure α := by
      simpa [show 1 + β - α = r by dsimp only [α]; ring] using hc t₀ ht₀_1
    exact ((lt_div_iff₀ (Real.rpow_pos_of_pos ht₀_pos r)).mpr hgt).not_gt hlt
  exact ⟨paretoRenewalSpace, inferInstance, paretoRenewalMeasure α, paretoInterarrival,
    paretoExampleProcess β, hreg, hint_ξp, hint_Mq, hint_Z, hnot_tendsto⟩

end TailAndSharpness

end Papers.arxiv_2305_13229
