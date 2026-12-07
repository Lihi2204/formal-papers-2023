module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Asymptotic Characterizations and Preliminary Probability Bounds

This module establishes the quantile characterizations of stochastic orders together with the
binomial, set-Bernoulli, and Markov probability bounds used throughout the growth-dynamics analysis:

1. **Test-sequence characterizations and witnesses**:
   quantile equivalences for `StochLe`, `StochGe`, `PowerUpper`, `PowerLowerRaw`, and
   `PowerLower`, together with the $\alpha < 0$ erratum counterexample
   `powerLower_neg_counterexample` and nontrivial witnesses on
   `setBer((Set.univ : Set (ℤ × ℤ)), p)`.
2. **Binomial and set-Bernoulli tail bounds**:
   exponential lower-tail bound at half the mean with rate $1 / 7$, and linear lower bound
   $n p / 2$ for nonvanishing when $n p \le 1$.
3. **Markov convergence criteria**:
   `lintegral` and Bochner integral criteria for convergence in probability and `PowerUpper`.

## Main declarations

- `Papers.arxiv_2305_04378.stochLe_iff_withHighProb_le`,
  `Papers.arxiv_2305_04378.stochGe_iff_tendsto_prob_le`,
  `Papers.arxiv_2305_04378.powerUpper_iff_withHighProb_le`,
  `Papers.arxiv_2305_04378.powerLowerRaw_iff_tendsto_prob_le`,
  `Papers.arxiv_2305_04378.powerLower_iff_tendsto_prob_le`,
  `Papers.arxiv_2305_04378.powerLower_neg_counterexample`,
  `Papers.arxiv_2305_04378.exists_nontrivial_asymptotics_witnesses`.
- `Papers.arxiv_2305_04378.binomial_real_le_half_mean_le_exp_div_seven`,
  `Papers.arxiv_2305_04378.setBernoulli_real_ncard_inter_le_half_le_exp_div_seven`,
  `Papers.arxiv_2305_04378.binomial_real_pos_ge_half_mean`,
  `Papers.arxiv_2305_04378.setBernoulli_real_nonempty_inter_ge_half_mean`.
- `Papers.arxiv_2305_04378.tendsto_prob_ge_zero_of_lintegral_isLittleO`,
  `Papers.arxiv_2305_04378.tendsto_prob_ge_zero_of_lintegral_le`,
  `Papers.arxiv_2305_04378.powerUpper_of_lintegral_le`,
  `Papers.arxiv_2305_04378.powerUpper_of_powerUpper_lintegral`,
  `Papers.arxiv_2305_04378.tendsto_prob_div_zero_of_integral_isLittleO`,
  `Papers.arxiv_2305_04378.powerUpper_of_integral_mul_rpow_tendsto_zero`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- Lemma 2.1 (`\label{lemma-prelim-1}`, lines 601–610): test-sequence characterizations.
- Lemma 2.4 (`\label{lemma-binom}`, lines 651–654): binomial and set-Bernoulli bounds.
- Lemma 2.5 (`\label{lemma-markov}`, lines 659–663): Markov convergence criteria.

## Formalization Notes

1. `lng2.tex` (`arXiv:2305.04378v2`), Lemma 2.1
   (`\label{lemma-prelim-1}`, lines 596 and 607–610): line 596 artificially declares
   $X \ge_{\mathrm{p}} \alpha$ whenever $\alpha < 0$, which falsifies "$X \ge_{\mathrm{p}} \alpha
   \iff \mathbb{P}(X \le t) \to 0$ for all $t \lesssim p^{-\alpha}$" when $\alpha < 0$
   (`powerLower_neg_counterexample`). Repaired unconditionally for `PowerLowerRaw`
   (`powerLowerRaw_iff_tendsto_prob_le`) and for `PowerLower` when $0 \le \alpha$
   (`powerLower_iff_tendsto_prob_le`).
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal NNReal unitInterval

/-! ### 1. Test-sequence characterizations and errata counterexample -/

section Characterizations

variable {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]

private noncomputable def buildStrictAntiUnitSeq {P : ℕ → unitInterval → Prop}
    (hP : ∀ m : ℕ, ∃ᶠ p in smallProbFilter, P m p) :
    ∀ m : ℕ, {p : unitInterval // P m p ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 / ((m : ℝ) + 1)}
  | 0 =>
    let hex0 := ((hP 0).and_eventually
      (eventually_pos_smallProbFilter.and eventually_lt_one_smallProbFilter)).exists
    ⟨Classical.choose hex0, by
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex0
      exact ⟨h1, h2, by simpa using h3⟩⟩
  | m + 1 =>
    let prev := buildStrictAntiUnitSeq hP m
    let hδ : 0 < min (1 / (((m + 1 : ℕ) : ℝ) + 1)) (prev.1 : ℝ) :=
      lt_min (by positivity) prev.2.2.1
    let hex := ((hP (m + 1)).and_eventually
      (eventually_pos_smallProbFilter.and (eventually_lt_smallProbFilter hδ))).exists
    ⟨Classical.choose hex, by
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
      exact ⟨h1, h2, lt_of_lt_of_le h3 (min_le_left _ _)⟩⟩

private lemma exists_strictAnti_seq_smallProbFilter {P : ℕ → unitInterval → Prop}
    (hP : ∀ m : ℕ, ∃ᶠ p in smallProbFilter, P m p) :
    ∃ pSeq : ℕ → unitInterval,
      Tendsto pSeq atTop smallProbFilter ∧ StrictAnti pSeq ∧
        (∀ m, 0 < (pSeq m : ℝ)) ∧ ∀ m, P m (pSeq m) := by
  let seq := buildStrictAntiUnitSeq hP
  refine ⟨fun m ↦ (seq m).1, ?_, strictAnti_nat_of_succ_lt fun m ↦ ?_,
    fun m ↦ (seq m).2.2.1, fun m ↦ (seq m).2.1⟩
  · rw [smallProbFilter_def, tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ (seq m).2.2.1⟩
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) := by
      have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun m ↦ (seq m).2.2.1.le)
      (Eventually.of_forall fun m ↦ (seq m).2.2.2.le)
  · change ((buildStrictAntiUnitSeq hP (m + 1)).1 : ℝ) < ((buildStrictAntiUnitSeq hP m).1 : ℝ)
    let prev := buildStrictAntiUnitSeq hP m
    let hδ : 0 < min (1 / (((m + 1 : ℕ) : ℝ) + 1)) (prev.1 : ℝ) :=
      lt_min (by positivity) prev.2.2.1
    let hex := ((hP (m + 1)).and_eventually
      (eventually_pos_smallProbFilter.and (eventually_lt_smallProbFilter hδ))).exists
    exact lt_of_lt_of_le (Classical.choose_spec hex).2.2 (min_le_right _ _)

private lemma eventually_ne_of_pos_seq {pSeq : ℕ → unitInterval}
    (hp_pos : ∀ m, 0 < (pSeq m : ℝ)) (M : ℕ) :
    ∀ᶠ p in smallProbFilter, ∀ k ∈ Finset.range M, p ≠ pSeq k := by
  rw [Filter.eventually_all_finset]
  intro k _
  refine (eventually_lt_smallProbFilter (hp_pos k)).mono fun p hp hpeq ↦ ?_
  exact lt_irrefl _ (hpeq ▸ hp)

/-- For an eventually positive deterministic scale $a_p$, $X \lesssim a$ holds if and only if
$\mathbb{P}(X_p \le t_p) \to 1$ for every eventually positive sequence $t$ with $a = o(t)$. -/
theorem stochLe_iff_withHighProb_le {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ} (hX : ∀ p, Measurable (X p))
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p) :
    StochLe μ X a ↔
      ∀ t : unitInterval → ℝ, (∀ᶠ p in smallProbFilter, 0 < t p) →
        a =o[smallProbFilter] t →
        WithHighProb μ (fun p ↦ {ω | ennrealLeReal (X p ω) (t p)}) := by
  refine ⟨fun hle t ht ho ↦ ?_, fun hwhp ↦ ?_⟩
  · rw [withHighProb_iff_tendsto_compl_zero
      (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal (hX p) (t p)), Metric.tendsto_nhds]
    intro ε hε
    rw [stochLe_def] at hle
    obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp (hle.eventually (gt_mem_nhds hε))
    let c : ℝ := max c₀ 1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right c₀ 1)
    have hlt := Filter.eventually_lt_of_limsup_lt (hc₀ c (le_max_left c₀ 1))
      (isBoundedUnder_le_measureReal_smallProbFilter μ _)
    filter_upwards [ha, ht, ho.bound (inv_pos.mpr hc_pos), hlt] with p hpa hpt hbound hp_lt
    rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
    have hcat : c * a p ≤ t p := by
      rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le] at hbound
      exact (le_inv_mul_iff₀ hc_pos).mp hbound
    have hsub : {ω | ennrealLeReal (X p ω) (t p)}ᶜ ⊆
        {ω | ennrealGeReal (X p ω) (c * a p)} := fun _ hω ↦
      (ennrealGeReal_of_not_ennrealLeReal hω).mono le_rfl hcat
    exact (ENNReal.toReal_mono (measure_ne_top (μ p) _) (measure_mono hsub)).trans_lt hp_lt
  · by_contra hnot
    classical
    rw [stochLe_def, Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq_c⟩ := hnot
    have hfreq_m : ∀ m : ℕ, ∃ᶠ p in smallProbFilter,
        0 < a p ∧ ε / 2 < (μ p).real {ω | ennrealGeReal (X p ω) (((m : ℝ) + 1) * a p)} :=
      fun m ↦ by
        obtain ⟨c, hcdist, hcm⟩ :=
          (hfreq_c.and_eventually (Filter.eventually_ge_atTop ((m : ℝ) + 1))).exists
        rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)]
          at hcdist
        have hmono : Filter.limsup
            (fun p ↦ (μ p).real {ω | ennrealGeReal (X p ω) (c * a p)}) smallProbFilter ≤
          Filter.limsup
            (fun p ↦ (μ p).real {ω | ennrealGeReal (X p ω) (((m : ℝ) + 1) * a p)})
            smallProbFilter :=
          limsup_measureReal_mono_smallProbFilter (ha.mono fun p hpa _ hω ↦
            hω.mono le_rfl (mul_le_mul_of_nonneg_right hcm hpa.le))
        have hfp := Filter.frequently_lt_of_lt_limsup
          (isCoboundedUnder_le_measureReal_smallProbFilter μ _)
          ((half_lt_self hε).trans_le (hcdist.trans hmono))
        exact (hfp.and_eventually ha).mono fun _ h ↦ ⟨h.2, h.1⟩
    obtain ⟨pSeq, hp_tend, hp_anti, hp_pos, hp_spec⟩ :=
      exists_strictAnti_seq_smallProbFilter hfreq_m
    let t : unitInterval → ℝ := fun p ↦
      if h : ∃ m : ℕ, p = pSeq m then (((Classical.choose h : ℕ) : ℝ) + 1 / 2) * a p
      else a p / (p : ℝ)
    have ht_pos : ∀ᶠ p in smallProbFilter, 0 < t p := by
      filter_upwards [ha, eventually_pos_smallProbFilter] with p hpa hp0
      dsimp only [t]; split_ifs with hex
      · exact mul_pos (by positivity) hpa
      · exact div_pos hpa hp0
    have ho : a =o[smallProbFilter] t := by
      refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      filter_upwards [ha, eventually_pos_smallProbFilter, eventually_lt_smallProbFilter hδ,
        eventually_ne_of_pos_seq hp_pos M] with p hpa hp0 hpδ hne
      rw [Real.norm_of_nonneg hpa.le]; dsimp only [t]; split_ifs with hex
      · let m := Classical.choose hex
        have hMm : M ≤ m := by
          by_contra hltM
          exact hne m (Finset.mem_range.mpr (Nat.lt_of_not_le hltM)) (Classical.choose_spec hex)
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((m : ℝ) + 1 / 2) * a p), ← mul_assoc]
        have h1 : 1 ≤ δ * ((m : ℝ) + 1 / 2) := by
          have hM_le : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hMm
          rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp (by linarith : 1 / δ < (m : ℝ) + 1 / 2)).le
        simpa using mul_le_mul_of_nonneg_right h1 hpa.le
      · rw [Real.norm_of_nonneg (div_pos hpa hp0).le, mul_div_left_comm]
        simpa using mul_le_mul_of_nonneg_left ((one_le_div hp0).mpr hpδ.le) hpa.le
    have hcompl := ((withHighProb_iff_tendsto_compl_zero
      (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal (hX p) (t p))).mp
      (hwhp t ht_pos ho)).comp hp_tend
    have hge_half : ∀ m : ℕ,
        ε / 2 < (μ (pSeq m)).real {ω | ennrealLeReal (X (pSeq m) ω) (t (pSeq m))}ᶜ := fun m ↦ by
      have hex_m : ∃ k : ℕ, pSeq m = pSeq k := ⟨m, rfl⟩
      have hchoose : Classical.choose hex_m = m :=
        hp_anti.injective (Classical.choose_spec hex_m).symm
      have htm : t (pSeq m) = ((m : ℝ) + 1 / 2) * a (pSeq m) := by
        simp only [t, hex_m, ↓reduceDIte, hchoose]
      have hlt_a : t (pSeq m) < ((m : ℝ) + 1) * a (pSeq m) :=
        htm ▸ mul_lt_mul_of_pos_right (by linarith) (hp_spec m).1
      have hsub : {ω | ennrealGeReal (X (pSeq m) ω) (((m : ℝ) + 1) * a (pSeq m))} ⊆
          {ω | ennrealLeReal (X (pSeq m) ω) (t (pSeq m))}ᶜ := fun _ hω ↦
        not_ennrealLeReal_of_ennrealGeReal_of_lt hlt_a hω
      exact (hp_spec m).2.trans_le
        (ENNReal.toReal_mono (measure_ne_top (μ (pSeq m)) _) (measure_mono hsub))
    have hle0 : ε / 2 ≤ 0 :=
      ge_of_tendsto hcompl (Eventually.of_forall fun m ↦ (hge_half m).le)
    linarith

/-- For an eventually positive deterministic scale $a_p$, $X \gtrsim a$ holds if and only if
$\mathbb{P}(X_p \le t_p) \to 0$ for every eventually nonnegative sequence $t$ with $t = o(a)$. -/
theorem stochGe_iff_tendsto_prob_le {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ} (ha : ∀ᶠ p in smallProbFilter, 0 < a p) :
    StochGe μ X a ↔
      ∀ t : unitInterval → ℝ, (∀ᶠ p in smallProbFilter, 0 ≤ t p) →
        t =o[smallProbFilter] a →
        Tendsto (fun p ↦ (μ p).real {ω | ennrealLeReal (X p ω) (t p)})
          smallProbFilter (nhds 0) := by
  refine ⟨fun hge t ht ho ↦ ?_, fun htend ↦ ?_⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    rw [stochGe_def] at hge
    have hev := hge.eventually (gt_mem_nhds hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hc_pos]; exact half_lt_self hδ
    have hlt := Filter.eventually_lt_of_limsup_lt (hball hc_dist hc_pos)
      (isBoundedUnder_le_measureReal_smallProbFilter μ _)
    filter_upwards [ha, ht, ho.bound hc_pos, hlt] with p hpa hpt hbound hp_lt
    rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
    have htca : t p ≤ c * a p := by
      rwa [Real.norm_of_nonneg hpt, Real.norm_of_nonneg hpa.le] at hbound
    have hsub : {ω | ennrealLeReal (X p ω) (t p)} ⊆
        {ω | ennrealLeReal (X p ω) (c * a p)} := fun _ hω ↦ hω.mono le_rfl htca
    exact (ENNReal.toReal_mono (measure_ne_top (μ p) _) (measure_mono hsub)).trans_lt hp_lt
  · by_contra hnot
    classical
    rw [stochGe_def, Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq_c⟩ := hnot
    have hfreq_m : ∀ m : ℕ, ∃ᶠ p in smallProbFilter, 0 < a p ∧
        ε / 2 < (μ p).real {ω | ennrealLeReal (X p ω) ((1 / ((m : ℝ) + 1)) * a p)} :=
      fun m ↦ by
        have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have hIoo : Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          mem_nhdsWithin.mpr ⟨Set.Iio (1 / ((m : ℝ) + 1)), isOpen_Iio, hm_pos,
            fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
        obtain ⟨c, hcdist, hc_mem⟩ := (hfreq_c.and_eventually hIoo).exists
        rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)]
          at hcdist
        have hmono : Filter.limsup
            (fun p ↦ (μ p).real {ω | ennrealLeReal (X p ω) (c * a p)}) smallProbFilter ≤
          Filter.limsup
            (fun p ↦ (μ p).real {ω | ennrealLeReal (X p ω) ((1 / ((m : ℝ) + 1)) * a p)})
            smallProbFilter :=
          limsup_measureReal_mono_smallProbFilter (ha.mono fun p hpa _ hω ↦
            hω.mono le_rfl (mul_le_mul_of_nonneg_right hc_mem.2.le hpa.le))
        have hfp := Filter.frequently_lt_of_lt_limsup
          (isCoboundedUnder_le_measureReal_smallProbFilter μ _)
          ((half_lt_self hε).trans_le (hcdist.trans hmono))
        exact (hfp.and_eventually ha).mono fun _ h ↦ ⟨h.2, h.1⟩
    obtain ⟨pSeq, hp_tend, hp_anti, hp_pos, hp_spec⟩ :=
      exists_strictAnti_seq_smallProbFilter hfreq_m
    let t : unitInterval → ℝ := fun p ↦
      if h : ∃ m : ℕ, p = pSeq m then (1 / (((Classical.choose h : ℕ) : ℝ) + 1)) * a p else 0
    have ht_nn : ∀ᶠ p in smallProbFilter, 0 ≤ t p := by
      filter_upwards [ha] with p hpa
      dsimp only [t]; split_ifs; · exact mul_nonneg (by positivity) hpa.le
      · exact le_rfl
    have ho : t =o[smallProbFilter] a := by
      refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      filter_upwards [ha, eventually_ne_of_pos_seq hp_pos M] with p hpa hne
      rw [Real.norm_of_nonneg hpa.le]; dsimp only [t]; split_ifs with hex
      · let m := Classical.choose hex
        have hMm : M ≤ m := by
          by_contra hltM
          exact hne m (Finset.mem_range.mpr (Nat.lt_of_not_le hltM)) (Classical.choose_spec hex)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hpa.le)]
        have hle_δ : 1 / ((m : ℝ) + 1) ≤ δ := by
          have hM_le : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hMm
          exact (div_le_iff₀ (by positivity)).mpr
            (((div_lt_iff₀ hδ).mp (by linarith : 1 / δ < (m : ℝ) + 1)).le.trans
              (by rw [mul_comm]))
        exact mul_le_mul_of_nonneg_right hle_δ hpa.le
      · rw [norm_zero]; positivity
    have hseq0 := (htend t ht_nn ho).comp hp_tend
    have hge_half : ∀ m : ℕ,
        ε / 2 < (μ (pSeq m)).real {ω | ennrealLeReal (X (pSeq m) ω) (t (pSeq m))} := fun m ↦ by
      have hex_m : ∃ k : ℕ, pSeq m = pSeq k := ⟨m, rfl⟩
      have hchoose : Classical.choose hex_m = m :=
        hp_anti.injective (Classical.choose_spec hex_m).symm
      have htm : t (pSeq m) = (1 / ((m : ℝ) + 1)) * a (pSeq m) := by
        simp only [t, hex_m, ↓reduceDIte, hchoose]
      exact htm ▸ (hp_spec m).2
    have hle0 : ε / 2 ≤ 0 :=
      ge_of_tendsto hseq0 (Eventually.of_forall fun m ↦ (hge_half m).le)
    linarith

/-- For every $\alpha \in \mathbb{R}$ and measurable $X_p$, $X \le_{\mathrm{p}} \alpha$ holds if
and only if $\mathbb{P}(X_p \le t_p) \to 1$ for every eventually nonnegative sequence $t$ with
$\mathrm{ofReal}(t_p) \gtrsim p^{-\alpha}$. -/
theorem powerUpper_iff_withHighProb_le {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} (hX : ∀ p, Measurable (X p)) (α : ℝ) :
    PowerUpper μ X α ↔ ∀ t : unitInterval → ℝ, (∀ᶠ p in smallProbFilter, 0 ≤ t p) →
      StochGe μ (fun p _ ↦ ENNReal.ofReal (t p)) (fun p ↦ (p : ℝ) ^ (-α)) →
      WithHighProb μ (fun p ↦ {ω | ennrealLeReal (X p ω) (t p)}) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-α) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp (-α)
  refine ⟨fun hup t ht hge ↦ ?_, fun hwhp ↦ (powerUpper_def _ _ _).mpr fun ε hε ↦ ?_⟩
  · obtain ⟨c, hc, hct⟩ := (stochGe_const_iff ht ha_pos).mp hge
    rw [withHighProb_iff_tendsto_compl_zero
      (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal (hX p) (t p))]
    rw [powerUpper_def] at hup
    refine tendsto_measureReal_zero_of_eventually_subset (hup (c / 2) (half_pos hc)) ?_
    filter_upwards [ht, ha_pos, hct] with p hpt hp_rpow hp_le ω hω
    have hlt := (mul_le_mul_of_nonneg_right (half_lt_self hc).le hp_rpow.le).trans hp_le
    exact ((not_ennrealLeReal_iff (X p ω) (t p)).mp hω).elim
      (fun ht_neg ↦ absurd hpt (not_le_of_gt ht_neg))
      (fun hgt ↦ (ENNReal.ofReal_le_ofReal hlt).trans hgt.le)
  · let t : unitInterval → ℝ := fun p ↦ (ε / 2) * (p : ℝ) ^ (-α)
    have ht_nn := ha_pos.mono fun _ hp ↦ mul_nonneg (half_pos hε).le hp.le
    have hge := (stochGe_const_iff (μ := μ) ht_nn ha_pos).mpr
      ⟨ε / 2, half_pos hε, Eventually.of_forall fun _ ↦ le_rfl⟩
    have hcompl := (withHighProb_iff_tendsto_compl_zero
      (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal (hX p) (t p))).mp
      (hwhp t ht_nn hge)
    refine tendsto_measureReal_zero_of_eventually_subset hcompl (ha_pos.mono fun p hp_rpow _ hω ↦
      not_ennrealLeReal_of_ennrealGeReal_of_lt
        (mul_lt_mul_of_pos_right (half_lt_self hε) hp_rpow)
        ((ennrealGeReal_def _ _).mpr (Or.inr hω)))

/-- For every $\alpha \in \mathbb{R}$, `PowerLowerRaw μ X α` holds if and only if
$\mathbb{P}(X_p \le t_p) \to 0$ for every eventually nonnegative sequence $t$ with
$\mathrm{ofReal}(t_p) \lesssim p^{-\alpha}$. -/
theorem powerLowerRaw_iff_tendsto_prob_le {μ : ∀ p, Measure (Ω p)}
    [∀ p, IsProbabilityMeasure (μ p)] {X : ∀ p, Ω p → ℝ≥0∞} (α : ℝ) :
    PowerLowerRaw μ X α ↔ ∀ t : unitInterval → ℝ, (∀ᶠ p in smallProbFilter, 0 ≤ t p) →
      StochLe μ (fun p _ ↦ ENNReal.ofReal (t p)) (fun p ↦ (p : ℝ) ^ (-α)) →
      Tendsto (fun p ↦ (μ p).real {ω | ennrealLeReal (X p ω) (t p)})
        smallProbFilter (nhds 0) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-α) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp (-α)
  refine ⟨fun hlow t ht hle ↦ ?_, fun htend ↦ (powerLowerRaw_def _ _ _).mpr fun M hM ↦ ?_⟩
  · obtain ⟨C, hC, htC⟩ := (stochLe_const_iff ht ha_pos).mp hle
    rw [powerLowerRaw_def] at hlow
    refine tendsto_measureReal_zero_of_eventually_subset (hlow C hC) ?_
    filter_upwards [htC] with p hp_le _ hω
    exact ((ennrealLeReal_def _ _).mp hω).2.trans (ENNReal.ofReal_le_ofReal hp_le)
  · let t : unitInterval → ℝ := fun p ↦ M * (p : ℝ) ^ (-α)
    have ht_nn := ha_pos.mono fun _ hp ↦ mul_nonneg hM.le hp.le
    have hle := (stochLe_const_iff (μ := μ) ht_nn ha_pos).mpr
      ⟨M, hM, Eventually.of_forall fun _ ↦ le_rfl⟩
    refine tendsto_measureReal_zero_of_eventually_subset (htend t ht_nn hle) ?_
    filter_upwards [ht_nn] with p hpt _ hω
    exact (ennrealLeReal_def _ _).mpr ⟨hpt, hω⟩

/-- For $\alpha \ge 0$, $X \ge_{\mathrm{p}} \alpha$ holds if and only if
$\mathbb{P}(X_p \le t_p) \to 0$ for every eventually nonnegative sequence $t$ with
$\mathrm{ofReal}(t_p) \lesssim p^{-\alpha}$. -/
theorem powerLower_iff_tendsto_prob_le {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {α : ℝ} (hα : 0 ≤ α) :
    PowerLower μ X α ↔ ∀ t : unitInterval → ℝ, (∀ᶠ p in smallProbFilter, 0 ≤ t p) →
      StochLe μ (fun p _ ↦ ENNReal.ofReal (t p)) (fun p ↦ (p : ℝ) ^ (-α)) →
      Tendsto (fun p ↦ (μ p).real {ω | ennrealLeReal (X p ω) (t p)})
        smallProbFilter (nhds 0) := by
  rw [powerLower_iff_raw_of_nonneg hα, powerLowerRaw_iff_tendsto_prob_le]

/-- **Errata counterexample ($\alpha < 0$ in `PowerLower`)**: on the nontrivial $\mathbb{Z}^2$
set-Bernoulli space `setBer((Set.univ : Set (ℤ × ℤ)), p)`, $\alpha = -1$, $X \equiv 0$, and
$t(p) = p$ satisfy $X \ge_{\mathrm{p}} -1$ and $\mathrm{ofReal}(t_p) \lesssim p^{-(-1)}$, yet
$\mathbb{P}(X_p \le t_p) = 1 \not\to 0$. -/
theorem powerLower_neg_counterexample :
    Nontrivial (Set (ℤ × ℤ)) ∧
      PowerLower (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)) (fun _ _ ↦ 0) (-1) ∧
      (∀ᶠ p : unitInterval in smallProbFilter, 0 ≤ (p : ℝ)) ∧
      StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p _ ↦ ENNReal.ofReal (p : ℝ)) (fun p ↦ (p : ℝ) ^ (-(-1 : ℝ))) ∧
      ¬ Tendsto (fun p : unitInterval ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (Set.ofPred fun _ : Set (ℤ × ℤ) ↦ ennrealLeReal 0 (p : ℝ)))
          smallProbFilter (nhds 0) := by
  have hnt : Nontrivial (Set (ℤ × ℤ)) := ⟨⟨∅, Set.univ, Set.empty_ne_univ⟩⟩
  have hp_nn : ∀ᶠ p : unitInterval in smallProbFilter, 0 ≤ (p : ℝ) :=
    Eventually.of_forall fun p ↦ unitInterval.nonneg p
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-(-1 : ℝ)) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  have hle : StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p _ ↦ ENNReal.ofReal (p : ℝ)) (fun p ↦ (p : ℝ) ^ (-(-1 : ℝ))) := by
    refine (stochLe_const_iff hp_nn ha_pos).mpr ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_pos_smallProbFilter] with p _; simp
  refine ⟨hnt, powerLower_of_neg (by norm_num), hp_nn, hle, fun htend ↦ ?_⟩
  have hconst : (fun p : unitInterval ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      (Set.ofPred fun _ : Set (ℤ × ℤ) ↦ ennrealLeReal 0 (p : ℝ))) = fun _ ↦ (1 : ℝ) := by
    ext p
    have huniv : (Set.ofPred fun _ : Set (ℤ × ℤ) ↦ ennrealLeReal 0 (p : ℝ)) = Set.univ := by
      ext _; simp [unitInterval.nonneg p]
    rw [huniv, probReal_univ]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hconst ▸ htend))

/-- Positive and negative witnesses on the nontrivial carrier `Set (ℤ × ℤ)` with
`setBer((Set.univ : Set (ℤ × ℤ)), p)` for `WithHighProb`, `StochLe`, `StochGe`, `StochAsymp`,
`PowerUpper`, `PowerLowerRaw`, and `PowerLower`. -/
theorem exists_nontrivial_asymptotics_witnesses :
    let μ := fun p : unitInterval ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)
    Nontrivial (Set (ℤ × ℤ)) ∧
      (∃ E, WithHighProb μ E) ∧ (∃ E, ¬ WithHighProb μ E) ∧
      (∃ X a, StochAsymp μ X a) ∧ (∃ X a, ¬ StochLe μ X a) ∧
      (∃ X a, ¬ StochGe μ X a) ∧ (∃ X a, ¬ StochAsymp μ X a) ∧
      (∃ X α, PowerUpper μ X α) ∧ (∃ X α, ¬ PowerUpper μ X α) ∧
      (∃ X α, PowerLowerRaw μ X α ∧ PowerLower μ X α) ∧
      (∃ X α, ¬ PowerLowerRaw μ X α ∧ ¬ PowerLower μ X α) := by
  intro μ
  have hnt : Nontrivial (Set (ℤ × ℤ)) := ⟨⟨∅, Set.univ, Set.empty_ne_univ⟩⟩
  let X₁ : ∀ p : unitInterval, Set (ℤ × ℤ) → ℝ≥0∞ :=
    fun p _ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(1 : ℝ)))
  have h1pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-(1 : ℝ)) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  have hasymp : StochAsymp μ X₁ (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) :=
    (stochAsymp_const_iff (h1pos.mono fun _ h ↦ h.le) h1pos).mpr
      ⟨⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ by simp⟩,
       ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ by simp⟩⟩
  have hnle : ¬ StochLe μ X₁ (fun _ ↦ 1) := by
    rw [stochLe_const_iff (h1pos.mono fun _ h ↦ h.le) (Eventually.of_forall fun _ ↦ zero_lt_one)]
    rintro ⟨C, _, hC⟩
    obtain ⟨p, hp1, hp2⟩ := (hC.and ((tendsto_rpow_neg_atTop_smallProbFilter
      zero_lt_one).eventually_gt_atTop (C * 1))).exists
    exact not_lt_of_ge hp1 hp2
  have hnge : ¬ StochGe μ (fun _ _ ↦ ENNReal.ofReal 0) (fun _ ↦ 1) := by
    rw [stochGe_const_iff (Eventually.of_forall fun _ ↦ le_rfl)
      (Eventually.of_forall fun _ ↦ zero_lt_one)]
    rintro ⟨c, hc, hc0⟩; obtain ⟨_, hp⟩ := hc0.exists; linarith
  have hup_pos : PowerUpper μ (fun _ _ ↦ ((0 : ℕ) : ℝ≥0∞)) 0 :=
    (powerUpper_natCast_iff_of_nonpos le_rfl).mpr (by simp)
  have hup_neg : ¬ PowerUpper μ X₁ 0 := fun h ↦ hnle (by simpa using h.stochLe)
  have hlow_pos : PowerLowerRaw μ (fun _ _ ↦ ⊤) 0 :=
    (powerLowerRaw_def _ _ _).mpr fun M _ ↦ by
      have h0 : (fun p : unitInterval ↦ (μ p).real
          (Set.ofPred fun _ : Set (ℤ × ℤ) ↦
            (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (M * (p : ℝ) ^ (-(0 : ℝ))))) =
          0 := by ext p; simp
      exact h0 ▸ tendsto_const_nhds
  have hlow_neg : ¬ PowerLowerRaw μ (fun _ _ ↦ 0) 0 := fun h ↦ by
    rw [powerLowerRaw_def] at h
    have ht := h 1 zero_lt_one
    have h1 : (fun p : unitInterval ↦ (μ p).real
        (Set.ofPred fun _ : Set (ℤ × ℤ) ↦
          (0 : ℝ≥0∞) ≤ ENNReal.ofReal (1 * (p : ℝ) ^ (-(0 : ℝ))))) =
        fun _ ↦ (1 : ℝ) := by ext p; simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h1 ▸ ht))
  refine ⟨hnt, ⟨fun _ ↦ Set.univ, by simp [withHighProb_def]⟩, ⟨fun _ ↦ ∅, fun h ↦ ?_⟩,
    ⟨X₁, _, hasymp⟩, ⟨X₁, _, hnle⟩, ⟨_, _, hnge⟩,
    ⟨X₁, _, fun h ↦ hnle ((stochAsymp_def _ _ _).mp h).1⟩,
    ⟨_, 0, hup_pos⟩, ⟨X₁, 0, hup_neg⟩,
    ⟨_, 0, hlow_pos, (powerLower_def _ _ _).mpr (Or.inr hlow_pos)⟩,
    ⟨_, 0, hlow_neg, fun h ↦ hlow_neg ((powerLower_iff_raw_of_nonneg le_rfl).mp h)⟩⟩
  rw [withHighProb_def] at h
  have h0 : (fun p : unitInterval ↦ (μ p).real ∅) = fun _ ↦ (0 : ℝ) := by ext p; simp
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (h0 ▸ h))

end Characterizations

/-! ### 2. Binomial and set-Bernoulli tail inequalities -/

section BinomialAndSetBernoulli

private lemma one_div_seven_le_bennettRate_neg_half :
    (1 : ℝ) / 7 ≤ bennettRate (-(1 / 2)) := by
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    have hval : (∑ k ∈ Finset.range 5, (1 : ℝ) ^ k / k.factorial) = 65 / 24 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp5 : (2 : ℝ) ^ (7 : ℕ) < Real.exp 5 := by
    have h27 : (2 : ℝ) ^ (7 : ℕ) < (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
    have hpow : (27 / 10 : ℝ) ^ (5 : ℕ) < Real.exp 1 ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have hmul : Real.exp 1 ^ (5 : ℕ) = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog2 : Real.log 2 ≤ 5 / 7 := by
    have hlog128 : Real.log ((2 : ℝ) ^ (7 : ℕ)) < Real.log (Real.exp 5) :=
      Real.log_lt_log (by norm_num) hexp5
    rw [Real.log_pow, Real.log_exp] at hlog128
    push_cast at hlog128
    linarith
  rw [bennettRate_def]
  have hhalf : (1 + -(1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv]
  linarith

/-- For every $n \in \mathbb{N}$ and $p \in [0, 1]$,
$\mathbb{P}(\mathrm{Binomial}(n, p) \le n p / 2) \le e^{-n p / 7}$. -/
theorem binomial_real_le_half_mean_le_exp_div_seven (n : ℕ) (p : unitInterval) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (n : ℝ) * (p : ℝ) / 2} ≤
      Real.exp (-(n : ℝ) * (p : ℝ) / 7) := by
  have hch := binomial_real_le_one_sub_mul_le_exp_bennettRate n p
    (δ := 1 / 2) (by norm_num) (by norm_num)
  have hval : (n : ℝ) * (p : ℝ) / 2 = (1 - 1 / 2) * ((p : ℝ) * n) := by ring
  rw [hval]
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hnp : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
  have hrate := mul_le_mul_of_nonneg_left one_div_seven_le_bennettRate_neg_half hnp
  linarith

/-- For every finite subset $F \subseteq \iota$ and $p \in [0, 1]$, under
`setBer((Set.univ : Set ι), p)`,
$\mathbb{P}(|F \cap S| \le |F| p / 2) \le e^{-|F| p / 7}$. -/
theorem setBernoulli_real_ncard_inter_le_half_le_exp_div_seven {ι : Type*} (F : Finset ι)
    (p : unitInterval) :
    (setBer((Set.univ : Set ι), p)).real
        {S : Set ι | (((F : Set ι) ∩ S).ncard : ℝ) ≤ (F.card : ℝ) * (p : ℝ) / 2} ≤
      Real.exp (-(F.card : ℝ) * (p : ℝ) / 7) := by
  classical
  let ν : Measure (ι → Prop) :=
    Measure.infinitePi fun i : ι ↦ Ber(i ∈ (Set.univ : Set ι), False, p)
  let Y : ι → (ι → Prop) → ℝ := fun i q ↦ if q i then 1 else 0
  have h_indep : iIndepFun Y ν :=
    iIndepFun_infinitePi
      (P := fun i : ι ↦ Ber(i ∈ (Set.univ : Set ι), False, p))
      (X := fun _ (b : Prop) ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete)
  have hY_meas : ∀ i ∈ F, AEMeasurable (Y i) ν := fun i _ ↦
    ((Measurable.of_discrete : Measurable fun b : Prop ↦ if b then (1 : ℝ) else 0).comp
      (measurable_pi_apply i)).aemeasurable
  have hY_01 : ∀ i ∈ F, ∀ᵐ q ∂ν, Y i q ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦
    Eventually.of_forall fun q ↦ by dsimp only [Y]; split_ifs <;> simp
  have hY_mean : ∀ i : ι, ν[Y i] = (p : ℝ) := fun i ↦ by
    have hind : Y i = {q : ι → Prop | q i}.indicator (1 : (ι → Prop) → ℝ) := by
      ext q; simp [Y, Set.indicator]
    have hm : MeasurableSet {q : ι → Prop | q i} := by
      have hds : MeasurableSet ({True} : Set Prop) := MeasurableSet.of_discrete
      convert measurable_pi_apply (X := fun _ : ι ↦ Prop) i hds using 1
      ext q; simp
    rw [hind, integral_indicator_one hm]
    have hpre : {q : ι → Prop | q i} =
        (fun q : ι → Prop ↦ {j | q j}) ⁻¹' {S : Set ι | (({i} : Finset ι) : Set ι) ⊆ S} := by
      ext q; simp
    rw [hpre, measureReal_def, ← setBernoulli_apply', ← measureReal_def,
      setBernoulli_real_subset_finset p (Set.subset_univ _)]
    simp
  have hsum_mean : (∑ i ∈ F, ν[Y i]) = (F.card : ℝ) * (p : ℝ) := by simp [hY_mean]
  have hpre_ev :
      (fun q : ι → Prop ↦ {i | q i}) ⁻¹'
        {S : Set ι | (((F : Set ι) ∩ S).ncard : ℝ) ≤ (F.card : ℝ) * (p : ℝ) / 2} =
      {q : ι → Prop | ∑ i ∈ F, Y i q ≤ (1 - 1 / 2) * (∑ i ∈ F, ν[Y i])} := by
    ext q
    have hinter : (F : Set ι) ∩ {i | q i} = ((F.filter (fun i ↦ q i) : Finset ι) : Set ι) := by
      ext i; simp
    have hncard : (((F : Set ι) ∩ {i | q i}).ncard : ℝ) = ∑ i ∈ F, Y i q := by
      rw [hinter, Set.ncard_coe_finset]; simp [Y, Finset.sum_boole]
    have hrhs : (F.card : ℝ) * (p : ℝ) / 2 = (1 - 1 / 2) * (∑ i ∈ F, ν[Y i]) := by
      rw [hsum_mean]; ring
    simp [hncard, hrhs]
  rw [measureReal_def, setBernoulli_apply', hpre_ev, ← measureReal_def]
  refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hY_meas hY_01
    (by norm_num) (by norm_num)).trans ?_
  rw [hsum_mean]; refine Real.exp_le_exp.mpr ?_
  have hfp : 0 ≤ (F.card : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
  have hrate := mul_le_mul_of_nonneg_left one_div_seven_le_bennettRate_neg_half hfp
  linarith

private lemma one_sub_pow_le_quadratic (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ n ≤ 1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
    have hdiff :
        (1 - ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * p) ^ 2 / 2) -
          (1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 / 2) * (1 - p) =
        p ^ 2 / 2 + (n : ℝ) ^ 2 * p ^ 3 / 2 := by push_cast; ring
    have hnn : 0 ≤ p ^ 2 / 2 + (n : ℝ) ^ 2 * p ^ 3 / 2 := by positivity
    rw [pow_succ]; linarith

private lemma one_sub_pow_ge_half_mul {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnp : (n : ℝ) * p ≤ 1) :
    (n : ℝ) * p / 2 ≤ 1 - (1 - p) ^ n := by
  have hquad := one_sub_pow_le_quadratic n hp0 hp1
  have h0 : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0
  have hsq : ((n : ℝ) * p) ^ 2 ≤ (n : ℝ) * p := by nlinarith
  linarith

/-- Whenever $n p \le 1$, $\mathbb{P}(\mathrm{Binomial}(n, p) > 0) \ge n p / 2$. -/
theorem binomial_real_pos_ge_half_mean {n : ℕ} {p : unitInterval}
    (hnp : (n : ℝ) * (p : ℝ) ≤ 1) :
    (n : ℝ) * (p : ℝ) / 2 ≤ Bin(n, p).real {k : ℕ | 0 < k} := by
  have hset : ({k : ℕ | 0 < k} : Set ℕ) = ({0} : Set ℕ)ᶜ := by ext k; simp [Nat.pos_iff_ne_zero]
  rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero]
  exact one_sub_pow_ge_half_mul (unitInterval.nonneg p) (unitInterval.le_one p) hnp

/-- Whenever $|F| p \le 1$, under `setBer((Set.univ : Set ι), p)`,
$\mathbb{P}(F \cap S \ne \emptyset) \ge |F| p / 2$. -/
theorem setBernoulli_real_nonempty_inter_ge_half_mean {ι : Type*} {F : Finset ι}
    {p : unitInterval} (hnp : (F.card : ℝ) * (p : ℝ) ≤ 1) :
    (F.card : ℝ) * (p : ℝ) / 2 ≤
      (setBer((Set.univ : Set ι), p)).real {S : Set ι | ((F : Set ι) ∩ S).Nonempty} := by
  have hset : ({S : Set ι | ((F : Set ι) ∩ S).Nonempty}) =
      {S : Set ι | Disjoint (F : Set ι) S}ᶜ := by
    ext S; simp [Set.not_disjoint_iff_nonempty_inter]
  rw [hset, probReal_compl_eq_one_sub (measurableSet_disjoint_finset F),
    setBernoulli_real_disjoint_finset p (Set.subset_univ _)]
  exact one_sub_pow_ge_half_mul (unitInterval.nonneg p) (unitInterval.le_one p) hnp

end BinomialAndSetBernoulli

/-! ### 3. Markov convergence criteria -/

section MarkovBounds

variable {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)] {μ : ∀ p, Measure (Ω p)}

/-- **Markov convergence criterion (`lintegral` little-$o$ form)**: if $X_p$ is eventually a.e.
measurable with finite `lintegral` satisfying $(\int^- X_p \, d\mu_p).\mathrm{toReal} = o(a_p)$ for
an eventually positive scale $a_p$, then $\mathbb{P}(X_p \ge \varepsilon \, a_p) \to 0$ for every
$\varepsilon > 0$. -/
theorem tendsto_prob_ge_zero_of_lintegral_isLittleO {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ}
    (hX : ∀ᶠ p in smallProbFilter, AEMeasurable (X p) (μ p))
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p)
    (hfin : ∀ᶠ p in smallProbFilter, ∫⁻ ω, X p ω ∂(μ p) ≠ ⊤)
    (ho : (fun p ↦ (∫⁻ ω, X p ω ∂(μ p)).toReal) =o[smallProbFilter] a) :
    ∀ ε > 0, Tendsto (fun p ↦ (μ p).real {ω | ENNReal.ofReal (ε * a p) ≤ X p ω})
      smallProbFilter (nhds 0) := fun ε hε ↦ by
  have hub : Tendsto (fun p ↦ ε⁻¹ * ((∫⁻ ω, X p ω ∂(μ p)).toReal / a p))
      smallProbFilter (nhds 0) := by simpa using ho.tendsto_div_nhds_zero.const_mul ε⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hX, ha, hfin] with p hpX hpa hpfin
  have hεa : 0 < ε * a p := mul_pos hε hpa
  have hmarkov := mul_meas_ge_le_lintegral₀ hpX (ENNReal.ofReal (ε * a p))
  have hle_div : (μ p) {ω | ENNReal.ofReal (ε * a p) ≤ X p ω} ≤
      (∫⁻ ω, X p ω ∂(μ p)) / ENNReal.ofReal (ε * a p) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hεa).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using hmarkov)
  have hreal := ENNReal.toReal_mono
    (ENNReal.div_ne_top hpfin (ENNReal.ofReal_pos.mpr hεa).ne') hle_div
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hεa.le] at hreal
  exact hreal.trans_eq (by ring)

/-- **Markov convergence criterion (`lintegral` upper-bound form)**: if $\int^- X_p \, d\mu_p \le
\mathrm{ofReal}(b_p)$ eventually with $0 \le b_p$ and $b = o(a)$ for an eventually positive scale
$a_p$, then $\mathbb{P}(X_p \ge \varepsilon \, a_p) \to 0$ for every $\varepsilon > 0$. -/
theorem tendsto_prob_ge_zero_of_lintegral_le {X : ∀ p, Ω p → ℝ≥0∞} {a b : unitInterval → ℝ}
    (hX : ∀ᶠ p in smallProbFilter, AEMeasurable (X p) (μ p))
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p)
    (hb0 : ∀ᶠ p in smallProbFilter, 0 ≤ b p)
    (hle : ∀ᶠ p in smallProbFilter, ∫⁻ ω, X p ω ∂(μ p) ≤ ENNReal.ofReal (b p))
    (ho : b =o[smallProbFilter] a) :
    ∀ ε > 0, Tendsto (fun p ↦ (μ p).real {ω | ENNReal.ofReal (ε * a p) ≤ X p ω})
      smallProbFilter (nhds 0) := by
  have hfin := hle.mono fun _ hp ↦ (hp.trans_lt ENNReal.ofReal_lt_top).ne
  have hbigO : (fun p ↦ (∫⁻ ω, X p ω ∂(μ p)).toReal) =O[smallProbFilter] b := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hb0, hle] with p hpb hp_le
    rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hpb,
      ← ENNReal.toReal_ofReal hpb]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hp_le
  exact tendsto_prob_ge_zero_of_lintegral_isLittleO hX ha hfin (hbigO.trans_isLittleO ho)

/-- **Markov upper power criterion (`lintegral` bound)**: for any $\gamma \in \mathbb{R}$, if
$X_p$ is eventually a.e. measurable and $\int^- X_p \, d\mu_p \le \mathrm{ofReal}(b_p)$ eventually
with $0 \le b_p$ and $b_p \, p^{\gamma} \to 0$, then $X \le_{\mathrm{p}} \gamma$. -/
theorem powerUpper_of_lintegral_le {X : ∀ p, Ω p → ℝ≥0∞} {γ : ℝ}
    (hX : ∀ᶠ p in smallProbFilter, AEMeasurable (X p) (μ p))
    (hb : ∃ b : unitInterval → ℝ,
      (∀ᶠ p in smallProbFilter, 0 ≤ b p ∧ ∫⁻ ω, X p ω ∂(μ p) ≤ ENNReal.ofReal (b p)) ∧
        Tendsto (fun p ↦ b p * (p : ℝ) ^ γ) smallProbFilter (nhds 0)) :
    PowerUpper μ X γ := by
  rw [powerUpper_def]
  obtain ⟨b, hble, hbtend⟩ := hb
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp (-γ)
  have ho : b =o[smallProbFilter] (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (ha_pos.mono fun _ hp h0 ↦ absurd h0 hp.ne')]
    refine hbtend.congr' ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    rw [Real.rpow_neg hp.le γ, div_inv_eq_mul]
  exact tendsto_prob_ge_zero_of_lintegral_le hX ha_pos
    (hble.mono fun _ h ↦ h.1) (hble.mono fun _ h ↦ h.2) ho

/-- If $\int^- X_p \, d\mu_p \ne \top$ eventually and $\int^- X_p \, d\mu_p \le_{\mathrm{p}}
\gamma$, then $X \le_{\mathrm{p}} \gamma$. -/
theorem powerUpper_of_powerUpper_lintegral [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {γ : ℝ}
    (hX : ∀ᶠ p in smallProbFilter, AEMeasurable (X p) (μ p))
    (hfin : ∀ᶠ p in smallProbFilter, ∫⁻ ω, X p ω ∂(μ p) ≠ ⊤)
    (hE : PowerUpper μ (fun p _ ↦ ∫⁻ ω, X p ω ∂(μ p)) γ) :
    PowerUpper μ X γ := by
  rw [powerUpper_def] at hE
  refine powerUpper_of_lintegral_le hX ⟨fun p ↦ (∫⁻ ω, X p ω ∂(μ p)).toReal, ?_, ?_⟩
  · filter_upwards [hfin] with p hpfin
    exact ⟨ENNReal.toReal_nonneg, by rw [ENNReal.ofReal_toReal hpfin]⟩
  · rw [Metric.tendsto_nhds]; intro δ hδ
    have hlt := (hE (δ / 2) (half_pos hδ)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_pos_smallProbFilter, hfin, hlt] with p hp hpfin hp_prob
    have hnn : 0 ≤ (∫⁻ ω, X p ω ∂(μ p)).toReal * (p : ℝ) ^ γ :=
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_pos_of_pos hp γ).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg hnn]
    by_contra hnot
    have hge_δ : δ ≤ (∫⁻ ω, X p ω ∂(μ p)).toReal * (p : ℝ) ^ γ := le_of_not_gt hnot
    have hge_rpow : (δ / 2) * (p : ℝ) ^ (-γ) ≤ (∫⁻ ω, X p ω ∂(μ p)).toReal := by
      have hmul := mul_le_mul_of_nonneg_right hge_δ (Real.rpow_pos_of_pos hp (-γ)).le
      rw [mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
      linarith [mul_lt_mul_of_pos_right (half_lt_self hδ) (Real.rpow_pos_of_pos hp (-γ))]
    have huniv : (Set.ofPred fun _ : Ω p ↦ ENNReal.ofReal ((δ / 2) * (p : ℝ) ^ (-γ)) ≤
        ∫⁻ ω', X p ω' ∂(μ p)) = Set.univ := by
      ext _; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← ENNReal.ofReal_toReal hpfin]; exact ENNReal.ofReal_le_ofReal hge_rpow
    rw [huniv, probReal_univ] at hp_prob; linarith

/-- **Real-valued Bochner Markov convergence criterion**: for eventually integrable, a.e.
nonnegative $Y_p : \Omega_p \to \mathbb{R}$ and eventually positive $a_p$, $\mathbb{E}[Y_p] =
o(a_p)$ implies $\mathbb{P}(Y_p / a_p \ge \varepsilon) \to 0$ for every $\varepsilon > 0$. -/
theorem tendsto_prob_div_zero_of_integral_isLittleO [∀ p, IsProbabilityMeasure (μ p)]
    {Y : ∀ p, Ω p → ℝ} {a : unitInterval → ℝ}
    (hY_int : ∀ᶠ p in smallProbFilter, Integrable (Y p) (μ p))
    (hY_nn : ∀ᶠ p in smallProbFilter, 0 ≤ᵐ[μ p] Y p)
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p)
    (ho : (fun p ↦ ∫ ω, Y p ω ∂(μ p)) =o[smallProbFilter] a) :
    ∀ ε > 0, Tendsto (fun p ↦ (μ p).real {ω | ε ≤ Y p ω / a p}) smallProbFilter (nhds 0) := by
  have hX := hY_int.mono fun _ hp ↦ hp.aemeasurable.ennreal_ofReal
  have hb0 := hY_nn.mono fun _ hp ↦ integral_nonneg_of_ae hp
  have hle : ∀ᶠ p in smallProbFilter,
      (∫⁻ ω, ENNReal.ofReal (Y p ω) ∂(μ p)) ≤ ENNReal.ofReal (∫ ω, Y p ω ∂(μ p)) := by
    filter_upwards [hY_int, hY_nn] with p hp_int hp_nn
    rw [ofReal_integral_eq_lintegral_ofReal hp_int hp_nn]
  have htend := tendsto_prob_ge_zero_of_lintegral_le hX ha hb0 hle ho
  intro ε hε
  refine tendsto_measureReal_zero_of_eventually_subset (htend ε hε) ?_
  filter_upwards [ha] with p hpa ω hω
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpa).mp hω)

/-- **Real-valued Bochner Markov upper power criterion**: for eventually integrable, a.e.
nonnegative $Y_p : \Omega_p \to \mathbb{R}$ and any $\gamma \in \mathbb{R}$,
$\mathbb{E}[Y_p] \, p^{\gamma} \to 0$ implies $\mathrm{ofReal}(Y_p) \le_{\mathrm{p}} \gamma$. -/
theorem powerUpper_of_integral_mul_rpow_tendsto_zero {Y : ∀ p, Ω p → ℝ} {γ : ℝ}
    (hY_int : ∀ᶠ p in smallProbFilter, Integrable (Y p) (μ p))
    (hY_nn : ∀ᶠ p in smallProbFilter, 0 ≤ᵐ[μ p] Y p)
    (htend : Tendsto (fun p ↦ (∫ ω, Y p ω ∂(μ p)) * (p : ℝ) ^ γ) smallProbFilter (nhds 0)) :
    PowerUpper μ (fun p ω ↦ ENNReal.ofReal (Y p ω)) γ := by
  refine powerUpper_of_lintegral_le
    (hY_int.mono fun _ hp ↦ hp.aemeasurable.ennreal_ofReal)
    ⟨fun p ↦ ∫ ω, Y p ω ∂(μ p), ?_, htend⟩
  filter_upwards [hY_int, hY_nn] with p hp_int hp_nn
  exact ⟨integral_nonneg_of_ae hp_nn, (ofReal_integral_eq_lintegral_ofReal hp_int hp_nn).ge⟩

end MarkovBounds

end Papers.arxiv_2305_04378
