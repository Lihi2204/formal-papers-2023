module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs

import PaperLib.Probability.ExtremeValue.Subexponential.DensityChar
import PaperLib.Probability.ExtremeValue.Subexponential.LongTailed
import Mathlib.Analysis.PSeries

/-!
# Two-Sided Subexponential Closure Properties and Exponential Tilt for `arXiv:2308.16727`

Formalizes the two-sided ($\mathbb{R}$) closure properties for the subexponential density class
$\mathcal{S}$ and the exponential-tilt equivalence between $\mathcal{S}$ and $\mathcal{S}_\gamma$
($\gamma > 0$) from Section 2.2 of Muneya Matsui and Toshiro Watanabe, *On convolution closure
properties of subexponentiality approaching from densities* (`arXiv:2308.16727`):

1. **Necessity of almost decreasingness $\mathcal{D}$ for two-sided mixtures** (`lem_ani_R`): for
   $f^+ \in \mathcal{S} \cap \mathcal{D}^c$ on $\mathbb{R}_+$ and $p \in (0, 1)$, there exists a
   density $f^-$ on $\mathbb{R}_-$ with $p f^+ + (1 - p) f^- \notin \mathcal{S}$.
2. **Two-sided mixture–convolution equivalence**: relates subexponentiality of $p f + (1 - p) g$
   ($p \in (0, 1)$) and of $f \ast g$ for $f, g \in \mathcal{L}$ on $\mathbb{R}$ under $\mathcal{D}$
   or lower-tail comparability as $x \to -\infty$, guarded against division-by-zero totalization.
3. **Two-sided tail-dominance preservation**: for $f \in \mathcal{L} \cap \mathcal{D}$ and
   $g(x) = o(f(x))$ on $\mathbb{R}$, $f \in \mathcal{S} \iff f \ast g \in \mathcal{S}$, and under
   middle-integral negligibility for an insensitivity scale $\alpha$,
   $f \in \mathcal{L} \cap \mathcal{S}^c \iff f \ast g \in \mathcal{L} \cap \mathcal{S}^c$ with
   $(f \ast g)(x) \sim f(x)$.
4. **Exponential-tilt equivalence**: for $\gamma > 0$ and $\widehat{f}(-\gamma) < \infty$, the
   Esscher tilt $f_\gamma(x) = e^{-\gamma x} f(x) / \widehat{f}(-\gamma)$ satisfies
   $f_\gamma \in \mathcal{L}_\gamma \iff f \in \mathcal{L}$ and
   $f_\gamma \in \mathcal{S}_\gamma \iff f \in \mathcal{S}$, preserving convolution closure.

## Main declarations

* **Necessity of $\mathcal{D}$ on $\mathbb{R}$**: `lem_ani_R`.
* **Lower-tail comparability bridges and two-sided mixture–convolution equivalence**:
  `eventually_le_mul_of_limsup_div_atBot`, `eventually_mul_le_of_liminf_div_atBot`,
  `lem_conv_sum_R_asymp_of_mixture`, `lem_conv_sum_R_subexp_of_mixture`,
  `lem_conv_sum_R_of_conv`, `remark_conv_sum_R_iff`.
* **Two-sided tail-dominance preservation**: `lem_conv_two_sided_i`, `lem_conv_two_sided_ii`.
* **Exponential-tilt equivalence**: `lem_exp_tilt_longTailed`, `lem_exp_tilt_subexp`,
  `lem_exp_tilt_convolution_subexp`.

## Source correspondence

Corresponds to Section 2.2 (,
, , ,
, lines 541–611) and Section 4 proofs (lines 1782–1990) of
`main.tex` (`arXiv:2308.16727`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Necessity of $\mathcal{D}$ for Two-Sided Mixtures -/

section NecessityOfAlmostDecreasing

private lemma summable_inv_succ_sq :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)

private lemma exists_spike_interval_of_not_isAlmostDecreasing
    {fPlus : ℝ → ℝ} (hfl : IsLongTailedFn fPlus) (hnd : ¬ IsAlmostDecreasing fPlus)
    (A B C : ℝ) (hB : 0 ≤ B) (hC : 0 < C) :
    ∃ a > A, ∃ b > B, 0 < fPlus a ∧ ∀ u ∈ Ioo b (b + 1), C * fPlus a ≤ fPlus (a + u) := by
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    (hfl.uniform_on_Icc zero_le_one (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.mp
    ((hfl.uniform_on_Icc (by linarith : 0 ≤ B + 1)
      (by norm_num : (0 : ℝ) < 1 / 2)).and hfl.eventually_pos)
  let x₀ : ℝ := max 1 (max A (max x₁ y₁))
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := max (2 * C + 1) 2
  have hK_pos : 0 < K := by positivity
  have hex : ∃ x > x₀, ∃ y > 0, K * fPlus x < fPlus (x + y) := by
    by_contra! hle; exact hnd (isAlmostDecreasing_iff.mpr ⟨hfl.nonneg, x₀, hx₀_pos, K, hK_pos, hle⟩)
  obtain ⟨x, hx, y, hy_pos, hspike⟩ := hex
  have hx_rest : max A (max x₁ y₁) < x := lt_of_le_of_lt (le_max_right 1 _) hx
  have hxA : A < x := lt_of_le_of_lt (le_max_left A _) hx_rest
  have hxx₁ : x₁ < x := lt_of_le_of_lt ((le_max_left x₁ y₁).trans (le_max_right A _)) hx_rest
  rcases hy₁ x (((le_max_right x₁ y₁).trans (le_max_right A _)).trans hx_rest.le) with
    ⟨hunif_B, hfx_pos⟩
  have hy_gt_B1 : B + 1 < y := by
    by_contra! hy_le
    have h1 := hunif_B (-y) (by rw [abs_neg, abs_of_pos hy_pos]; exact hy_le)
    rw [sub_neg_eq_add] at h1
    have h3 : fPlus (x + y) ≤ (3 / 2) * fPlus x :=
      (div_le_iff₀ hfx_pos).mp (by linarith [(abs_le.mp h1).2])
    nlinarith [le_max_right (2 * C + 1) 2]
  refine ⟨x, hxA, y - 1, by linarith, hfx_pos, fun u hu ↦ ?_⟩
  have h1 := hx₁ (x + y) (by linarith) (y - u)
    (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  rw [show (x + y) - (y - u) = x + u by ring] at h1
  have hfxy_pos : 0 < fPlus (x + y) := (mul_pos hK_pos hfx_pos).trans hspike
  have h3 : (1 / 2) * fPlus (x + y) ≤ fPlus (x + u) :=
    (le_div_iff₀ hfxy_pos).mp (by linarith [(abs_le.mp h1).1])
  nlinarith [le_max_left (2 * C + 1) 2]

private noncomputable def spikePairSeq (fPlus : ℝ → ℝ) (hfl : IsLongTailedFn fPlus)
    (hnd : ¬ IsAlmostDecreasing fPlus) : ℕ → ℝ × ℝ
  | 0 =>
    let hex := exists_spike_interval_of_not_isAlmostDecreasing hfl hnd 0 0 1 le_rfl one_pos
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)
  | n + 1 =>
    let prev := spikePairSeq fPlus hfl hnd n
    let hex := exists_spike_interval_of_not_isAlmostDecreasing hfl hnd
      (max prev.1 ((n + 1 : ℕ) : ℝ)) (max (prev.2 + 1) ((n + 1 : ℕ) : ℝ))
      (((n + 2 : ℕ) : ℝ) ^ 4) (le_max_of_le_right (Nat.cast_nonneg _)) (by positivity)
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)

private lemma spikePairSeq_spec {fPlus : ℝ → ℝ} (hfl : IsLongTailedFn fPlus)
    (hnd : ¬ IsAlmostDecreasing fPlus) :
    let ab := spikePairSeq fPlus hfl hnd
    (∀ n : ℕ, (n : ℝ) < (ab n).1) ∧ (∀ n : ℕ, 0 < (ab n).2) ∧
    (∀ n : ℕ, (ab n).2 + 1 < (ab (n + 1)).2) ∧ (∀ n : ℕ, 0 < fPlus (ab n).1) ∧
    (∀ n : ℕ, ∀ u ∈ Ioo (ab n).2 ((ab n).2 + 1),
      (((n + 1 : ℕ) : ℝ) ^ 4) * fPlus (ab n).1 ≤ fPlus ((ab n).1 + u)) := by
  intro ab
  have h0 : 0 < (ab 0).1 ∧ 0 < (ab 0).2 ∧ 0 < fPlus (ab 0).1 ∧
      ∀ u ∈ Ioo (ab 0).2 ((ab 0).2 + 1), 1 * fPlus (ab 0).1 ≤ fPlus ((ab 0).1 + u) := by
    dsimp only [ab, spikePairSeq]
    let hex := exists_spike_interval_of_not_isAlmostDecreasing hfl hnd 0 0 1 le_rfl one_pos
    have hb := Classical.choose_spec (Classical.choose_spec hex).2
    exact ⟨(Classical.choose_spec hex).1, hb.1, hb.2.1, hb.2.2⟩
  have hstep : ∀ n : ℕ,
      max (ab n).1 ((n + 1 : ℕ) : ℝ) < (ab (n + 1)).1 ∧
      max ((ab n).2 + 1) ((n + 1 : ℕ) : ℝ) < (ab (n + 1)).2 ∧
      0 < fPlus (ab (n + 1)).1 ∧
      ∀ u ∈ Ioo (ab (n + 1)).2 ((ab (n + 1)).2 + 1),
        (((n + 2 : ℕ) : ℝ) ^ 4) * fPlus (ab (n + 1)).1 ≤ fPlus ((ab (n + 1)).1 + u) := fun n ↦ by
    dsimp only [ab, spikePairSeq]
    let prev := spikePairSeq fPlus hfl hnd n
    let hex := exists_spike_interval_of_not_isAlmostDecreasing hfl hnd
      (max prev.1 ((n + 1 : ℕ) : ℝ)) (max (prev.2 + 1) ((n + 1 : ℕ) : ℝ))
      (((n + 2 : ℕ) : ℝ) ^ 4) (le_max_of_le_right (Nat.cast_nonneg _)) (by positivity)
    have hb := Classical.choose_spec (Classical.choose_spec hex).2
    exact ⟨(Classical.choose_spec hex).1, hb.1, hb.2.1, hb.2.2⟩
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ lt_of_le_of_lt (le_max_left _ _) (hstep n).2.1,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero => simpa using h0.1
    | succ k => exact lt_of_le_of_lt (le_max_right _ _) (hstep k).1
  · induction n with
    | zero => exact h0.2.1
    | succ k ih => linarith [lt_of_le_of_lt (le_max_left _ _) (hstep k).2.1]
  · cases n with | zero => exact h0.2.2.1 | succ k => exact (hstep k).2.2.1
  · cases n with | zero => simpa using h0.2.2.2 | succ k => exact (hstep k).2.2.2

private lemma disjoint_neg_spike_intervals {b : ℕ → ℝ} (hstep : ∀ n, b n + 1 < b (n + 1)) :
    Pairwise (fun m n ↦ Disjoint (Ioo (-b m - 1) (-b m)) (Ioo (-b n - 1) (-b n))) := by
  have hb_mono : ∀ {m n}, m < n → b m + 1 < b n := by
    intro m n hmn; induction hmn with
    | refl => exact hstep m
    | step _ ih => linarith [hstep ‹_›]
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact Set.disjoint_left.mpr fun x hxm hxn ↦ by linarith [hb_mono hlt, hxm.1, hxn.2]
  · exact Set.disjoint_left.mpr fun x hxm hxn ↦ by linarith [hb_mono hgt, hxn.1, hxm.2]

private lemma isNegProbDensity_spikeNeg {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hstep : ∀ n, b n + 1 < b (n + 1)) :
    let cSum : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
    let g : ℕ → ℝ → ℝ := fun n x ↦
      (Ioo (-b n - 1) (-b n)).indicator (fun _ ↦ (cSum * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) x
    IsNegProbDensity (fun x ↦ ∑' n : ℕ, g n x) := by
  intro cSum g
  have hsum_sq := summable_inv_succ_sq
  have hcSum_pos : 0 < cSum := hsum_sq.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)
  have hdisj := disjoint_neg_spike_intervals hstep
  have hg_meas : ∀ n, Measurable (g n) := fun _ ↦ measurable_const.indicator measurableSet_Ioo
  have hg_nn : ∀ n x, 0 ≤ g n x := fun _ x ↦ indicator_nonneg (fun _ _ ↦ by positivity) x
  have hg_sum_pt : ∀ x, Summable (fun n ↦ g n x) := fun x ↦ by
    by_cases hex : ∃ n, x ∈ Ioo (-b n - 1) (-b n)
    · obtain ⟨n, hxn⟩ := hex
      refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ indicator_of_notMem
        (fun hxm ↦ Set.disjoint_left.mp (hdisj (Finset.notMem_singleton.mp hm)) hxm hxn) _
    · push Not at hex
      rw [show (fun n ↦ g n x) = 0 from funext fun n ↦ indicator_of_notMem (hex n) _]
      exact summable_zero
  have hf_meas : Measurable (fun x ↦ ∑' n : ℕ, g n x) := Measurable.tsum hg_meas
  have hg_int_eq : ∀ n, ∫ x, g n x = cSum⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun n ↦ by
    dsimp only [g]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
      Real.volume_Ioo, show -b n - (-b n - 1) = 1 by ring, ENNReal.toReal_ofReal zero_le_one,
      one_smul, mul_inv]
  have hg_integrable : ∀ n, Integrable (g n) volume := fun _ ↦
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  have hnorm_sum : Summable (fun n ↦ ∫ x, ‖g n x‖) := by
    rw [show (fun n ↦ ∫ x, ‖g n x‖) = fun n ↦ cSum⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ from
      funext fun n ↦ by
        rw [show (fun x ↦ ‖g n x‖) = g n from funext fun x ↦ Real.norm_of_nonneg (hg_nn n x),
          hg_int_eq n]]
    exact hsum_sq.mul_left cSum⁻¹
  have hf_int : Integrable (fun x ↦ ∑' n : ℕ, g n x) volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hmeas_n : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (g n x)) volume :=
      fun n ↦ (ENNReal.measurable_ofReal.comp (hg_meas n)).aemeasurable
    rw [hasFiniteIntegral_iff_eNorm, show (fun x ↦ ‖∑' n : ℕ, g n x‖ₑ) =
      fun x ↦ ∑' n : ℕ, ENNReal.ofReal (g n x) from funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal (tsum_nonneg fun n ↦ hg_nn n x),
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nn n x) (hg_sum_pt x)],
      lintegral_tsum hmeas_n]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hg_integrable _)
      (Eventually.of_forall (hg_nn _)), hg_int_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_sq.mul_left cSum⁻¹),
      tsum_mul_left, inv_mul_cancel₀ hcSum_pos.ne', ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hf_int_one : ∫ x, (∑' n : ℕ, g n x) = 1 := by
    rw [← integral_tsum_of_summable_integral_norm hg_integrable hnorm_sum]
    simp_rw [hg_int_eq]; rw [tsum_mul_left]; exact inv_mul_cancel₀ hcSum_pos.ne'
  refine isNegProbDensity_iff.mpr
    ⟨isProbDensity_iff.mpr
        ⟨hf_meas, fun x ↦ tsum_nonneg fun n ↦ hg_nn n x, hf_int, hf_int_one⟩,
      fun x hx ↦ ?_⟩
  have hzero : ∀ n, g n x = 0 := fun n ↦
    indicator_of_notMem (fun hmem ↦ by linarith [hmem.2, hb_pos n]) _
  simp [hzero]

/-- **Necessity of almost decreasingness $\mathcal{D}$ for two-sided mixtures**: for any
positive-half subexponential density `fPlus ∈ 𝒮` that is not almost decreasing (`fPlus ∉ 𝒟`) and
any `p ∈ (0, 1)`, there exists a negative-half probability density `fMinus` such that the mixture
`p * fPlus + (1 - p) * fMinus` is not subexponential. -/
theorem lem_ani_R {fPlus : ℝ → ℝ} (hfPlus : IsPosProbDensity fPlus)
    (hsub : IsSubexpDensity fPlus) (hnd : ¬ IsAlmostDecreasing fPlus)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ fMinus : ℝ → ℝ, IsNegProbDensity fMinus ∧
      ¬ IsSubexpDensity (fun x ↦ p * fPlus x + (1 - p) * fMinus x) := by
  have hfl : IsLongTailedFn fPlus := (isSubexpDensity_iff.mp hsub).2.1
  let ab := spikePairSeq fPlus hfl hnd
  let a : ℕ → ℝ := fun n ↦ (ab n).1
  let b : ℕ → ℝ := fun n ↦ (ab n).2
  rcases spikePairSeq_spec hfl hnd with ⟨ha_gt, hb_pos, hb_step, hfa_pos, hspike⟩
  let cSum : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hcSum_pos : 0 < cSum :=
    summable_inv_succ_sq.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)
  let g : ℕ → ℝ → ℝ := fun n x ↦
    (Ioo (-b n - 1) (-b n)).indicator (fun _ ↦ (cSum * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) x
  let fMinus : ℝ → ℝ := fun x ↦ ∑' n : ℕ, g n x
  have hfMinus : IsNegProbDensity fMinus := isNegProbDensity_spikeNeg hb_pos hb_step
  refine ⟨fMinus, hfMinus, ?_⟩
  let f : ℝ → ℝ := fun x ↦ p * fPlus x + (1 - p) * fMinus x
  have hf_prob :=
    isProbDensity_convex_comb hfPlus.isProbDensity hfMinus.isProbDensity hp.1.le hp.2.le
  have ha_top := tendsto_atTop_mono (fun n ↦ (ha_gt n).le) tendsto_natCast_atTop_atTop
  intro hf_sub
  have hconv_seq := (isSubexpDensity_iff.mp hf_sub).2.2.comp ha_top
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hdiv_top :
      Tendsto (fun n : ℕ ↦ (2 * (1 - p) / cSum) * ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_atTop_mono (fun n ↦ by exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop))
  obtain ⟨n, hn_pos, hpos_r, hub_r, hge4⟩ :=
    ((eventually_ge_atTop 1).and
      ((hconv_seq.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        ((hconv_seq.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
          (hdiv_top.eventually (eventually_ge_atTop 4))))).exists
  have han_pos : 0 < a n := (Nat.cast_pos.mpr hn_pos).trans (ha_gt n)
  have hfa_eq : f (a n) = p * fPlus (a n) := by
    dsimp only [f]; rw [hfMinus.eq_zero_of_nonneg han_pos.le, mul_zero, add_zero]
  have hfan_pos : 0 < f (a n) := hfa_eq ▸ mul_pos hp.1 (hfa_pos n)
  have hconv_pos : 0 < (f ⋆ f) (a n) :=
    (div_pos_iff_of_pos_right (by positivity : 0 < 2 * f (a n))).mp (lt_trans (by norm_num) hpos_r)
  have hint_ff : Integrable (fun y ↦ f (a n - y) * f y) volume := by
    by_contra hnot
    rw [convolution_eq_integral_sub, integral_undef hnot] at hconv_pos; exact lt_irrefl 0 hconv_pos
  let S₁ : Set ℝ := Ioo (-b n - 1) (-b n)
  let S₂ : Set ℝ := Ioo (a n + b n) (a n + b n + 1)
  have hdisj_S : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ by linarith [hy1.2, hy2.1, han_pos, hb_pos n]
  let cVal : ℝ := p * (1 - p) * (cSum * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
    ((((n + 1 : ℕ) : ℝ) ^ 4) * fPlus (a n))
  have hfMinus_ge : ∀ y ∈ S₁, (cSum * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ fMinus y := fun y hy ↦ by
    have hsum_y : Summable (fun m ↦ g m y) :=
      summable_of_ne_finset_zero (s := {n}) fun m hm ↦ indicator_of_notMem
        (fun hym ↦ Set.disjoint_left.mp
          (disjoint_neg_spike_intervals hb_step (Finset.notMem_singleton.mp hm)) hym hy) _
    have hle := hsum_y.le_tsum n fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) y
    dsimp only [g] at hle; rwa [indicator_of_mem hy] at hle
  have hpt_S₁ : ∀ y ∈ S₁, cVal ≤ f (a n - y) * f y := fun y hy ↦ by
    have hsp := hspike n (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [show a n + -y = a n - y by ring] at hsp
    have hf1 : p * ((((n + 1 : ℕ) : ℝ) ^ 4) * fPlus (a n)) ≤ f (a n - y) :=
      (mul_le_mul_of_nonneg_left hsp hp.1.le).trans
        (le_add_of_nonneg_right (mul_nonneg hq.le (hfMinus.isProbDensity.nonneg _)))
    have hf2 : (1 - p) * (cSum * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ f y :=
      (mul_le_mul_of_nonneg_left (hfMinus_ge y hy) hq.le).trans
        (le_add_of_nonneg_left (mul_nonneg hp.1.le (hfPlus.isProbDensity.nonneg _)))
    calc cVal
        = (p * ((((n + 1 : ℕ) : ℝ) ^ 4) * fPlus (a n))) *
            ((1 - p) * (cSum * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by dsimp only [cVal]; ring
      _ ≤ f (a n - y) * f y := mul_le_mul hf1 hf2 (by positivity) (hf_prob.nonneg _)
  have hint_S₁ : cVal ≤ ∫ y in S₁, f (a n - y) * f y := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hint_ff.integrableOn measurableSet_Ioo hpt_S₁
    simpa [S₁, setIntegral_const, Measure.real, Real.volume_Ioo,
      show -b n - (-b n - 1) = 1 by ring] using h1
  have hint_S₂ : cVal ≤ ∫ y in S₂, f (a n - y) * f y := by
    have hpt_S₂ : ∀ y ∈ S₂, cVal ≤ f (a n - y) * f y := fun y hy ↦ by
      simpa only [sub_sub_cancel, mul_comm] using
        hpt_S₁ (a n - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hint_ff.integrableOn measurableSet_Ioo hpt_S₂
    simpa [S₂, setIntegral_const, Measure.real, Real.volume_Ioo,
      show a n + b n + 1 - (a n + b n) = 1 by ring] using h1
  have hconv_lb : 2 * cVal ≤ (f ⋆ f) (a n) := by
    have hunion := (setIntegral_union hdisj_S measurableSet_Ioo
      hint_ff.integrableOn hint_ff.integrableOn).symm
    have hle_full : ∫ y in S₁ ∪ S₂, f (a n - y) * f y ≤ (f ⋆ f) (a n) := by
      rw [convolution_eq_integral_sub]
      exact setIntegral_le_integral hint_ff
        (Eventually.of_forall fun _ ↦ mul_nonneg (hf_prob.nonneg _) (hf_prob.nonneg _))
    linarith
  have hratio_lb : (2 * (1 - p) / cSum) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (f ⋆ f) (a n) / f (a n) := by
    rw [le_div_iff₀ hfan_pos]
    have hcalc : ((2 * (1 - p) / cSum) * ((n + 1 : ℕ) : ℝ) ^ 2) * f (a n) = 2 * cVal := by
      rw [hfa_eq]; dsimp only [cVal]
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hcSum_pos.ne', hn1_ne]
    linarith
  have hlt4 : (f ⋆ f) (a n) / f (a n) < 4 := by
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * f (a n))).mp hub_r
    exact (div_lt_iff₀ hfan_pos).mpr (by linarith)
  linarith

end NecessityOfAlmostDecreasing

/-! ### 2. Integral-Comparison Helpers and Lower-Tail Bridges on $\mathbb{R}$ -/

section TwoSidedHelpers

variable {f g u v α : ℝ → ℝ}

private lemma tendsto_add_div_add_one_R
    (hu : Tendsto (fun x ↦ u x / f x) atTop (𝓝 1))
    (hv : Tendsto (fun x ↦ v x / g x) atTop (𝓝 1))
    (hf : ∀ᶠ x in atTop, 0 < f x) (hg : ∀ᶠ x in atTop, 0 < g x) :
    Tendsto (fun x ↦ (u x + v x) / (f x + g x)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((hf.and hg).and
    ((hu.eventually (Metric.ball_mem_nhds 1 (half_pos hε))).and
      (hv.eventually (Metric.ball_mem_nhds 1 (half_pos hε))))))
  refine ⟨M, fun x hx ↦ ?_⟩
  rcases hM x hx with ⟨⟨hfx, hgx⟩, ⟨hux, hvx⟩⟩
  rw [Real.dist_eq, abs_lt] at hux hvx ⊢
  have hu1 : (1 - ε / 2) * f x < u x := (lt_div_iff₀ hfx).mp (by linarith)
  have hu2 : u x < (1 + ε / 2) * f x := (div_lt_iff₀ hfx).mp (by linarith)
  have hv1 : (1 - ε / 2) * g x < v x := (lt_div_iff₀ hgx).mp (by linarith)
  have hv2 : v x < (1 + ε / 2) * g x := (div_lt_iff₀ hgx).mp (by linarith)
  have hlo : 1 - ε / 2 < (u x + v x) / (f x + g x) :=
    (lt_div_iff₀ (add_pos hfx hgx)).mpr (by linarith)
  have hhi : (u x + v x) / (f x + g x) < 1 + ε / 2 :=
    (div_lt_iff₀ (add_pos hfx hgx)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_center_sum_div_add_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hαf : IsInsensitive f α) (hαg : IsInsensitive g α) :
    Tendsto (fun x ↦ ((∫ y in Icc (-α x) (α x), f (x - y) * g y) +
        (∫ y in Icc (-α x) (α x), g (x - y) * f y)) / (f x + g x)) atTop (𝓝 1) :=
  tendsto_add_div_add_one_R
    (tendsto_setIntegral_Icc_insensitive hg hαf hf.measurable hf.nonneg)
    (tendsto_setIntegral_Icc_insensitive hf hαg hg.measurable hg.nonneg)
    hfl.eventually_pos hgl.eventually_pos

private lemma eventually_integrable_sum_self_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g) :
    ∀ᶠ x in atTop, Integrable (fun y ↦ (f (x - y) + g (x - y)) * (f y + g y)) volume := by
  have hHalf_prob := isProbDensity_convex_comb hf hg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hHalf_lt := hfl.convex_comb hgl (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  filter_upwards [eventually_integrable_convolution_integrand hHalf_prob hHalf_prob
    hHalf_lt hHalf_lt] with x hint
  exact (hint.const_mul 4).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)

private lemma tendsto_setIntegral_div_zero_of_dom
    {S : ℝ → Set ℝ} {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {C c : ℝ}
    (hS : ∀ x, MeasurableSet (S x)) (hφ₁_nn : ∀ x, 0 ≤ φ₁ x) (hφ₂_nn : ∀ x, 0 ≤ φ₂ x)
    (hψ₁_nn : ∀ x, 0 ≤ ψ₁ x) (hψ₂_nn : ∀ x, 0 ≤ ψ₂ x)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_pos : ∀ᶠ x in atTop, 0 < v x) (hC : 0 ≤ C) (hc : 0 < c)
    (href : Tendsto (fun x ↦ (∫ y in S x, ψ₁ (x - y) * ψ₂ y) / v x) atTop (𝓝 0))
    (hpt : ∀ᶠ x in atTop, ∀ y ∈ S x, φ₁ (x - y) * φ₂ y ≤ C * (ψ₁ (x - y) * ψ₂ y))
    (hden : ∀ᶠ x in atTop, c * v x ≤ u x)
    (hint_φ : ∀ᶠ x in atTop, Integrable (fun y ↦ φ₁ (x - y) * φ₂ y) volume)
    (hint_ψ : ∀ᶠ x in atTop, Integrable (fun y ↦ ψ₁ (x - y) * ψ₂ y) volume) :
    Tendsto (fun x ↦ (∫ y in S x, φ₁ (x - y) * φ₂ y) / u x) atTop (𝓝 0) := by
  have hub : Tendsto (fun x ↦ (C / c) * ((∫ y in S x, ψ₁ (x - y) * ψ₂ y) / v x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using href.const_mul (C / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun x ↦ div_nonneg
      (setIntegral_nonneg (hS x) fun _ _ ↦ mul_nonneg (hφ₁_nn _) (hφ₂_nn _)) (hu_nn x)) ?_
  filter_upwards [hv_pos, hpt, hden, hint_φ, hint_ψ] with x hvx hptx hdenx hint_φx hint_ψx
  have hint_le : ∫ y in S x, φ₁ (x - y) * φ₂ y ≤ C * ∫ y in S x, ψ₁ (x - y) * ψ₂ y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_φx.integrableOn (hint_ψx.const_mul C).integrableOn (hS x) hptx
  have hψ_nn : 0 ≤ ∫ y in S x, ψ₁ (x - y) * ψ₂ y :=
    setIntegral_nonneg (hS x) fun y _ ↦ mul_nonneg (hψ₁_nn (x - y)) (hψ₂_nn y)
  calc (∫ y in S x, φ₁ (x - y) * φ₂ y) / u x
      ≤ (C * ∫ y in S x, ψ₁ (x - y) * ψ₂ y) / (c * v x) :=
        div_le_div₀ (mul_nonneg hC hψ_nn) hint_le (mul_pos hc hvx) hdenx
    _ = (C / c) * ((∫ y in S x, ψ₁ (x - y) * ψ₂ y) / v x) := by field_simp [hc.ne', hvx.ne']

/-- **Upper lower-tail comparability bridge at $-\infty$**: when `0 < f x + g x` holds eventually
as `x → -∞` and the ratio `(f ⋆ g) x / (f x + g x)` is eventually bounded above with
`limsup ≤ C` (`0 < C`), `(f ⋆ g) x` is eventually bounded above by a positive multiple of
`f x + g x` as `x → -∞`. -/
theorem eventually_le_mul_of_limsup_div_atBot {C : ℝ} (hC : 0 < C)
    (hpos : ∀ᶠ x in atBot, 0 < f x + g x)
    (hbdd : IsBoundedUnder (· ≤ ·) atBot (fun x ↦ (f ⋆ g) x / (f x + g x)))
    (hlim : limsup (fun x ↦ (f ⋆ g) x / (f x + g x)) atBot ≤ C) :
    ∃ C' > 0, ∀ᶠ x in atBot, (f ⋆ g) x ≤ C' * (f x + g x) := by
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hpos,
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (lt_add_one C)) hbdd] with x hx_pos hx_lt
  exact ((div_lt_iff₀ hx_pos).mp hx_lt).le

/-- **Lower lower-tail comparability bridge at $-\infty$**: when `0 < f x + g x` holds eventually
as `x → -∞`, `f` and `g` are nonnegative, and `C ≤ liminf ((f ⋆ g) x / (f x + g x))` (`0 < C`),
`(f ⋆ g) x` is eventually bounded below by a positive multiple of `f x + g x` as `x → -∞`. -/
theorem eventually_mul_le_of_liminf_div_atBot {C : ℝ} (hC : 0 < C)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hpos : ∀ᶠ x in atBot, 0 < f x + g x)
    (hlim : C ≤ liminf (fun x ↦ (f ⋆ g) x / (f x + g x)) atBot) :
    ∃ C' > 0, ∀ᶠ x in atBot, C' * (f x + g x) ≤ (f ⋆ g) x := by
  refine ⟨C / 2, half_pos hC, ?_⟩
  have hbdd : IsBoundedUnder (· ≥ ·) atBot (fun x ↦ (f ⋆ g) x / (f x + g x)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun x ↦
      div_nonneg (convolution_nonneg hf_nn hg_nn x) (add_nonneg (hf_nn x) (hg_nn x)))⟩
  filter_upwards [hpos, eventually_lt_of_lt_liminf (lt_of_lt_of_le (half_lt_self hC) hlim) hbdd]
    with x hx_pos hx_gt
  exact ((lt_div_iff₀ hx_pos).mp hx_gt).le

end TwoSidedHelpers

/-! ### 3. Two-Sided Mixture–Convolution Equivalence -/

section TwoSidedMixtureConvolution

variable {f g : ℝ → ℝ}

private lemma sum_nonneg_pos_integrable_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g) :
    (∀ x, 0 ≤ f x + g x) ∧ (∀ᶠ x in atTop, 0 < f x + g x) ∧
    (∀ᶠ x in atTop, Integrable (fun y ↦ (f (x - y) + g (x - y)) * (f y + g y)) volume) :=
  ⟨fun x ↦ add_nonneg (hf.nonneg x) (hg.nonneg x),
    (hfl.eventually_pos.and hgl.eventually_pos).mono fun _ ⟨h1, h2⟩ ↦ add_pos h1 h2,
    eventually_integrable_sum_self_R hf hg hfl hgl⟩

private lemma cross_integrals_zero_of_sum_bounds
    {u α : ℝ → ℝ} (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_pos : ∀ᶠ x in atTop, 0 < u x)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x),
      (f (x - y) + g (x - y)) * (f y + g y)) / u x) atTop (𝓝 0))
    (hneg : Tendsto (fun x ↦ (∫ y in Iic (-α x),
      (f (x - y) + g (x - y)) * (f y + g y)) / u x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ((∫ y in Iic (-α x), f (x - y) * g y) +
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) +
      (∫ y in Iic (-α x), g (x - y) * f y)) / u x) atTop (𝓝 0) := by
  rcases sum_nonneg_pos_integrable_R hf hg hfl hgl with ⟨hs_nn, _, hint_ss⟩
  have hint_fg := eventually_integrable_convolution_integrand hf hg hfl hgl
  have hint_gf := eventually_integrable_convolution_integrand hg hf hgl hfl
  have hfg_le : ∀ x y, f (x - y) * g y ≤ 1 * ((f (x - y) + g (x - y)) * (f y + g y)) :=
    fun x y ↦ by nlinarith [hf.nonneg (x - y), hf.nonneg y, hg.nonneg (x - y), hg.nonneg y]
  have hgf_le : ∀ x y, g (x - y) * f y ≤ 1 * ((f (x - y) + g (x - y)) * (f y + g y)) :=
    fun x y ↦ by nlinarith [hf.nonneg (x - y), hf.nonneg y, hg.nonneg (x - y), hg.nonneg y]
  have h1 := tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Iic)
    hf.nonneg hg.nonneg hs_nn hs_nn hu_nn hu_pos zero_le_one one_pos hneg
    (Eventually.of_forall fun x y _ ↦ hfg_le x y) (Eventually.of_forall fun _ ↦ by simp)
    hint_fg hint_ss
  have h3 := tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Icc)
    hf.nonneg hg.nonneg hs_nn hs_nn hu_nn hu_pos zero_le_one one_pos hmid
    (Eventually.of_forall fun x y _ ↦ hfg_le x y) (Eventually.of_forall fun _ ↦ by simp)
    hint_fg hint_ss
  have h5 := tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Iic)
    hg.nonneg hf.nonneg hs_nn hs_nn hu_nn hu_pos zero_le_one one_pos hneg
    (Eventually.of_forall fun x y _ ↦ hgf_le x y) (Eventually.of_forall fun _ ↦ by simp)
    hint_gf hint_ss
  have hsum := (h1.add h3).add h5; rw [add_zero, add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring

private lemma mixture_subexp_middle_and_neg_bounds
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hmix : IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x))
    {α : ℝ → ℝ} (hαf : IsInsensitive f α) (hαg : IsInsensitive g α) :
    Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x),
      (f (x - y) + g (x - y)) * (f y + g y)) / (f x + g x)) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ (∫ y in Iic (-α x),
      (f (x - y) + g (x - y)) * (f y + g y)) / (f x + g x)) atTop (𝓝 0) := by
  let m : ℝ → ℝ := fun x ↦ p * f x + (1 - p) * g x
  let s : ℝ → ℝ := fun x ↦ f x + g x
  have hm_prob := isProbDensity_convex_comb hf hg hp.1.le hp.2.le
  have hm_lt := hfl.convex_comb hgl hp
  rcases (isSubexpDensity_iff_middle_and_neg_integral hm_prob hm_lt
    (hαf.convex_comb hαg hf.nonneg hg.nonneg hp)).mp hmix with ⟨hmid_m, hneg_m⟩
  let c : ℝ := min p (1 - p)
  have hc : 0 < c := lt_min hp.1 (sub_pos.mpr hp.2)
  have hs_le : ∀ t, s t ≤ c⁻¹ * m t := fun t ↦ by
    have hcm : c * s t ≤ m t := by
      dsimp only [m, s]
      linarith [mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (hf.nonneg t),
        mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (hg.nonneg t)]
    calc s t = c⁻¹ * (c * s t) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * m t := mul_le_mul_of_nonneg_left hcm (inv_nonneg.mpr hc.le)
  have hm_le : ∀ t, 1 * m t ≤ s t := fun t ↦ by
    dsimp only [m, s]; nlinarith [hp.1, hp.2, hf.nonneg t, hg.nonneg t]
  rcases sum_nonneg_pos_integrable_R hf hg hfl hgl with ⟨hs_nn, _, hint_ss⟩
  have hint_mm := eventually_integrable_convolution_integrand hm_prob hm_prob hm_lt hm_lt
  have hpt : ∀ (S : ℝ → Set ℝ), ∀ᶠ x in atTop, ∀ y ∈ S x,
      s (x - y) * s y ≤ (c⁻¹) ^ 2 * (m (x - y) * m y) := fun _ ↦
    Eventually.of_forall fun x y _ ↦ by
      calc s (x - y) * s y
          ≤ (c⁻¹ * m (x - y)) * (c⁻¹ * m y) :=
            mul_le_mul (hs_le (x - y)) (hs_le y) (hs_nn y)
              (mul_nonneg (inv_nonneg.mpr hc.le) (hm_prob.nonneg (x - y)))
        _ = (c⁻¹) ^ 2 * (m (x - y) * m y) := by ring
  exact ⟨tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Icc)
      hs_nn hs_nn hm_prob.nonneg hm_prob.nonneg hs_nn hm_lt.eventually_pos (by positivity) one_pos
      hmid_m (hpt _) (Eventually.of_forall hm_le) hint_ss hint_mm,
    tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Iic)
      hs_nn hs_nn hm_prob.nonneg hm_prob.nonneg hs_nn hm_lt.eventually_pos (by positivity) one_pos
      hneg_m (hpt _) (Eventually.of_forall hm_le) hint_ss hint_mm⟩

/-- If `f` and `g` are long-tailed probability densities on `ℝ` and a strict convex mixture
`p * f + (1 - p) * g` (`p ∈ (0, 1)`) is subexponential, then `(f ⋆ g) x / (f x + g x) → 1` as
`x → ∞`. -/
theorem lem_conv_sum_R_asymp_of_mixture
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hmix : IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x)) :
    Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1) := by
  obtain ⟨α, hαf, hαg⟩ := hfl.exists_common_isInsensitive hgl
  rcases mixture_subexp_middle_and_neg_bounds hf hg hfl hgl hp hmix hαf hαg with
    ⟨hmid_ss, hneg_ss⟩
  rcases sum_nonneg_pos_integrable_R hf hg hfl hgl with ⟨hs_nn, hs_pos, _⟩
  have hrem := cross_integrals_zero_of_sum_bounds hf hg hfl hgl hs_nn hs_pos hmid_ss hneg_ss
  have hsum := (tendsto_center_sum_div_add_R hf hg hfl hgl hαf hαg).add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hs_pos,
    eventually_integrable_convolution_integrand hf hg hfl hgl] with x hα_pos hα_half hsx hint
  rw [convolution_five_regions hint hα_pos.le hα_half.le]
  field_simp [hsx.ne']; ring

private lemma isAlmostDecreasing_sum_of_mixture
    (hf : IsProbDensity f) (hg : IsProbDensity g) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hm_ald : IsAlmostDecreasing (fun x ↦ p * f x + (1 - p) * g x)) :
    IsAlmostDecreasing (fun x ↦ f x + g x) := by
  let c : ℝ := min p (1 - p)
  have hc : 0 < c := lt_min hp.1 (sub_pos.mpr hp.2)
  rcases isAlmostDecreasing_iff.mp hm_ald with ⟨_, x₀, hx₀, K, hK, hbd⟩
  refine isAlmostDecreasing_iff.mpr ⟨fun x ↦ add_nonneg (hf.nonneg x) (hg.nonneg x),
    x₀, hx₀, K / c, div_pos hK hc, fun x hx y hy ↦ ?_⟩
  have hcm : c * (f (x + y) + g (x + y)) ≤ p * f (x + y) + (1 - p) * g (x + y) := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (hf.nonneg (x + y)),
      mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (hg.nonneg (x + y))]
  have hmx_le : p * f x + (1 - p) * g x ≤ f x + g x := by
    nlinarith [hp.1, hp.2, hf.nonneg x, hg.nonneg x]
  calc f (x + y) + g (x + y)
      = c⁻¹ * (c * (f (x + y) + g (x + y))) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * (p * f (x + y) + (1 - p) * g (x + y)) :=
        mul_le_mul_of_nonneg_left hcm (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * (K * (p * f x + (1 - p) * g x)) :=
        mul_le_mul_of_nonneg_left (hbd x hx y hy) (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * (K * (f x + g x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmx_le hK.le) (inv_nonneg.mpr hc.le)
    _ = (K / c) * (f x + g x) := by ring

/-- **Forward direction of two-sided mixture–convolution equivalence**: if `f, g ∈ ℒ` are
probability densities on `ℝ`, `p * f + (1 - p) * g ∈ 𝒮` for some `p ∈ (0, 1)`, and either
`p * f + (1 - p) * g ∈ 𝒟` or `(f ⋆ g) x ≤ C * (f x + g x)` eventually as `x → -∞` for some
`0 < C`, then `f ⋆ g ∈ 𝒮`. -/
theorem lem_conv_sum_R_subexp_of_mixture
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hmix : IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x))
    (hcond : IsAlmostDecreasing (fun x ↦ p * f x + (1 - p) * g x) ∨
      ∃ C > 0, ∀ᶠ x in atBot, (f ⋆ g) x ≤ C * (f x + g x)) :
    IsSubexpDensity (f ⋆ g) := by
  have hasymp := lem_conv_sum_R_asymp_of_mixture hf hg hfl hgl hp hmix
  have hfg_prob := isProbDensity_convolution hf hg
  have hfg_lt := hfl.convolution hgl hf hg
  obtain ⟨α, hαf, hαg, hαfg⟩ := hfl.exists_common_isInsensitive_three hgl hfg_lt
  rcases mixture_subexp_middle_and_neg_bounds hf hg hfl hgl hp hmix hαf hαg with
    ⟨hmid_ss, hneg_ss⟩
  rcases sum_nonneg_pos_integrable_R hf hg hfl hgl with ⟨hs_nn, hs_pos, hint_ss⟩
  have hint_conv := eventually_integrable_convolution_integrand hfg_prob hfg_prob hfg_lt hfg_lt
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs_pos.and
    (hasymp.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))))
  have hbounds_top : ∀ t ≥ M,
      (1 / 2 : ℝ) * (f t + g t) ≤ (f ⋆ g) t ∧ (f ⋆ g) t ≤ 2 * (f t + g t) := fun t ht ↦ by
    rcases hM t ht with ⟨hst, hdist⟩; rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨(le_div_iff₀ hst).mp (by linarith), (div_le_iff₀ hst).mp (by linarith)⟩
  have hmid_conv := tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Icc)
    hfg_prob.nonneg hfg_prob.nonneg hs_nn hs_nn hfg_prob.nonneg hs_pos
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2) hmid_ss
    ((hαfg.tendsto_atTop.eventually (eventually_ge_atTop M)).mono fun x hαM y hy ↦ by
      calc (f ⋆ g) (x - y) * (f ⋆ g) y
          ≤ (2 * (f (x - y) + g (x - y))) * (2 * (f y + g y)) :=
            mul_le_mul (hbounds_top (x - y) (by linarith [hαM, hy.2])).2
              (hbounds_top y (hαM.trans hy.1)).2 (hfg_prob.nonneg y)
              (mul_nonneg zero_le_two (hs_nn _))
        _ = 4 * ((f (x - y) + g (x - y)) * (f y + g y)) := by ring)
    ((eventually_ge_atTop M).mono fun x hxM ↦ (hbounds_top x hxM).1) hint_conv hint_ss
  rcases hcond with hm_ald | ⟨C, hC_pos, hbot⟩
  · exact (isSubexpDensity_iff_middle_integral_of_isAlmostDecreasing hfg_prob hfg_lt
      (IsAlmostDecreasing.of_isEquivalent hfg_prob.nonneg
        (isAlmostDecreasing_sum_of_mixture hf hg hp hm_ald) one_pos hasymp) hαfg).mpr hmid_conv
  · obtain ⟨B, hB⟩ := eventually_atBot.mp hbot
    refine (isSubexpDensity_iff_middle_and_neg_integral hfg_prob hfg_lt hαfg).mpr ⟨hmid_conv,
      tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Iic)
        hfg_prob.nonneg hfg_prob.nonneg hs_nn hs_nn hfg_prob.nonneg hs_pos
        (by positivity : 0 ≤ 2 * C) (by norm_num : (0 : ℝ) < 1 / 2) hneg_ss ?_
        ((eventually_ge_atTop M).mono fun x hxM ↦ (hbounds_top x hxM).1) hint_conv hint_ss⟩
    filter_upwards [eventually_ge_atTop M,
      hαfg.tendsto_atTop.eventually (eventually_ge_atTop (max 0 (-B)))] with x hxM hαB y hy
    have hα_nn : 0 ≤ α x := (le_max_left 0 (-B)).trans hαB
    have hy_le_B : y ≤ B := by linarith [mem_Iic.mp hy, (le_max_right 0 (-B)).trans hαB]
    calc (f ⋆ g) (x - y) * (f ⋆ g) y
        ≤ (2 * (f (x - y) + g (x - y))) * (C * (f y + g y)) :=
          mul_le_mul (hbounds_top (x - y) (by linarith [mem_Iic.mp hy])).2 (hB y hy_le_B)
            (hfg_prob.nonneg y) (mul_nonneg zero_le_two (hs_nn _))
      _ = (2 * C) * ((f (x - y) + g (x - y)) * (f y + g y)) := by ring

private lemma conv_subexp_sum_bounds
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hconv : IsSubexpDensity (f ⋆ g))
    (hcond : IsAlmostDecreasing (f ⋆ g) ∨
      ∃ C > 0, ∀ᶠ x in atBot, C * (f x + g x) ≤ (f ⋆ g) x)
    {α : ℝ → ℝ} (hαfg : IsInsensitive (f ⋆ g) α) :
    Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x),
      (f (x - y) + g (x - y)) * (f y + g y)) / (f ⋆ g) x) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ (∫ y in Iic (-α x),
      (f (x - y) + g (x - y)) * (f y + g y)) / (f ⋆ g) x) atTop (𝓝 0) := by
  have hfg_prob := isProbDensity_convolution hf hg
  have hfg_lt := (isSubexpDensity_iff.mp hconv).2.1
  rcases (isSubexpDensity_iff_middle_and_neg_integral hfg_prob hfg_lt hαfg).mp hconv with
    ⟨hmid_conv, hneg_conv⟩
  rcases sum_nonneg_pos_integrable_R hf hg hfl hgl with ⟨hs_nn, hs_pos, hint_ss⟩
  have hint_conv := eventually_integrable_convolution_integrand hfg_prob hfg_prob hfg_lt hfg_lt
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs_pos.and
    (eventually_le_convolution_div_add hf hg hfl hgl (by norm_num : (0 : ℝ) < 1 / 2)))
  have hs_le_conv : ∀ t ≥ M, f t + g t ≤ 2 * (f ⋆ g) t := fun t ht ↦ by
    rcases hM t ht with ⟨hst, hrat⟩; linarith [(le_div_iff₀ hst).mp hrat]
  refine ⟨tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Icc)
      hs_nn hs_nn hfg_prob.nonneg hfg_prob.nonneg hfg_prob.nonneg hfg_lt.eventually_pos
      (by norm_num : (0 : ℝ) ≤ 4) one_pos hmid_conv
      ((hαfg.tendsto_atTop.eventually (eventually_ge_atTop M)).mono fun x hαM y hy ↦ by
        calc (f (x - y) + g (x - y)) * (f y + g y)
            ≤ (2 * (f ⋆ g) (x - y)) * (2 * (f ⋆ g) y) :=
              mul_le_mul (hs_le_conv (x - y) (by linarith [hαM, hy.2]))
                (hs_le_conv y (hαM.trans hy.1)) (hs_nn y)
                (mul_nonneg zero_le_two (hfg_prob.nonneg _))
          _ = 4 * ((f ⋆ g) (x - y) * (f ⋆ g) y) := by ring)
      (Eventually.of_forall fun _ ↦ by simp) hint_ss hint_conv, ?_⟩
  rcases hcond with hfg_ald | ⟨C, hC_pos, hbot⟩
  · rcases isAlmostDecreasing_iff.mp hfg_ald with ⟨_, x₀, _, K, _, hbd⟩
    have hs_int : Integrable (fun y ↦ f y + g y) volume := hf.integrable.add hg.integrable
    have htail : Tendsto (fun x ↦ (2 * K) * ∫ y in Iic (-α x), (f y + g y)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_setIntegral_Iic_neg_zero hs_int hαfg.tendsto_atTop).const_mul (2 * K)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun x ↦ div_nonneg
        (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ mul_nonneg (hs_nn _) (hs_nn _))
        (hfg_prob.nonneg x)) ?_
    filter_upwards [eventually_gt_atTop x₀, eventually_ge_atTop M,
      hαfg.eventually_pos_alpha, hfg_lt.eventually_pos, hint_ss] with
      x hx_x0 hxM hα_pos hfgx hint_ss_x
    have hpt : ∀ y ∈ Iic (-α x),
        (f (x - y) + g (x - y)) * (f y + g y) ≤ (2 * K * (f ⋆ g) x) * (f y + g y) :=
      fun y hy ↦ by
        have h1 := hs_le_conv (x - y) (by linarith [mem_Iic.mp hy])
        have h2 : (f ⋆ g) (x - y) ≤ K * (f ⋆ g) x := by
          simpa only [sub_eq_add_neg] using hbd x hx_x0 (-y) (by linarith [mem_Iic.mp hy])
        exact mul_le_mul_of_nonneg_right (by linarith) (hs_nn y)
    rw [div_le_iff₀ hfgx]
    calc ∫ y in Iic (-α x), (f (x - y) + g (x - y)) * (f y + g y)
        ≤ ∫ y in Iic (-α x), (2 * K * (f ⋆ g) x) * (f y + g y) :=
          setIntegral_mono_on hint_ss_x.integrableOn
            (hs_int.const_mul (2 * K * (f ⋆ g) x)).integrableOn measurableSet_Iic hpt
      _ = ((2 * K) * ∫ y in Iic (-α x), (f y + g y)) * (f ⋆ g) x := by
          rw [integral_const_mul]; ring
  · obtain ⟨B, hB⟩ := eventually_atBot.mp hbot
    refine tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Iic)
      hs_nn hs_nn hfg_prob.nonneg hfg_prob.nonneg hfg_prob.nonneg hfg_lt.eventually_pos
      (by positivity : 0 ≤ 2 / C) one_pos hneg_conv ?_
      (Eventually.of_forall fun _ ↦ by simp) hint_ss hint_conv
    filter_upwards [eventually_ge_atTop M,
      hαfg.tendsto_atTop.eventually (eventually_ge_atTop (max 0 (-B)))] with x hxM hαB y hy
    have hα_nn : 0 ≤ α x := (le_max_left 0 (-B)).trans hαB
    have hy_le_B : y ≤ B := by linarith [mem_Iic.mp hy, (le_max_right 0 (-B)).trans hαB]
    have h2 : f y + g y ≤ C⁻¹ * (f ⋆ g) y := by
      calc f y + g y = C⁻¹ * (C * (f y + g y)) := by field_simp [hC_pos.ne']
        _ ≤ C⁻¹ * (f ⋆ g) y := mul_le_mul_of_nonneg_left (hB y hy_le_B) (inv_nonneg.mpr hC_pos.le)
    calc (f (x - y) + g (x - y)) * (f y + g y)
        ≤ (2 * (f ⋆ g) (x - y)) * (C⁻¹ * (f ⋆ g) y) :=
          mul_le_mul (hs_le_conv (x - y) (by linarith [mem_Iic.mp hy])) h2 (hs_nn y)
            (mul_nonneg zero_le_two (hfg_prob.nonneg _))
      _ = (2 / C) * ((f ⋆ g) (x - y) * (f ⋆ g) y) := by ring

/-- **Converse direction of two-sided mixture–convolution equivalence**: if `f, g ∈ ℒ` are
probability densities on `ℝ`, `f ⋆ g ∈ 𝒮`, and either `f ⋆ g ∈ 𝒟` or
`C * (f x + g x) ≤ (f ⋆ g) x` eventually as `x → -∞` for some `0 < C`, then
`(f ⋆ g) x / (f x + g x) → 1` as `x → ∞` and the midpoint mixture `(1 / 2) * (f + g)` belongs to
`𝒮`. -/
theorem lem_conv_sum_R_of_conv
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hconv : IsSubexpDensity (f ⋆ g))
    (hcond : IsAlmostDecreasing (f ⋆ g) ∨
      ∃ C > 0, ∀ᶠ x in atBot, C * (f x + g x) ≤ (f ⋆ g) x) :
    Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1) ∧
      IsSubexpDensity (fun x ↦ (1 / 2 : ℝ) * (f x + g x)) := by
  have hfg_prob := isProbDensity_convolution hf hg
  have hfg_lt := (isSubexpDensity_iff.mp hconv).2.1
  obtain ⟨α, hαf, hαg, hαfg⟩ := hfl.exists_common_isInsensitive_three hgl hfg_lt
  rcases conv_subexp_sum_bounds hf hg hfl hgl hconv hcond hαfg with ⟨hmid_ss_conv, hneg_ss_conv⟩
  rcases sum_nonneg_pos_integrable_R hf hg hfl hgl with ⟨_, hs_pos, _⟩
  let hHalf : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (f x + g x)
  have hHalf_eq : hHalf = fun x ↦ (1 / 2 : ℝ) * f x + (1 - 1 / 2 : ℝ) * g x :=
    funext fun _ ↦ by dsimp only [hHalf]; ring
  let rem : ℝ → ℝ := fun x ↦
    (∫ y in Iic (-α x), f (x - y) * g y) +
    (∫ y in Icc (α x) (x - α x), f (x - y) * g y) +
    (∫ y in Iic (-α x), g (x - y) * f y)
  have hrem_div : Tendsto (fun x ↦ rem x / (f ⋆ g) x) atTop (𝓝 0) :=
    cross_integrals_zero_of_sum_bounds hf hg hfl hgl hfg_prob.nonneg hfg_lt.eventually_pos
      hmid_ss_conv hneg_ss_conv
  have hden : Tendsto (fun x ↦ 1 - rem x / (f ⋆ g) x) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem_div
  have hasymp : Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1) := by
    have hdiv := (tendsto_center_sum_div_add_R hf hg hfl hgl hαf hαg).div hden one_ne_zero
    rw [div_one] at hdiv
    refine (hdiv.congr fun _ ↦ rfl).congr' ?_
    filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hs_pos,
      hfg_lt.eventually_pos, eventually_integrable_convolution_integrand hf hg hfl hgl,
      hden.eventually (Ioi_mem_nhds zero_lt_one)] with x hα_pos hα_half hsx hfgx hint hden_pos
    have hdecomp := convolution_five_regions hint hα_pos.le hα_half.le
    have hden_ne : 1 - rem x / (f ⋆ g) x ≠ 0 := hden_pos.ne'
    have hsub_ne : (f ⋆ g) x - rem x ≠ 0 := fun h0 ↦
      hden_ne (by rw [show rem x = (f ⋆ g) x by linarith, div_self hfgx.ne', sub_self])
    have hsub : (∫ y in Icc (-α x) (α x), f (x - y) * g y) +
        (∫ y in Icc (-α x) (α x), g (x - y) * f y) = (f ⋆ g) x - rem x := by
      dsimp only [rem]; linarith
    rw [Pi.div_apply, hsub]
    field_simp [hsx.ne', hfgx.ne', hden_ne, hsub_ne]
  have hhalf_int : ∀ {S : ℝ → Set ℝ},
      Tendsto (fun x ↦ (∫ y in S x,
        (f (x - y) + g (x - y)) * (f y + g y)) / (f ⋆ g) x) atTop (𝓝 0) →
      Tendsto (fun x ↦ (∫ y in S x, hHalf (x - y) * hHalf y) / hHalf x) atTop (𝓝 0) := by
    intro S hs_lim
    have hprod : Tendsto (fun x ↦ (1 / 2 : ℝ) *
        (((∫ y in S x, (f (x - y) + g (x - y)) * (f y + g y)) / (f ⋆ g) x) *
          ((f ⋆ g) x / (f x + g x)))) atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using (hs_lim.mul hasymp).const_mul (1 / 2 : ℝ)
    refine hprod.congr' ?_
    filter_upwards [hs_pos, hfg_lt.eventually_pos] with x hsx hfgx
    have hInt : ∫ y in S x, hHalf (x - y) * hHalf y =
        (1 / 4 : ℝ) * ∫ y in S x, (f (x - y) + g (x - y)) * (f y + g y) := by
      rw [← integral_const_mul]; congr 1 with y; dsimp only [hHalf]; ring
    rw [hInt]; dsimp only [hHalf]; field_simp [hsx.ne', hfgx.ne']; ring
  have hHalf_prob : IsProbDensity hHalf :=
    hHalf_eq ▸ isProbDensity_convex_comb hf hg (by norm_num) (by norm_num)
  have hHalf_lt : IsLongTailedFn hHalf := hHalf_eq ▸ hfl.convex_comb hgl (by norm_num)
  have hHalf_ins : IsInsensitive hHalf α :=
    hHalf_eq ▸ hαf.convex_comb hαg hf.nonneg hg.nonneg (by norm_num)
  exact ⟨hasymp, (isSubexpDensity_iff_middle_and_neg_integral hHalf_prob hHalf_lt hHalf_ins).mpr
    ⟨hhalf_int hmid_ss_conv, hhalf_int hneg_ss_conv⟩⟩

/-- **Two-sided mixture–convolution equivalence criterion**: if `f, g ∈ ℒ` are probability
densities on `ℝ` and either `f ⋆ g ∈ 𝒟` or `f ⋆ g` is comparable to `f + g` as `x → -∞`, then a
strict convex mixture `p * f + (1 - p) * g` belongs to `𝒮` for some `p ∈ (0, 1)` if and only if
`f ⋆ g ∈ 𝒮`. -/
theorem remark_conv_sum_R_iff
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hcond : IsAlmostDecreasing (f ⋆ g) ∨
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ x in atBot,
        c₁ * (f x + g x) ≤ (f ⋆ g) x ∧ (f ⋆ g) x ≤ c₂ * (f x + g x))) :
    (∃ p ∈ Ioo (0 : ℝ) 1, IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x)) ↔
      IsSubexpDensity (f ⋆ g) := by
  constructor
  · rintro ⟨p, hp, hmix⟩
    rcases hcond with hfg_ald | ⟨_, _, c₂, hc₂_pos, hbot⟩
    · have hasymp := lem_conv_sum_R_asymp_of_mixture hf hg hfl hgl hp hmix
      have hinv := hasymp.inv₀ one_ne_zero; rw [inv_one] at hinv
      rcases isAlmostDecreasing_iff.mp (IsAlmostDecreasing.of_isEquivalent
        (fun x ↦ add_nonneg (hf.nonneg x) (hg.nonneg x)) hfg_ald one_pos
        (hinv.congr fun x ↦ inv_div ((f ⋆ g) x) (f x + g x))) with ⟨_, x₀, hx₀, K, hK, hbd⟩
      let c : ℝ := min p (1 - p)
      have hc : 0 < c := lt_min hp.1 (sub_pos.mpr hp.2)
      refine lem_conv_sum_R_subexp_of_mixture hf hg hfl hgl hp hmix (Or.inl <|
        isAlmostDecreasing_iff.mpr ⟨(isProbDensity_convex_comb hf hg hp.1.le hp.2.le).nonneg,
          x₀, hx₀, K / c, div_pos hK hc, fun x hx y hy ↦ ?_⟩)
      have hle1 : p * f (x + y) + (1 - p) * g (x + y) ≤ f (x + y) + g (x + y) := by
        nlinarith [hp.1, hp.2, hf.nonneg (x + y), hg.nonneg (x + y)]
      have hle2 : c * (f x + g x) ≤ p * f x + (1 - p) * g x := by
        linarith [mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (hf.nonneg x),
          mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (hg.nonneg x)]
      calc p * f (x + y) + (1 - p) * g (x + y)
          ≤ K * (f x + g x) := hle1.trans (hbd x hx y hy)
        _ = (K / c) * (c * (f x + g x)) := by field_simp [hc.ne']
        _ ≤ (K / c) * (p * f x + (1 - p) * g x) :=
            mul_le_mul_of_nonneg_left hle2 (div_pos hK hc).le
    · exact lem_conv_sum_R_subexp_of_mixture hf hg hfl hgl hp hmix
        (Or.inr ⟨c₂, hc₂_pos, hbot.mono fun _ h ↦ h.2⟩)
  · intro hconv
    have hcond' : IsAlmostDecreasing (f ⋆ g) ∨
        ∃ C > 0, ∀ᶠ x in atBot, C * (f x + g x) ≤ (f ⋆ g) x :=
      hcond.imp id fun ⟨c₁, hc₁_pos, _, _, hbot⟩ ↦ ⟨c₁, hc₁_pos, hbot.mono fun _ h ↦ h.1⟩
    exact ⟨1 / 2, by norm_num, (show (fun x ↦ (1 / 2 : ℝ) * f x + (1 - 1 / 2 : ℝ) * g x) =
      fun x ↦ (1 / 2 : ℝ) * (f x + g x) from funext fun _ ↦ by ring) ▸
        (lem_conv_sum_R_of_conv hf hg hfl hgl hconv hcond').2⟩

end TwoSidedMixtureConvolution

/-! ### 4. Two-Sided Tail-Dominance Preservation -/

section TwoSidedTailDominance

variable {f g α : ℝ → ℝ}

private lemma eventually_integrable_of_dom_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, Integrable (fun y ↦ f (x - y) * g y) volume := by
  obtain ⟨Mf, _, hMf⟩ := hfl.bounded_eventually hf
  have hmul : Tendsto (fun x ↦ (g x / f x) * f x) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdom.mul (hfl.tendsto_zero_of_isProbDensity hf)
  have hg_zero :=
    hmul.congr' (hfl.eventually_pos.mono fun x hfx ↦ div_mul_cancel₀ (g x) hfx.ne')
  exact eventually_integrable_convolution_integrand_of_bdd hf hg ⟨Mf, hMf⟩
    ⟨1, (hg_zero.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le⟩

private lemma tendsto_fourth_region_div_left_zero_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0))
    (hins : IsInsensitive f α) :
    Tendsto (fun x ↦ (∫ y in Icc (-α x) (α x), g (x - y) * f y) / f x) atTop (𝓝 0) := by
  have hIff := tendsto_setIntegral_Icc_insensitive hf hins hf.measurable hf.nonneg
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp (hfl.eventually_pos.and (hdom.eventually (Iio_mem_nhds hδ)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp (((((eventually_ge_atTop (2 * M)).and
    hins.eventually_lt_half).and hfl.eventually_pos).and
    (eventually_integrable_convolution_integrand hf hf hfl hfl)).and
    (hIff.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))))
  refine ⟨X, fun x hx ↦ ?_⟩
  rcases hX x hx with ⟨⟨⟨⟨hxM, hα_half⟩, hfx⟩, hint_ff⟩, hIff_lt⟩
  have hpt : ∀ y ∈ Icc (-α x) (α x), g (x - y) * f y ≤ δ * (f (x - y) * f y) := fun y hy ↦ by
    have hxy := hM (x - y) (by linarith [hy.2, hα_half, hxM])
    calc g (x - y) * f y
        ≤ (δ * f (x - y)) * f y :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hxy.1).mp hxy.2.le) (hf.nonneg y)
      _ = δ * (f (x - y) * f y) := by ring
  have hint_gf : IntegrableOn (fun y ↦ g (x - y) * f y) (Icc (-α x) (α x)) volume := by
    refine (hint_ff.const_mul δ).integrableOn.mono'
      (((hg.measurable.comp (measurable_const.sub measurable_id)).mul
        hf.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hg.nonneg _) (hf.nonneg _))]; exact hpt y hy
  have hint_le : ∫ y in Icc (-α x) (α x), g (x - y) * f y ≤
      δ * ∫ y in Icc (-α x) (α x), f (x - y) * f y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_gf (hint_ff.const_mul δ).integrableOn measurableSet_Icc hpt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ mul_nonneg (hg.nonneg _) (hf.nonneg _)) hfx.le)]
  calc (∫ y in Icc (-α x) (α x), g (x - y) * f y) / f x
      ≤ δ * ((∫ y in Icc (-α x) (α x), f (x - y) * f y) / f x) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hint_le hfx.le
    _ < δ * 2 := mul_lt_mul_of_pos_left hIff_lt hδ
    _ < ε := by dsimp only [δ]; linarith

private lemma tendsto_fifth_region_div_left_zero_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) (hins : IsInsensitive f α) :
    Tendsto (fun x ↦ (∫ y in Iic (-α x), g (x - y) * f y) / f x) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hfl.eventually_pos.and
    (hdom.eventually (Iio_mem_nhds zero_lt_one)))
  refine tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Iic)
    hg.nonneg hf.nonneg hf.nonneg hf.nonneg hf.nonneg hfl.eventually_pos zero_le_one one_pos
    (tendsto_neg_tail_convolution_div_zero_of_isAlmostDecreasing
      hf hf hfd hins.tendsto_atTop hfl.eventually_pos)
    ?_ (Eventually.of_forall fun _ ↦ by simp)
    ((eventually_integrable_of_dom_R hf hg hfl hdom).mono fun x hint ↦
      (hint.comp_sub_left x).congr
        (Eventually.of_forall fun _ ↦ by dsimp; rw [sub_sub_cancel, mul_comm]))
    (eventually_integrable_convolution_integrand hf hf hfl hfl)
  filter_upwards [eventually_ge_atTop M, hins.eventually_pos_alpha] with x hxM hα_pos y hy
  rcases hM (x - y) (by linarith [mem_Iic.mp hy]) with ⟨hf_xy, hrat⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hf_xy).mp hrat.le)
    (hf.nonneg y)

private lemma tendsto_conv_div_left_of_middle_zero_R
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) (hins : IsInsensitive f α)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) := by
  have h1 := tendsto_neg_tail_convolution_div_zero_of_isAlmostDecreasing
    hf hg hfd hins.tendsto_atTop hfl.eventually_pos
  have h2 := tendsto_setIntegral_Icc_insensitive hg hins hf.measurable hf.nonneg
  have h4 := tendsto_fourth_region_div_left_zero_R hf hg hfl hdom hins
  have h5 := tendsto_fifth_region_div_left_zero_R hf hg hfl hfd hdom hins
  have hsum := (((h1.add h2).add hmid).add h4).add h5
  simp only [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hins.eventually_pos_alpha, hins.eventually_lt_half,
    eventually_integrable_of_dom_R hf hg hfl hdom] with x hα_pos hα_half hint
  rw [convolution_five_regions hint hα_pos.le hα_half.le, add_div, add_div, add_div, add_div]

private lemma lem_conv_two_sided_asymp_of_subexp
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) (hfs : IsSubexpDensity f) :
    Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) := by
  obtain ⟨α, hins⟩ := hfl.exists_isInsensitive
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hfl.eventually_pos.and
    (hdom.eventually (Iio_mem_nhds zero_lt_one)))
  refine tendsto_conv_div_left_of_middle_zero_R hf hg hfl hfd hdom hins <|
    tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Icc)
      hf.nonneg hg.nonneg hf.nonneg hf.nonneg hf.nonneg hfl.eventually_pos zero_le_one one_pos
      (((isSubexpDensity_iff_middle_and_neg_integral hf hfl hins).mp hfs).1) ?_
      (Eventually.of_forall fun _ ↦ by simp) (eventually_integrable_of_dom_R hf hg hfl hdom)
      (eventually_integrable_convolution_integrand hf hf hfl hfl)
  filter_upwards [hins.tendsto_atTop.eventually (eventually_ge_atTop M)] with x hαM y hy
  rcases hM y (hαM.trans hy.1) with ⟨hfy, hrat⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_left ((div_le_one hfy).mp hrat.le)
    (hf.nonneg (x - y))

private lemma lem_conv_two_sided_left_of_subexp
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) (hfg : IsSubexpDensity (f ⋆ g)) :
    IsSubexpDensity f := by
  have hfg_prob := isProbDensity_convolution hf hg
  have hfg_lt := (isSubexpDensity_iff.mp hfg).2.1
  have hint := eventually_integrable_of_dom_R hf hg hfl hdom
  have hdiv_le : ∀ᶠ x in atTop, f x / (f ⋆ g) x ≤ 2 := by
    simpa only [one_add_one_eq_two] using eventually_div_convolution_le_left hfl hg hint zero_lt_one
  obtain ⟨α, hαf, hαh⟩ := hfl.exists_common_isInsensitive hfg_lt
  have h1 := tendsto_neg_tail_convolution_div_zero_of_isAlmostDecreasing
    hf hg hfd hαf.tendsto_atTop hfl.eventually_pos
  have h2 := tendsto_setIntegral_Icc_insensitive hg hαf hf.measurable hf.nonneg
  have h4 := tendsto_fourth_region_div_left_zero_R hf hg hfl hdom hαf
  have h5 := tendsto_fifth_region_div_left_zero_R hf hg hfl hfd hdom hαf
  let outer : ℝ → ℝ := fun x ↦ (∫ y in Iic (-α x), f (x - y) * g y) +
    (∫ y in Icc (-α x) (α x), g (x - y) * f y) + (∫ y in Iic (-α x), g (x - y) * f y)
  have h145 : Tendsto (fun x ↦ outer x / f x) atTop (𝓝 0) := by
    have hsum := (h1.add h4).add h5; rw [add_zero, add_zero] at hsum
    exact hsum.congr fun _ ↦ by dsimp only [outer]; ring
  have hI145 : Tendsto (fun x ↦ (f x / (f ⋆ g) x) * (outer x / f x)) atTop (𝓝 0) := by
    have hub : Tendsto (fun x ↦ 2 * (outer x / f x)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h145.const_mul 2
    have hsum_nn : ∀ x, 0 ≤ outer x / f x := fun x ↦ div_nonneg (add_nonneg (add_nonneg
      (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ mul_nonneg (hg.nonneg _) (hf.nonneg _)))
      (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ mul_nonneg (hg.nonneg _) (hf.nonneg _)))
      (hf.nonneg x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun x ↦
        mul_nonneg (div_nonneg (hf.nonneg x) (hfg_prob.nonneg x)) (hsum_nn x))
      (hdiv_le.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (hsum_nn x))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((hfl.eventually_pos.and hfg_lt.eventually_pos).and
    (hdom.eventually (Iio_mem_nhds zero_lt_one))).and hdiv_le)
  have hI3 := tendsto_setIntegral_div_zero_of_dom (fun _ ↦ measurableSet_Icc)
    hf.nonneg hg.nonneg hfg_prob.nonneg hfg_prob.nonneg hfg_prob.nonneg hfg_lt.eventually_pos
    (by norm_num : (0 : ℝ) ≤ 4) one_pos
    (((isSubexpDensity_iff_middle_and_neg_integral hfg_prob hfg_lt hαh).mp hfg).1)
    ((hαf.tendsto_atTop.eventually (eventually_ge_atTop M)).mono fun x hαM y hy ↦ by
      rcases hM (x - y) (by linarith [hαM, hy.2]) with ⟨⟨⟨_, hfg_xy⟩, _⟩, hle_xy⟩
      rcases hM y (hαM.trans hy.1) with ⟨⟨⟨hfy, hfg_y⟩, hdom_y⟩, hle_y⟩
      calc f (x - y) * g y
          ≤ (2 * (f ⋆ g) (x - y)) * (2 * (f ⋆ g) y) :=
            mul_le_mul ((div_le_iff₀ hfg_xy).mp hle_xy)
              (((div_le_one hfy).mp hdom_y.le).trans ((div_le_iff₀ hfg_y).mp hle_y))
              (hg.nonneg y) (mul_nonneg zero_le_two (hfg_prob.nonneg (x - y)))
        _ = 4 * ((f ⋆ g) (x - y) * (f ⋆ g) y) := by ring)
    (Eventually.of_forall fun _ ↦ by simp) hint
    (eventually_integrable_convolution_integrand hfg_prob hfg_prob hfg_lt hfg_lt)
  have hnum : Tendsto (fun x ↦ 1 - (f x / (f ⋆ g) x) * (outer x / f x) -
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f ⋆ g) x) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hI145).sub hI3
  have hfh : Tendsto (fun x ↦ f x / (f ⋆ g) x) atTop (𝓝 1) := by
    have hdiv := hnum.div h2 one_ne_zero; rw [div_one] at hdiv
    refine (hdiv.congr fun _ ↦ rfl).congr' ?_
    filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hfl.eventually_pos,
      hfg_lt.eventually_pos, hint, h2.eventually (Ioi_mem_nhds zero_lt_one)] with
      x hα_pos hα_half hfx hfgx hint_x h2_pos
    have hdecomp := convolution_five_regions hint_x hα_pos.le hα_half.le
    have h2_ne : (∫ y in Icc (-α x) (α x), f (x - y) * g y) / f x ≠ 0 := h2_pos.ne'
    have hInt2_ne : ∫ y in Icc (-α x) (α x), f (x - y) * g y ≠ 0 :=
      fun h0 ↦ h2_ne (by rw [h0, zero_div])
    rw [Pi.div_apply, div_eq_iff h2_ne]; dsimp only [outer]
    field_simp [hfx.ne', hfgx.ne', hInt2_ne]; linarith
  have hinv := hfh.inv₀ one_ne_zero; rw [inv_one] at hinv
  exact IsSubexpDensity.of_isEquivalent_of_isAlmostDecreasing hfg_prob hf hfg
    (IsAlmostDecreasing.of_isEquivalent hfg_prob.nonneg hfd one_pos
      (hinv.congr fun x ↦ inv_div (f x) ((f ⋆ g) x))) one_pos hfh

/-- **Two-sided tail-dominance preservation of $\mathcal{S}$**: if `f` and `g` are probability
densities on `ℝ` with `f ∈ ℒ ∩ 𝒟` and `g x / f x → 0` as `x → ∞`, then `f ∈ 𝒮` holds if and only
if `f ⋆ g ∈ 𝒮`; moreover, when `f ∈ 𝒮`, `(f ⋆ g) x / f x → 1` as `x → ∞`. -/
theorem lem_conv_two_sided_i
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) :
    (IsSubexpDensity f ↔ IsSubexpDensity (f ⋆ g)) ∧
    (IsSubexpDensity f → Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1)) := by
  refine ⟨⟨fun hfs ↦ ?_, lem_conv_two_sided_left_of_subexp hf hg hfl hfd hdom⟩,
    lem_conv_two_sided_asymp_of_subexp hf hg hfl hfd hdom⟩
  exact IsSubexpDensity.of_isEquivalent_of_isAlmostDecreasing hf (isProbDensity_convolution hf hg)
    hfs hfd one_pos (lem_conv_two_sided_asymp_of_subexp hf hg hfl hfd hdom hfs)

/-- **Two-sided tail-dominance preservation of $\mathcal{L} \cap \mathcal{S}^c$**: if `f` and `g`
are probability densities on `ℝ` with `f ∈ ℒ ∩ 𝒟`, `g x / f x → 0` as `x → ∞`, and the middle
integral `(∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x` vanishes for an insensitivity
function `α` of `f`, then `f ∈ ℒ ∩ 𝒮^c` holds if and only if `f ⋆ g ∈ ℒ ∩ 𝒮^c`, and
`(f ⋆ g) x / f x → 1` as `x → ∞`. -/
theorem lem_conv_two_sided_ii
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) {α : ℝ → ℝ} (hins : IsInsensitive f α)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x) atTop (𝓝 0)) :
    ((IsLongTailedFn f ∧ ¬ IsSubexpDensity f) ↔
      (IsLongTailedFn (f ⋆ g) ∧ ¬ IsSubexpDensity (f ⋆ g))) ∧
    Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) := by
  have hasymp := tendsto_conv_div_left_of_middle_zero_R hf hg hfl hfd hdom hins hmid
  have hfg_prob := isProbDensity_convolution hf hg
  have hfg_lt :=
    IsLongTailedFn.of_isEquivalent hfg_prob.measurable hfg_prob.nonneg hfl one_pos hasymp
  have hiff := (lem_conv_two_sided_i hf hg hfl hfd hdom).1
  exact ⟨⟨fun ⟨_, hnf⟩ ↦ ⟨hfg_lt, fun hfg ↦ hnf (hiff.mpr hfg)⟩,
    fun ⟨_, hnh⟩ ↦ ⟨hfl, fun hf' ↦ hnh (hiff.mp hf')⟩⟩, hasymp⟩

end TwoSidedTailDominance

/-! ### 5. Exponential-Tilt Equivalence Between $\mathcal{S}$ and $\mathcal{S}_\gamma$ -/

section ExponentialTiltEquivalence

variable {f g : ℝ → ℝ}

private lemma exp_neg_mul_conv_eq {γ : ℝ} (f g : ℝ → ℝ) :
    (fun z ↦ Real.exp (-γ * z) * (f ⋆ g) z) =
      ((fun u ↦ Real.exp (-γ * u) * f u) ⋆ (fun v ↦ Real.exp (-γ * v) * g v)) :=
  funext fun z ↦ by
    rw [convolution_eq_integral_sub, convolution_eq_integral_sub, ← integral_const_mul]
    congr 1 with y
    rw [show Real.exp (-γ * z) = Real.exp (-γ * (z - y)) * Real.exp (-γ * y) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

/-- **Exponential-tilt equivalence for long-tailed classes**: for any probability density `f` on
`ℝ`, `0 < γ`, and finite `(-γ)`-moment `∫ x, exp (-γ * x) * f x < ∞`, the Esscher exponential tilt
`expTilt γ f` belongs to `ℒ_γ` if and only if `f` belongs to `ℒ`. -/
theorem lem_exp_tilt_longTailed
    (hf : IsProbDensity f) {γ : ℝ} (hγ : 0 < γ)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) :
    IsLongTailedGamma γ (expTilt γ f) ↔ IsLongTailedFn f := by
  have hmom_pos : 0 < expMoment f (-γ) := expMoment_pos_of_isProbDensity hf hint
  have htilt_prob : IsProbDensity (expTilt γ f) := isProbDensity_expTilt hf hint
  have hratio : ∀ x y : ℝ,
      expTilt γ f (x - y) / expTilt γ f x = Real.exp (γ * y) * (f (x - y) / f x) := fun x y ↦ by
    rw [expTilt_def, expTilt_def, div_div_div_cancel_right₀ hmom_pos.ne', mul_div_mul_comm,
      ← Real.exp_sub, show -γ * (x - y) - -γ * x = γ * y by ring]
  constructor
  · intro htilt; refine isLongTailedFn_iff.mpr ⟨hf.measurable, hf.nonneg, fun y ↦ ?_⟩
    have hshift := (htilt.tendsto_shift y).const_mul (Real.exp (γ * y))⁻¹
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hshift
    exact hshift.congr fun x ↦ by rw [hratio x y, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  · intro hfl; refine isLongTailedGamma_of_tendsto_shift hγ.le htilt_prob.measurable
      htilt_prob.nonneg fun y ↦ ?_
    have hshift := ((isLongTailedFn_iff.mp hfl).2.2 y).const_mul (Real.exp (γ * y))
    rw [mul_one] at hshift; exact hshift.congr fun x ↦ (hratio x y).symm

/-- **Exponential-tilt equivalence for subexponential densities**: for any probability density `f`
on `ℝ`, `0 < γ`, and finite `(-γ)`-moment `∫ x, exp (-γ * x) * f x < ∞`, the Esscher exponential
tilt `expTilt γ f` belongs to `𝒮_γ` if and only if `f` belongs to `𝒮`. -/
theorem lem_exp_tilt_subexp
    (hf : IsProbDensity f) {γ : ℝ} (hγ : 0 < γ)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) :
    IsSubexpDensityGamma γ (expTilt γ f) ↔ IsSubexpDensity f := by
  have hmom_pos : 0 < expMoment f (-γ) := expMoment_pos_of_isProbDensity hf hint
  have htilt_prob : IsProbDensity (expTilt γ f) := isProbDensity_expTilt hf hint
  have hconv_self : ∀ x : ℝ,
      (expTilt γ f ⋆ expTilt γ f) x =
        (Real.exp (-γ * x) / (expMoment f (-γ)) ^ 2) * (f ⋆ f) x := fun x ↦ by
    rw [expTilt_convolution_eq hint hint x, expTilt_def, expMoment_def]
    have hmom_sq : ∫ z, Real.exp (-γ * z) * (f ⋆ f) z = (expMoment f (-γ)) ^ 2 := by
      rw [exp_neg_mul_conv_eq f f, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hint hint]
      simp [expMoment_def, sq]
    rw [hmom_sq]; ring
  have hratio_eq : ∀ x : ℝ,
      (expTilt γ f ⋆ expTilt γ f) x / (2 * expMoment (expTilt γ f) γ * expTilt γ f x) =
        (f ⋆ f) x / (2 * f x) := fun x ↦ by
    rw [hconv_self x, expMoment_expTilt_eq_inv hf, expTilt_def]
    field_simp [hmom_pos.ne', (Real.exp_pos (-γ * x)).ne']
  constructor
  · intro htilt_sub; rcases isSubexpDensityGamma_iff.mp htilt_sub with ⟨_, htilt_lt, _, htilt_conv⟩
    exact isSubexpDensity_iff.mpr ⟨hf, (lem_exp_tilt_longTailed hf hγ hint).mp htilt_lt,
      htilt_conv.congr hratio_eq⟩
  · intro hf_sub; rcases isSubexpDensity_iff.mp hf_sub with ⟨_, hfl, hf_conv⟩
    exact isSubexpDensityGamma_iff.mpr ⟨htilt_prob,
      (lem_exp_tilt_longTailed hf hγ hint).mpr hfl, integrable_exp_mul_expTilt hf γ,
      hf_conv.congr fun x ↦ (hratio_eq x).symm⟩

/-- **Convolution preservation of exponential-tilt subexponentiality**: for probability densities
`f` and `g` on `ℝ` with `0 < γ` and finite `(-γ)`-moments, `f ⋆ g ∈ 𝒮` holds if and only if
`expTilt γ f ⋆ expTilt γ g ∈ 𝒮_γ`. -/
theorem lem_exp_tilt_convolution_subexp
    (hf : IsProbDensity f) (hg : IsProbDensity g) {γ : ℝ} (hγ : 0 < γ)
    (hint_f : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume)
    (hint_g : Integrable (fun x ↦ Real.exp (-γ * x) * g x) volume) :
    IsSubexpDensity (f ⋆ g) ↔ IsSubexpDensityGamma γ (expTilt γ f ⋆ expTilt γ g) := by
  have hint_fg : Integrable (fun x ↦ Real.exp (-γ * x) * (f ⋆ g) x) volume :=
    exp_neg_mul_conv_eq f g ▸ hint_f.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hint_g
  rw [show expTilt γ f ⋆ expTilt γ g = expTilt γ (f ⋆ g) from
    funext (expTilt_convolution_eq hint_f hint_g)]
  exact (lem_exp_tilt_subexp (isProbDensity_convolution hf hg) hγ hint_fg).symm

end ExponentialTiltEquivalence

end Papers.arxiv_2308_16727
