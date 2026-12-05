module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Order.IntermediateValue

/-!
# Poisson Channel Asymptotics, Chernoff Tails, and Slope Inequalities

This module formalizes the analytic, probabilistic, and asymptotic estimates supporting the
capacity analysis of the Poisson optical intensity channel under an average-intensity constraint
under standard Lean axioms.

## Main declarations

- **Transcendental logarithmic roots**: `Papers.arxiv_2310_15756.transcendentalLogFun`,
  `Papers.arxiv_2310_15756.transcendentalLogRoot`,
  `Papers.arxiv_2310_15756.transcendentalLogRoot_spec`,
  `Papers.arxiv_2310_15756.transcendentalLogRoot_unique`,
  `Papers.arxiv_2310_15756.tendsto_transcendentalLogRoot_atTop`,
  `Papers.arxiv_2310_15756.tendsto_log_transcendentalLogRoot_div_log`, and
  `Papers.arxiv_2310_15756.tendsto_transcendentalLogRoot_div` (existence, uniqueness, strict
  monotonicity, divergence, and first-order asymptotics $u \sim \mathrm{rhs} / \log \mathrm{rhs}$
  of the root $u > \lambda$ to $(u - c)\log(u/\lambda) = \mathrm{rhs}$).
- **Poisson channel threshold asymptotics**: `Papers.arxiv_2310_15756.poissonEtaReal`,
  `Papers.arxiv_2310_15756.poissonEta`, `Papers.arxiv_2310_15756.poissonLowerEta0`,
  `Papers.arxiv_2310_15756.tendsto_log_poissonEta_div_log_log`,
  `Papers.arxiv_2310_15756.tendsto_poissonEta_div`,
  `Papers.arxiv_2310_15756.eventually_poissonEta_pow_self_ge`,
  `Papers.arxiv_2310_15756.one_le_liminf_poissonEta_pow_self_div`,
  `Papers.arxiv_2310_15756.exp_poissonEta_le`,
  `Papers.arxiv_2310_15756.limsup_exp_poissonEta_div_le_one`,
  `Papers.arxiv_2310_15756.tendsto_log_poissonLowerEta0_div_log_log`, and
  `Papers.arxiv_2310_15756.tendsto_poissonLowerEta0_div` (threshold parameters and low-SNR
  asymptotic bounds as $\mathcal{E} \to 0^+$).
- **Poisson Chernoff tail bounds**: `Papers.arxiv_2310_15756.poissonMeasure_real_ge_le` and
  `Papers.arxiv_2310_15756.poissonMeasure_real_le_le` (upper and lower Poisson tail bounds
  derived from Bennett's Poissonian concentration inequalities).
- **Repaired Poisson slope and tail bounds**:
  `Papers.arxiv_2310_15756.poissonPMF_pred_le_linear`,
  `Papers.arxiv_2310_15756.exp_neg_mul_pow_le_linear`, and
  `Papers.arxiv_2310_15756.one_add_log_mul_exp_neg_mul_pow_le` (globally valid linear and
  supremum bounds for shifted Poisson weights via Stirling's lower bound and the mean value
  theorem).

## Source correspondence

- `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):
  - Section 3.2, Lemma 5 (`\label{lem5}`, eqs. `eq:etaeq`–`eq:173approx`) and Appendix B:
    `poissonEtaReal`, `poissonEta`,
    `tendsto_log_poissonEta_div_log_log`, `tendsto_poissonEta_div`,
    `eventually_poissonEta_pow_self_ge`, `one_le_liminf_poissonEta_pow_self_div`,
    `exp_poissonEta_le`, `limsup_exp_poissonEta_div_le_one`.
  - Section 3.2, eqs. `eq:eta0value`, `eq:logeta0`, `eta02`: `poissonLowerEta0`,
    `tendsto_log_poissonLowerEta0_div_log_log`, `tendsto_poissonLowerEta0_div`.
  - Section 3.2, Lemma 1 (`\label{lem1}`, eq. `eq:secinq`) and Appendix C:
    `poissonMeasure_real_ge_le`, `poissonMeasure_real_le_le`.
  - Section 3.2, repaired slope and tail bounds replacing eqs. `eq:supachi1`–`eq:supachi2`,
    `eq:firref2`–`eq:firref`, and `eq:supachi`–`eq:sub12`: `poissonPMF_pred_le_linear`,
    `exp_neg_mul_pow_le_linear`, `one_add_log_mul_exp_neg_mul_pow_le`.

## Formalization Notes

See `README.md#formalization-notes` for details on the repaired Poisson slope and supremum
bounds in Section 3.2 of `arXiv:2310.15756v1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal Nat

namespace Papers.arxiv_2310_15756

/-! ### Section 1: Transcendental logarithmic roots -/

section TranscendentalRoot

/-- Transcendental function `u ↦ (u - c) * Real.log (u / lam)` on `ℝ`. -/
noncomputable def transcendentalLogFun (c lam u : ℝ) : ℝ :=
  (u - c) * Real.log (u / lam)

/-- Definitional unfolding of `transcendentalLogFun`. -/
theorem transcendentalLogFun_def (c lam u : ℝ) :
    transcendentalLogFun c lam u = (u - c) * Real.log (u / lam) :=
  rfl

/-- `transcendentalLogFun c lam` vanishes at `lam`. -/
@[simp, grind =]
theorem transcendentalLogFun_self (c lam : ℝ) : transcendentalLogFun c lam lam = 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp [transcendentalLogFun_def]
  · simp [transcendentalLogFun_def, div_self hlam]

/-- For `0 < lam` and `c ≤ lam`, `transcendentalLogFun c lam` is strictly monotone on `[lam, ∞)`.
-/
theorem strictMonoOn_transcendentalLogFun {c lam : ℝ} (hlam : 0 < lam) (hc : c ≤ lam) :
    StrictMonoOn (transcendentalLogFun c lam) (Set.Ici lam) := by
  intro u₁ hu₁ u₂ hu₂ hu
  rw [Set.mem_Ici] at hu₁ hu₂
  have hu₁_pos : 0 < u₁ := hlam.trans_le hu₁
  have hdiv_ge_one : 1 ≤ u₁ / lam := (one_le_div hlam).mpr hu₁
  have hdiv_lt : u₁ / lam < u₂ / lam := div_lt_div_of_pos_right hu hlam
  have hlog_le : Real.log (u₁ / lam) ≤ Real.log (u₂ / lam) :=
    Real.log_le_log (div_pos hu₁_pos hlam) hdiv_lt.le
  have hlog_pos : 0 < Real.log (u₂ / lam) := Real.log_pos (hdiv_ge_one.trans_lt hdiv_lt)
  rw [transcendentalLogFun_def, transcendentalLogFun_def]
  exact (mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) hlog_pos)

/-- For `0 < lam`, `transcendentalLogFun c lam` is continuous on `[lam, ∞)`. -/
theorem continuousOn_transcendentalLogFun {c lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (transcendentalLogFun c lam) (Set.Ici lam) := by
  refine ContinuousOn.mul (continuous_id.sub continuous_const).continuousOn ?_
  refine ContinuousOn.log (continuous_id.div_const lam).continuousOn fun u hu ↦ ?_
  exact (div_pos (hlam.trans_le (Set.mem_Ici.mp hu)) hlam).ne'

private lemma exists_transcendentalLogRoot {c lam rhs : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (hrhs : 0 < rhs) :
    ∃ u : ℝ, lam < u ∧ (u - c) * Real.log (u / lam) = rhs := by
  set U : ℝ := lam * Real.exp 1 + rhs
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlam_lt_U : lam < U := by
    have h1 : lam < lam * Real.exp 1 := lt_mul_of_one_lt_right hlam hexp1
    linarith
  have hU_ge : rhs < transcendentalLogFun c lam U := by
    rw [transcendentalLogFun_def]
    have hsub : rhs < U - c := by
      have h1 : 0 < lam * (Real.exp 1 - 1) := mul_pos hlam (sub_pos.mpr hexp1)
      linarith
    have hdiv : Real.exp 1 < U / lam := (lt_div_iff₀ hlam).mpr (by nlinarith)
    have hlog : 1 < Real.log (U / lam) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hdiv
    nlinarith
  have hcont : ContinuousOn (transcendentalLogFun c lam) (Set.Icc lam U) :=
    (continuousOn_transcendentalLogFun hlam).mono Set.Icc_subset_Ici_self
  have hmem : rhs ∈ Set.Icc (transcendentalLogFun c lam lam) (transcendentalLogFun c lam U) := by
    rw [transcendentalLogFun_self]
    exact ⟨hrhs.le, hU_ge.le⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hlam_lt_U.le hcont hmem
  refine ⟨u, ?_, hu_eq⟩
  rcases hu_mem.1.eq_or_lt with rfl | hlt
  · rw [transcendentalLogFun_self] at hu_eq; linarith
  · exact hlt

/-- Unique root `u > lam` solving `(u - c) * Real.log (u / lam) = rhs` for `0 < lam`, `c ≤ lam`,
and `0 < rhs`. -/
noncomputable def transcendentalLogRoot (c lam rhs : ℝ) : ℝ :=
  Classical.epsilon fun u : ℝ ↦ lam < u ∧ (u - c) * Real.log (u / lam) = rhs

/-- Specification of `transcendentalLogRoot`: for `0 < lam`, `c ≤ lam`, and `0 < rhs`,
`u = transcendentalLogRoot c lam rhs` satisfies `lam < u` and `(u - c) * Real.log (u / lam) = rhs`.
-/
theorem transcendentalLogRoot_spec {c lam rhs : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (hrhs : 0 < rhs) :
    lam < transcendentalLogRoot c lam rhs ∧
      (transcendentalLogRoot c lam rhs - c) *
        Real.log (transcendentalLogRoot c lam rhs / lam) = rhs :=
  Classical.epsilon_spec (exists_transcendentalLogRoot hlam hc hrhs)

/-- Strict lower bound `lam < transcendentalLogRoot c lam rhs`. -/
theorem lt_transcendentalLogRoot {c lam rhs : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (hrhs : 0 < rhs) :
    lam < transcendentalLogRoot c lam rhs :=
  (transcendentalLogRoot_spec hlam hc hrhs).1

/-- Defining equation `(u - c) * Real.log (u / lam) = rhs` at `u = transcendentalLogRoot c lam rhs`.
-/
theorem transcendentalLogRoot_eq {c lam rhs : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (hrhs : 0 < rhs) :
    (transcendentalLogRoot c lam rhs - c) *
      Real.log (transcendentalLogRoot c lam rhs / lam) = rhs :=
  (transcendentalLogRoot_spec hlam hc hrhs).2

/-- Uniqueness of the root `u ≥ lam` solving `(u - c) * Real.log (u / lam) = rhs`. -/
theorem transcendentalLogRoot_unique {c lam rhs u : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (hrhs : 0 < rhs) (hu : lam ≤ u) (heq : (u - c) * Real.log (u / lam) = rhs) :
    u = transcendentalLogRoot c lam rhs := by
  obtain ⟨hr_gt, hr_eq⟩ := transcendentalLogRoot_spec hlam hc hrhs
  refine (strictMonoOn_transcendentalLogFun hlam hc).injOn hu hr_gt.le ?_
  rw [transcendentalLogFun_def, transcendentalLogFun_def, heq, hr_eq]

/-- As `rhs → +∞`, `transcendentalLogRoot c lam rhs → +∞`. -/
theorem tendsto_transcendentalLogRoot_atTop {c lam : ℝ} (hlam : 0 < lam) (hc : c ≤ lam) :
    Tendsto (transcendentalLogRoot c lam) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M (lam + 1)
  have hM'_gt : lam < M' := lt_of_lt_of_le (lt_add_one lam) (le_max_right M (lam + 1))
  set B : ℝ := (M' - c) * Real.log (M' / lam)
  refine ⟨B + 1, fun rhs hrhs ↦ ?_⟩
  have hB_pos : 0 < B :=
    mul_pos (by linarith) (Real.log_pos ((one_lt_div hlam).mpr hM'_gt))
  obtain ⟨hu_gt, hu_eq⟩ := transcendentalLogRoot_spec hlam hc (by linarith)
  have hlt_fun : transcendentalLogFun c lam M' <
      transcendentalLogFun c lam (transcendentalLogRoot c lam rhs) := by
    rw [transcendentalLogFun_def, transcendentalLogFun_def, hu_eq]
    linarith
  have hlt : M' < transcendentalLogRoot c lam rhs := by
    by_contra hle
    push Not at hle
    have hmono := (strictMonoOn_transcendentalLogFun hlam hc).monotoneOn
      hu_gt.le hM'_gt.le hle
    linarith
  exact (le_max_left M (lam + 1)).trans hlt.le

private lemma tendsto_log_sub_div_log {c : ℝ} :
    Tendsto (fun u : ℝ ↦ Real.log (u - c) / Real.log u) atTop (𝓝 1) := by
  have h_ev : ∀ᶠ u : ℝ in atTop,
      1 - Real.log 2 / Real.log u ≤ Real.log (u - c) / Real.log u ∧
      Real.log (u - c) / Real.log u ≤ 1 + Real.log (3 / 2) / Real.log u := by
    filter_upwards [eventually_gt_atTop (max (2 * |c|) 2)] with u hu
    have hu_gt2 : 2 < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hu_gt2c : 2 * |c| < u := lt_of_le_of_lt (le_max_left _ _) hu
    have h1 : u / 2 < u - c := by linarith [le_abs_self c]
    have h2 : u - c < 3 / 2 * u := by linarith [neg_abs_le c]
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
    have hlow : Real.log u - Real.log 2 ≤ Real.log (u - c) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by positivity) h1.le
    have hhigh : Real.log (u - c) ≤ Real.log (3 / 2) + Real.log u := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) h2.le
    constructor
    · rw [le_div_iff₀ hlog_pos]
      have hid : (1 - Real.log 2 / Real.log u) * Real.log u = Real.log u - Real.log 2 := by
        field_simp [hlog_pos.ne']
      linarith
    · rw [div_le_iff₀ hlog_pos]
      have hid : (1 + Real.log (3 / 2) / Real.log u) * Real.log u =
          Real.log (3 / 2) + Real.log u := by
        field_simp [hlog_pos.ne']
        exact add_comm _ _
      linarith
  have htend_low : Tendsto (fun u : ℝ ↦ 1 - Real.log 2 / Real.log u) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have htend_high : Tendsto (fun u : ℝ ↦ 1 + Real.log (3 / 2) / Real.log u) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_high
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

private lemma tendsto_log_log_div_div_log {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun u : ℝ ↦ Real.log (Real.log (u / lam)) / Real.log u) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun u : ℝ ↦ Real.log (Real.log (u / lam)) / Real.log (u / lam))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hlam))
  have hratio : Tendsto (fun u : ℝ ↦ Real.log (u / lam) / Real.log u) atTop (𝓝 1) := by
    have h_ev : ∀ᶠ u : ℝ in atTop,
        Real.log (u / lam) / Real.log u = 1 - Real.log lam / Real.log u := by
      filter_upwards [eventually_gt_atTop (max lam 2)] with u hu
      have hu_pos : 0 < u := hlam.trans (lt_of_le_of_lt (le_max_left _ _) hu)
      have hlog_ne : Real.log u ≠ 0 :=
        (Real.log_pos (by linarith [le_max_right lam 2])).ne'
      rw [Real.log_div hu_pos.ne' hlam.ne']
      field_simp [hlog_ne]
    refine Tendsto.congr' (EventuallyEq.symm h_ev) ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hmul := hcomp.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (lam * Real.exp 1)] with u hu
  have hdiv : Real.exp 1 < u / lam := (lt_div_iff₀ hlam).mpr (by linarith)
  have h0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlog_pos : 0 < Real.log (u / lam) := by linarith [Real.log_lt_log (Real.exp_pos 1) hdiv]
  exact div_mul_div_cancel₀ hlog_pos.ne'

/-- First-order logarithmic asymptotics of `transcendentalLogRoot c lam rhs` as `rhs → +∞`:
`Real.log (transcendentalLogRoot c lam rhs) / Real.log rhs → 1`. -/
theorem tendsto_log_transcendentalLogRoot_div_log {c lam : ℝ} (hlam : 0 < lam) (hc : c ≤ lam) :
    Tendsto (fun rhs ↦ Real.log (transcendentalLogRoot c lam rhs) / Real.log rhs)
      atTop (𝓝 1) := by
  set u : ℝ → ℝ := transcendentalLogRoot c lam
  have hu_top : Tendsto u atTop atTop := tendsto_transcendentalLogRoot_atTop hlam hc
  have h_inv : Tendsto (fun rhs ↦ Real.log rhs / Real.log (u rhs)) atTop (𝓝 1) := by
    have hsum := (tendsto_log_sub_div_log (c := c) |>.comp hu_top).add
      (tendsto_log_log_div_div_log hlam |>.comp hu_top)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hu_top.eventually_gt_atTop (max (lam * Real.exp 1) (c + 1))] with rhs hrhs hu
    have hu_gt_exp : lam * Real.exp 1 < u rhs := lt_of_le_of_lt (le_max_left _ _) hu
    have hu_gt_c : c + 1 < u rhs := lt_of_le_of_lt (le_max_right _ _) hu
    have hsub_pos : 0 < u rhs - c := by linarith
    have hdiv : Real.exp 1 < u rhs / lam := (lt_div_iff₀ hlam).mpr (by linarith)
    have h0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
    have hlog_pos : 0 < Real.log (u rhs / lam) := by
      linarith [Real.log_lt_log (Real.exp_pos 1) hdiv]
    have hlog_rhs : Real.log rhs = Real.log (u rhs - c) + Real.log (Real.log (u rhs / lam)) := by
      conv_lhs =>
        rw [(transcendentalLogRoot_eq hlam hc hrhs).symm, Real.log_mul hsub_pos.ne' hlog_pos.ne']
    dsimp only [Function.comp_apply]
    rw [hlog_rhs, add_div]
  simpa using (h_inv.inv₀ one_ne_zero).congr fun rhs ↦ inv_div (Real.log rhs) (Real.log (u rhs))

/-- First-order asymptotic equivalence `transcendentalLogRoot c lam rhs ~ rhs / Real.log rhs` as
`rhs → +∞`. -/
theorem tendsto_transcendentalLogRoot_div {c lam : ℝ} (hlam : 0 < lam) (hc : c ≤ lam) :
    Tendsto (fun rhs ↦ transcendentalLogRoot c lam rhs / (rhs / Real.log rhs))
      atTop (𝓝 1) := by
  set u : ℝ → ℝ := transcendentalLogRoot c lam
  have hu_top : Tendsto u atTop atTop := tendsto_transcendentalLogRoot_atTop hlam hc
  have h_uc : Tendsto (fun rhs ↦ u rhs / (u rhs - c)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - c / x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hsub
    have hinv := (hsub.comp hu_top).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hu_top.eventually_gt_atTop (max c 1)] with rhs hu
    have hu_ne : u rhs ≠ 0 := (zero_lt_one.trans (lt_of_le_of_lt (le_max_right c 1) hu)).ne'
    dsimp only [Function.comp_apply]
    rw [one_sub_div hu_ne, inv_div]
  have h_log : Tendsto (fun rhs ↦ Real.log rhs / Real.log (u rhs)) atTop (𝓝 1) := by
    simpa using (tendsto_log_transcendentalLogRoot_div_log hlam hc).inv₀ one_ne_zero
  have h_ulam : Tendsto (fun rhs ↦ Real.log (u rhs) / Real.log (u rhs / lam)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - Real.log lam / x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hsub
    have hinv := (hsub.comp (Real.tendsto_log_atTop.comp hu_top)).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hu_top.eventually_gt_atTop (max lam 2)] with rhs hu
    have hu_pos : 0 < u rhs := hlam.trans (lt_of_le_of_lt (le_max_left _ _) hu)
    have hlog_ne : Real.log (u rhs) ≠ 0 :=
      (Real.log_pos (by linarith [le_max_right lam 2])).ne'
    dsimp only [Function.comp_apply]
    rw [Real.log_div hu_pos.ne' hlam.ne']
    field_simp [hlog_ne]
  have hprod := (h_uc.mul h_log).mul h_ulam
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hu_top.eventually_gt_atTop (max (max (lam * Real.exp 1) (c + 1)) 1)] with rhs hrhs hu
  have hu_gt_exp : lam * Real.exp 1 < u rhs :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hu
  have hu_gt_c : c + 1 < u rhs :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hu
  have hu_gt1 : 1 < u rhs := lt_of_le_of_lt (le_max_right _ _) hu
  have hsub_ne : u rhs - c ≠ 0 := (by linarith : 0 < u rhs - c).ne'
  have hlog_u_ne : Real.log (u rhs) ≠ 0 := (Real.log_pos hu_gt1).ne'
  have hdiv : Real.exp 1 < u rhs / lam := (lt_div_iff₀ hlam).mpr (by linarith)
  have h0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlog_div_ne : Real.log (u rhs / lam) ≠ 0 := by
    linarith [Real.log_lt_log (Real.exp_pos 1) hdiv]
  have heq : rhs = (u rhs - c) * Real.log (u rhs / lam) :=
    (transcendentalLogRoot_eq hlam hc (zero_lt_one.trans hrhs)).symm
  set v : ℝ := u rhs
  change v / (v - c) * (Real.log rhs / Real.log v) * (Real.log v / Real.log (v / lam)) =
    v / (rhs / Real.log rhs)
  rw [heq]
  field_simp [hsub_ne, hlog_u_ne, hlog_div_ne]

end TranscendentalRoot

/-! ### Section 2: Poisson threshold parameters and low-SNR asymptotics -/

section PoissonThresholdAsymptotics

/-- Real threshold `η'` solving `(η' - lam) * Real.log (η' / lam) = aP * Real.log (1 / E)`. -/
noncomputable def poissonEtaReal (lam aP E : ℝ) : ℝ :=
  transcendentalLogRoot lam lam (aP * Real.log (1 / E))

/-- Definitional unfolding of `poissonEtaReal`. -/
theorem poissonEtaReal_def (lam aP E : ℝ) :
    poissonEtaReal lam aP E = transcendentalLogRoot lam lam (aP * Real.log (1 / E)) :=
  rfl

/-- Integer threshold `η = ⌊poissonEtaReal lam aP E⌋₊` used in the Poisson duality upper bound. -/
noncomputable def poissonEta (lam aP E : ℝ) : ℕ :=
  Nat.floor (poissonEtaReal lam aP E)

/-- Definitional unfolding of `poissonEta`. -/
theorem poissonEta_def (lam aP E : ℝ) :
    poissonEta lam aP E = Nat.floor (poissonEtaReal lam aP E) :=
  rfl

/-- Lower-bound threshold `η₀` solving `η₀ * Real.log (η₀ / lam) = aP * Real.log (1 / E)`. -/
noncomputable def poissonLowerEta0 (lam aP E : ℝ) : ℝ :=
  transcendentalLogRoot 0 lam (aP * Real.log (1 / E))

/-- Definitional unfolding of `poissonLowerEta0`. -/
theorem poissonLowerEta0_def (lam aP E : ℝ) :
    poissonLowerEta0 lam aP E = transcendentalLogRoot 0 lam (aP * Real.log (1 / E)) :=
  rfl

private lemma mul_log_inv_pos {aP E : ℝ} (haP : 0 < aP) (hE0 : 0 < E) (hE1 : E < 1) :
    0 < aP * Real.log (1 / E) :=
  mul_pos haP (Real.log_pos ((one_lt_div hE0).mpr hE1))

/-- Specification of `poissonEtaReal`: for `0 < lam`, `0 < aP`, and `0 < E < 1`,
`lam < poissonEtaReal lam aP E` and `(poissonEtaReal lam aP E - lam) * Real.log
(poissonEtaReal lam aP E / lam) = aP * Real.log (1 / E)`. -/
theorem poissonEtaReal_spec {lam aP E : ℝ} (hlam : 0 < lam) (haP : 0 < aP) (hE0 : 0 < E)
    (hE1 : E < 1) :
    lam < poissonEtaReal lam aP E ∧
      (poissonEtaReal lam aP E - lam) * Real.log (poissonEtaReal lam aP E / lam) =
        aP * Real.log (1 / E) :=
  transcendentalLogRoot_spec hlam le_rfl (mul_log_inv_pos haP hE0 hE1)

/-- Specification of `poissonLowerEta0`: for `0 < lam`, `0 < aP`, and `0 < E < 1`,
`lam < poissonLowerEta0 lam aP E` and
`poissonLowerEta0 lam aP E * Real.log (poissonLowerEta0 lam aP E / lam) = aP * Real.log (1 / E)`.
-/
theorem poissonLowerEta0_spec {lam aP E : ℝ} (hlam : 0 < lam) (haP : 0 < aP) (hE0 : 0 < E)
    (hE1 : E < 1) :
    lam < poissonLowerEta0 lam aP E ∧
      poissonLowerEta0 lam aP E * Real.log (poissonLowerEta0 lam aP E / lam) =
        aP * Real.log (1 / E) := by
  simpa [poissonLowerEta0_def] using
    transcendentalLogRoot_spec hlam hlam.le (mul_log_inv_pos haP hE0 hE1)

/-- Floor lower bound `(poissonEta lam aP E : ℝ) ≤ poissonEtaReal lam aP E` for `0 < E < 1`. -/
theorem poissonEta_le_poissonEtaReal {lam aP E : ℝ} (hlam : 0 < lam) (haP : 0 < aP)
    (hE0 : 0 < E) (hE1 : E < 1) :
    (poissonEta lam aP E : ℝ) ≤ poissonEtaReal lam aP E :=
  Nat.floor_le (hlam.trans (poissonEtaReal_spec hlam haP hE0 hE1).1).le

/-- Floor upper bound `poissonEtaReal lam aP E < (poissonEta lam aP E : ℝ) + 1`. -/
theorem poissonEtaReal_lt_poissonEta_add_one (lam aP E : ℝ) :
    poissonEtaReal lam aP E < (poissonEta lam aP E : ℝ) + 1 :=
  Nat.lt_floor_add_one (poissonEtaReal lam aP E)

private lemma tendsto_mul_log_inv_nhdsGT_zero {aP : ℝ} (haP : 0 < aP) :
    Tendsto (fun E : ℝ ↦ aP * Real.log (1 / E)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun E : ℝ ↦ 1 / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact (Real.tendsto_log_atTop.comp hinv).const_mul_atTop haP

private lemma tendsto_log_log_inv_nhdsGT_zero :
    Tendsto (fun E : ℝ ↦ Real.log (Real.log (1 / E))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp (by simpa using tendsto_mul_log_inv_nhdsGT_zero zero_lt_one)

private lemma tendsto_log_mul_log_inv_div {aP : ℝ} (haP : 0 < aP) :
    Tendsto (fun E : ℝ ↦ Real.log (aP * Real.log (1 / E)) / Real.log (Real.log (1 / E)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlog_top : Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop := by
    simpa using tendsto_mul_log_inv_nhdsGT_zero zero_lt_one
  have h_add : Tendsto (fun E : ℝ ↦ 1 + Real.log aP / Real.log (Real.log (1 / E)))
      (𝓝[>] 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_log_inv_nhdsGT_zero)
  rw [add_zero] at h_add
  refine h_add.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop (Real.exp 1)] with E hE
  have hlog_pos : 0 < Real.log (1 / E) := (Real.exp_pos 1).trans hE
  have h0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlog2_ne : Real.log (Real.log (1 / E)) ≠ 0 := by
    linarith [Real.log_lt_log (Real.exp_pos 1) hE]
  rw [Real.log_mul haP.ne' hlog_pos.ne']
  field_simp [hlog2_ne]
  ring

/-- As `E → 0⁺`, `poissonEtaReal lam aP E → +∞`. -/
theorem tendsto_poissonEtaReal_atTop {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (poissonEtaReal lam aP) (𝓝[>] 0) atTop :=
  (tendsto_transcendentalLogRoot_atTop hlam le_rfl).comp
    (tendsto_mul_log_inv_nhdsGT_zero (zero_lt_one.trans haP))

/-- As `E → 0⁺`, `poissonEta lam aP E → ∞` in `ℕ`. -/
theorem tendsto_poissonEta_atTop {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (poissonEta lam aP) (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_poissonEtaReal_atTop hlam haP)

/-- As `E → 0⁺`, `poissonLowerEta0 lam aP E → +∞`. -/
theorem tendsto_poissonLowerEta0_atTop {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
  (tendsto_transcendentalLogRoot_atTop hlam hlam.le).comp
    (tendsto_mul_log_inv_nhdsGT_zero (zero_lt_one.trans haP))

private lemma tendsto_log_root_div_log_log {c lam aP : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (haP : 1 < aP) :
    Tendsto (fun E ↦ Real.log (transcendentalLogRoot c lam (aP * Real.log (1 / E))) /
      Real.log (Real.log (1 / E))) (𝓝[>] 0) (𝓝 1) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have hprod := ((tendsto_log_transcendentalLogRoot_div_log hlam hc).comp
    (tendsto_mul_log_inv_nhdsGT_zero haP_pos)).mul (tendsto_log_mul_log_inv_div haP_pos)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [(tendsto_mul_log_inv_nhdsGT_zero haP_pos).eventually_gt_atTop (Real.exp 1)]
    with E hE
  have h0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlog_ne : Real.log (aP * Real.log (1 / E)) ≠ 0 := by
    linarith [Real.log_lt_log (Real.exp_pos 1) hE]
  exact div_mul_div_cancel₀ hlog_ne

private lemma tendsto_root_div_approx {c lam aP : ℝ} (hlam : 0 < lam) (hc : c ≤ lam)
    (haP : 1 < aP) :
    Tendsto (fun E ↦ transcendentalLogRoot c lam (aP * Real.log (1 / E)) /
      (aP * Real.log (1 / E) / Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 1) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have h1 := (tendsto_transcendentalLogRoot_div hlam hc).comp
    (tendsto_mul_log_inv_nhdsGT_zero haP_pos)
  have h2 := (tendsto_log_mul_log_inv_div haP_pos).inv₀ one_ne_zero
  rw [inv_one] at h2
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [(tendsto_mul_log_inv_nhdsGT_zero haP_pos).eventually_gt_atTop (Real.exp 1),
    tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0] with E hE1 hE2
  have hR_ne : aP * Real.log (1 / E) ≠ 0 := ((Real.exp_pos 1).trans hE1).ne'
  have h0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlogR_ne : Real.log (aP * Real.log (1 / E)) ≠ 0 := by
    linarith [Real.log_lt_log (Real.exp_pos 1) hE1]
  have hlog2_ne : Real.log (Real.log (1 / E)) ≠ 0 := hE2.ne'
  dsimp only [Function.comp_apply]
  field_simp [hR_ne, hlogR_ne, hlog2_ne]

/-- First asymptotic relation for `poissonEta`:
`Real.log (poissonEta lam aP E) / Real.log (Real.log (1 / E)) → 1` as `E → 0⁺`. -/
theorem tendsto_log_poissonEta_div_log_log {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E ↦ Real.log (poissonEta lam aP E) / Real.log (Real.log (1 / E)))
      (𝓝[>] 0) (𝓝 1) := by
  have h_eta'_top : Tendsto (poissonEtaReal lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonEtaReal_atTop hlam haP
  have h_floor_ratio :
      Tendsto (fun E ↦ Real.log (poissonEta lam aP E) / Real.log (poissonEtaReal lam aP E))
        (𝓝[>] 0) (𝓝 1) := by
    have h_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ),
        1 - Real.log 2 / Real.log (poissonEtaReal lam aP E) ≤
          Real.log (poissonEta lam aP E) / Real.log (poissonEtaReal lam aP E) ∧
        Real.log (poissonEta lam aP E) / Real.log (poissonEtaReal lam aP E) ≤ 1 := by
      filter_upwards [h_eta'_top.eventually_gt_atTop 2] with E hE
      set u : ℝ := poissonEtaReal lam aP E
      set n : ℕ := poissonEta lam aP E
      have hu_pos : 0 < u := by linarith
      have hn_lt : u - 1 < (n : ℝ) := Nat.sub_one_lt_floor u
      have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hlow : Real.log u - Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_div hu_pos.ne' (by norm_num)]
        exact Real.log_le_log (by positivity) (by linarith)
      constructor
      · rw [le_div_iff₀ hlog_pos]
        have hid : (1 - Real.log 2 / Real.log u) * Real.log u = Real.log u - Real.log 2 := by
          field_simp [hlog_pos.ne']
        linarith
      · exact (div_le_one hlog_pos).mpr (Real.log_le_log (by linarith) (Nat.floor_le hu_pos.le))
    have hlow_t : Tendsto (fun E ↦ 1 - Real.log 2 / Real.log (poissonEtaReal lam aP E))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp h_eta'_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds
      (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
  have hprod := h_floor_ratio.mul (tendsto_log_root_div_log_log hlam le_rfl haP)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [h_eta'_top.eventually_gt_atTop 2] with E hE
  have hlog_ne : Real.log (poissonEtaReal lam aP E) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [poissonEtaReal_def] at hlog_ne ⊢
  exact div_mul_div_cancel₀ hlog_ne

/-- Second asymptotic relation for `poissonEta`:
`(poissonEta lam aP E : ℝ) / (aP * Real.log (1 / E) / Real.log (Real.log (1 / E))) → 1` as
`E → 0⁺`. -/
theorem tendsto_poissonEta_div {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E ↦ (poissonEta lam aP E : ℝ) /
      (aP * Real.log (1 / E) / Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 1) := by
  have h_eta'_top : Tendsto (poissonEtaReal lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonEtaReal_atTop hlam haP
  have h_floor_ratio :
      Tendsto (fun E ↦ (poissonEta lam aP E : ℝ) / poissonEtaReal lam aP E) (𝓝[>] 0) (𝓝 1) := by
    have h_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ),
        1 - 1 / poissonEtaReal lam aP E ≤
          (poissonEta lam aP E : ℝ) / poissonEtaReal lam aP E ∧
        (poissonEta lam aP E : ℝ) / poissonEtaReal lam aP E ≤ 1 := by
      filter_upwards [h_eta'_top.eventually_gt_atTop 1] with E hE
      set u : ℝ := poissonEtaReal lam aP E
      have hu_pos : 0 < u := zero_lt_one.trans hE
      have hn_lt : u - 1 < (poissonEta lam aP E : ℝ) := Nat.sub_one_lt_floor u
      constructor
      · rw [le_div_iff₀ hu_pos]
        have hid : (1 - 1 / u) * u = u - 1 := by field_simp [hu_pos.ne']
        linarith
      · exact (div_le_one hu_pos).mpr (Nat.floor_le hu_pos.le)
    have hlow_t : Tendsto (fun E ↦ 1 - 1 / poissonEtaReal lam aP E) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_eta'_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds
      (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
  have hprod := h_floor_ratio.mul (tendsto_root_div_approx hlam le_rfl haP)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [h_eta'_top.eventually_gt_atTop 1] with E hE
  have hu_ne : poissonEtaReal lam aP E ≠ 0 := (zero_lt_one.trans hE).ne'
  rw [poissonEtaReal_def] at hu_ne ⊢
  exact div_mul_div_cancel₀ hu_ne

private lemma poissonEtaReal_pow_self_eq {lam aP E : ℝ} (hlam : 0 < lam) (haP : 0 < aP)
    (hE0 : 0 < E) (hE1 : E < 1) :
    poissonEtaReal lam aP E ^ poissonEtaReal lam aP E =
      (1 / E ^ aP) * poissonEtaReal lam aP E ^ lam *
        lam ^ (poissonEtaReal lam aP E - lam) := by
  set u : ℝ := poissonEtaReal lam aP E
  obtain ⟨hu_gt, hu_eq⟩ := poissonEtaReal_spec hlam haP hE0 hE1
  have hu_pos : 0 < u := hlam.trans hu_gt
  have hpow1 : (u / lam) ^ (u - lam) = 1 / E ^ aP := by
    rw [Real.rpow_def_of_pos (div_pos hu_pos hlam), mul_comm (Real.log (u / lam)) (u - lam),
      hu_eq, mul_comm aP (Real.log (1 / E)),
      ← Real.rpow_def_of_pos (one_div_pos.mpr hE0), Real.div_rpow zero_le_one hE0.le,
      Real.one_rpow]
  rw [Real.div_rpow hu_pos.le hlam.le, Real.rpow_sub hu_pos] at hpow1
  have h1 : u ^ lam ≠ 0 := (Real.rpow_pos_of_pos hu_pos lam).ne'
  have h2 : lam ^ (u - lam) ≠ 0 := (Real.rpow_pos_of_pos hlam (u - lam)).ne'
  calc
    u ^ u = (u ^ u / u ^ lam / lam ^ (u - lam)) * u ^ lam * lam ^ (u - lam) := by
      field_simp [h1, h2]
    _ = (1 / E ^ aP) * u ^ lam * lam ^ (u - lam) := by rw [hpow1]

private lemma poissonEta_pow_self_lower_factor {lam aP E : ℝ} (hlam : 0 < lam) (haP : 0 < aP)
    (hE0 : 0 < E) (hE1 : E < 1) (hn1 : 1 ≤ poissonEta lam aP E) :
    Real.exp 1 * ((poissonEta lam aP E : ℝ) / ((poissonEta lam aP E : ℝ) + 1)) ^
        (poissonEta lam aP E + 1) *
      ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
        lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1)) ≤
      (poissonEta lam aP E : ℝ) ^ (poissonEta lam aP E) := by
  set u : ℝ := poissonEtaReal lam aP E
  set n : ℕ := poissonEta lam aP E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn1)
  have hn_le : (n : ℝ) ≤ u := poissonEta_le_poissonEtaReal hlam haP hE0 hE1
  have hu_le : u ≤ (n : ℝ) + 1 := (poissonEtaReal_lt_poissonEta_add_one lam aP E).le
  have hu_pos : 0 < u := hn_pos.trans_le hn_le
  have hu_pow_le : u ^ u ≤ ((n : ℝ) + 1) ^ (n + 1) := by
    have h1 : u ^ u ≤ ((n : ℝ) + 1) ^ u := Real.rpow_le_rpow hu_pos.le hu_le hu_pos.le
    have h2 : ((n : ℝ) + 1) ^ u ≤ ((n : ℝ) + 1) ^ ((n : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hu_le
    have h3 : ((n : ℝ) + 1) ^ ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (n + 1) := by
      simpa using Real.rpow_natCast ((n : ℝ) + 1) (n + 1)
    exact h1.trans (h2.trans_eq h3)
  have hn_lam_le : (n : ℝ) ^ lam ≤ u ^ lam := Real.rpow_le_rpow hn_pos.le hn_le hlam.le
  have hlam_pow_le : lam ^ ((n : ℝ) - lam) * min lam 1 ≤ lam ^ (u - lam) := by
    by_cases hlam1 : lam ≤ 1
    · rw [min_eq_left hlam1]
      have h1 : lam ^ (((n : ℝ) - lam) + 1) ≤ lam ^ (u - lam) :=
        Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
      rwa [Real.rpow_add hlam, Real.rpow_one] at h1
    · push Not at hlam1
      rw [min_eq_right hlam1.le, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le hlam1.le (by linarith)
  have hu_eq := poissonEtaReal_pow_self_eq hlam haP hE0 hE1
  change u ^ u = (1 / E ^ aP) * u ^ lam * lam ^ (u - lam) at hu_eq
  have hprod_le :
      (1 / E ^ aP) * (n : ℝ) ^ (lam - 1) * lam ^ ((n : ℝ) - lam) * min lam 1 ≤ u ^ u / n := by
    rw [le_div_iff₀ hn_pos, hu_eq]
    have hmul : (n : ℝ) ^ (lam - 1) * (n : ℝ) = (n : ℝ) ^ lam := by
      rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
    have hrew : (1 / E ^ aP) * (n : ℝ) ^ (lam - 1) * lam ^ ((n : ℝ) - lam) * min lam 1 * n =
        (1 / E ^ aP) * (n : ℝ) ^ lam * (lam ^ ((n : ℝ) - lam) * min lam 1) := by
      rw [← hmul]; ring
    rw [hrew]; gcongr
  have hpow_nat : (n : ℝ) ^ n =
      ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) * (((n : ℝ) + 1) ^ (n + 1) / n) := by
    rw [div_pow, pow_succ ((n : ℝ) + 1) n, pow_succ (n : ℝ) n]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn_pos.ne', hn1_ne]
  have hratio_nonneg : 0 ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) := by positivity
  calc
    Real.exp 1 * ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) *
        ((1 / E ^ aP) * (n : ℝ) ^ (lam - 1) * lam ^ ((n : ℝ) - lam) *
          (min lam 1 / Real.exp 1))
      = ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) *
          ((1 / E ^ aP) * (n : ℝ) ^ (lam - 1) * lam ^ ((n : ℝ) - lam) * min lam 1) := by
        field_simp [Real.exp_ne_zero 1]
    _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) * (u ^ u / n) :=
        mul_le_mul_of_nonneg_left hprod_le hratio_nonneg
    _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) * (((n : ℝ) + 1) ^ (n + 1) / n) := by gcongr
    _ = (n : ℝ) ^ n := hpow_nat.symm

private lemma half_le_exp_mul_div_add_one_pow {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.exp 1 * ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    have hpow_exp : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hn_pos.ne']
    exact (pow_le_pow_left₀ (by positivity) h1 n).trans_eq hpow_exp
  have h2 : 1 + 1 / (n : ℝ) ≤ 2 := by linarith [div_le_one_of_le₀ hn_ge1 hn_pos.le]
  have hpow_succ : (1 + 1 / (n : ℝ)) ^ (n + 1) ≤ 2 * Real.exp 1 := by
    rw [pow_succ']
    exact mul_le_mul h2 hpow (by positivity) (by norm_num)
  have hinv_eq : (n : ℝ) / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
    field_simp [hn_pos.ne']
  rw [hinv_eq, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- Lower bound for `η ^ η` in terms of `E ^ (-aP)`: eventually as `E → 0⁺`,
`(1 / 2) * ((1 / E ^ aP) * η ^ (lam - 1) * lam ^ (η - lam) * (min lam 1 / exp 1)) ≤ η ^ η`.
-/
theorem eventually_poissonEta_pow_self_ge {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    ∀ᶠ E in 𝓝[>] 0,
      (1 / 2 : ℝ) * ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
        lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1)) ≤
      (poissonEta lam aP E : ℝ) ^ (poissonEta lam aP E) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (tendsto_poissonEta_atTop hlam haP).eventually_ge_atTop 1] with E hE0 hE1 hn1
  have hden_nonneg : 0 ≤ (1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
      lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1) := by
    have : 0 < E := hE0
    positivity
  calc
    (1 / 2 : ℝ) * ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
        lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1))
      ≤ Real.exp 1 * ((poissonEta lam aP E : ℝ) / ((poissonEta lam aP E : ℝ) + 1)) ^
          (poissonEta lam aP E + 1) *
        ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
          lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1)) :=
        mul_le_mul_of_nonneg_right (half_le_exp_mul_div_add_one_pow hn1) hden_nonneg
    _ ≤ (poissonEta lam aP E : ℝ) ^ (poissonEta lam aP E) :=
        poissonEta_pow_self_lower_factor hlam haP_pos hE0 hE1 hn1

private lemma tendsto_exp_mul_div_add_one_pow :
    Tendsto (fun n : ℕ ↦ Real.exp 1 * ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / n) ^ n) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h2
  have hprod : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / n) ^ (n + 1)) atTop (𝓝 (Real.exp 1)) := by
    simpa [pow_succ] using h1.mul h2
  have hinv := (hprod.inv₀ (Real.exp_ne_zero 1)).const_mul (Real.exp 1)
  rw [mul_inv_cancel₀ (Real.exp_ne_zero 1)] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_eq : ((1 : ℝ) + 1 / n)⁻¹ = (n : ℝ) / ((n : ℝ) + 1) := by field_simp [hn_ne]
  rw [← inv_pow, hdiv_eq]

private lemma frequently_poissonEta_pow_ratio_le {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    ∃ᶠ E in 𝓝[>] 0,
      (poissonEta lam aP E : ℝ) ^ (poissonEta lam aP E) /
        ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
          lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1)) ≤
      Real.exp 1 * (2 : ℝ) ^ lam * Real.exp 1 * (max lam 1 / min lam 1) := by
  set uSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 - 1 / ((k : ℝ) + 2)
  set ESeq : ℕ → ℝ := fun k ↦ Real.exp (-((uSeq k - lam) * Real.log (uSeq k / lam)) / aP)
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have huSeq_top : Tendsto uSeq atTop atTop := by
    have h1 := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using h0.neg
    simpa only [uSeq, sub_eq_add_neg] using h1.atTop_add h2
  have hESeq_tendsto : Tendsto ESeq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ Real.exp_pos _⟩
    have hmul := (huSeq_top.atTop_add (tendsto_const_nhds (x := -lam))).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (huSeq_top.atTop_div_const hlam))
    have hdiv : Tendsto (fun k ↦ -((uSeq k - lam) * Real.log (uSeq k / lam)) / aP)
        atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp (hmul.atTop_div_const haP_pos)
    exact Real.tendsto_exp_atBot.comp hdiv
  refine hESeq_tendsto.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil lam + 1))] with k hk
  set u : ℝ := uSeq k
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_lam : Nat.ceil lam + 1 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hu_gt_k : (k : ℝ) < u := by
    dsimp only [u, uSeq]
    linarith [(div_lt_one hk2_pos).mpr (by linarith : (1 : ℝ) < (k : ℝ) + 2)]
  have hu_lt_succ : u < (k : ℝ) + 1 := by
    dsimp only [u, uSeq]
    linarith [one_div_pos.mpr hk2_pos]
  have hlam_lt_k : lam < (k : ℝ) := by
    have h2 : (Nat.ceil lam : ℝ) + 1 ≤ k := by exact_mod_cast hk_lam
    linarith [Nat.le_ceil lam]
  have hu_gt_lam : lam < u := hlam_lt_k.trans hu_gt_k
  have hu_pos : 0 < u := hk_pos.trans hu_gt_k
  have hE_lt1 : ESeq k < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr hu_gt_lam)
      (Real.log_pos ((one_lt_div hlam).mpr hu_gt_lam)))) haP_pos
  have hrhs_eq : aP * Real.log (1 / ESeq k) = (u - lam) * Real.log (u / lam) := by
    dsimp only [u, ESeq]
    rw [one_div, Real.log_inv, Real.log_exp]
    field_simp [haP_pos.ne']
  have hetaReal_eq : poissonEtaReal lam aP (ESeq k) = u := by
    rw [poissonEtaReal_def, hrhs_eq]
    exact (transcendentalLogRoot_unique hlam le_rfl
      (mul_pos (sub_pos.mpr hu_gt_lam) (Real.log_pos ((one_lt_div hlam).mpr hu_gt_lam)))
      hu_gt_lam.le rfl).symm
  have heta_eq : poissonEta lam aP (ESeq k) = k := by
    rw [poissonEta_def, hetaReal_eq]
    exact (Nat.floor_eq_iff hu_pos.le).mpr ⟨hu_gt_k.le, hu_lt_succ⟩
  rw [heta_eq]
  have hu_pow_eq : u ^ u = (1 / ESeq k ^ aP) * u ^ lam * lam ^ (u - lam) := by
    rw [← hetaReal_eq]
    exact poissonEtaReal_pow_self_eq hlam haP_pos (Real.exp_pos _) hE_lt1
  have hu_pow_ge : (k : ℝ) ^ (k + 1) / Real.exp 1 ≤ u ^ u := by
    have hsplit : u ^ u = u ^ ((k : ℝ) + 1) / u ^ (1 / ((k : ℝ) + 2)) := by
      change u ^ ((k : ℝ) + 1 - 1 / ((k : ℝ) + 2)) = _
      exact Real.rpow_sub hu_pos ((k : ℝ) + 1) (1 / ((k : ℝ) + 2))
    have h1 : (k : ℝ) ^ (k + 1) ≤ u ^ ((k : ℝ) + 1) := by
      rw [← Real.rpow_natCast (k : ℝ) (k + 1)]
      push_cast
      exact Real.rpow_le_rpow hk_pos.le hu_gt_k.le (by positivity)
    have hpow_le : u ^ (1 / ((k : ℝ) + 2)) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hu_pos, Real.exp_le_exp]
      have hlog_le : Real.log u ≤ (k : ℝ) + 2 := by
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      rw [mul_one_div, div_le_one hk2_pos]
      exact hlog_le
    rw [hsplit]
    exact div_le_div₀ (by positivity) h1 (Real.rpow_pos_of_pos hu_pos _) hpow_le
  have huk_le : u / (k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hk_pos]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hlam_pow_le : lam ^ (u - (k : ℝ)) ≤ max lam 1 := by
    by_cases hlam1 : lam ≤ 1
    · rw [max_eq_right hlam1]
      exact Real.rpow_le_one hlam.le hlam1 (by linarith)
    · push Not at hlam1
      rw [max_eq_left hlam1.le]
      exact (Real.rpow_le_rpow_of_exponent_le hlam1.le (by linarith)).trans_eq (Real.rpow_one lam)
  have hden_pos : 0 < (1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) *
      lam ^ ((k : ℝ) - lam) * (min lam 1 / Real.exp 1) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hmin_ne : min lam 1 ≠ 0 := (lt_min hlam zero_lt_one).ne'
  have hlam_sub : lam ^ ((k : ℝ) - lam) = lam ^ (u - lam) / lam ^ (u - (k : ℝ)) := by
    rw [← Real.rpow_sub hlam]; congr 1; ring
  have hid :
      Real.exp 1 * (2 : ℝ) ^ lam * Real.exp 1 * (max lam 1 / min lam 1) *
        ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ ((k : ℝ) - lam) *
          (min lam 1 / Real.exp 1)) =
      Real.exp 1 * (2 : ℝ) ^ lam * (max lam 1 / lam ^ (u - (k : ℝ))) *
        ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam)) := by
    rw [hlam_sub]
    field_simp [hmin_ne, Real.exp_ne_zero 1, (Real.rpow_pos_of_pos hlam _).ne']
  rw [hid]
  have h2_eq : Real.exp 1 * ((u / (k : ℝ)) ^ lam *
      ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam))) =
      (Real.exp 1 * u ^ u) / (k : ℝ) := by
    rw [hu_pow_eq, Real.div_rpow hu_pos.le hk_pos.le]
    have hkl : (k : ℝ) ^ (lam - 1) * (k : ℝ) = (k : ℝ) ^ lam := by
      rw [← Real.rpow_add_one hk_pos.ne', sub_add_cancel]
    have hk_lam_ne : (k : ℝ) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hk_pos lam).ne'
    field_simp [hk_pos.ne', hk_lam_ne]
    rw [← hkl]
  have hpart1 : (k : ℝ) ^ k ≤ Real.exp 1 * ((u / (k : ℝ)) ^ lam *
      ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam))) := by
    rw [h2_eq, le_div_iff₀ hk_pos]
    calc
      (k : ℝ) ^ k * (k : ℝ) = (k : ℝ) ^ (k + 1) := (pow_succ (k : ℝ) k).symm
      _ = Real.exp 1 * ((k : ℝ) ^ (k + 1) / Real.exp 1) := by
        field_simp [Real.exp_ne_zero 1]
      _ ≤ Real.exp 1 * (u ^ u) := mul_le_mul_of_nonneg_left hu_pow_ge (Real.exp_pos 1).le
  have hpart2 : (u / (k : ℝ)) ^ lam ≤ (2 : ℝ) ^ lam :=
    Real.rpow_le_rpow (div_nonneg hu_pos.le hk_pos.le) huk_le hlam.le
  have hpart3 : (1 : ℝ) ≤ max lam 1 / lam ^ (u - (k : ℝ)) :=
    (one_le_div (Real.rpow_pos_of_pos hlam _)).mpr hlam_pow_le
  have hnn : 0 ≤ (1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam) := by positivity
  calc
    (k : ℝ) ^ k ≤ Real.exp 1 * ((u / (k : ℝ)) ^ lam *
        ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam))) := hpart1
    _ ≤ Real.exp 1 * ((2 : ℝ) ^ lam *
          ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam))) := by gcongr
    _ = Real.exp 1 * (2 : ℝ) ^ lam * 1 *
          ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam)) := by ring
    _ ≤ Real.exp 1 * (2 : ℝ) ^ lam * (max lam 1 / lam ^ (u - (k : ℝ))) *
          ((1 / ESeq k ^ aP) * (k : ℝ) ^ (lam - 1) * lam ^ (u - lam)) := by gcongr

/-- Asymptotic `liminf` form of the `η ^ η` lower bound as `E → 0⁺`. -/
theorem one_le_liminf_poissonEta_pow_self_div {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    1 ≤ Filter.liminf
      (fun E ↦ (poissonEta lam aP E : ℝ) ^ (poissonEta lam aP E) /
        ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
          lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1)))
      (𝓝[>] 0) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  set g : ℝ → ℝ := fun E ↦
    Real.exp 1 * ((poissonEta lam aP E : ℝ) / ((poissonEta lam aP E : ℝ) + 1)) ^
      (poissonEta lam aP E + 1)
  set r : ℝ → ℝ := fun E ↦
    (poissonEta lam aP E : ℝ) ^ (poissonEta lam aP E) /
      ((1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
        lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1))
  have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝 1) :=
    tendsto_exp_mul_div_add_one_pow.comp (tendsto_poissonEta_atTop hlam haP)
  have hle_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ), g E ≤ r E := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      (tendsto_poissonEta_atTop hlam haP).eventually_ge_atTop 1] with E hE0 hE1 hn1
    have hden_pos : 0 < (1 / E ^ aP) * (poissonEta lam aP E : ℝ) ^ (lam - 1) *
        lam ^ ((poissonEta lam aP E : ℝ) - lam) * (min lam 1 / Real.exp 1) := by
      have : 0 < E := hE0
      have : (0 : ℝ) < poissonEta lam aP E := Nat.cast_pos.mpr (zero_lt_one.trans_le hn1)
      positivity
    rw [le_div_iff₀ hden_pos]
    exact poissonEta_pow_self_lower_factor hlam haP_pos hE0 hE1 hn1
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) r :=
    Filter.IsCoboundedUnder.of_frequently_le (frequently_poissonEta_pow_ratio_le hlam haP)
  have hliminf := Filter.liminf_le_liminf hle_ev hg_tendsto.isBoundedUnder_ge hcob
  rwa [hg_tendsto.liminf_eq] at hliminf

/-- Eventually as `E → 0⁺`, `Real.exp (poissonEta lam aP E)` is bounded above by
`Real.exp lam * E ^ (-(aP / Real.log (poissonEta lam aP E / lam)))`. -/
theorem exp_poissonEta_le {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    ∀ᶠ E in 𝓝[>] 0,
      Real.exp (poissonEta lam aP E) ≤
        Real.exp lam * E ^ (-(aP / Real.log ((poissonEta lam aP E : ℝ) / lam))) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have h_eta_gt : ∀ᶠ E in 𝓝[>] (0 : ℝ), lam < (poissonEta lam aP E : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_poissonEta_atTop hlam haP)).eventually_gt_atTop lam
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    h_eta_gt] with E hE0 hE1 hn_gt
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  set n : ℕ := poissonEta lam aP E
  obtain ⟨hu_gt, hu_eq⟩ := poissonEtaReal_spec hlam haP_pos hE0' hE1'
  have hn_le : (n : ℝ) ≤ poissonEtaReal lam aP E :=
    poissonEta_le_poissonEtaReal hlam haP_pos hE0' hE1'
  generalize poissonEtaReal lam aP E = u at hu_gt hu_eq hn_le
  have hlog_n_pos : 0 < Real.log ((n : ℝ) / lam) := Real.log_pos ((one_lt_div hlam).mpr hn_gt)
  have hlog_u_pos : 0 < Real.log (u / lam) := Real.log_pos ((one_lt_div hlam).mpr hu_gt)
  have hlog_le : Real.log ((n : ℝ) / lam) ≤ Real.log (u / lam) :=
    Real.log_le_log (div_pos (hlam.trans hn_gt) hlam) (div_le_div_of_nonneg_right hn_le hlam.le)
  have hu_sol : u = lam - aP * Real.log E / Real.log (u / lam) := by
    have h1 : u - lam = aP * Real.log (1 / E) / Real.log (u / lam) :=
      eq_div_of_mul_eq hlog_u_pos.ne' hu_eq
    rw [one_div, Real.log_inv, mul_neg, neg_div] at h1
    linarith
  have hexp_u : Real.exp u = Real.exp lam * E ^ (-(aP / Real.log (u / lam))) := by
    rw [Real.rpow_def_of_pos hE0', ← Real.exp_add]
    nth_rw 1 [hu_sol]
    congr 1
    ring
  have hexp_le : -(aP / Real.log ((n : ℝ) / lam)) ≤ -(aP / Real.log (u / lam)) :=
    neg_le_neg (div_le_div_of_nonneg_left haP_pos.le hlog_n_pos hlog_le)
  have hrpow_le : E ^ (-(aP / Real.log (u / lam))) ≤ E ^ (-(aP / Real.log ((n : ℝ) / lam))) :=
    Real.rpow_le_rpow_of_exponent_ge hE0' hE1'.le hexp_le
  calc
    Real.exp (n : ℝ) ≤ Real.exp u := Real.exp_le_exp.mpr hn_le
    _ = Real.exp lam * E ^ (-(aP / Real.log (u / lam))) := hexp_u
    _ ≤ Real.exp lam * E ^ (-(aP / Real.log ((n : ℝ) / lam))) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos lam).le

/-- Asymptotic `limsup` form of the `exp (poissonEta lam aP E)` upper bound as `E → 0⁺`. -/
theorem limsup_exp_poissonEta_div_le_one {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Filter.limsup
      (fun E ↦ Real.exp (poissonEta lam aP E) /
        (Real.exp lam * E ^ (-(aP / Real.log ((poissonEta lam aP E : ℝ) / lam)))))
      (𝓝[>] 0) ≤ 1 := by
  set r : ℝ → ℝ := fun E ↦
    Real.exp (poissonEta lam aP E) /
      (Real.exp lam * E ^ (-(aP / Real.log ((poissonEta lam aP E : ℝ) / lam))))
  have hle_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ), r E ≤ 1 := by
    filter_upwards [eventually_mem_nhdsWithin, exp_poissonEta_le hlam haP] with E hE0 hle
    have hden_pos : 0 < Real.exp lam *
        E ^ (-(aP / Real.log ((poissonEta lam aP E : ℝ) / lam))) := by
      have : 0 < E := hE0
      positivity
    exact (div_le_one hden_pos).mpr hle
  have hnonneg_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ), 0 ≤ r E := by
    filter_upwards [eventually_mem_nhdsWithin] with E hE0
    have : 0 < E := hE0
    positivity
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[>] 0) r :=
    Filter.IsCoboundedUnder.of_frequently_ge hnonneg_ev.frequently
  exact Filter.limsup_le_of_le hcob hle_ev

/-- First asymptotic relation for `poissonLowerEta0`:
`Real.log (poissonLowerEta0 lam aP E) / Real.log (Real.log (1 / E)) → 1` as `E → 0⁺`. -/
theorem tendsto_log_poissonLowerEta0_div_log_log {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E ↦ Real.log (poissonLowerEta0 lam aP E) / Real.log (Real.log (1 / E)))
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_log_root_div_log_log hlam hlam.le haP

/-- Second asymptotic relation for `poissonLowerEta0`:
`poissonLowerEta0 lam aP E / (aP * Real.log (1 / E) / Real.log (Real.log (1 / E))) → 1` as
`E → 0⁺`. -/
theorem tendsto_poissonLowerEta0_div {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E ↦ poissonLowerEta0 lam aP E /
      (aP * Real.log (1 / E) / Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 1) :=
  tendsto_root_div_approx hlam hlam.le haP

end PoissonThresholdAsymptotics

/-! ### Section 3: Poisson Chernoff tail inequalities -/

section PoissonChernoff

/-- Upper-tail Chernoff bound for a Poisson distribution of rate `rho > 0`: for any `ξ > rho`,
`(poissonMeasure rho.toNNReal).real {k : ℕ | ξ ≤ k} ≤ Real.exp (-ξ * Real.log (ξ / rho) + ξ - rho)`.
-/
theorem poissonMeasure_real_ge_le {rho ξ : ℝ} (hrho : 0 < rho) (hξ : rho < ξ) :
    (poissonMeasure rho.toNNReal).real {k : ℕ | ξ ≤ k} ≤
      Real.exp (-ξ * Real.log (ξ / rho) + ξ - rho) := by
  set r : ℝ≥0 := rho.toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr hrho
  have hr_coe : (r : ℝ) = rho := Real.coe_toNNReal rho hrho.le
  set t : ℝ := ξ - rho
  have hset : ({k : ℕ | ξ ≤ (k : ℝ)} : Set ℕ) = {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} := by
    ext k; simp only [Set.mem_ofPred_eq, hr_coe]; constructor <;> intro hk <;> linarith
  rw [hset]
  refine (ProbabilityTheory.poissonMeasure_real_sub_ge_le hr (sub_nonneg.mpr hξ.le)).trans_eq ?_
  congr 1
  rw [hr_coe, ProbabilityTheory.bennettRate_def]
  have h1u : 1 + t / rho = ξ / rho := by field_simp [hrho.ne']; ring
  rw [h1u]; field_simp [hrho.ne']; ring

/-- Lower-tail Chernoff bound for a Poisson distribution of rate `rho > 0`: for any `0 ≤ ξ < rho`,
`(poissonMeasure rho.toNNReal).real {k : ℕ | (k : ℝ) ≤ ξ} ≤
Real.exp (-ξ * Real.log (ξ / rho) + ξ - rho)`. -/
theorem poissonMeasure_real_le_le {rho ξ : ℝ} (hrho : 0 < rho) (hξ0 : 0 ≤ ξ) (hξ : ξ < rho) :
    (poissonMeasure rho.toNNReal).real {k : ℕ | (k : ℝ) ≤ ξ} ≤
      Real.exp (-ξ * Real.log (ξ / rho) + ξ - rho) := by
  set r : ℝ≥0 := rho.toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr hrho
  have hr_coe : (r : ℝ) = rho := Real.coe_toNNReal rho hrho.le
  rcases hξ0.eq_or_lt with rfl | hξ_pos
  · have hset : ({k : ℕ | (k : ℝ) ≤ (0 : ℝ)} : Set ℕ) =
        {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)} := by
      ext k; simp [hr_coe]
    rw [hset, ProbabilityTheory.poissonMeasure_real_sub_le_neg_self r]
    simp [hr_coe]
  · set t : ℝ := rho - ξ
    have htr : t < (r : ℝ) := by rw [hr_coe]; linarith
    have hset : ({k : ℕ | (k : ℝ) ≤ ξ} : Set ℕ) = {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} := by
      ext k; simp only [Set.mem_ofPred_eq, hr_coe]; constructor <;> intro hk <;> linarith
    rw [hset]
    refine (ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_bennettRate hr
      (sub_nonneg.mpr hξ.le) htr).trans_eq ?_
    congr 1
    rw [hr_coe, ProbabilityTheory.bennettRate_def]
    have h1u : 1 + -t / rho = ξ / rho := by field_simp [hrho.ne']; ring
    rw [h1u]; field_simp [hrho.ne']; ring

end PoissonChernoff

/-! ### Section 4: Repaired Poisson slope and tail bounds -/

section RepairedSlopeBounds

private lemma exp_neg_mul_pow_le_of_le {u M : ℝ} (hu : 0 < u) (hM : 0 < M) (m : ℕ)
    (hmu : (u - M) * ((m : ℝ) - M) ≤ 0) :
    Real.exp (-u) * u ^ m ≤ Real.exp (-M) * M ^ m := by
  have hlog : Real.log (u / M) ≤ u / M - 1 := Real.log_le_sub_one_of_pos (div_pos hu hM)
  have hexp_le : Real.log (u / M) * (m : ℝ) ≤ u - M := by
    have hmul := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg m)
    have hdiff : (u / M - 1) * (m : ℝ) - (u - M) = (u - M) * ((m : ℝ) - M) / M := by
      field_simp [hM.ne']
    have hnonpos : (u - M) * ((m : ℝ) - M) / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmu hM.le
    linarith
  have hdiv_pow : (u / M) ^ m ≤ Real.exp (u - M) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hu hM)]
    exact Real.exp_le_exp.mpr hexp_le
  rw [div_pow, div_le_iff₀ (pow_pos hM m)] at hdiv_pow
  have hmul_exp := mul_le_mul_of_nonneg_left hdiv_pow (Real.exp_pos (-u)).le
  have hexp_eq : Real.exp (-u) * (Real.exp (u - M) * M ^ m) = Real.exp (-M) * M ^ m := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  exact hmul_exp.trans_eq hexp_eq

private lemma exp_neg_mul_pow_le_self {u : ℝ} (hu : 0 < u) (m : ℕ) :
    Real.exp (-u) * u ^ m ≤ Real.exp (-(m : ℝ)) * (m : ℝ) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hu.le]
  · exact exp_neg_mul_pow_le_of_le hu (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) m (by simp)

private lemma hasDerivAt_exp_neg_mul_pow (m : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * t ^ m)
      (Real.exp (-u) * ((m : ℝ) * u ^ (m - 1) - u ^ m)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  convert h1.mul (hasDerivAt_pow m u) using 1; ring

private lemma exp_neg_mul_pow_div_factorial_le_inv_sqrt {u : ℝ} (hu : 0 < u) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.exp (-u) * u ^ k / (k ! : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hstirl := Stirling.le_factorial_stirling k
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpow_eq : ((k : ℝ) / Real.exp 1) ^ k = Real.exp (-(k : ℝ)) * (k : ℝ) ^ k := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]; ring
  rw [hpow_eq] at hstirl
  have h1 : Real.exp (-u) * u ^ k ≤ (k ! : ℝ) / Real.sqrt (2 * Real.pi * (k : ℝ)) := by
    refine (exp_neg_mul_pow_le_self hu k).trans ?_
    rw [le_div_iff₀ hsq_pos, mul_comm]; exact hstirl
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hsq_pos, one_mul,
    ← le_div_iff₀ hsq_pos]
  exact h1

/-- Repaired linear bound on `Poi_{lam + x}(η - 1)` for `0 < lam`, `3 ≤ η`, `lam < η - 1`, and
`0 ≤ x`. -/
theorem poissonPMF_pred_le_linear {lam : ℝ} {η : ℕ} (hlam : 0 < lam) (hη : 3 ≤ η)
    (hlam_lt : lam < (η : ℝ) - 1) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(lam + x)) * (lam + x) ^ (η - 1) / ((η - 1)! : ℝ) ≤
      Real.exp (-lam) * lam ^ (η - 1) / ((η - 1)! : ℝ) +
        x / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) := by
  set m : ℕ := η - 1
  have hm1 : 1 ≤ m - 1 := by omega
  have hm_cast : (m : ℝ) = (η : ℝ) - 1 := by
    have : 1 ≤ η := by omega
    simp [m, Nat.cast_sub this]
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (η : ℝ) - 2 := by
    have : 2 ≤ η := by omega
    have hsub : m - 1 = η - 2 := by omega
    rw [hsub, Nat.cast_sub this]; norm_num
  set f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ m / (m ! : ℝ)
  set f' : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((m : ℝ) * t ^ (m - 1) - t ^ m) / (m ! : ℝ)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (hasDerivAt_exp_neg_mul_pow m t).div_const (m ! : ℝ)
  have hf'_bound : ∀ t : ℝ, 0 < t → f' t ≤ 1 / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) := by
    intro t ht
    dsimp only [f']
    have hpow_le : (m : ℝ) * t ^ (m - 1) - t ^ m ≤ (m : ℝ) * t ^ (m - 1) := by
      linarith [pow_pos ht m]
    have hfac_eq : (m ! : ℝ) = (m : ℝ) * ((m - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    calc
      Real.exp (-t) * ((m : ℝ) * t ^ (m - 1) - t ^ m) / (m ! : ℝ)
        ≤ Real.exp (-t) * ((m : ℝ) * t ^ (m - 1)) / (m ! : ℝ) := by gcongr
      _ = Real.exp (-t) * t ^ (m - 1) / ((m - 1)! : ℝ) := by
          rw [hfac_eq]; field_simp [hm_pos.ne']
      _ ≤ 1 / Real.sqrt (2 * Real.pi * ((m - 1 : ℕ) : ℝ)) :=
          exp_neg_mul_pow_div_factorial_le_inv_sqrt ht hm1
      _ = 1 / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) := by rw [hm1_cast]
  have hslope_le : ∀ a b : ℝ, 0 < a → a < b →
      f b - f a ≤ (b - a) / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) := by
    intro a b ha hab
    have hcont : ContinuousOn f (Set.Icc a b) :=
      fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hab hcont
      (fun t _ ↦ hf_deriv t)
    have hfc := hf'_bound c (ha.trans hc_mem.1)
    rwa [hc_eq, div_le_iff₀ (sub_pos.mpr hab), one_div_mul_eq_div] at hfc
  change f (lam + x) ≤ f lam + x / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · by_cases hle : lam + x ≤ (η : ℝ) - 1
    · have h1 := hslope_le lam (lam + x) hlam (by linarith)
      have hsub : lam + x - lam = x := by ring
      rw [hsub] at h1; linarith
    · push Not at hle
      have h1 := hslope_le lam ((η : ℝ) - 1) hlam hlam_lt
      have hf_max : f (lam + x) ≤ f ((η : ℝ) - 1) := by
        dsimp only [f]; rw [← hm_cast]
        exact div_le_div_of_nonneg_right (exp_neg_mul_pow_le_self (by linarith) m)
          (Nat.cast_nonneg _)
      have hsub_le : ((η : ℝ) - 1 - lam) / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) ≤
          x / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith

private lemma sixty_four_le_of_three_quarters_bound {η : ℕ} (h16 : 16 ≤ η)
    (h3 : (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * Real.exp 1 * Real.sqrt (2 * Real.pi)) :
    64 ≤ η := by
  by_contra hlt
  push Not at hlt
  have hrhs_lt : 2 * Real.exp 1 * Real.sqrt (2 * Real.pi) < 18 := by
    have hpi : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, Real.sqrt_nonneg (2 * Real.pi)]
  have hbase_gt : (96 / 100 : ℝ) < 3 * Real.exp (1 / 4) / 4 := by
    have hsum : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg zero_le_one 5
      have hval : ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i ! : ℝ) = 65 / 24 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hpow4 : (128 / 100 : ℝ) ^ (4 : ℕ) < Real.exp (1 / 4) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    linarith [lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow4]
  have hbase_le1 : 3 * Real.exp (1 / 4) / 4 ≤ 1 := by
    have hpow4 : Real.exp (1 / 4) ^ (4 : ℕ) ≤ (4 / 3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three]
    linarith [le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow4]
  have hpow_ge : ∀ k : ℕ, η - 1 ≤ k →
      (96 / 100 : ℝ) ^ k ≤ (3 * Real.exp (1 / 4) / 4) ^ (η - 1) := fun k hk ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) hbase_gt.le (η - 1))
  have hrpow_eq : ∀ n : ℕ, (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := fun n ↦ by
    have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add_of_nonneg (Nat.cast_nonneg n) zero_le_one (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hstep : ∀ a b s : ℕ, a ≤ η → η ≤ b → s ^ 2 ≤ a →
      (18 : ℝ) < (96 / 100 : ℝ) ^ (b - 1) * ((a : ℝ) * (s : ℝ)) → False := by
    intro a b s ha hb hs hnum
    have h1 := hpow_ge (b - 1) (by omega)
    have h2 : (a : ℝ) * (s : ℝ) ≤ (η : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hrpow_eq η]
      have hηa : (a : ℝ) ≤ η := by exact_mod_cast ha
      have hsq : (s : ℝ) ≤ Real.sqrt η := by
        rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg η)]
        have : ((s ^ 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast hs
        push_cast at this
        linarith
      nlinarith
    have hpow_nn : 0 ≤ (96 / 100 : ℝ) ^ (b - 1) := by positivity
    have has_nn : 0 ≤ (a : ℝ) * (s : ℝ) := by positivity
    nlinarith
  rcases lt_or_ge η 33 with h33 | h33
  · exact hstep 16 32 4 h16 (by omega) (by norm_num) (by norm_num)
  · rcases lt_or_ge η 49 with h49 | h49
    · exact hstep 33 48 5 h33 (by omega) (by norm_num) (by norm_num)
    · exact hstep 49 63 7 h49 (by omega) (by norm_num) (by norm_num)

/-- Repaired linear bound on `exp (-(lam + x)) * (lam + x) ^ η` for `0 < lam`, `4 * lam ≤ η`,
`16 ≤ η`, `(3 * exp (1 / 4) / 4) ^ (η - 1) * η ^ (3 / 2) ≤ 2 * exp 1 * √(2 * π)`, and `0 ≤ x`. -/
theorem exp_neg_mul_pow_le_linear {lam : ℝ} {η : ℕ} (hlam : 0 < lam)
    (h1 : 4 * lam ≤ η) (h2 : 16 ≤ η)
    (h3 : (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * Real.exp 1 * Real.sqrt (2 * Real.pi))
    {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(lam + x)) * (lam + x) ^ η ≤
      Real.exp (-lam) * lam ^ η + (((η - 1)! : ℝ) / Real.sqrt η) * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  have h64 : 64 ≤ η := sixty_four_le_of_three_quarters_bound h2 h3
  have hη_ne : η ≠ 0 := by omega
  have hη_pos : (0 : ℝ) < η := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hpow_eta : (η : ℝ) ^ (η - 1) * (η : ℝ) = (η : ℝ) ^ η := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hstirl_pred : Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1) ≤
      ((η - 1)! : ℝ) / Real.sqrt (2 * Real.pi * (η : ℝ)) := by
    have hst := exp_neg_mul_pow_div_factorial_le_inv_sqrt hη_pos (by omega : 1 ≤ η)
    have hfac : (η ! : ℝ) = (η : ℝ) * ((η - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hη_ne).symm
    have hsq2pi_pos : 0 < Real.sqrt (2 * Real.pi * (η : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [hfac, ← hpow_eta] at hst
    have hdiv : Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1) / ((η - 1)! : ℝ) ≤
        1 / Real.sqrt (2 * Real.pi * (η : ℝ)) := by
      refine le_trans (le_of_eq ?_) hst
      field_simp [hη_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (η - 1))).ne']
    rwa [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (η - 1))) hsq2pi_pos, one_mul,
      ← le_div_iff₀ hsq2pi_pos] at hdiv
  have hsqrt_eq : Real.sqrt (2 * Real.pi * (η : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt η :=
    Real.sqrt_mul (by positivity) (η : ℝ)
  by_cases hregime : (3 / 4 : ℝ) * η < lam + x
  · have hx_gt : (1 / 2 : ℝ) * η < x := by linarith
    have hmax : Real.exp (-(lam + x)) * (lam + x) ^ η ≤
        (η : ℝ) * (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1)) := by
      have hpow : (η : ℝ) * (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1)) =
          Real.exp (-(η : ℝ)) * (η : ℝ) ^ η := by rw [← hpow_eta]; ring
      rw [hpow]
      exact exp_neg_mul_pow_le_self (by linarith) η
    have h2_le_sqrt : 2 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    have hbound : (η : ℝ) * (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1)) ≤
        (((η - 1)! : ℝ) / Real.sqrt η) * x := by
      calc
        (η : ℝ) * (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1))
          ≤ (η : ℝ) * (((η - 1)! : ℝ) / Real.sqrt (2 * Real.pi * (η : ℝ))) :=
            mul_le_mul_of_nonneg_left hstirl_pred hη_pos.le
        _ = ((η : ℝ) / Real.sqrt (2 * Real.pi)) * (((η - 1)! : ℝ) / Real.sqrt η) := by
            rw [hsqrt_eq]; ring
        _ ≤ ((η : ℝ) / 2) * (((η - 1)! : ℝ) / Real.sqrt η) := by gcongr
        _ ≤ x * (((η - 1)! : ℝ) / Real.sqrt η) := by
            have : (η : ℝ) / 2 ≤ x := by linarith
            gcongr
        _ = (((η - 1)! : ℝ) / Real.sqrt η) * x := mul_comm _ _
    have hlam_nonneg : 0 ≤ Real.exp (-lam) * lam ^ η := by positivity
    linarith
  · push Not at hregime
    set g : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ η
    set g' : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((η : ℝ) * t ^ (η - 1) - t ^ η)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := hasDerivAt_exp_neg_mul_pow η
    have hg_cont : ContinuousOn g (Set.Icc lam (lam + x)) :=
      fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : lam < lam + x)
      hg_cont (fun t _ ↦ hg_deriv t)
    have hc_pos : 0 < c := hlam.trans hc_mem.1
    have hc_le : c ≤ (3 / 4 : ℝ) * η := hc_mem.2.le.trans hregime
    have hm_cast : ((η - 1 : ℕ) : ℝ) = (η : ℝ) - 1 := by
      have : 1 ≤ η := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hg'c : g' c ≤ (((η - 1)! : ℝ) / Real.sqrt η) := by
      have h1_le : g' c ≤ Real.exp (-c) * c ^ (η - 1) * η := by
        dsimp only [g']
        have : (η : ℝ) * c ^ (η - 1) - c ^ η ≤ (η : ℝ) * c ^ (η - 1) := by
          linarith [pow_pos hc_pos η]
        nlinarith [Real.exp_pos (-c)]
      have h3q : Real.exp (-c) * c ^ (η - 1) ≤
          Real.exp (-((3 / 4 : ℝ) * η)) * ((3 / 4 : ℝ) * η) ^ (η - 1) := by
        refine exp_neg_mul_pow_le_of_le hc_pos (by positivity) (η - 1) ?_
        have hsub1 : c - (3 / 4 : ℝ) * η ≤ 0 := sub_nonpos.mpr hc_le
        have hsub2 : 0 ≤ ((η - 1 : ℕ) : ℝ) - (3 / 4 : ℝ) * η := by
          rw [hm_cast]
          have h16_real : (16 : ℝ) ≤ η := by exact_mod_cast h2
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg hsub1 hsub2
      have hid_exp : Real.exp (-((3 / 4 : ℝ) * η)) * ((3 / 4 : ℝ) * η) ^ (η - 1) * η =
          Real.exp (1 / 4) * ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * η) *
            (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1)) := by
        have hexp_split : Real.exp (-((3 / 4 : ℝ) * η)) =
            Real.exp (1 / 4) * Real.exp (1 / 4) ^ (η - 1) * Real.exp (-(η : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; rw [hm_cast]; ring
        have h_pow_lhs : ((3 / 4 : ℝ) * (η : ℝ)) ^ (η - 1) =
            3 ^ (η - 1) / 4 ^ (η - 1) * (η : ℝ) ^ (η - 1) := by
          rw [mul_pow, div_pow]
        have h_pow_rhs : (3 * Real.exp (1 / 4) / 4) ^ (η - 1) =
            3 ^ (η - 1) * Real.exp (1 / 4) ^ (η - 1) / 4 ^ (η - 1) := by
          rw [div_pow, mul_pow]
        rw [hexp_split, h_pow_lhs, h_pow_rhs]; ring
      have hη_rpow : (η : ℝ) = (η : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt η := by
        have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        rw [h1, Real.rpow_add hη_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        field_simp [hsq_pos.ne']
      have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hη_split : (η : ℝ) / Real.sqrt (2 * Real.pi * (η : ℝ)) =
          (η : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Real.sqrt η) ^ 2) := by
        rw [hsqrt_eq]; nth_rw 1 [hη_rpow]; ring
      have h3_le : Real.exp (1 / 4) * ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * η) *
          (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1)) ≤
          (2 * Real.exp (5 / 4) / Real.sqrt η) * (((η - 1)! : ℝ) / Real.sqrt η) := by
        calc
          Real.exp (1 / 4) * ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * η) *
              (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1))
            ≤ Real.exp (1 / 4) * ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * η) *
                (((η - 1)! : ℝ) / Real.sqrt (2 * Real.pi * (η : ℝ))) := by gcongr
          _ = (Real.exp (1 / 4) / (Real.sqrt (2 * Real.pi) * Real.sqrt η)) *
                ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ)) *
                (((η - 1)! : ℝ) / Real.sqrt η) := by
              have h1 : Real.exp (1 / 4) * ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ)) *
                  (((η - 1)! : ℝ) / Real.sqrt (2 * Real.pi * (η : ℝ))) =
                  Real.exp (1 / 4) * (3 * Real.exp (1 / 4) / 4) ^ (η - 1) *
                    ((η : ℝ) / Real.sqrt (2 * Real.pi * (η : ℝ))) * ((η - 1)! : ℝ) := by ring
              rw [h1, hη_split]; ring
          _ ≤ (Real.exp (1 / 4) / (Real.sqrt (2 * Real.pi) * Real.sqrt η)) *
                (2 * Real.exp 1 * Real.sqrt (2 * Real.pi)) *
                (((η - 1)! : ℝ) / Real.sqrt η) := by gcongr
          _ = (2 * Real.exp (5 / 4) / Real.sqrt η) * (((η - 1)! : ℝ) / Real.sqrt η) := by
              have hexp54 : Real.exp (1 / 4) * Real.exp 1 = Real.exp (5 / 4) := by
                rw [← Real.exp_add]; norm_num
              field_simp [hsqrt2pi_pos.ne', hsq_pos.ne']; rw [← hexp54]
      have hcoef_le : 2 * Real.exp (5 / 4) / Real.sqrt η ≤ 1 := by
        have hexp54_lt : Real.exp (5 / 4) < 4 := by
          have hpow4 : Real.exp (5 / 4) ^ (4 : ℕ) < (4 : ℝ) ^ (4 : ℕ) := by
            rw [← Real.exp_nat_mul]
            have h5 : (4 : ℕ) * (5 / 4 : ℝ) = (5 : ℕ) * (1 : ℝ) := by norm_num
            rw [h5, Real.exp_nat_mul]
            have hexp1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
            exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
          exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4
        have h8_le : 8 ≤ Real.sqrt η := by
          rw [Real.le_sqrt (by norm_num) hη_pos.le]; exact_mod_cast h64
        rw [div_le_one hsq_pos]; linarith
      have hfac_nonneg : 0 ≤ ((η - 1)! : ℝ) / Real.sqrt η := by positivity
      calc
        g' c ≤ Real.exp (-c) * c ^ (η - 1) * η := h1_le
        _ ≤ Real.exp (-((3 / 4 : ℝ) * η)) * ((3 / 4 : ℝ) * η) ^ (η - 1) * η :=
            mul_le_mul_of_nonneg_right h3q hη_pos.le
        _ = Real.exp (1 / 4) * ((3 * Real.exp (1 / 4) / 4) ^ (η - 1) * η) *
              (Real.exp (-(η : ℝ)) * (η : ℝ) ^ (η - 1)) := hid_exp
        _ ≤ (2 * Real.exp (5 / 4) / Real.sqrt η) * (((η - 1)! : ℝ) / Real.sqrt η) := h3_le
        _ ≤ 1 * (((η - 1)! : ℝ) / Real.sqrt η) :=
            mul_le_mul_of_nonneg_right hcoef_le hfac_nonneg
        _ = ((η - 1)! : ℝ) / Real.sqrt η := one_mul _
    rw [hc_eq, div_le_iff₀ (by linarith)] at hg'c
    dsimp only [g] at hg'c
    have hsub : lam + x - lam = x := by ring
    rw [hsub] at hg'c
    linarith

/-- Repaired upper bound on
`(1 + Real.log (1 + x / lam)) * (Real.exp (-(lam + x)) * (lam + x) ^ η / ((η - 1)! : ℝ))`
for `0 < lam`, `2 ≤ η`, `lam < η + 1`, and `η - lam < x`. -/
theorem one_add_log_mul_exp_neg_mul_pow_le {lam : ℝ} {η : ℕ} (hlam : 0 < lam) (hη : 2 ≤ η)
    (hlam_lt : lam < (η : ℝ) + 1) {x : ℝ} (hx : (η : ℝ) - lam < x) :
    (1 + Real.log (1 + x / lam)) *
        (Real.exp (-(lam + x)) * (lam + x) ^ η / ((η - 1)! : ℝ)) ≤
      (1 + Real.log (((η : ℝ) + 1) / lam)) *
        ((η : ℝ) / (Real.sqrt (2 * Real.pi * ((η : ℝ) - 1)) * Real.exp 1) *
          ((η : ℝ) / ((η : ℝ) - 1)) ^ (η - 1)) := by
  set u : ℝ := lam + x
  have hu_gt : (η : ℝ) < u := by linarith
  have hη_pos : (0 : ℝ) < η := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := hη_pos.trans hu_gt
  have h1x_eq : 1 + x / lam = u / lam := by field_simp [hlam.ne']; ring
  rw [h1x_eq]
  change (1 + Real.log (u / lam)) * (Real.exp (-u) * u ^ η / ((η - 1)! : ℝ)) ≤ _
  have hlog_nonneg : 0 ≤ 1 + Real.log (((η : ℝ) + 1) / lam) := by
    linarith [Real.log_pos ((one_lt_div hlam).mpr hlam_lt)]
  have hprod_le : (1 + Real.log (u / lam)) * (Real.exp (-u) * u ^ η) ≤
      (1 + Real.log (((η : ℝ) + 1) / lam)) * (Real.exp (-(η : ℝ)) * (η : ℝ) ^ η) := by
    by_cases hu_le : u ≤ (η : ℝ) + 1
    · have hlog_le : 1 + Real.log (u / lam) ≤ 1 + Real.log (((η : ℝ) + 1) / lam) := by gcongr
      exact mul_le_mul hlog_le (exp_neg_mul_pow_le_self hu_pos η) (by positivity) hlog_nonneg
    · push Not at hu_le
      set Φ : ℝ → ℝ := fun t ↦ (1 + Real.log (t / lam)) * (Real.exp (-t) * t ^ η)
      set Φ' : ℝ → ℝ := fun t ↦
        (1 / t) * (Real.exp (-t) * t ^ η) +
          (1 + Real.log (t / lam)) * (Real.exp (-t) * ((η : ℝ) * t ^ (η - 1) - t ^ η))
      have hΦ_deriv : ∀ t : ℝ, (η : ℝ) < t → HasDerivAt Φ (Φ' t) t := by
        intro t ht
        have ht_pos : 0 < t := hη_pos.trans ht
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.log (s / lam)) (1 / t) t := by
          have hdiv : HasDerivAt (fun s : ℝ ↦ s / lam) (1 / lam) t :=
            (hasDerivAt_id t).div_const lam
          have hadd := (hdiv.log (div_pos ht_pos hlam).ne').const_add 1
          convert hadd using 1
          field_simp [hlam.ne', ht_pos.ne']
        exact h1.mul (hasDerivAt_exp_neg_mul_pow η t)
      have hΦ_cont : ContinuousOn Φ (Set.Icc ((η : ℝ) + 1) u) :=
        fun t ht ↦ (hΦ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' hu_le hΦ_cont
        (fun t ht ↦ hΦ_deriv t (by linarith [ht.1]))
      have hc_gt : (η : ℝ) + 1 < c := hc_mem.1
      have hc_pos : 0 < c := by linarith
      have hΦ'c : Φ' c ≤ 0 := by
        have h1_lt : 1 < 1 + Real.log (c / lam) := by
          linarith [Real.log_pos ((one_lt_div hlam).mpr (hlam_lt.trans hc_gt))]
        have hsub_neg : (η : ℝ) - c < -1 := by linarith
        have hid : Φ' c = Real.exp (-c) * c ^ (η - 1) *
            (1 + (1 + Real.log (c / lam)) * ((η : ℝ) - c)) := by
          dsimp only [Φ']
          have hc_pow : c ^ η = c * c ^ (η - 1) := by
            rw [← pow_succ' c (η - 1), Nat.sub_add_cancel (by omega)]
          rw [hc_pow]; field_simp [hc_pos.ne']
        have hbrack : 1 + (1 + Real.log (c / lam)) * ((η : ℝ) - c) ≤ 0 := by nlinarith
        rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbrack
      have hΦ_le : Φ u ≤ Φ ((η : ℝ) + 1) := by
        have hsub_pos : 0 < u - ((η : ℝ) + 1) := sub_pos.mpr hu_le
        rw [hc_eq, div_le_iff₀ hsub_pos, zero_mul] at hΦ'c; linarith
      exact hΦ_le.trans (mul_le_mul_of_nonneg_left
        (exp_neg_mul_pow_le_self (by positivity) η) hlog_nonneg)
  have hstirl : Real.exp (-(η : ℝ)) * (η : ℝ) ^ η / ((η - 1)! : ℝ) ≤
      (η : ℝ) / (Real.sqrt (2 * Real.pi * ((η : ℝ) - 1)) * Real.exp 1) *
        ((η : ℝ) / ((η : ℝ) - 1)) ^ (η - 1) := by
    set m : ℕ := η - 1
    have hm1 : 1 ≤ m := by omega
    have hm_cast : (m : ℝ) = (η : ℝ) - 1 := by
      have : 1 ≤ η := by omega
      simp [m, Nat.cast_sub this]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hbase := exp_neg_mul_pow_div_factorial_le_inv_sqrt hm_pos hm1
    have hpow_eta : (η : ℝ) ^ m * (η : ℝ) = (η : ℝ) ^ η := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hexp_eta : Real.exp (-(η : ℝ)) = Real.exp (-1) * Real.exp (-(m : ℝ)) := by
      rw [← Real.exp_add]; congr 1; rw [hm_cast]; ring
    have hid1 : Real.exp (-(η : ℝ)) * (η : ℝ) ^ η / (m ! : ℝ) =
        ((η : ℝ) / Real.exp 1 * ((η : ℝ) / ((η : ℝ) - 1)) ^ m) *
          (Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m ! : ℝ)) := by
      rw [← hm_cast, div_pow, hexp_eta, Real.exp_neg (1 : ℝ)]
      have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := (pow_pos hm_pos m).ne'
      field_simp [Real.exp_ne_zero 1, hm_pow_ne]; rw [← hpow_eta]; ring
    have hid2 : (η : ℝ) / (Real.sqrt (2 * Real.pi * ((η : ℝ) - 1)) * Real.exp 1) *
        ((η : ℝ) / ((η : ℝ) - 1)) ^ m =
        ((η : ℝ) / Real.exp 1 * ((η : ℝ) / ((η : ℝ) - 1)) ^ m) *
          (1 / Real.sqrt (2 * Real.pi * (m : ℝ))) := by
      rw [← hm_cast]; ring
    have hsub_pos : 0 < (η : ℝ) - 1 := by rw [← hm_cast]; exact hm_pos
    have hcoef_nn : 0 ≤ (η : ℝ) / Real.exp 1 * ((η : ℝ) / ((η : ℝ) - 1)) ^ m := by positivity
    rw [hid1, hid2]
    exact mul_le_mul_of_nonneg_left hbase hcoef_nn
  have hrew : (1 + Real.log (u / lam)) * (Real.exp (-u) * u ^ η / ((η - 1)! : ℝ)) =
      (1 + Real.log (u / lam)) * (Real.exp (-u) * u ^ η) / ((η - 1)! : ℝ) := by ring
  have hrew2 : (1 + Real.log (((η : ℝ) + 1) / lam)) *
      (Real.exp (-(η : ℝ)) * (η : ℝ) ^ η / ((η - 1)! : ℝ)) =
      (1 + Real.log (((η : ℝ) + 1) / lam)) *
        (Real.exp (-(η : ℝ)) * (η : ℝ) ^ η) / ((η - 1)! : ℝ) := by ring
  rw [hrew]
  exact (div_le_div_of_nonneg_right hprod_le (Nat.cast_nonneg _)).trans
    (hrew2 ▸ mul_le_mul_of_nonneg_left hstirl hlog_nonneg)

end RepairedSlopeBounds

end Papers.arxiv_2310_15756
