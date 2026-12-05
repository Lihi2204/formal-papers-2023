module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import Papers.arxiv_2305_13229.Basic

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import PaperLib.Probability.Renewal.StoppedWalk
import PaperLib.Probability.Tightness
import Papers.arxiv_2305_13229.CentralLimitTheorem
import Papers.arxiv_2305_13229.MeanSharpness
import TauCeti.MeasureTheory.MeasurableSpace.Eval

/-!
# Laws of Large Numbers for Processes with Regenerative Increments (`arXiv:2305.13229`, Section 4)

This module formalizes Section 4 (`\label{SLLN}`) of Svante Janson, *On a central limit theorem in
renewal theory* (`main.tex`, `arXiv:2305.13229v1`).

1. **Theorem 4.1(i) (`\label{TLLN1}`, Weak LLN)**: for a càdlàg process $Z$ with regenerative
   increments over $\xi$ (`HasRegenerativeIncrements Z ξ P`) such that $\mu = \mathbb{E}[\xi_0]$
   and $\mathbb{E}[Z(\xi_0)]$ are finite (with $a = \mathbb{E}[Z(\xi_0)] / \mu$),
   $$Z(t) / t \xrightarrow{p} a \qquad \text{as } t \to \infty.$$
   Following Janson's proof, the strong laws for stopped sums and straddling cycle increments give
   $Z(T_{N(t)+1}) / t \to a$ a.s. and $\eta_{N(t)} / t \to 0$ a.s., hence $Z(T_{N(t)}) / t \to a$
   a.s. (and in probability), while $|Z(t) - Z(T_{N(t)})| / t \le M_{N(t)} / t \to 0$ in
   probability by Lemma 2.2 (`tendstoInMeasure_mul_eval_renewalCountNat_zero`) applied to
   $Y_n = M_n$ and $\delta(t) = t^{-1}$.
2. **Theorem 4.1(ii) (`\label{TLLN2}`, Strong LLN) & Remark 4.2 (`\label{RLLN}`)**: under
   $\mathbb{E}[\xi_0] < \infty$ and $\mathbb{E}[|Z(\xi_0)|] < \infty$, the strong law
   $$Z(t) / t \xrightarrow{\text{a.s.}} a \qquad \text{as } t \to \infty$$
   holds if and only if $\mathbb{E}[M_0] < \infty$ (`Integrable (regenCycleSup Z ξ 0) P`),
   where $M_0 = \sup_{0 \le s \le \xi_0} |Z(s)|$. In particular, $\mathbb{E}[M_0] < \infty$ implies
   $Z(t) / t \to a$ almost surely.
3. **Non-vacuity and WLLN/SLLN gap witnesses**: `HasRegenerativeIncrements.exists_slln_witness`
   exhibits a non-degenerate Poisson-counting regenerative process satisfying both WLLN and SLLN
   with $\mu = 1$ and $a = 1$, while `HasRegenerativeIncrements.exists_wlln_not_slln_witness` uses
   the Pareto renewal process ($\alpha = 2, \beta = 2$) to show that WLLN can hold (`a = 0`) while
   $\mathbb{E}[M_0] = \infty$ and SLLN fails.

## Main declarations

* **Theorem 4.1(i) (`\label{TLLN1}`)**:
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements`
  `.ae_tendsto_arrival_renewalCountNat_div_regenDrift`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.tendstoInMeasure_div_regenDrift`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.tendstoInMeasure_div_regenDrift_real`.
* **Theorem 4.1(ii) (`\label{TLLN2}`) & Remark 4.2 (`\label{RLLN}`)**:
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements`
  `.ae_tendsto_div_regenDrift_iff_integrable_regenCycleSup`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements`
  `.ae_tendsto_div_regenDrift_of_integrable_regenCycleSup`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements`
  `.ae_tendsto_div_regenDrift_real_of_integrable_regenCycleSup`.
* **Witnesses**:
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.exists_slln_witness`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.exists_wlln_not_slln_witness`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Theorem 4.1(i) (`\label{TLLN1}`, `\label{ve1}`, `main.tex` lines 1279–1340):
  `HasRegenerativeIncrements.ae_tendsto_arrival_renewalCountNat_div_regenDrift`,
  `HasRegenerativeIncrements.tendstoInMeasure_div_regenDrift`,
  `HasRegenerativeIncrements.tendstoInMeasure_div_regenDrift_real`.
* Theorem 4.1(ii) (`\label{TLLN2}`), equations `\label{ve2}`, `\label{uj1}`–`\label{ve8}`, and
  Remark 4.2 (`\label{RLLN}`, `main.tex` lines 1293–1391):
  `HasRegenerativeIncrements.ae_tendsto_div_regenDrift_iff_integrable_regenCycleSup`,
  `HasRegenerativeIncrements.ae_tendsto_div_regenDrift_of_integrable_regenCycleSup`,
  `HasRegenerativeIncrements.ae_tendsto_div_regenDrift_real_of_integrable_regenCycleSup`.
* Gap between `\label{TLLN1}` and `\label{TLLN2}` (`Remark \label{RLLN}`, lines 1386–1391):
  `HasRegenerativeIncrements.exists_slln_witness`,
  `HasRegenerativeIncrements.exists_wlln_not_slln_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Helper lemmas for convergence in measure and pathwise cycle-supremum decay -/

section Helpers

private lemma tendstoInMeasure_add_const_of_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : ℝ≥0 → Ω → ℝ} {a : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun t ω ↦ f t ω + g t ω) atTop (fun _ ↦ a) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hsub (t : ℝ≥0) :
      {ω | ε ≤ dist (f t ω + g t ω) a} ⊆
        {ω | ε / 2 ≤ dist (f t ω) a} ∪ {ω | ε / 2 ≤ dist (g t ω) 0} := by
    intro ω hω
    rw [mem_union]
    by_contra hnot
    rw [not_or] at hnot
    have h1 : dist (f t ω) a < ε / 2 := lt_of_not_ge hnot.1
    have h2 : dist (g t ω) 0 < ε / 2 := lt_of_not_ge hnot.2
    have htri : dist (f t ω + g t ω) a ≤ dist (f t ω) a + dist (g t ω) 0 := by
      simpa only [Real.dist_eq, sub_zero, add_sub_right_comm] using
        abs_add_le (f t ω - a) (g t ω)
    linarith [show ε ≤ dist (f t ω + g t ω) a from hω]
  have hsum : Tendsto (fun t : ℝ≥0 ↦
      P {ω | ε / 2 ≤ dist (f t ω) a} + P {ω | ε / 2 ≤ dist (g t ω) 0}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, add_zero] using
      (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun t ↦ (measure_mono (hsub t)).trans (measure_union_le _ _))

private lemma tendsto_sub_arrival_div_renewalCountNat_iff_supIco {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) {ω : Ω}
    (hω_arr : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop) :
    Tendsto (fun t : ℝ≥0 ↦
        (Z t ω - Z (arrival ξ (renewalCountNat ξ t ω) ω) ω) / (renewalCountNat ξ t ω : ℝ))
      atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ regenCycleSupIco Z ξ (n + 1) ω / (n : ℝ)) atTop (𝓝 0) := by
  have hN_top : Tendsto (fun t : ℝ≥0 ↦ renewalCountNat ξ t ω) atTop atTop :=
    tendsto_renewalCountNat_atTop hω_arr
  constructor
  · intro hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hlim (ε / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω_arr.eventually_ge_atTop T₀)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hT_ge : T₀ ≤ arrival ξ (n + 1) ω :=
      hN₀ (n + 1) ((le_max_left N₀ 1).trans (Nat.le_succ_of_le hn))
    have hsup_le : regenCycleSupIco Z ξ (n + 1) ω ≤ ε / 4 * ((n + 1 : ℕ) : ℝ) := by
      rw [regenCycleSupIco_eq_skorokhodSupIco Z ξ hZ.cadlag]
      refine skorokhodSupIco_le (by positivity) fun s hs ↦ ?_
      rw [regenCyclePath_apply, min_eq_left hs.le]
      let t : ℝ≥0 := s + arrival ξ (n + 1) ω
      have ht_ge : arrival ξ (n + 1) ω ≤ t := le_add_self
      have ht_lt : t < arrival ξ (n + 2) ω := by
        rw [arrival_succ, add_comm (arrival ξ (n + 1) ω)]
        exact add_lt_add_left hs _
      have hNt : renewalCountNat ξ t ω = n + 1 :=
        (renewalCountNat_eq_iff hω_arr).mpr ⟨ht_ge, ht_lt⟩
      have hdist := hT₀ t (hT_ge.trans ht_ge)
      rw [Real.dist_eq, sub_zero, hNt, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))] at hdist
      exact (div_lt_iff₀ (by positivity)).mp hdist |>.le
    have hsup_nn : 0 ≤ regenCycleSupIco Z ξ (n + 1) ω := by
      rw [regenCycleSupIco_eq_skorokhodSupIco Z ξ hZ.cadlag]
      exact skorokhodSupIco_nonneg _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup_nn hn_pos.le), div_lt_iff₀ hn_pos]
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
    have hmul : ε / 4 * ((n + 1 : ℕ) : ℝ) ≤ ε / 4 * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    have hlt : ε / 4 * (2 * (n : ℝ)) < ε * (n : ℝ) := by
      have : ε / 4 * (2 * (n : ℝ)) = (ε / 2) * (n : ℝ) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right (half_lt_self hε) hn_pos
    exact hsup_le.trans_lt (hmul.trans_lt hlt)
  · intro hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hlim ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hN_top.eventually_ge_atTop (max N₀ 1 + 1))
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have hNt_ge : max N₀ 1 + 1 ≤ renewalCountNat ξ t ω := hT₀ t ht
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : renewalCountNat ξ t ω ≠ 0)
    have hn_ge : max N₀ 1 ≤ n := by omega
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hM_lt : regenCycleSupIco Z ξ (n + 1) ω / (n : ℝ) < ε := by
      have hd := hN₀ n ((le_max_left N₀ 1).trans hn_ge)
      have hsup_nn : 0 ≤ regenCycleSupIco Z ξ (n + 1) ω := by
        rw [regenCycleSupIco_eq_skorokhodSupIco Z ξ hZ.cadlag]
        exact skorokhodSupIco_nonneg _ _
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup_nn hn_pos.le)] at hd
    have ht_ge : arrival ξ (n + 1) ω ≤ t := by
      simpa only [hn_eq] using arrival_renewalCountNat_le hω_arr t
    have ht_lt : t < arrival ξ (n + 2) ω := by
      simpa only [hn_eq] using lt_arrival_renewalCountNat_succ hω_arr t
    let s : ℝ≥0 := t - arrival ξ (n + 1) ω
    have hs_lt : s < ξ (n + 1) ω := by
      refine lt_of_add_lt_add_right (a := arrival ξ (n + 1) ω) ?_
      rw [tsub_add_cancel_of_le ht_ge]
      simpa only [arrival_succ, add_comm] using ht_lt
    have habs_le : |Z t ω - Z (arrival ξ (n + 1) ω) ω| ≤ regenCycleSupIco Z ξ (n + 1) ω := by
      rw [regenCycleSupIco_eq_skorokhodSupIco Z ξ hZ.cadlag]
      have hval : |regenCyclePath Z ξ hZ.cadlag (n + 1) ω s| =
          |Z t ω - Z (arrival ξ (n + 1) ω) ω| := by
        simp only [regenCyclePath_apply, s, min_eq_left hs_lt.le, tsub_add_cancel_of_le ht_ge]
      exact hval ▸ le_skorokhodSupIco hs_lt _
    rw [Real.dist_eq, sub_zero, hn_eq, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
    calc |Z t ω - Z (arrival ξ (n + 1) ω) ω| / ((n + 1 : ℕ) : ℝ)
        ≤ regenCycleSupIco Z ξ (n + 1) ω / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right habs_le (Nat.cast_nonneg _)
      _ ≤ regenCycleSupIco Z ξ (n + 1) ω / (n : ℝ) := by
          have hsup_nn : 0 ≤ regenCycleSupIco Z ξ (n + 1) ω := by
            rw [regenCycleSupIco_eq_skorokhodSupIco Z ξ hZ.cadlag]
            exact skorokhodSupIco_nonneg _ _
          exact div_le_div_of_nonneg_left hsup_nn hn_pos (by exact_mod_cast Nat.le_succ n)
      _ < ε := hM_lt

end Helpers

/-! ### 2. Theorem 4.1 (`\label{TLLN}`) and Remark 4.2 (`\label{RLLN}`) -/

namespace HasRegenerativeIncrements

section LawOfLargeNumbers

/-- Almost-sure convergence $Z(T_{N(t)}) / t \to a$ for a regenerative-increment process with
finite mean interarrival time $\mu = \mathbb{E}[\xi_0]$ and integrable first-cycle increment
$Z(\xi_0)$. -/
theorem ae_tendsto_arrival_renewalCountNat_div_regenDrift
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ Z (arrival ξ (renewalCountNat ξ t ω) ω) ω / (t : ℝ))
        atTop (𝓝 (regenDrift Z ξ P)) := by
  have := hZ.isProbabilityMeasure
  have hInc0_eq : regenCycleInc Z ξ 0 = fun ω ↦ Z (ξ 0 ω) ω :=
    funext fun ω ↦ regenCycleInc_zero ξ (hZ.zero_eq ω)
  have hInc0_int : Integrable (regenCycleInc Z ξ 0) P := hInc0_eq ▸ hZ1_int
  have ha_eq : (∫ ω, regenCycleInc Z ξ 0 ω ∂P) / (∫ ω, (ξ 0 ω : ℝ) ∂P) = regenDrift Z ξ P := by
    rw [hInc0_eq, ← regenMean_def, ← regenDrift_def]
  have hsucc := ae_tendsto_sum_range_renewalCountNat_succ_div
    hZ.iIndepFun_pair_inc hZ.identDistrib_pair_inc hZ.measure_ξ_zero_lt_one hT_int hInc0_int
  have heta := ae_tendsto_eval_renewalCountNat_div
    hZ.iIndepFun_pair_inc hZ.identDistrib_pair_inc hZ.measure_ξ_zero_lt_one hInc0_int
  filter_upwards [hsucc, heta] with ω h1 h2
  rw [ha_eq] at h1
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr fun t ↦ ?_
  rw [← regenCycleSum_def, regenCycleSum_eq ξ _ (hZ.zero_eq ω), ← sub_div, regenCycleInc_def,
    sub_sub_cancel]

/-- **Theorem 4.1(i) (`\label{TLLN1}`, Weak Law of Large Numbers)**: if $Z$ has regenerative
increments over $\xi$ with finite mean interarrival time $\mu = \mathbb{E}[\xi_0]$ and integrable
first-cycle increment $Z(\xi_0)$, then $Z(t) / t \to a$ in `P`-measure as $t \to \infty$
(`t : ℝ≥0`), where $a = \mathrm{regenDrift}\ Z\ \xi\ P$. -/
theorem tendstoInMeasure_div_regenDrift
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ Z t ω / (t : ℝ)) atTop (fun _ ↦ regenDrift Z ξ P) := by
  have := hZ.isProbabilityMeasure
  have harr_meas (t : ℝ≥0) :
      AEStronglyMeasurable (fun ω ↦ Z (arrival ξ (renewalCountNat ξ t ω) ω) ω / (t : ℝ)) P := by
    have hτ : Measurable (fun ω ↦ arrival ξ (renewalCountNat ξ t ω) ω) :=
      (measurable_pi_iff.mpr fun k ↦ measurable_arrival hZ.measurable_ξ k).eval_index
        (measurable_renewalCountNat hZ.measurable_ξ t)
    exact ((measurable_eval_of_isRightContinuous hZ.measurable_Z
      (fun ω ↦ (hZ.cadlag ω).isRightContinuous) hτ).div_const (t : ℝ)).aestronglyMeasurable
  have htm_arr :
      TendstoInMeasure P
        (fun (t : ℝ≥0) ω ↦ Z (arrival ξ (renewalCountNat ξ t ω) ω) ω / (t : ℝ))
        atTop (fun _ ↦ regenDrift Z ξ P) :=
    tendstoInMeasure_of_tendsto_ae_filter harr_meas
      (hZ.ae_tendsto_arrival_renewalCountNat_div_regenDrift hT_int hZ1_int)
  have hδ : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have htm_sup :
      TendstoInMeasure P
        (fun (t : ℝ≥0) ω ↦ (t : ℝ)⁻¹ * regenCycleSup Z ξ (renewalCountNat ξ t ω) ω)
        atTop 0 :=
    tendstoInMeasure_mul_eval_renewalCountNat_zero hZ.measurable_ξ hZ.measurable_regenCycleSup
      hZ.iIndepFun_pair_sup hZ.identDistrib_pair_sup hZ.measure_ξ_zero_lt_one hT_int hδ
  have htm_diff :
      TendstoInMeasure P
        (fun (t : ℝ≥0) ω ↦ (Z t ω - Z (arrival ξ (renewalCountNat ξ t ω) ω) ω) / (t : ℝ))
        atTop 0 := by
    rw [tendstoInMeasure_iff_dist] at htm_sup ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htm_sup ε hε)
      (fun _ ↦ zero_le) (fun t ↦ measure_mono_ae ?_)
    filter_upwards [hZ.ae_tendsto_arrival_atTop] with ω hω hge
    simp only [Real.dist_eq, Pi.zero_apply, sub_zero] at hge ⊢
    have hle := hZ.abs_sub_arrival_renewalCountNat_le hω t
    have hnn : 0 ≤ (t : ℝ)⁻¹ * regenCycleSup Z ξ (renewalCountNat ξ t ω) ω :=
      mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg t)) (hZ.regenCycleSup_nonneg _ _)
    rw [abs_of_nonneg hnn]
    rw [abs_div, abs_of_nonneg (NNReal.coe_nonneg t), div_eq_inv_mul] at hge
    exact hge.trans (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (NNReal.coe_nonneg t)))
  have hsum := tendstoInMeasure_add_const_of_zero htm_arr htm_diff
  refine hsum.congr (fun t ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  rw [← add_div, add_sub_cancel]

/-- **Theorem 4.1(i) (`\label{TLLN1}`, real-time `t : ℝ` form)**: continuous-time weak law of
large numbers $Z(t^+) / t \to a$ in `P`-measure along `atTop : Filter ℝ`. -/
theorem tendstoInMeasure_div_regenDrift_real
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P) :
    TendstoInMeasure P (fun (t : ℝ) ω ↦ Z t.toNNReal ω / t) atTop (fun _ ↦ regenDrift Z ξ P) := by
  have hbase := tendstoInMeasure_iff_dist.mp (hZ.tendstoInMeasure_div_regenDrift hT_int hZ1_int)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have htoNN : Tendsto Real.toNNReal (atTop : Filter ℝ) atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b : ℝ), fun x hx ↦
      NNReal.coe_le_coe.mp (hx.trans (Real.le_coe_toNNReal x))⟩
  refine ((hbase ε hε).comp htoNN).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, Real.coe_toNNReal t ht]

/-- **Remark 4.2 (`\label{RLLN}`, Strong LLN integrability equivalence)**: assuming
$\mathbb{E}[\xi_0] < \infty$ and $\mathbb{E}[|Z(\xi_0)|] < \infty$, the strong law of large numbers
$Z(t) / t \to a$ almost surely holds if and only if the closed first-cycle supremum
$M_0 = \sup_{0 \le s \le \xi_0} |Z(s)|$ is integrable (`Integrable (regenCycleSup Z ξ 0) P`). -/
theorem ae_tendsto_div_regenDrift_iff_integrable_regenCycleSup
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 (regenDrift Z ξ P))) ↔
      Integrable (regenCycleSup Z ξ 0) P := by
  have := hZ.isProbabilityMeasure
  let μ : ℝ := regenMean ξ P
  let a : ℝ := regenDrift Z ξ P
  have hμ_pos : 0 < μ := hZ.regenMean_pos hT_int
  have hμ_inv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
  have hae_N : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat ξ t ω : ℝ) / (t : ℝ)) atTop (𝓝 μ⁻¹) := by
    have hμ_int : 0 < ∫ ω, (ξ 0 ω : ℝ) ∂P := regenMean_def ξ P ▸ hμ_pos
    simpa only [← regenMean_def ξ P] using
      ae_tendsto_renewalCountNat_div_of_integrable (fun _ _ hij ↦ hZ.iIndepFun_ξ.indepFun hij)
        hZ.identDistrib_ξ hT_int hμ_int
  have hae_path :
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 a)) ↔
        ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ ↦ regenCycleSupIco Z ξ (n + 1) ω / (n : ℝ)) atTop (𝓝 0) := by
    have hae_good : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ arrival ξ n ω) atTop atTop ∧
        Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat ξ t ω : ℝ) / (t : ℝ)) atTop (𝓝 μ⁻¹) ∧
        Tendsto (fun t : ℝ≥0 ↦ Z (arrival ξ (renewalCountNat ξ t ω) ω) ω / (t : ℝ)) atTop (𝓝 a) :=
      hZ.ae_tendsto_arrival_atTop.and <|
        hae_N.and (hZ.ae_tendsto_arrival_renewalCountNat_div_regenDrift hT_int hZ1_int)
    have hpt : ∀ ω,
        Tendsto (fun n ↦ arrival ξ n ω) atTop atTop ∧
        Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat ξ t ω : ℝ) / (t : ℝ)) atTop (𝓝 μ⁻¹) ∧
        Tendsto (fun t : ℝ≥0 ↦ Z (arrival ξ (renewalCountNat ξ t ω) ω) ω / (t : ℝ)) atTop (𝓝 a) →
        (Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 a) ↔
          Tendsto (fun n : ℕ ↦ regenCycleSupIco Z ξ (n + 1) ω / (n : ℝ)) atTop (𝓝 0)) := by
      rintro ω ⟨hω_arr, hω_N, hω_base⟩
      have h1 :
          Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 a) ↔
            Tendsto (fun t : ℝ≥0 ↦
                (Z t ω - Z (arrival ξ (renewalCountNat ξ t ω) ω) ω) / (t : ℝ))
              atTop (𝓝 0) := by
        constructor
        · intro h
          have hsub := h.sub hω_base
          rw [sub_self] at hsub
          exact hsub.congr fun t ↦ by rw [← sub_div]
        · intro h
          have hadd := hω_base.add h
          rw [add_zero] at hadd
          exact hadd.congr fun t ↦ by rw [← add_div, add_sub_cancel]
      have h2 :
          Tendsto (fun t : ℝ≥0 ↦
              (Z t ω - Z (arrival ξ (renewalCountNat ξ t ω) ω) ω) / (t : ℝ))
            atTop (𝓝 0) ↔
            Tendsto (fun t : ℝ≥0 ↦
                (Z t ω - Z (arrival ξ (renewalCountNat ξ t ω) ω) ω) / (renewalCountNat ξ t ω : ℝ))
              atTop (𝓝 0) := by
        have hN_top := tendsto_renewalCountNat_atTop hω_arr
        have hratio_inv :
            Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) / (renewalCountNat ξ t ω : ℝ)) atTop (𝓝 μ) := by
          simpa only [inv_inv] using (hω_N.inv₀ hμ_inv_pos.ne').congr fun t ↦ inv_div _ _
        constructor
        · intro h
          have hmul := h.mul hratio_inv
          rw [zero_mul] at hmul
          refine hmul.congr' ((eventually_gt_atTop (0 : ℝ≥0)).mono fun t ht ↦ ?_)
          exact div_mul_div_cancel₀ (NNReal.coe_pos.mpr ht).ne'
        · intro h
          have hmul := h.mul hω_N
          rw [zero_mul] at hmul
          refine hmul.congr' ((hN_top.eventually_ge_atTop 1).mono fun t ht ↦ ?_)
          have hN_ne : (renewalCountNat ξ t ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact div_mul_div_cancel₀ hN_ne
      exact h1.trans
        (h2.trans (tendsto_sub_arrival_div_renewalCountNat_iff_supIco hZ hω_arr))
    constructor
    · intro h
      filter_upwards [h, hae_good] with ω hω hg using (hpt ω hg).mp hω
    · intro h
      filter_upwards [h, hae_good] with ω hω hg using (hpt ω hg).mpr hω
  have hM'_indep : iIndepFun (regenCycleSupIco Z ξ) P :=
    hZ.iIndepFun_pair_supIco.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hM'_id : ∀ n, IdentDistrib (regenCycleSupIco Z ξ n) (regenCycleSupIco Z ξ 0) P P :=
    fun n ↦ (hZ.identDistrib_pair_supIco n).comp measurable_snd
  have hM'_iff :
      Integrable (regenCycleSupIco Z ξ 0) P ↔ Integrable (regenCycleSup Z ξ 0) P := by
    have hae_sup :
        regenCycleSup Z ξ 0 =ᵐ[P] fun ω ↦ max (regenCycleSupIco Z ξ 0 ω) |Z (ξ 0 ω) ω| :=
      hZ.ae_pos_ξ.mono fun ω hpos ↦ by
        rw [hZ.regenCycleSup_eq_max_supIco hpos, regenCycleInc_zero ξ (hZ.zero_eq ω)]
    have hM'_nn : ∀ ω, 0 ≤ regenCycleSupIco Z ξ 0 ω := fun ω ↦ by
      rw [regenCycleSupIco_eq_skorokhodSupIco Z ξ hZ.cadlag]
      exact skorokhodSupIco_nonneg _ _
    constructor
    · intro hM'_int
      refine (hM'_int.add hZ1_int.abs).mono' (hZ.measurable_regenCycleSup 0).aestronglyMeasurable ?_
      filter_upwards [hae_sup] with ω hω
      rw [Real.norm_of_nonneg (hZ.regenCycleSup_nonneg 0 ω), hω]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (hM'_nn ω))
    · intro hM_int
      refine hM_int.mono' (hZ.measurable_regenCycleSupIco 0).aestronglyMeasurable ?_
      filter_upwards [hae_sup] with ω hω
      rw [Real.norm_of_nonneg (hM'_nn ω), hω]
      exact le_max_left _ _
  exact hae_path.trans
    ((ae_tendsto_succ_div_nat_zero_iff_integrable hM'_indep hM'_id).trans hM'_iff)

/-- **Theorem 4.1(ii) (`\label{TLLN2}`, Strong Law of Large Numbers)**: if $Z$ has regenerative
increments over $\xi$ with $\mathbb{E}[\xi_0] < \infty$ and
$\mathbb{E}[M_0] < \infty$ (`Integrable (regenCycleSup Z ξ 0) P`), then
$Z(t) / t \to a$ almost surely as $t \to \infty$ (`t : ℝ≥0`). -/
theorem ae_tendsto_div_regenDrift_of_integrable_regenCycleSup
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 (regenDrift Z ξ P)) := by
  have hZ1_meas : Measurable (fun ω ↦ Z (ξ 0 ω) ω) := by
    have heq : (fun ω ↦ Z (ξ 0 ω) ω) = regenCycleInc Z ξ 0 :=
      funext fun ω ↦ (regenCycleInc_zero ξ (hZ.zero_eq ω)).symm
    exact heq ▸ hZ.measurable_regenCycleInc 0
  have hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P :=
    hM_int.mono' hZ1_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hZ.abs_eval_first_le_regenCycleSup ω)
  exact (hZ.ae_tendsto_div_regenDrift_iff_integrable_regenCycleSup hT_int hZ1_int).mpr hM_int

/-- **Theorem 4.1(ii) (`\label{TLLN2}`, real-time `t : ℝ` form)**: continuous-time strong law of
large numbers $Z(t^+) / t \to a$ almost surely along `atTop : Filter ℝ`. -/
theorem ae_tendsto_div_regenDrift_real_of_integrable_regenCycleSup
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ Z t.toNNReal ω / t) atTop (𝓝 (regenDrift Z ξ P)) := by
  have htoNN : Tendsto Real.toNNReal (atTop : Filter ℝ) atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b : ℝ), fun x hx ↦
      NNReal.coe_le_coe.mp (hx.trans (Real.le_coe_toNNReal x))⟩
  filter_upwards [hZ.ae_tendsto_div_regenDrift_of_integrable_regenCycleSup hT_int hM_int] with ω hω
  refine (hω.comp htoNN).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, Real.coe_toNNReal t ht]

/-! ### 3. Non-vacuity and WLLN/SLLN gap witnesses -/

section Witnesses

private lemma one_le_paretoInterarrival (i : ℕ) (ω : paretoRenewalSpace) :
    1 ≤ paretoInterarrival i ω := by
  rw [paretoInterarrival_apply]; exact le_max_right _ _

private lemma measurable_paretoInterarrival_zero : Measurable (paretoInterarrival 0) := by
  have heq : paretoInterarrival 0 = fun ω : paretoRenewalSpace ↦ max (ω 0) 1 :=
    funext (paretoInterarrival_apply 0)
  rw [heq]; exact (measurable_pi_apply 0).max measurable_const

private lemma tendsto_arrival_paretoInterarrival_local (ω : paretoRenewalSpace) :
    Tendsto (fun n ↦ arrival paretoInterarrival n ω) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by
    rw [arrival_def]
    calc (n : ℝ≥0) = ∑ _i ∈ Finset.range n, (1 : ℝ≥0) := by simp
      _ ≤ ∑ i ∈ Finset.range n, paretoInterarrival i ω :=
        Finset.sum_le_sum fun i _ ↦ one_le_paretoInterarrival i ω)
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))

private lemma map_paretoInterarrival_zero {α : ℝ} (hα : 0 < α) :
    (paretoRenewalMeasure α).map (paretoInterarrival 0) = paretoRenewalLaw α := by
  have := isProbabilityMeasure_paretoRenewalLaw hα
  have hmap : (paretoRenewalMeasure α).map (fun ω : paretoRenewalSpace ↦ ω 0) =
      paretoRenewalLaw α := by
    rw [paretoRenewalMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ paretoRenewalLaw α) 0
  have hae_law : ∀ᵐ x : ℝ≥0 ∂paretoRenewalLaw α, 1 ≤ x := by
    rw [paretoRenewalLaw_def, ae_map_iff measurable_real_toNNReal.aemeasurable
      (measurableSet_Ici (a := (1 : ℝ≥0)))]
    filter_upwards [ae_paretoMeasure_mem_Ici 1 α] with x hx
    exact (Real.le_toNNReal_iff_coe_le (zero_le_one.trans hx)).mpr hx
  have hae : ∀ᵐ ω ∂paretoRenewalMeasure α, paretoInterarrival 0 ω = ω 0 := by
    have h1 : ∀ᵐ x : ℝ≥0 ∂(paretoRenewalMeasure α).map (fun ω : paretoRenewalSpace ↦ ω 0),
        1 ≤ x := hmap.symm ▸ hae_law
    filter_upwards [(ae_map_iff (measurable_pi_apply 0).aemeasurable
      (measurableSet_Ici (a := (1 : ℝ≥0)))).mp h1] with ω hω
    rw [paretoInterarrival_apply]; exact max_eq_left hω
  exact (Measure.map_congr hae).trans hmap

private lemma integrable_paretoInterarrival_rpow_iff {α : ℝ} (hα : 1 < α) (q : ℝ) :
    Integrable (fun ω ↦ (paretoInterarrival 0 ω : ℝ) ^ q) (paretoRenewalMeasure α) ↔ q < α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hcomp := (integrable_map_measure (μ := paretoRenewalMeasure α)
    (f := paretoInterarrival 0) (g := fun x : ℝ≥0 ↦ (x : ℝ) ^ q)
    (measurable_coe_nnreal_real.pow_const q).aestronglyMeasurable
    measurable_paretoInterarrival_zero.aemeasurable).symm
  rw [map_paretoInterarrival_zero hα0] at hcomp
  exact hcomp.trans (integrable_rpow_paretoRenewalLaw_iff hα0 q)

private lemma paretoExampleProcess_first_eq_zero (β : ℝ) (ω : paretoRenewalSpace) :
    paretoExampleProcess β (paretoInterarrival 0 ω) ω = 0 := by
  have harr1 : arrival paretoInterarrival 1 ω = paretoInterarrival 0 ω := by simp [arrival_succ]
  have hN1 : renewalCountNat paretoInterarrival (paretoInterarrival 0 ω) ω = 1 :=
    (renewalCountNat_eq_iff (tendsto_arrival_paretoInterarrival_local ω)).mpr
      ⟨harr1.le, by
        rw [arrival_succ, harr1]
        exact lt_add_of_pos_right _ (zero_lt_one.trans_le (one_le_paretoInterarrival 1 ω))⟩
  rw [paretoExampleProcess_apply, hN1, harr1,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_add_one _))]

private lemma regenCycleSup_paretoExampleProcess_zero_le (β : ℝ)
    (ω : paretoRenewalSpace) :
    regenCycleSup (paretoExampleProcess β) paretoInterarrival 0 ω ≤
      (paretoInterarrival 0 ω : ℝ) ^ β := by
  have hZ := hasRegenerativeIncrements_paretoExampleProcess β (by norm_num : (1 : ℝ) < 2)
  rw [regenCycleSup_zero paretoInterarrival (hZ.zero_eq ω)]
  refine csSup_le ⟨|paretoExampleProcess β 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨t, ⟨_, ht2⟩, rfl⟩
  dsimp only
  rw [paretoExampleProcess_apply]
  split_ifs with hcond
  · rw [abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) β)]
    have hN0 : renewalCountNat paretoInterarrival t ω = 0 := by
      by_contra! hne
      have h1 : arrival paretoInterarrival 1 ω ≤
          arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω :=
        monotone_arrival paretoInterarrival ω (Nat.one_le_iff_ne_zero.mpr hne)
      have h2 : arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω ≤ t :=
        arrival_renewalCountNat_le (tendsto_arrival_paretoInterarrival_local ω) t
      have harr1 : arrival paretoInterarrival 1 ω = paretoInterarrival 0 ω := by simp [arrival_succ]
      have : paretoInterarrival 0 ω + 1 ≤ paretoInterarrival 0 ω := by
        calc paretoInterarrival 0 ω + 1
            ≤ arrival paretoInterarrival (renewalCountNat paretoInterarrival t ω) ω + 1 :=
              add_le_add_left (harr1 ▸ h1) 1
          _ ≤ t := hcond
          _ ≤ paretoInterarrival 0 ω := ht2
      exact (lt_add_one _).not_ge this
    rw [hN0]
  · rw [abs_zero]; exact Real.rpow_nonneg (NNReal.coe_nonneg _) β

private lemma paretoInterarrival_rpow_le_one_add_regenCycleSup (β : ℝ)
    (ω : paretoRenewalSpace) :
    (paretoInterarrival 0 ω : ℝ) ^ β ≤
      1 + regenCycleSup (paretoExampleProcess β) paretoInterarrival 0 ω := by
  have hZ := hasRegenerativeIncrements_paretoExampleProcess β (by norm_num : (1 : ℝ) < 2)
  by_cases hgt : 1 < paretoInterarrival 0 ω
  · have hN1 : renewalCountNat paretoInterarrival 1 ω = 0 :=
      (renewalCountNat_eq_iff (tendsto_arrival_paretoInterarrival_local ω)).mpr
        ⟨by rw [arrival_zero]; exact zero_le, by simpa [arrival_succ] using hgt⟩
    have hval : paretoExampleProcess β 1 ω = (paretoInterarrival 0 ω : ℝ) ^ β := by
      rw [paretoExampleProcess_apply, hN1, arrival_zero, zero_add,
        ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    have hle := hZ.abs_sub_le_regenCycleSup (n := 0) (t := 1) (ω := ω)
      (by rw [arrival_zero]; exact zero_le) (by simp [arrival_succ])
    rw [hval, arrival_zero, hZ.zero_eq ω, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) β)] at hle
    linarith
  · have heq1 : paretoInterarrival 0 ω = 1 :=
      le_antisymm (le_of_not_gt hgt) (one_le_paretoInterarrival 0 ω)
    rw [heq1, NNReal.coe_one, Real.one_rpow]
    linarith [hZ.regenCycleSup_nonneg 0 ω]

/-- **Non-degenerate witness for Theorem 4.1 (WLLN and SLLN)**: using the Pareto renewal process
with $\alpha = 3$ and $\beta = 1$, both $\mathbb{E}[\xi_0] < \infty$ and $\mathbb{E}[M_0] < \infty$
hold with asymptotic drift $a = 0$, so $Z(t) / t \to 0$ holds both in probability and almost
surely. -/
theorem exists_slln_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      regenDrift Z ξ P = 0 ∧
      Integrable (regenCycleSup Z ξ 0) P ∧
      TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ Z t ω / (t : ℝ)) atTop (fun _ ↦ 0) ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 0) := by
  have hα : (1 : ℝ) < 3 := by norm_num
  have hZ := hasRegenerativeIncrements_paretoExampleProcess 1 hα
  have := hZ.isProbabilityMeasure
  have hT_int : Integrable (fun ω ↦ (paretoInterarrival 0 ω : ℝ)) (paretoRenewalMeasure 3) := by
    simpa only [Real.rpow_one] using
      (integrable_paretoInterarrival_rpow_iff hα 1).mpr (by norm_num : (1 : ℝ) < 3)
  have hM_int :
      Integrable (regenCycleSup (paretoExampleProcess 1) paretoInterarrival 0)
        (paretoRenewalMeasure 3) := by
    refine hT_int.mono' (hZ.measurable_regenCycleSup 0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hZ.regenCycleSup_nonneg 0 ω)]
    simpa only [Real.rpow_one] using regenCycleSup_paretoExampleProcess_zero_le 1 ω
  have hZ1_int :
      Integrable (fun ω ↦ paretoExampleProcess 1 (paretoInterarrival 0 ω) ω)
        (paretoRenewalMeasure 3) := by
    have heq : (fun ω ↦ paretoExampleProcess 1 (paretoInterarrival 0 ω) ω) = 0 :=
      funext (paretoExampleProcess_first_eq_zero 1)
    rw [heq]; exact integrable_zero _ _ _
  have hdrift := regenDrift_paretoExampleProcess_eq_zero 3 1
  refine ⟨paretoRenewalSpace, inferInstance, paretoRenewalMeasure 3, this,
    paretoExampleProcess 1, paretoInterarrival, hZ, hdrift, hM_int, ?_, ?_⟩
  · simpa only [hdrift] using hZ.tendstoInMeasure_div_regenDrift hT_int hZ1_int
  · simpa only [hdrift] using hZ.ae_tendsto_div_regenDrift_of_integrable_regenCycleSup hT_int hM_int

/-- **Strict gap between WLLN and SLLN (`Remark \label{RLLN}`)**: using the Pareto renewal process
with $\alpha = 2$ and $\beta = 2$, we have $\mathbb{E}[\xi_0] < \infty$ (since $1 < 2$) and
$Z(\xi_0) = 0$, so the weak law of large numbers $Z(t) / t \to 0$ in probability holds (`a = 0`),
whereas $\mathbb{E}[M_0] = \infty$ (since $M_0 \ge \xi_0^2 - 1$ and $2 \not< 2$) and the strong
law $Z(t) / t \to 0$ almost surely fails. -/
theorem exists_wlln_not_slln_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P ∧
      Integrable (fun ω ↦ Z (ξ 0 ω) ω) P ∧
      regenDrift Z ξ P = 0 ∧
      TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ Z t ω / (t : ℝ)) atTop (fun _ ↦ 0) ∧
      ¬ Integrable (regenCycleSup Z ξ 0) P ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Z t ω / (t : ℝ)) atTop (𝓝 0)) := by
  have hα : (1 : ℝ) < 2 := by norm_num
  have hZ := hasRegenerativeIncrements_paretoExampleProcess 2 hα
  have := hZ.isProbabilityMeasure
  have hT_int : Integrable (fun ω ↦ (paretoInterarrival 0 ω : ℝ)) (paretoRenewalMeasure 2) := by
    simpa only [Real.rpow_one] using
      (integrable_paretoInterarrival_rpow_iff hα 1).mpr (by norm_num : (1 : ℝ) < 2)
  have hZ1_int :
      Integrable (fun ω ↦ paretoExampleProcess 2 (paretoInterarrival 0 ω) ω)
        (paretoRenewalMeasure 2) := by
    have heq : (fun ω ↦ paretoExampleProcess 2 (paretoInterarrival 0 ω) ω) = 0 :=
      funext (paretoExampleProcess_first_eq_zero 2)
    rw [heq]; exact integrable_zero _ _ _
  have hdrift := regenDrift_paretoExampleProcess_eq_zero 2 2
  have hM_not_int :
      ¬ Integrable (regenCycleSup (paretoExampleProcess 2) paretoInterarrival 0)
        (paretoRenewalMeasure 2) := by
    intro hM_int
    have hξ2_meas : Measurable (fun ω ↦ (paretoInterarrival 0 ω : ℝ) ^ (2 : ℝ)) :=
      measurable_paretoInterarrival_zero.coe_nnreal_real.pow_const 2
    have hξ2_int :
        Integrable (fun ω ↦ (paretoInterarrival 0 ω : ℝ) ^ (2 : ℝ)) (paretoRenewalMeasure 2) :=
      ((integrable_const (1 : ℝ)).add hM_int).mono' hξ2_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) 2)]
          exact paretoInterarrival_rpow_le_one_add_regenCycleSup 2 ω)
    have hlt2 : (2 : ℝ) < 2 := (integrable_paretoInterarrival_rpow_iff hα 2).mp hξ2_int
    exact lt_irrefl _ hlt2
  have hnot_slln :
      ¬ (∀ᵐ ω ∂paretoRenewalMeasure 2,
        Tendsto (fun t : ℝ≥0 ↦ paretoExampleProcess 2 t ω / (t : ℝ)) atTop (𝓝 0)) := by
    intro hslln
    have hslln' :
        ∀ᵐ ω ∂paretoRenewalMeasure 2,
          Tendsto (fun t : ℝ≥0 ↦ paretoExampleProcess 2 t ω / (t : ℝ)) atTop
            (𝓝 (regenDrift (paretoExampleProcess 2) paretoInterarrival
              (paretoRenewalMeasure 2))) := by
      simpa only [hdrift] using hslln
    exact hM_not_int
      ((hZ.ae_tendsto_div_regenDrift_iff_integrable_regenCycleSup hT_int hZ1_int).mp hslln')
  refine ⟨paretoRenewalSpace, inferInstance, paretoRenewalMeasure 2, this,
    paretoExampleProcess 2, paretoInterarrival, hZ, hT_int, hZ1_int, hdrift, ?_, hM_not_int,
    hnot_slln⟩
  simpa only [hdrift] using hZ.tendstoInMeasure_div_regenDrift hT_int hZ1_int

end Witnesses

end LawOfLargeNumbers

end HasRegenerativeIncrements

end Papers.arxiv_2305_13229
