module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_02613/README.md. -/

public import Papers.arxiv_2303_02613.RestartModulation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Epoch Protection, Post-Restart Bounds, and Cash-Financing Equivalence

Formalization of epoch-wise drawdown protection, post-restart gain and allocation bounds, global
drawdown bounds in terms of the restart count, cash-financing conditions, and trajectory
comparisons against modulation without restart from Sections 3.3 and 4 of Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Epoch-wise protection, post-restart bounds, and global restart-count bound**:
  - `Papers.arxiv_2303_02613.restartValue_pos_and_local_protection`,
    `Papers.arxiv_2303_02613.abs_restartGainCoeff_le_of_isRestartStage`,
    `Papers.arxiv_2303_02613.abs_restartPolicy_le_of_isRestartStage`,
    `Papers.arxiv_2303_02613.exists_counterexample_restart_policy_unscaled_bound`,
    `Papers.arxiv_2303_02613.restartCount`,
    `Papers.arxiv_2303_02613.percentageDrawdown_restartValue_le_of_restartCount`.
- **Cash-financing condition and restart vs. stop-loss phenomena**:
  - `Papers.arxiv_2303_02613.abs_mul_le_self_iff_abs_le_one`,
    `Papers.arxiv_2303_02613.abs_modulationPolicy_le_of_abs_le_inv_dmax`,
    `Papers.arxiv_2303_02613.forall_abs_modulationPolicy_le_iff_abs_le_inv_dmax`,
    `Papers.arxiv_2303_02613.abs_restartPolicy_le_of_abs_le_inv_dmax`,
    `Papers.arxiv_2303_02613.forall_abs_restartPolicy_le_iff_abs_le_inv_dmax`,
    `Papers.arxiv_2303_02613.exists_restart_strictly_outperforms_without_restart`,
    `Papers.arxiv_2303_02613.exists_restart_global_drawdown_gt_dmax`.

## Source correspondence

- `\label{ineq: restart threshold}` and `\label{eq: time-varying restart gain}` (Section 3.3 and
  Remark 3.3(ii)): `restartValue_pos_and_local_protection`,
  `abs_restartGainCoeff_le_of_isRestartStage`, `abs_restartPolicy_le_of_isRestartStage`,
  `restartCount`, `percentageDrawdown_restartValue_le_of_restartCount`.
- `\label{section: empirical studies}`, and
  `\label{table:Performance Metrics for BTC-USD}` (Section 4): `abs_mul_le_self_iff_abs_le_one`,
  `abs_modulationPolicy_le_of_abs_le_inv_dmax`,
  `forall_abs_modulationPolicy_le_iff_abs_le_inv_dmax`,
  `abs_restartPolicy_le_of_abs_le_inv_dmax`,
  `forall_abs_restartPolicy_le_iff_abs_le_inv_dmax`,
  `exists_restart_strictly_outperforms_without_restart`, `exists_restart_global_drawdown_gt_dmax`.

## Formalization Notes

- **Account-value factor $V(k_0)$ in the post-restart control bound of Remark 3.3(ii)
  (`arXiv:2303.02613v1`)**: Remark 3.3(ii) writes that after a restart at stage $k_0$, the control
  policy satisfies $|u(k_0)| \le |\gamma^*| \alpha d_{\max}$ since $M(k) \le d_{\max}$. Because
  $u(k_0) = K(k_0) V(k_0)$ with $K(k_0) = \gamma^* \alpha e^{-k_0 / N} M(k_0)$, the unscaled bound
  $|\gamma^*| \alpha d_{\max}$ applies to the dimensionless gain coefficient $|K(k_0)|$, whereas
  the dollar allocation $|u(k_0)|$ carries an additional factor of $V(k_0)$ (even when $V(0) = 1$,
  since $V(k_0)$ may exceed $e^{k_0 / N}$ prior to a drop from a higher running peak). Here
  `abs_restartGainCoeff_le_of_isRestartStage` proves $|K(k_0)| \le |\gamma^*| \alpha d_{\max}$,
  `abs_restartPolicy_le_of_isRestartStage` proves $|u(k_0)| \le |\gamma^*| \alpha e^{-k_0 / N}
  d_{\max} V(k_0) \le |\gamma^*| \alpha d_{\max} V(k_0)$, and
  `exists_counterexample_restart_policy_unscaled_bound` exhibits a normalized path ($V(0) = 1$)
  satisfying all standing market assumptions on which $|u(k_0)| > |\gamma^*| \alpha d_{\max}$.
-/

public section

namespace Papers.arxiv_2303_02613

/-! ### Epoch-wise drawdown protection, post-restart bounds, and global restart-count bound -/

private lemma restart_control_bounds_of_mem_feasibleGainSetAt {Xmin Xmax r dmax d V g : ℝ}
    (hXmin_lt : Xmin < 0) (hr_nonneg : 0 ≤ r) (hr_lt : r < Xmax)
    (hM : 0 ≤ drawdownModulator dmax d) (hV : 0 ≤ V) (hg : g ∈ feasibleGainSetAt Xmin Xmax r) :
    drawdownControlLowerBound Xmax r dmax d V ≤ g * drawdownModulator dmax d * V ∧
    g * drawdownModulator dmax d * V ≤ drawdownControlUpperBound Xmin r dmax d V := by
  rw [mem_feasibleGainSetAt_iff] at hg
  have hpos1 : 0 < Xmax - r := sub_pos.mpr hr_lt
  have hpos2 : 0 < |Xmin| + r := by rw [abs_of_neg hXmin_lt]; linarith
  set M : ℝ := drawdownModulator dmax d
  refine ⟨?_, ?_⟩
  · rw [drawdownControlLowerBound_def]
    have h2 : -((M + r) / (Xmax - r)) ≤ -1 / (Xmax - r) * M := by
      have hdiff : -1 / (Xmax - r) * M - -((M + r) / (Xmax - r)) = r / (Xmax - r) := by ring
      linarith [div_nonneg hr_nonneg hpos1.le]
    exact mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right hg.1 hM)) hV
  · rw [drawdownControlUpperBound_def]
    have h2 : 1 / (|Xmin| + r) * M ≤ (M + r) / (|Xmin| + r) := by
      have hdiff : (M + r) / (|Xmin| + r) - 1 / (|Xmin| + r) * M = r / (|Xmin| + r) := by ring
      linarith [div_nonneg hr_nonneg hpos2.le]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hg.2 hM).trans h2) hV

private lemma one_step_epoch_floor {Xmin Xmax r dmax v m g x : ℝ}
    (hXmin_lt : Xmin < 0) (hdmax1 : dmax < 1) (hv : 0 < v) (hm : 0 < m)
    (hd : (m - v) / m ≤ dmax) (hx : x ∈ Set.Icc Xmin Xmax) (hr_nonneg : 0 ≤ r) (hr_lt : r < Xmax)
    (hg : g ∈ feasibleGainSetAt Xmin Xmax r) :
    let u := g * drawdownModulator dmax ((m - v) / m) * v
    (1 - dmax) * m ≤ v + u * x + (v - u) * r := by
  intro u; set d := (m - v) / m
  have hd1 : d < 1 := lt_of_le_of_lt hd hdmax1
  have hmul := (drawdownControl_mul_iff_div hXmin_lt hr_nonneg hr_lt).mpr
    (restart_control_bounds_of_mem_feasibleGainSetAt hXmin_lt hr_nonneg hr_lt
      (drawdownModulator_nonneg hd hd1) hv.le hg)
  set M : ℝ := drawdownModulator dmax d
  have hstep : -(M + r) * v ≤ (x - r) * u := by
    by_cases hu : 0 ≤ u
    · have hupper := hmul.2; rw [abs_of_neg hXmin_lt] at hupper
      linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hx.1 r) hu]
    · push Not at hu
      exact hmul.1.trans (mul_le_mul_of_nonpos_right (sub_le_sub_right hx.2 r) hu.le)
  have h1d : 1 - d = v / m := by dsimp only [d]; rw [sub_div, div_self hm.ne']; ring
  have hfloor : (1 - M) * v = (1 - dmax) * m := by
    rw [one_sub_drawdownModulator hd1.ne, h1d]; field_simp [hm.ne', hv.ne']
  linarith

/-- Number of restart stages occurring in `{1, …, k}` along `(X, rf)`. -/
noncomputable def restartCount (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ) (k : ℕ) : ℕ :=
  (@Finset.filter ℕ (IsRestartStage v₀ dmax ε γ_star α N X rf) (Classical.decPred _)
    (Finset.Icc 1 k)).card

/-- Unfolding lemma for `restartCount`. -/
theorem restartCount_def (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ) (k : ℕ) :
    restartCount v₀ dmax ε γ_star α N X rf k =
      (@Finset.filter ℕ (IsRestartStage v₀ dmax ε γ_star α N X rf) (Classical.decPred _)
        (Finset.Icc 1 k)).card := (rfl)

@[simp, grind =] theorem restartCount_zero (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ) :
    restartCount v₀ dmax ε γ_star α N X rf 0 = 0 := by simp [restartCount_def]

private lemma restartCount_succ_eq {v₀ dmax ε γ_star α : ℝ} {N : ℕ} {X rf : ℕ → ℝ} (k : ℕ) :
    restartCount v₀ dmax ε γ_star α N X rf (k + 1) =
      @ite _ (IsRestartStage v₀ dmax ε γ_star α N X rf (k + 1)) (Classical.propDecidable _)
        (restartCount v₀ dmax ε γ_star α N X rf k + 1)
        (restartCount v₀ dmax ε γ_star α N X rf k) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [restartCount_def, restartCount_def, hIcc,
    @Finset.filter_insert ℕ (IsRestartStage v₀ dmax ε γ_star α N X rf) (Classical.decPred _)]
  split_ifs
  · refine Finset.card_insert_of_notMem ?_; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · rfl

/-- For strictly positive wealth `0 < V`, the cash-financing constraint `|K * V| ≤ V` on a linear
feedback allocation `u = K * V` is equivalent to `|K| ≤ 1`. -/
theorem abs_mul_le_self_iff_abs_le_one {K V : ℝ} (hV : 0 < V) : |K * V| ≤ V ↔ |K| ≤ 1 := by
  rw [abs_mul, abs_of_pos hV]; constructor <;> intro h <;> nlinarith

section EpochProtection

variable {v₀ Xmin Xmax dmax ε γ_star α rfMin rfMax : ℝ} {N : ℕ} {X rf : ℕ → ℝ}
  (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
  (hε : ε ∈ Set.Ioo 0 dmax) (hα : α ∈ Set.Ioc 0 1) (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
  (hγ_star : γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
  (hX : ∀ k, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k, rf k ∈ Set.Icc rfMin rfMax)
include hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf

/-- Epoch-wise drawdown protection and strict wealth positivity for the drawdown modulation policy
with restart: under the standing market assumptions, at every stage `k` wealth and local peak stay
strictly positive, `restartActiveGain` stays feasible, `restartRawDrawdown ≤ dmax`,
`restartLocalDrawdown ≤ dmax - ε`, and `restartPolicy` satisfies both division-form drawdown
modulation bounds relative to `restartLocalDrawdown` and `restartValue`. -/
theorem restartValue_pos_and_local_protection (k : ℕ) :
    let V := restartValue v₀ dmax ε γ_star α N X rf k
    let d := restartLocalDrawdown v₀ dmax ε γ_star α N X rf k
    let u := restartPolicy v₀ dmax ε γ_star α N X rf k
    0 < V ∧ 0 < restartLocalMax v₀ dmax ε γ_star α N X rf k ∧
    restartActiveGain v₀ dmax ε γ_star α N X rf k ∈ feasibleGainSet Xmin Xmax rfMin rfMax ∧
    restartRawDrawdown v₀ dmax ε γ_star α N X rf k ≤ dmax ∧ d ≤ dmax - ε ∧
    drawdownControlLowerBound Xmax (rf k) dmax d V ≤ u ∧
    u ≤ drawdownControlUpperBound Xmin (rf k) dmax d V := by
  have hinv : 0 < restartValue v₀ dmax ε γ_star α N X rf k ∧
      0 < restartLocalMax v₀ dmax ε γ_star α N X rf k ∧
      restartActiveGain v₀ dmax ε γ_star α N X rf k ∈ feasibleGainSet Xmin Xmax rfMin rfMax ∧
      restartRawDrawdown v₀ dmax ε γ_star α N X rf k ≤ dmax ∧
      restartLocalDrawdown v₀ dmax ε γ_star α N X rf k ≤ dmax - ε := by
    induction k with
    | zero =>
      rw [restartValue_zero, restartLocalMax_zero, restartActiveGain_zero]
      refine ⟨hv₀, hv₀, hγ_star, ?_, ?_⟩
      · rw [restartRawDrawdown_zero hv₀.ne']; exact hdmax.1.le
      · rw [restartLocalDrawdown_zero hv₀.ne']; exact sub_nonneg.mpr hε.2.le
    | succ j ih =>
      obtain ⟨hvj, hmj, hgj, _, hdlj⟩ := ih
      have hfloor : (1 - dmax) * restartLocalMax v₀ dmax ε γ_star α N X rf j ≤
          restartValue v₀ dmax ε γ_star α N X rf (j + 1) := by
        rw [restartValue_succ, restartPolicy_def, restartGainCoeff_def, restartLocalDrawdown_def]
        exact one_step_epoch_floor hXmin_lt hdmax.2 hvj hmj
          (by rw [← restartLocalDrawdown_def]; linarith [hε.1]) (hX j) (hrfMin.trans (hrf j).1)
          (lt_of_le_of_lt (hrf j).2 hrfMax)
          (feasibleGainSet_subset_feasibleGainSetAt hXmin_lt hrfMin (hrf j).1 (hrf j).2 hrfMax hgj)
      have hv_succ := lt_of_lt_of_le (mul_pos (sub_pos.mpr hdmax.2) hmj) hfloor
      have hraw_le : restartRawDrawdown v₀ dmax ε γ_star α N X rf (j + 1) ≤ dmax := by
        rw [restartRawDrawdown_def, restartRawMax_succ]
        by_cases hle : restartValue v₀ dmax ε γ_star α N X rf (j + 1) ≤
            restartLocalMax v₀ dmax ε γ_star α N X rf j
        · rw [max_eq_left hle, div_le_iff₀ hmj]; linarith
        · push Not at hle; rw [max_eq_right hle.le, sub_self, zero_div]; exact hdmax.1.le
      by_cases hres : IsRestartStage v₀ dmax ε γ_star α N X rf (j + 1)
      · refine ⟨hv_succ, by rwa [restartLocalMax_of_isRestartStage_succ hres], ?_, hraw_le, ?_⟩
        · rw [restartActiveGain_def, restartState_of_isRestartStage_succ hres]
          exact restartGain_mem_feasibleGainSet hXmin_lt hrfMin ((hrf 0).1.trans (hrf 0).2) hrfMax
            hγ_star hα N (j + 1)
        · rw [restartLocalDrawdown_of_isRestartStage hv_succ.ne' hres]; exact sub_nonneg.mpr hε.2.le
      · refine ⟨hv_succ, ?_, ?_, hraw_le, ?_⟩
        · rw [restartLocalMax_def, restartState_of_not_isRestartStage_succ hres, restartRawMax_succ]
          exact hmj.trans_le (le_max_left _ _)
        · rwa [restartActiveGain_def, restartState_of_not_isRestartStage_succ hres]
        · rw [restartLocalDrawdown_def, restartLocalMax_def,
            restartState_of_not_isRestartStage_succ hres, ← restartRawDrawdown_def]
          rw [isRestartStage_iff] at hres; linarith
  obtain ⟨hv, hm, hg, hraw, hloc⟩ := hinv
  have hd_le : restartLocalDrawdown v₀ dmax ε γ_star α N X rf k ≤ dmax := by linarith [hε.1]
  have hM := drawdownModulator_nonneg hd_le (lt_of_le_of_lt hd_le hdmax.2)
  have hbounds := restart_control_bounds_of_mem_feasibleGainSetAt
    hXmin_lt (hrfMin.trans (hrf k).1) (lt_of_le_of_lt (hrf k).2 hrfMax) hM hv.le
    (feasibleGainSet_subset_feasibleGainSetAt hXmin_lt hrfMin (hrf k).1 (hrf k).2 hrfMax hg)
  rw [← restartGainCoeff_def, ← restartPolicy_def] at hbounds
  exact ⟨hv, hm, hg, hraw, hloc, hbounds.1, hbounds.2⟩

/-- At any restart stage `k₀` under the standing market assumptions, the dimensionless feedback
gain coefficient `K(k₀) = restartGainCoeff ... k₀` satisfies `|K(k₀)| ≤ |γ_star| * α * dmax`. -/
theorem abs_restartGainCoeff_le_of_isRestartStage {k₀ : ℕ}
    (hk₀ : IsRestartStage v₀ dmax ε γ_star α N X rf k₀) :
    |restartGainCoeff v₀ dmax ε γ_star α N X rf k₀| ≤ |γ_star| * α * dmax := by
  have hv := (restartValue_pos_and_local_protection (N := N) hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax
    hγ_star hX hrf k₀).1
  rw [restartGainCoeff_of_isRestartStage hv₀.ne' hε.2.le hk₀,
    restartLocalDrawdown_of_isRestartStage hv.ne' hk₀, drawdownModulator_zero,
    abs_mul, abs_mul, abs_of_pos (forgettingFactor_pos hα.1 N k₀), abs_of_pos hdmax.1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (forgettingFactor_le_self hα.1.le N k₀) (abs_nonneg γ_star))
    hdmax.1.le

/-- Account-value-scaled post-restart dollar-allocation bounds at any restart stage `k₀` under the
standing market assumptions:
`|u(k₀)| ≤ |γ_star| * forgettingFactor α N k₀ * dmax * V(k₀) ≤ |γ_star| * α * dmax * V(k₀)`. -/
theorem abs_restartPolicy_le_of_isRestartStage {k₀ : ℕ}
    (hk₀ : IsRestartStage v₀ dmax ε γ_star α N X rf k₀) :
    |restartPolicy v₀ dmax ε γ_star α N X rf k₀| ≤
      |γ_star| * forgettingFactor α N k₀ * dmax * restartValue v₀ dmax ε γ_star α N X rf k₀ ∧
    |restartPolicy v₀ dmax ε γ_star α N X rf k₀| ≤
      |γ_star| * α * dmax * restartValue v₀ dmax ε γ_star α N X rf k₀ := by
  have hv := (restartValue_pos_and_local_protection (N := N) hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax
    hγ_star hX hrf k₀).1
  have heq : |restartPolicy v₀ dmax ε γ_star α N X rf k₀| =
      |γ_star| * forgettingFactor α N k₀ * dmax * restartValue v₀ dmax ε γ_star α N X rf k₀ := by
    rw [restartPolicy_def, restartGainCoeff_of_isRestartStage hv₀.ne' hε.2.le hk₀,
      restartLocalDrawdown_of_isRestartStage hv.ne' hk₀, drawdownModulator_zero,
      abs_mul, abs_mul, abs_mul, abs_of_pos (forgettingFactor_pos hα.1 N k₀),
      abs_of_pos hdmax.1, abs_of_pos hv]
  rw [restartPolicy_def, abs_mul, abs_of_pos hv] at heq ⊢
  exact ⟨heq.le, mul_le_mul_of_nonneg_right (abs_restartGainCoeff_le_of_isRestartStage
    hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf hk₀) hv.le⟩

/-- Global drawdown bound in terms of `restartCount`: under the standing market assumptions, at
every stage `k`, `(1 - dmax) ^ (restartCount ... k + 1) * runningMax (restartValue ...) k ≤
restartValue ... k`, hence `percentageDrawdown (restartValue ...) k ≤ 1 - (1 - dmax) ^
(restartCount ... k + 1)`. -/
theorem percentageDrawdown_restartValue_le_of_restartCount (k : ℕ) :
    let V := restartValue v₀ dmax ε γ_star α N X rf
    let r := restartCount v₀ dmax ε γ_star α N X rf k
    (1 - dmax) ^ (r + 1) * runningMax V k ≤ V k ∧
    percentageDrawdown V k ≤ 1 - (1 - dmax) ^ (r + 1) := by
  intro V r
  have h1dmax_pos : 0 < 1 - dmax := sub_pos.mpr hdmax.2
  have h1dmax_le : 1 - dmax ≤ 1 := by linarith [hdmax.1]
  have hrm_le : (1 - dmax) ^ r * runningMax V k ≤
      restartLocalMax v₀ dmax ε γ_star α N X rf k := by
    dsimp only [r]; induction k with
    | zero => simp [V]
    | succ j ih =>
      set c : ℕ := restartCount v₀ dmax ε γ_star α N X rf j
      have hps := restartValue_pos_and_local_protection (N := N)
        hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf (j + 1)
      have hpj := restartValue_pos_and_local_protection (N := N)
        hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf j
      have hstep : (1 - dmax) * restartLocalMax v₀ dmax ε γ_star α N X rf j ≤ V (j + 1) := by
        have hraw := hps.2.2.2.1; rw [restartRawDrawdown_def, restartRawMax_succ] at hraw
        by_cases hle : V (j + 1) ≤ restartLocalMax v₀ dmax ε γ_star α N X rf j
        · rw [max_eq_left hle, div_le_iff₀ hpj.2.1] at hraw; linarith
        · push Not at hle; exact (mul_le_of_le_one_left hpj.2.1.le h1dmax_le).trans hle.le
      rw [restartCount_succ_eq]; split_ifs with hres
      · rw [restartLocalMax_of_isRestartStage_succ hres, runningMax_succ,
          mul_max_of_nonneg _ _ (pow_nonneg h1dmax_pos.le _)]
        refine max_le ?_ (mul_le_of_le_one_left hps.1.le (pow_le_one₀ h1dmax_pos.le h1dmax_le))
        calc
          (1 - dmax) ^ (c + 1) * runningMax V j
              = (1 - dmax) * ((1 - dmax) ^ c * runningMax V j) := by rw [pow_succ']; ring
          _ ≤ (1 - dmax) * restartLocalMax v₀ dmax ε γ_star α N X rf j :=
              mul_le_mul_of_nonneg_left ih h1dmax_pos.le
          _ ≤ V (j + 1) := hstep
      · rw [restartLocalMax_def, restartState_of_not_isRestartStage_succ hres, restartRawMax_succ,
          runningMax_succ, mul_max_of_nonneg _ _ (pow_nonneg h1dmax_pos.le _)]
        exact max_le (ih.trans (le_max_left _ _))
          ((mul_le_of_le_one_left hps.1.le (pow_le_one₀ h1dmax_pos.le h1dmax_le)).trans
            (le_max_right _ _))
  have hpk := restartValue_pos_and_local_protection (N := N)
    hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf k
  have hloc_le : restartLocalDrawdown v₀ dmax ε γ_star α N X rf k ≤ dmax := by
    linarith [hpk.2.2.2.2.1, hε.1]
  rw [restartLocalDrawdown_def, div_le_iff₀ hpk.2.1] at hloc_le
  have hfloor : (1 - dmax) ^ (r + 1) * runningMax V k ≤ V k := by
    calc
      (1 - dmax) ^ (r + 1) * runningMax V k
          = (1 - dmax) * ((1 - dmax) ^ r * runningMax V k) := by rw [pow_succ']; ring
      _ ≤ (1 - dmax) * restartLocalMax v₀ dmax ε γ_star α N X rf k :=
          mul_le_mul_of_nonneg_left hrm_le h1dmax_pos.le
      _ ≤ V k := by linarith
  exact ⟨hfloor, by rwa [percentageDrawdown_le_iff (runningMax_pos (by simpa [V] using hv₀) k),
    sub_sub_cancel]⟩

/-- Sufficient gain condition `|γ_star| ≤ 1 / dmax` ensuring the cash-financing constraint
`|u(k)| ≤ V(k)` at every stage `k` for the drawdown modulation policy with restart. -/
theorem abs_restartPolicy_le_of_abs_le_inv_dmax (hγ_cf : |γ_star| ≤ 1 / dmax) (k : ℕ) :
    |restartPolicy v₀ dmax ε γ_star α N X rf k| ≤ restartValue v₀ dmax ε γ_star α N X rf k := by
  have hg_le : |restartActiveGain v₀ dmax ε γ_star α N X rf k| ≤ |γ_star| := by
    induction k with
    | zero => simp
    | succ j ih =>
      by_cases hres : IsRestartStage v₀ dmax ε γ_star α N X rf (j + 1)
      · rw [restartActiveGain_def, restartState_of_isRestartStage_succ hres, abs_mul,
          abs_of_pos (forgettingFactor_pos hα.1 N (j + 1))]
        exact mul_le_of_le_one_right (abs_nonneg γ_star)
          ((forgettingFactor_le_self hα.1.le N (j + 1)).trans hα.2)
      · rwa [restartActiveGain_def, restartState_of_not_isRestartStage_succ hres]
  have hpk := restartValue_pos_and_local_protection (N := N)
    hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf k
  have hd0 : 0 ≤ restartLocalDrawdown v₀ dmax ε γ_star α N X rf k :=
    restartLocalDrawdown_nonneg hpk.2.1.le
  have hd_le : restartLocalDrawdown v₀ dmax ε γ_star α N X rf k ≤ dmax := by
    linarith [hpk.2.2.2.2.1, hε.1]
  have hd1 := lt_of_le_of_lt hd_le hdmax.2
  have hM0 := drawdownModulator_nonneg hd_le hd1
  rw [restartPolicy_def, abs_mul_le_self_iff_abs_le_one hpk.1, restartGainCoeff_def,
    abs_mul, abs_of_nonneg hM0]
  exact (mul_le_mul (hg_le.trans hγ_cf) (drawdownModulator_le_self hd0 hd1 hdmax.2.le) hM0
    (div_nonneg zero_le_one hdmax.1.le)).trans_eq (one_div_mul_cancel hdmax.1.ne')

/-- Exact cash-financing equivalence for the drawdown modulation policy with restart: under the
standing market assumptions, `|u(k)| ≤ V(k)` holds at every stage `k` if and only if
`|γ_star| ≤ 1 / dmax`. -/
theorem forall_abs_restartPolicy_le_iff_abs_le_inv_dmax :
    (∀ k, |restartPolicy v₀ dmax ε γ_star α N X rf k| ≤
      restartValue v₀ dmax ε γ_star α N X rf k) ↔
    |γ_star| ≤ 1 / dmax := by
  refine ⟨fun h ↦ ?_, fun h k ↦ abs_restartPolicy_le_of_abs_le_inv_dmax
    hv₀ hXmin_lt hdmax hε hα hrfMin hrfMax hγ_star hX hrf h k⟩
  have h0 := h 0
  rw [restartPolicy_zero hv₀.ne', restartValue_zero, abs_mul, abs_mul,
    abs_of_pos hdmax.1, abs_of_pos hv₀, mul_assoc] at h0
  rw [le_div_iff₀ hdmax.1]
  nlinarith

end EpochProtection

/-- Counterexample to omitting `V(k₀)` in the post-restart dollar allocation bound: even with
normalized initial wealth `v₀ = 1` and all standing market assumptions, there exist a bounded
return trajectory and `k₀ < N` satisfying `IsRestartStage` and
`maxPercentageDrawdown (restartValue ...) k₀ ≤ dmax`, yet
`|γ_star| * α * dmax < |restartPolicy v₀ dmax ε γ_star α N X (fun _ ↦ r) k₀|`. -/
theorem exists_counterexample_restart_policy_unscaled_bound :
    ∃ (N : ℕ) (v₀ Xmin Xmax r dmax ε α γ_star : ℝ) (X : ℕ → ℝ) (k₀ : ℕ),
      0 < N ∧ v₀ = 1 ∧ 0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧
      r ∈ Set.Ico 0 Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 dmax ∧ α ∈ Set.Ioc 0 1 ∧
      γ_star ∈ feasibleGainSet Xmin Xmax r r ∧ (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧ k₀ < N ∧
      IsRestartStage v₀ dmax ε γ_star α N X (fun _ ↦ r) k₀ ∧
      maxPercentageDrawdown (restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r)) k₀ ≤ dmax ∧
      |γ_star| * α * dmax < |restartPolicy v₀ dmax ε γ_star α N X (fun _ ↦ r) k₀| := by
  let X : ℕ → ℝ := fun | 0 => 4 | 1 => -1 / 2 | _ + 2 => 0
  have hX_mem : ∀ k, X k ∈ Set.Icc (-1 / 2 : ℝ) 4 :=
    fun | 0 | 1 | _ + 2 => ⟨by norm_num, by norm_num⟩
  have hγ_mem : (2 : ℝ) ∈ feasibleGainSet (-1 / 2) 4 0 0 := by
    rw [mem_feasibleGainSet_iff, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; constructor <;> norm_num
  refine ⟨3, 1, -1 / 2, 4, 0, 1 / 2, 1 / 10, 1, 2, X, 2,
    by norm_num, rfl, zero_lt_one, by norm_num, by norm_num, by norm_num,
    ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨zero_lt_one, le_rfl⟩, hγ_mem, hX_mem, by norm_num, ?_⟩
  let V : ℕ → ℝ := restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0)
  have hV1 : V 1 = 5 := by
    change restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5
    rw [restartValue_succ, restartValue_zero, restartPolicy_zero one_ne_zero]; norm_num [X]
  have hnot1 : ¬ IsRestartStage 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 := by
    rw [isRestartStage_iff, restartRawDrawdown_def, restartRawMax_succ, restartLocalMax_zero,
      show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5 from hV1]; norm_num
  have hm1 : restartLocalMax 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5 := by
    rw [restartLocalMax_def, restartState_of_not_isRestartStage_succ hnot1, restartRawMax_succ,
      restartLocalMax_zero, show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5 from hV1]
    norm_num
  have hu1 : restartPolicy 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5 := by
    rw [restartPolicy_def, restartGainCoeff_def, restartLocalDrawdown_def, restartActiveGain_def,
      restartState_of_not_isRestartStage_succ hnot1, restartActiveGain_zero, hm1,
      show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5 from hV1,
      sub_self, zero_div, drawdownModulator_zero]; norm_num
  have hV2 : V 2 = 5 / 2 := by
    change restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 = 5 / 2
    rw [restartValue_succ, hu1, show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 1 = 5
      from hV1]; norm_num [X]
  have hres2 : IsRestartStage 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 := by
    rw [isRestartStage_iff, restartRawDrawdown_def, restartRawMax_succ, hm1,
      show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 = 5 / 2 from hV2]; norm_num
  have hmdd : maxPercentageDrawdown V 2 ≤ 1 / 2 := by
    rw [maxPercentageDrawdown_succ, maxPercentageDrawdown_succ, maxPercentageDrawdown_zero]
    have hV0 : V 0 = 1 := restartValue_zero ..
    have hrm1 : runningMax V 1 = 5 := by
      rw [runningMax_succ, runningMax_zero, hV0, hV1]; norm_num
    have hrm2 : runningMax V 2 = 5 := by rw [runningMax_succ, hrm1, hV2]; norm_num
    rw [percentageDrawdown_zero (by rw [hV0]; exact one_ne_zero), percentageDrawdown_def, hrm1,
      hV1, percentageDrawdown_def, hrm2, hV2]; norm_num
  refine ⟨hres2, hmdd, ?_⟩
  have hV2_ne : restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 ≠ 0 := by
    rw [show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 = 5 / 2 from hV2]; norm_num
  have hu2 : restartPolicy 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 =
      (5 / 2) * Real.exp (-2 / 3) := by
    rw [restartPolicy_def, restartGainCoeff_eq_mul_dmax_of_isRestartStage one_ne_zero (by norm_num)
      hV2_ne hres2, show restartValue 1 (1 / 2) (1 / 10) 2 1 3 X (fun _ ↦ 0) 2 = 5 / 2 from hV2]
    push_cast; ring_nf
  have he2 : Real.exp 2 < 9 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hadd : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have he23 : Real.exp (2 / 3) < 5 / 2 := by
    by_contra! hle
    have hcube := pow_le_pow_left₀ (by norm_num) hle 3
    have hexp3 : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (5 / 2 : ℝ) ^ 3 = 125 / 8 by norm_num]
  have hprod : Real.exp (2 / 3) * Real.exp (-2 / 3) = 1 := by rw [← Real.exp_add]; norm_num
  rw [hu2, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos (-2 / 3)))]
  linarith [mul_lt_mul_of_pos_right he23 (Real.exp_pos (-2 / 3)),
    show |(2 : ℝ)| * 1 * (1 / 2) = 1 by norm_num]

/-! ### Cash-financing condition and restart vs. stop-loss trajectories -/

/-- Sufficient gain condition `|γ| ≤ 1 / dmax` ensuring the cash-financing constraint
`|u(k)| ≤ V(k)` at every stage `k` for the drawdown modulation policy without restart. -/
theorem abs_modulationPolicy_le_of_abs_le_inv_dmax
    {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax) (hγ_cf : |γ| ≤ 1 / dmax)
    (hX : ∀ k, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k, rf k ∈ Set.Icc rfMin rfMax) (k : ℕ) :
    |modulationPolicy v₀ dmax X rf (fun _ ↦ γ) k| ≤
      modulationValue v₀ dmax X rf (fun _ ↦ γ) k := by
  have hsat := modulationPolicy_satisfies_bounds_of_mem_feasibleGainSetAt hv₀ hXmin_lt hdmax hX
    (fun j ↦ ⟨hrfMin.trans (hrf j).1, lt_of_le_of_lt (hrf j).2 hrfMax⟩)
    (fun j ↦ feasibleGainSet_subset_feasibleGainSetAt hXmin_lt hrfMin (hrf j).1 (hrf j).2
      hrfMax hγ) k
  set V : ℕ → ℝ := modulationValue v₀ dmax X rf (fun _ ↦ γ)
  have hd0 : 0 ≤ percentageDrawdown V k := percentageDrawdown_nonneg (by simpa [V] using hv₀) k
  have hd1 : percentageDrawdown V k < 1 := lt_of_le_of_lt hsat.1 hdmax.2
  have hM0 : 0 ≤ drawdownModulator dmax (percentageDrawdown V k) :=
    drawdownModulator_nonneg hsat.1 hd1
  rw [modulationPolicy_def, abs_mul_le_self_iff_abs_le_one hsat.2.1, abs_mul, abs_of_nonneg hM0]
  exact (mul_le_mul hγ_cf (drawdownModulator_le_self hd0 hd1 hdmax.2.le) hM0
    (div_nonneg zero_le_one hdmax.1.le)).trans_eq (one_div_mul_cancel hdmax.1.ne')

/-- Exact cash-financing equivalence for the drawdown modulation policy without restart: under the
standing market assumptions, `|u(k)| ≤ V(k)` holds at every stage `k` if and only if
`|γ| ≤ 1 / dmax`. -/
theorem forall_abs_modulationPolicy_le_iff_abs_le_inv_dmax
    {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hX : ∀ k, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k, rf k ∈ Set.Icc rfMin rfMax) :
    (∀ k, |modulationPolicy v₀ dmax X rf (fun _ ↦ γ) k| ≤
      modulationValue v₀ dmax X rf (fun _ ↦ γ) k) ↔
    |γ| ≤ 1 / dmax := by
  refine ⟨fun h ↦ ?_, fun h k ↦ abs_modulationPolicy_le_of_abs_le_inv_dmax
    hv₀ hXmin_lt hdmax hrfMin hrfMax hγ h hX hrf k⟩
  have h0 := h 0
  rw [modulationPolicy_def, percentageDrawdown_zero (by rw [modulationValue_zero]; exact hv₀.ne'),
    drawdownModulator_zero, modulationValue_zero, abs_mul, abs_mul, abs_of_pos hdmax.1,
    abs_of_pos hv₀, mul_assoc] at h0
  rw [le_div_iff₀ hdmax.1]
  nlinarith

private lemma sample_crash_stage_one {X : ℕ → ℝ} (hX0 : X 0 = -1 / 2) :
    (2 : ℝ) ∈ feasibleGainSet (-1 / 2) 1 0 0 ∧
    restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4 ∧
    runningMax (restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0)) 1 = 1 ∧
    IsRestartStage 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 ∧
    restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = (3 / 8) * Real.exp (-1 / 2) := by
  have hγ : (2 : ℝ) ∈ feasibleGainSet (-1 / 2) 1 0 0 := by
    rw [mem_feasibleGainSet_iff, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; constructor <;> norm_num
  have hur0 : restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 0 = 1 / 2 := by
    rw [restartPolicy_zero one_ne_zero]; norm_num
  have hVr1 : restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4 := by
    rw [restartValue_succ, restartValue_zero, hur0, hX0]; norm_num
  have hrm1 : runningMax (restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0)) 1 = 1 := by
    rw [runningMax_succ, runningMax_zero, restartValue_zero, hVr1]; norm_num
  have hres1 : IsRestartStage 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 := by
    rw [isRestartStage_iff, restartRawDrawdown_def, restartRawMax_succ, restartLocalMax_zero,
      hVr1]; norm_num
  have hur1 : restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 =
      (3 / 8) * Real.exp (-1 / 2) := by
    rw [restartPolicy_def, restartGainCoeff_eq_mul_dmax_of_isRestartStage one_ne_zero (by norm_num)
      (by rw [hVr1]; norm_num) hres1, hVr1]; push_cast; ring_nf
  exact ⟨hγ, hVr1, hrm1, hres1, hur1⟩

/-- Remedy of the stop-loss phenomenon on a crash-then-recovery path: there exist valid market
parameters (`0 < N`, `0 < v₀`, `-1 < Xmin < 0 < Xmax`, `r ∈ [0, Xmax)`, `dmax ∈ (0, 1)`,
`ε ∈ (0, dmax)`, `α ∈ (0, 1]`, `γ_star ∈ feasibleGainSet Xmin Xmax r r`, and `|γ_star| ≤ 1 / dmax`
so both policies satisfy cash-financing `|u(k)| ≤ V(k)` at every stage) and a bounded path `X` on
which modulation without restart hits stop-loss while modulation with restart restarts before `N`,
keeps global `maxPercentageDrawdown ≤ dmax`, and achieves strictly higher wealth at stage `N`. -/
theorem exists_restart_strictly_outperforms_without_restart :
    ∃ (N : ℕ) (v₀ Xmin Xmax r dmax ε α γ_star : ℝ) (X : ℕ → ℝ),
      0 < N ∧ 0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧
      r ∈ Set.Ico 0 Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 dmax ∧ α ∈ Set.Ioc 0 1 ∧
      γ_star ∈ feasibleGainSet Xmin Xmax r r ∧ |γ_star| ≤ 1 / dmax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧
      (∀ k, |modulationPolicy v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ_star) k| ≤
        modulationValue v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ_star) k) ∧
      (∀ k, |restartPolicy v₀ dmax ε γ_star α N X (fun _ ↦ r) k| ≤
        restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r) k) ∧
      (∃ k₀ < N, IsRestartStage v₀ dmax ε γ_star α N X (fun _ ↦ r) k₀) ∧
      maxPercentageDrawdown (restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r)) N ≤ dmax ∧
      modulationValue v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ_star) N <
        restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r) N := by
  let X : ℕ → ℝ := fun | 0 => -1 / 2 | 1 => 1 | _ + 2 => 0
  have hX_mem : ∀ k, X k ∈ Set.Icc (-1 / 2 : ℝ) 1 :=
    fun | 0 | 1 | _ + 2 => ⟨by norm_num, by norm_num⟩
  obtain ⟨hγ_mem, hVr1, hrm_r1, hres1, hur1⟩ := sample_crash_stage_one (X := X) rfl
  have hdmax : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 10 : ℝ) ∈ Set.Ioo 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  have hα : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨2, 1, -1 / 2, 1, 0, 1 / 4, 1 / 10, 1, 2, X, by norm_num, zero_lt_one, by norm_num,
    by norm_num, zero_lt_one, ⟨le_rfl, zero_lt_one⟩, hdmax, hε, hα, hγ_mem, by norm_num, hX_mem,
    fun k ↦ abs_modulationPolicy_le_of_abs_le_inv_dmax zero_lt_one (by norm_num) hdmax le_rfl
      zero_lt_one hγ_mem (by norm_num) hX_mem (fun _ ↦ ⟨le_rfl, le_rfl⟩) k,
    fun k ↦ abs_restartPolicy_le_of_abs_le_inv_dmax (N := 2) zero_lt_one (by norm_num) hdmax hε hα
      le_rfl zero_lt_one hγ_mem hX_mem (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num) k, ?_⟩
  let Vm : ℕ → ℝ := modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2)
  have hVm0 : Vm 0 = 1 := modulationValue_zero ..
  have hVm1 : Vm 1 = 3 / 4 := by
    change modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 1 = 3 / 4
    rw [modulationValue_succ_eq_mul,
      percentageDrawdown_zero (by rw [modulationValue_zero]; exact one_ne_zero),
      drawdownModulator_zero, modulationValue_zero]; norm_num [X]
  have hdm1 : percentageDrawdown Vm 1 = 1 / 4 := by
    rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, hVm0, hVm1]; norm_num
  have hVm2 : Vm 2 = 3 / 4 := by
    change modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 2 = 3 / 4
    rw [modulationValue_succ_eq_mul, show percentageDrawdown (modulationValue 1 (1 / 4) X
      (fun _ ↦ 0) (fun _ ↦ 2)) 1 = 1 / 4 from hdm1, drawdownModulator_self (by norm_num),
      show modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 1 = 3 / 4 from hVm1]; ring
  have hVr2 : restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 2 =
      3 / 4 + (3 / 8) * Real.exp (-1 / 2) := by
    rw [restartValue_succ, hur1, hVr1]; dsimp only [X]; ring
  have hmdd_r : maxPercentageDrawdown (restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0)) 2 ≤
      1 / 4 := by
    rw [maxPercentageDrawdown_succ, maxPercentageDrawdown_succ, maxPercentageDrawdown_zero,
      percentageDrawdown_zero (by rw [restartValue_zero]; exact one_ne_zero),
      percentageDrawdown_def, hrm_r1, hVr1]
    refine max_le (by norm_num) ?_
    rw [percentageDrawdown_succ_le_iff (by rw [hrm_r1]; norm_num) (by norm_num), hrm_r1, hVr2]
    linarith [Real.exp_pos (-1 / 2)]
  refine ⟨⟨1, by norm_num, hres1⟩, hmdd_r, ?_⟩
  change Vm 2 < restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 2
  rw [hVm2, hVr2]; linarith [Real.exp_pos (-1 / 2)]

/-- Global drawdown exceeding `dmax` across multiple epochs after a restart: there exist valid
market parameters and a bounded two-crash trajectory `X` on which every local epoch drawdown stays
within `dmax` and wealth remains strictly positive at all stages, yet the global maximum percentage
drawdown relative to the all-time running peak satisfies
`dmax < maxPercentageDrawdown (restartValue ...) N`. -/
theorem exists_restart_global_drawdown_gt_dmax :
    ∃ (N : ℕ) (v₀ Xmin Xmax r dmax ε α γ_star : ℝ) (X : ℕ → ℝ),
      0 < N ∧ 0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧
      r ∈ Set.Ico 0 Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 dmax ∧ α ∈ Set.Ioc 0 1 ∧
      γ_star ∈ feasibleGainSet Xmin Xmax r r ∧ |γ_star| ≤ 1 / dmax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧
      (∀ k, 0 < restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r) k ∧
        restartRawDrawdown v₀ dmax ε γ_star α N X (fun _ ↦ r) k ≤ dmax ∧
        restartLocalDrawdown v₀ dmax ε γ_star α N X (fun _ ↦ r) k ≤ dmax - ε) ∧
      dmax < maxPercentageDrawdown (restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r)) N := by
  let X : ℕ → ℝ := fun _ ↦ -1 / 2
  have hX_mem : ∀ k, X k ∈ Set.Icc (-1 / 2 : ℝ) 1 := fun _ ↦ ⟨le_rfl, by norm_num⟩
  obtain ⟨hγ_mem, hVr1, hrm1, _, hur1⟩ := sample_crash_stage_one (X := X) rfl
  have hdmax : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 10 : ℝ) ∈ Set.Ioo 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  refine ⟨2, 1, -1 / 2, 1, 0, 1 / 4, 1 / 10, 1, 2, X, by norm_num, zero_lt_one, by norm_num,
    by norm_num, zero_lt_one, ⟨le_rfl, zero_lt_one⟩, hdmax, hε, ⟨zero_lt_one, le_rfl⟩, hγ_mem,
    by norm_num, hX_mem, ?_, ?_⟩
  · intro k
    have hp := restartValue_pos_and_local_protection (v₀ := 1) (Xmin := -1 / 2) (Xmax := 1)
      (rfMin := 0) (rfMax := 0) (N := 2) zero_lt_one (by norm_num) hdmax hε ⟨zero_lt_one, le_rfl⟩
      le_rfl zero_lt_one hγ_mem hX_mem (fun _ ↦ ⟨le_rfl, le_rfl⟩) k
    exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  · have hVr2 : restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 2 =
        3 / 4 - (3 / 16) * Real.exp (-1 / 2) := by
      rw [restartValue_succ, hur1, hVr1]; simp only [X]; ring
    have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos (-1 / 2)
    have hrm2 : runningMax (restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0)) 2 = 1 := by
      rw [runningMax_succ, hrm1, max_eq_left]; rw [hVr2]; linarith
    exact lt_of_lt_of_le (by rw [percentageDrawdown_def, hrm2, hVr2]; linarith)
      (percentageDrawdown_le_maxPercentageDrawdown (k := 2) (N := 2) le_rfl)

end Papers.arxiv_2303_02613
