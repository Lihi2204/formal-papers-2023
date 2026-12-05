module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2309_07787.AccuracyClosedForm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed-Form Cutoff Power/Logarithmic Accuracy Schedules and Online Recursion

Closed-form piecewise cutoff accuracy schedules and explicit multipliers for the extended
power/logarithmic oracle cost family $h_r$ ($r \ge 0$), together with the online accuracy
recursion, boundary-saturation counterexample, and two-sided active-cutoff witness under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.piecewisePowerAccuracySchedule`,
  `Papers.arxiv_2309_07787.cutoffAccuracyMultiplier`: closed-form piecewise cutoff schedule and
  multiplier $\hat{\lambda}$ for $r = 0$ and $r > 0$.
* `Papers.arxiv_2309_07787.piecewiseAccuracySchedule_powerOracleCost_eq`,
  `Papers.arxiv_2309_07787.exists_cutoff_optimalAccuracySchedule_powerOracleCost`: general
  cutoff optimality theorem for `powerOracleCost r` ($r \ge 0$).
* `Papers.arxiv_2309_07787.optimalAccuracySchedule_online_recursion`,
  `Papers.arxiv_2309_07787.exists_counterexample_boundary_accuracy_recursion`,
  `Papers.arxiv_2309_07787.exists_nontrivial_cutoff_optimalAccuracySchedule`: online accuracy
  recursion, boundary counterexample, and nontrivial two-sided cutoff witness.

## Source correspondence

* Section 3.3.2 & Appendix A.4 (`TOM.tex`, lines 562–566, 899–916, `arXiv:2309.07787v1`):
  `\label{eq:delta_optimal_simplified_contd}`,
  `\label{eq:closed_hat_lambda}`.

## Formalization Notes

* Boundary anchor discrepancy in Section 3.3.2 (`\eqref{eq:delta_optimal_simplified_contd}`,
  `TOM.tex` lines 562–566) of `arXiv:2309.07787v1`: line 562 states the recursion for
  $\delta^*_k \in [m \bar{\delta}, M \bar{\delta}]$, which can fail when $\delta^*_k$ is strictly
  clamped (`exists_counterexample_boundary_accuracy_recursion`); restricting to
  $\delta^*_k \in (m \bar{\delta}, M \bar{\delta})$ repairs it
  (`optimalAccuracySchedule_online_recursion`).
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Closed-Form Piecewise Accuracy Schedules with Cutoffs -/

private lemma isTunableOracleCost_powerOracleCost {N : ℕ} {b : Fin N → ℝ} {r l u : ℝ}
    (hb : CoordLt 0 b) (hr : 0 ≤ r) (hl : 0 < l) (hr0 : r = 0 → u ≤ 1) :
    IsTunableOracleCost b (powerOracleCost r) (Set.Icc l u) :=
  (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ isTunableOracleCost_powerOracleCost_zero hb hl (hr0 h.symm))
    fun h ↦ isTunableOracleCost_powerOracleCost_pos hb h hl

private lemma prod_rpow_neg_eq_exp {N : ℕ} {a b : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (s : Finset (Fin N)) :
    ∏ j ∈ s, (b j / a j) ^ (-b j) = Real.exp (-∑ j ∈ s, b j * Real.log (b j / a j)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Real.rpow_def_of_pos (div_pos (hb.pos j) (ha.pos j)), mul_neg, mul_comm]

private lemma b_mul_ratio_rpow_neg {ak bk r : ℝ} (ha : 0 < ak) (hb : 0 < bk) (hr : 0 < r) :
    bk * ((bk / ak) ^ (1 / (r + 1))) ^ (-r) = (bk * ak ^ r) ^ (1 / (r + 1)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hexp : 1 + -(r / (r + 1)) = 1 / (r + 1) := by field_simp [hr1]; ring
  rw [← Real.rpow_mul (div_pos hb ha).le, Real.div_rpow hb.le ha.le,
    show 1 / (r + 1) * -r = -(r / (r + 1)) by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le,
    div_inv_eq_mul, mul_comm (bk ^ (r / (r + 1)))⁻¹, ← mul_assoc, ← Real.rpow_neg hb.le,
    mul_right_comm bk, ← Real.rpow_one_add' hb.le (by rw [hexp]; positivity), hexp,
    Real.mul_rpow hb.le (Real.rpow_nonneg ha.le r), ← Real.rpow_mul ha.le,
    show r * (1 / (r + 1)) = r / (r + 1) by ring]

/-- Closed-form piecewise accuracy schedule for `powerOracleCost r` ($r \ge 0$). -/
noncomputable def piecewisePowerAccuracySchedule {N : ℕ} (a b : Fin N → ℝ) (r δBar m M : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) (k : Fin N) : ℝ :=
  if (ρ k : ℕ) < Nplus then M * δBar
  else if (ρ k : ℕ) + Nminus < N then lamHat * (b k / a k) ^ (1 / (r + 1)) else m * δBar

theorem piecewisePowerAccuracySchedule_def {N : ℕ} (a b : Fin N → ℝ) (r δBar m M : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) :
    piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat = fun k ↦
      if (ρ k : ℕ) < Nplus then M * δBar
      else if (ρ k : ℕ) + Nminus < N then lamHat * (b k / a k) ^ (1 / (r + 1)) else m * δBar := by
  rfl

theorem piecewisePowerAccuracySchedule_apply {N : ℕ} (a b : Fin N → ℝ) (r δBar m M : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) (k : Fin N) :
    piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat k =
      if (ρ k : ℕ) < Nplus then M * δBar
      else if (ρ k : ℕ) + Nminus < N then lamHat * (b k / a k) ^ (1 / (r + 1)) else m * δBar := by
  rfl

@[simp]
theorem piecewisePowerAccuracySchedule_of_mem_upperCutoffSet {N : ℕ} (a b : Fin N → ℝ)
    (r δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) {k : Fin N}
    (hk : k ∈ upperCutoffSet ρ Nplus) :
    piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat k = M * δBar := by
  rw [mem_upperCutoffSet_iff] at hk; simp [piecewisePowerAccuracySchedule, hk]

@[simp]
theorem piecewisePowerAccuracySchedule_of_mem_transientSet {N : ℕ} (a b : Fin N → ℝ)
    (r δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) {k : Fin N}
    (hk : k ∈ transientSet ρ Nplus Nminus) :
    piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat k =
      lamHat * (b k / a k) ^ (1 / (r + 1)) := by
  rw [mem_transientSet_iff] at hk; simp [piecewisePowerAccuracySchedule, not_lt.mpr hk.1, hk.2]

@[simp]
theorem piecewisePowerAccuracySchedule_of_mem_lowerCutoffSet {N : ℕ} (a b : Fin N → ℝ)
    (r δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) {Nplus Nminus : ℕ} (hN : Nplus + Nminus ≤ N)
    (lamHat : ℝ) {k : Fin N} (hk : k ∈ lowerCutoffSet ρ Nminus) :
    piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat k = m * δBar := by
  rw [mem_lowerCutoffSet_iff] at hk; have hnot₁ : ¬ (ρ k : ℕ) < Nplus := by omega
  simp [piecewisePowerAccuracySchedule, hnot₁, not_lt.mpr hk]

/-- Closed-form cutoff multiplier $\hat{\lambda}$ for `powerOracleCost r` ($r \ge 0$). -/
noncomputable def cutoffAccuracyMultiplier {N : ℕ} (a b : Fin N → ℝ) (r δBar m M : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) : ℝ :=
  if r = 0 then
    δBar * ((M ^ (∑ k ∈ upperCutoffSet ρ Nplus, b k) * m ^ (∑ k ∈ lowerCutoffSet ρ Nminus, b k)) /
      ∏ k ∈ transientSet ρ Nplus Nminus, (b k / a k) ^ (-b k)) ^
      (-(∑ k ∈ transientSet ρ Nplus Nminus, b k)⁻¹)
  else
    δBar * (((∑ k, b k) - (∑ k ∈ upperCutoffSet ρ Nplus, b k) * M ^ (-r) -
      (∑ k ∈ lowerCutoffSet ρ Nminus, b k) * m ^ (-r)) /
      ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1))) ^ (-1 / r)

theorem cutoffAccuracyMultiplier_def {N : ℕ} (a b : Fin N → ℝ) (r δBar m M : ℝ)
    (ρ : Equiv.Perm (Fin N)) :
    cutoffAccuracyMultiplier a b r δBar m M ρ = fun Nplus Nminus ↦
      if r = 0 then δBar * ((M ^ (∑ k ∈ upperCutoffSet ρ Nplus, b k) *
        m ^ (∑ k ∈ lowerCutoffSet ρ Nminus, b k)) / ∏ k ∈ transientSet ρ Nplus Nminus,
        (b k / a k) ^ (-b k)) ^ (-(∑ k ∈ transientSet ρ Nplus Nminus, b k)⁻¹)
      else δBar * (((∑ k, b k) - (∑ k ∈ upperCutoffSet ρ Nplus, b k) * M ^ (-r) -
        (∑ k ∈ lowerCutoffSet ρ Nminus, b k) * m ^ (-r)) / ∑ k ∈ transientSet ρ Nplus Nminus,
        (a k ^ r * b k) ^ (1 / (r + 1))) ^ (-1 / r) := by
  rfl

@[simp]
theorem cutoffAccuracyMultiplier_zero {N : ℕ} (a b : Fin N → ℝ) (δBar m M : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) :
    cutoffAccuracyMultiplier a b 0 δBar m M ρ Nplus Nminus =
      δBar * ((M ^ (∑ k ∈ upperCutoffSet ρ Nplus, b k) * m ^ (∑ k ∈ lowerCutoffSet ρ Nminus, b k)) /
        ∏ k ∈ transientSet ρ Nplus Nminus, (b k / a k) ^ (-b k)) ^
        (-(∑ k ∈ transientSet ρ Nplus Nminus, b k)⁻¹) := by
  simp [cutoffAccuracyMultiplier]

@[simp]
theorem cutoffAccuracyMultiplier_of_pos {N : ℕ} (a b : Fin N → ℝ) {r : ℝ} (hr : 0 < r)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) :
    cutoffAccuracyMultiplier a b r δBar m M ρ Nplus Nminus =
      δBar * (((∑ k, b k) - (∑ k ∈ upperCutoffSet ρ Nplus, b k) * M ^ (-r) -
        (∑ k ∈ lowerCutoffSet ρ Nminus, b k) * m ^ (-r)) /
        ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1))) ^ (-1 / r) := by
  simp [cutoffAccuracyMultiplier, hr.ne']

/-- Identification of `piecewiseAccuracySchedule` under `powerOracleCost r` with
`piecewisePowerAccuracySchedule` whenever all transient entries lie in
$(m \bar{\delta}, M \bar{\delta})$. -/
theorem piecewiseAccuracySchedule_powerOracleCost_eq {N : ℕ} {a b : Fin N → ℝ}
    {r δBar m M lamHat : ℝ} {ρ : Equiv.Perm (Fin N)} {Nplus Nminus : ℕ}
    (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 ≤ r) (hδBar : 0 < δBar) (hm : 0 < m)
    (hlam : 0 < lamHat)
    (htr : ∀ k ∈ transientSet ρ Nplus Nminus,
      lamHat * (b k / a k) ^ (1 / (r + 1)) ∈ Set.Ioo (m * δBar) (M * δBar)) :
    let lamStar := if r = 0 then -lamHat⁻¹ else -r * lamHat ^ (-(r + 1))
    lamStar < 0 ∧
      piecewiseAccuracySchedule a b (powerOracleCost r) δBar m M ρ Nplus Nminus lamStar =
        piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat := by
  have hmδ : 0 < m * δBar := mul_pos hm hδBar
  set lamStar := if r = 0 then -lamHat⁻¹ else -r * lamHat ^ (-(r + 1))
  have hlamStar_neg : lamStar < 0 := (eq_or_lt_of_le hr).elim
    (fun h ↦ by subst h; simpa [lamStar] using inv_pos.mpr hlam)
    fun h ↦ by simp only [lamStar, h.ne', ↓reduceIte]
               exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h) (Real.rpow_pos_of_pos hlam _)
  refine ⟨hlamStar_neg, funext fun k ↦ ?_⟩
  rw [piecewiseAccuracySchedule_apply, piecewisePowerAccuracySchedule_apply]
  split_ifs with h1 h2
  · rfl
  · have hmem := htr k (mem_transientSet_iff.mpr ⟨not_lt.mp h1, h2⟩)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have harg : a k * lamStar / b k = -(a k / (lamHat * b k)) := by
        simp only [lamStar, ↓reduceIte]; field_simp [(hb.pos k).ne', hlam.ne']
      have hinv : (a k / (lamHat * b k))⁻¹ = lamHat * (b k / a k) := by
        field_simp [(ha.pos k).ne', (hb.pos k).ne', hlam.ne']
      simp only [zero_add, div_one, Real.rpow_one] at hmem ⊢
      rw [harg, invOracleDeriv_powerOracleCost_zero hmδ (by rwa [hinv]), hinv]
    · have hr1 : r + 1 ≠ 0 := by linarith
      set ω := r * lamHat ^ (-(r + 1)) * (a k / b k)
      have hω_pos : 0 < ω := mul_pos (mul_pos hr_pos (Real.rpow_pos_of_pos hlam _))
        (div_pos (ha.pos k) (hb.pos k))
      have hpow : (ω / r) ^ (-1 / (r + 1)) = lamHat * (b k / a k) ^ (1 / (r + 1)) := by
        dsimp [ω]; rw [mul_assoc, mul_div_cancel_left₀ _ hr_pos.ne',
          Real.mul_rpow (Real.rpow_nonneg hlam.le _) (div_pos (ha.pos k) (hb.pos k)).le,
          ← Real.rpow_mul hlam.le, show -(r + 1) * (-1 / (r + 1)) = 1 by field_simp [hr1],
          Real.rpow_one, show -1 / (r + 1) = -(1 / (r + 1)) by ring,
          Real.rpow_neg (div_pos (ha.pos k) (hb.pos k)).le,
          ← Real.inv_rpow (div_pos (ha.pos k) (hb.pos k)).le, inv_div]
      rw [show a k * lamStar / b k = -ω by simp only [lamStar, hr_pos.ne', ↓reduceIte, ω]; ring,
        invOracleDeriv_powerOracleCost_pos hr_pos hmδ hω_pos (by rwa [hpow]), hpow]
  · rfl

private lemma eq_cutoffAccuracyMultiplier_of_piecewise_budget {N : ℕ} {a b : Fin N → ℝ}
    {r δBar m M lamHat : ℝ} {ρ : Equiv.Perm (Fin N)} {Nplus Nminus : ℕ}
    (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 ≤ r) (hδBar : 0 < δBar) (hm : 0 < m)
    (hM : 0 < M) (hlam : 0 < lamHat) (hsum_lt : Nplus + Nminus < N)
    (hbud : oracleBudget b (powerOracleCost r)
      (piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat) =
      oracleBudget b (powerOracleCost r) (fun _ ↦ δBar)) :
    lamHat = cutoffAccuracyMultiplier a b r δBar m M ρ Nplus Nminus := by
  have htr_ne := transientSet_nonempty ρ hsum_lt
  set up := ∑ k ∈ upperCutoffSet ρ Nplus, b k; set lo := ∑ k ∈ lowerCutoffSet ρ Nminus, b k
  set tr := ∑ k ∈ transientSet ρ Nplus Nminus, b k
  have htr_pos : 0 < tr := Finset.sum_pos (fun k _ ↦ hb.pos k) htr_ne
  set δStar := piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat
  have hpart := sum_univ_eq_sum_cutoff_partition ρ hsum_lt.le
    (fun k ↦ b k * powerOracleCost r (δStar k))
  rw [← oracleBudget_apply, hbud, oracleBudget_const] at hpart
  have hup : (∑ k ∈ upperCutoffSet ρ Nplus, b k * powerOracleCost r (δStar k)) =
      up * powerOracleCost r (M * δBar) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [show δStar k = M * δBar from piecewisePowerAccuracySchedule_of_mem_upperCutoffSet
        a b r δBar m M ρ Nplus Nminus lamHat hk]
  have hlo : (∑ k ∈ lowerCutoffSet ρ Nminus, b k * powerOracleCost r (δStar k)) =
      lo * powerOracleCost r (m * δBar) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [show δStar k = m * δBar from piecewisePowerAccuracySchedule_of_mem_lowerCutoffSet
        a b r δBar m M ρ hsum_lt.le lamHat hk]
  rw [hup, hlo] at hpart
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [cutoffAccuracyMultiplier_zero]
    set Ltr := ∑ k ∈ transientSet ρ Nplus Nminus, b k * Real.log (b k / a k)
    have htr_sum : (∑ k ∈ transientSet ρ Nplus Nminus, b k * powerOracleCost 0 (δStar k)) =
        -tr * Real.log lamHat - Ltr := by
      have hterm : ∀ k ∈ transientSet ρ Nplus Nminus, b k * powerOracleCost 0 (δStar k) =
          -(b k * Real.log lamHat) - b k * Real.log (b k / a k) := fun k hk ↦ by
        have hδk : δStar k = lamHat * (b k / a k) := by
          simpa using piecewisePowerAccuracySchedule_of_mem_transientSet a b 0 δBar m M ρ
            Nplus Nminus lamHat hk
        rw [powerOracleCost_zero, hδk, Real.log_mul hlam.ne' (div_pos (hb.pos k) (ha.pos k)).ne']
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, neg_mul]
    rw [sum_univ_eq_sum_cutoff_partition ρ hsum_lt.le b, powerOracleCost_zero,
      powerOracleCost_zero, powerOracleCost_zero, Real.log_mul hM.ne' hδBar.ne',
      Real.log_mul hm.ne' hδBar.ne', htr_sum] at hpart
    have hlog_eq : Real.log (lamHat / δBar) = -(up * Real.log M + lo * Real.log m + Ltr) / tr := by
      rw [Real.log_div hlam.ne' hδBar.ne', eq_div_iff htr_pos.ne']; linarith
    have hMmp : 0 < M ^ up * m ^ lo :=
      mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hm _)
    have hpp : 0 < ∏ k ∈ transientSet ρ Nplus Nminus, (b k / a k) ^ (-b k) :=
      Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos (hb.pos k) (ha.pos k)) _
    change lamHat = δBar * ((M ^ up * m ^ lo) /
      ∏ k ∈ transientSet ρ Nplus Nminus, (b k / a k) ^ (-b k)) ^ (-tr⁻¹)
    rw [Real.rpow_def_of_pos (div_pos hMmp hpp), Real.log_div hMmp.ne' hpp.ne',
      Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hm _).ne',
      Real.log_rpow hM, Real.log_rpow hm, prod_rpow_neg_eq_exp ha hb, Real.log_exp,
      show (up * Real.log M + lo * Real.log m - -Ltr) * -tr⁻¹ = Real.log (lamHat / δBar) by
        rw [hlog_eq]; ring, Real.exp_log (div_pos hlam hδBar), mul_div_cancel₀ _ hδBar.ne']
  · rw [cutoffAccuracyMultiplier_of_pos _ _ hr_pos]
    set S := ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1))
    have htr_sum : (∑ k ∈ transientSet ρ Nplus Nminus, b k * powerOracleCost r (δStar k)) =
        lamHat ^ (-r) * S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [powerOracleCost_of_pos hr_pos, show δStar k = lamHat * (b k / a k) ^ (1 / (r + 1)) from
          piecewisePowerAccuracySchedule_of_mem_transientSet a b r δBar m M ρ Nplus Nminus
            lamHat hk,
        Real.mul_rpow hlam.le (Real.rpow_nonneg (div_pos (hb.pos k) (ha.pos k)).le _),
        ← mul_assoc, mul_comm (b k), mul_assoc, b_mul_ratio_rpow_neg (ha.pos k) (hb.pos k) hr_pos,
        mul_comm (b k) (a k ^ r)]
    have hS_pos : 0 < S := Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (ha.pos k) r) (hb.pos k)) _)
      htr_ne
    rw [powerOracleCost_of_pos hr_pos, powerOracleCost_of_pos hr_pos, powerOracleCost_of_pos hr_pos,
      Real.mul_rpow hM.le hδBar.le, Real.mul_rpow hm.le hδBar.le, htr_sum] at hpart
    have hδr_ne : δBar ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos hδBar (-r)).ne'
    have hq_eq : ((∑ k, b k) - up * M ^ (-r) - lo * m ^ (-r)) / S = (lamHat / δBar) ^ (-r) := by
      rw [Real.div_rpow hlam.le hδBar.le, div_eq_iff hS_pos.ne']
      apply mul_right_cancel₀ hδr_ne
      rw [div_mul_eq_mul_div, mul_comm (lamHat ^ (-r)), div_mul_cancel₀ _ hδr_ne]; linarith
    change lamHat = δBar * (((∑ k, b k) - up * M ^ (-r) - lo * m ^ (-r)) / S) ^ (-1 / r)
    rw [hq_eq, ← Real.rpow_mul (div_pos hlam hδBar).le,
      show -r * (-1 / r) = 1 by field_simp [hr_pos.ne'], Real.rpow_one,
      mul_div_cancel₀ _ hδBar.ne']

/-- Closed-form cutoff theorem for the accuracy-controlled master problem under `powerOracleCost r`
($r \ge 0$): there exist $N_\oplus, N_\ominus < N$ with $N_\oplus + N_\ominus < N$ and
$\hat{\lambda} = \mathrm{cutoffAccuracyMultiplier} > 0$ such that
`piecewisePowerAccuracySchedule` is feasible and globally optimal. -/
theorem exists_cutoff_optimalAccuracySchedule_powerOracleCost {N : ℕ} {a b : Fin N → ℝ}
    {r δBar m M : ℝ} {ρ : Equiv.Perm (Fin N)} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (hr : 0 ≤ r) (hr0 : r = 0 → M * δBar ≤ 1) (hδBar : 0 < δBar) (hm_pos : 0 < m)
    (hm : m < 1) (hM : 1 < M) (hρ : IsDescendingRank (fun k ↦ b k / a k) ρ) :
    ∃ (Nplus Nminus : ℕ) (lamHat : ℝ),
      Nplus < N ∧ Nminus < N ∧ Nplus + Nminus < N ∧ 0 < lamHat ∧
      lamHat = cutoffAccuracyMultiplier a b r δBar m M ρ Nplus Nminus ∧
      piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat ∈
        accuracyFeasibleSet b (powerOracleCost r) δBar m M ∧
      IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M
        (piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat) := by
  have hmδ : 0 < m * δBar := mul_pos hm_pos hδBar
  obtain ⟨Np, Nm, lamStar, hNp, hNm, hsum_le, hlam_cond, _, hfeas, hopt⟩ :=
    exists_piecewise_optimalAccuracySchedule hN hδBar hm hM ha
      (isTunableOracleCost_powerOracleCost hb hr hmδ hr0) hρ
  set δStar := piecewiseAccuracySchedule a b (powerOracleCost r) δBar m M ρ Np Nm lamStar
  have hex : ∃ (Nplus Nminus : ℕ) (lamHat : ℝ),
      Nplus < N ∧ Nminus < N ∧ Nplus + Nminus < N ∧ 0 < lamHat ∧
      piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat = δStar := by
    rcases lt_or_eq_of_le hsum_le with hsum_lt | hsum_eq
    · obtain ⟨_, htr_img⟩ := hlam_cond hsum_lt
      have htr_Ioo : ∀ k ∈ transientSet ρ Np Nm, δStar k ∈ Set.Ioo (m * δBar) (M * δBar) :=
        fun k hk ↦ by
          rw [show δStar k = invOracleDeriv (powerOracleCost r) (Set.Icc (m * δBar) (M * δBar))
            (a k * lamStar / b k) from piecewiseAccuracySchedule_of_mem_transientSet _ _ _ _ _ _ _
              _ _ _ hk, ← interior_Icc]
          exact invOracleDeriv_mem_interior (htr_img k hk)
      obtain ⟨k₀, hk₀⟩ := transientSet_nonempty ρ hsum_lt
      obtain ⟨hlam_pos, hclamped⟩ :=
        eq_clamped_of_isOptimalAccuracySchedule_powerOracleCost_of_mem_Ioo ha hb hr hr0 hδBar
          hm_pos hfeas hopt (htr_Ioo k₀ hk₀)
      set lamHat := δStar k₀ / (b k₀ / a k₀) ^ (1 / (r + 1))
      refine ⟨Np, Nm, lamHat, hNp, hNm, hsum_lt, hlam_pos, funext fun k ↦ ?_⟩
      rw [piecewisePowerAccuracySchedule_apply, show δStar k =
        piecewiseAccuracySchedule a b (powerOracleCost r) δBar m M ρ Np Nm lamStar k from rfl,
        piecewiseAccuracySchedule_apply]
      split_ifs with h1 h2
      · rfl
      · have hk_Ioo := htr_Ioo k (mem_transientSet_iff.mpr ⟨not_lt.mp h1, h2⟩)
        have hcl := hclamped k; set uk := lamHat * (b k / a k) ^ (1 / (r + 1))
        have hMM : m * δBar < M * δBar := lt_trans hk_Ioo.1 hk_Ioo.2
        have h_gt : m * δBar < uk := by
          by_contra! hle; rw [min_eq_right (hle.trans hMM.le), max_eq_left hle] at hcl
          exact hk_Ioo.1.ne' hcl
        have h_lt : uk < M * δBar := by
          by_contra! hge; rw [min_eq_left hge, max_eq_right hMM.le] at hcl; exact hk_Ioo.2.ne hcl
        rw [min_eq_right h_lt.le, max_eq_right h_gt.le] at hcl
        rw [← hcl, ← piecewiseAccuracySchedule_of_mem_transientSet a b (powerOracleCost r) δBar m M
          ρ Np Nm lamStar (mem_transientSet_iff.mpr ⟨not_lt.mp h1, h2⟩)]
      · rfl
    · let k₀ : Fin N := ρ.symm ⟨Np, hNp⟩; have hk₀_rank : (ρ k₀ : ℕ) = Np := by simp [k₀]
      have hrat₀ : 0 < (b k₀ / a k₀) ^ (1 / (r + 1)) :=
        Real.rpow_pos_of_pos (div_pos (hb.pos k₀) (ha.pos k₀)) _
      refine ⟨Np, Nm - 1, (m * δBar) / (b k₀ / a k₀) ^ (1 / (r + 1)), hNp, by omega, by omega,
        div_pos hmδ hrat₀, funext fun k ↦ ?_⟩
      rw [piecewisePowerAccuracySchedule_apply, show δStar k =
        piecewiseAccuracySchedule a b (powerOracleCost r) δBar m M ρ Np Nm lamStar k from rfl,
        piecewiseAccuracySchedule_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; omega
      · have hk_eq : k = k₀ := ρ.injective (Fin.ext (by rw [hk₀_rank]; omega))
        subst hk_eq; exact div_mul_cancel₀ _ hrat₀.ne'
      · exfalso; omega
      · rfl
  obtain ⟨Nplus, Nminus, lamHat, hNp', hNm', hsum_lt, hlam_pos, hpw_eq⟩ := hex
  have hfeas' : piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat ∈
      accuracyFeasibleSet b (powerOracleCost r) δBar m M := hpw_eq.symm ▸ hfeas
  exact ⟨Nplus, Nminus, lamHat, hNp', hNm', hsum_lt, hlam_pos,
    eq_cutoffAccuracyMultiplier_of_piecewise_budget ha hb hr hδBar hm_pos
      (lt_trans zero_lt_one hM) hlam_pos hsum_lt (mem_accuracyFeasibleSet_iff.mp hfeas').2,
    hfeas', hpw_eq.symm ▸ hopt⟩

/-! ### 2. Online Accuracy Recursion, Boundary Counterexample, and Nontrivial Cutoff Witness -/

/-- Online accuracy recursion from an interior anchor
$\delta^*_k \in (m \bar{\delta}, M \bar{\delta})$. -/
theorem optimalAccuracySchedule_online_recursion {N : ℕ} {a b : Fin N → ℝ} {r δBar m M : ℝ}
    {δStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 ≤ r)
    (hr0 : r = 0 → M * δBar ≤ 1) (hδBar : 0 < δBar) (hm : 0 < m)
    (hfeas : δStar ∈ accuracyFeasibleSet b (powerOracleCost r) δBar m M)
    (hopt : IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M δStar)
    {k : Fin N} (hk : δStar k ∈ Set.Ioo (m * δBar) (M * δBar)) (kHat : Fin N) :
    δStar kHat = max (m * δBar) (min (M * δBar)
      (((b kHat / a kHat) * (a k / b k)) ^ (1 / (r + 1)) * δStar k)) := by
  obtain ⟨_, hclamped⟩ :=
    eq_clamped_of_isOptimalAccuracySchedule_powerOracleCost_of_mem_Ioo ha hb hr hr0 hδBar hm
      hfeas hopt hk
  rw [hclamped kHat]; congr 2
  rw [show (b kHat / a kHat) * (a k / b k) = (b kHat / a kHat) / (b k / a k) by
      rw [div_eq_mul_inv (b kHat / a kHat), inv_div],
    Real.div_rpow (div_pos (hb.pos kHat) (ha.pos kHat)).le (div_pos (hb.pos k) (ha.pos k)).le]
  ring

private lemma rpow_half_of_sq {x y : ℝ} (hy : 0 ≤ y) (hsq : y ^ 2 = x) : x ^ (1 / 2 : ℝ) = y := by
  rw [← hsq, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy]; norm_num

private lemma fin3_clamped_optimal_accuracy :
    CoordLt 0 (![1 / 16, 4 / 9, 16] : Fin 3 → ℝ) ∧ CoordLt 0 (![1, 1, 1] : Fin 3 → ℝ) ∧
      (![3, 3 / 2, 1 / 2] : Fin 3 → ℝ) ∈
        accuracyFeasibleSet ![1, 1, 1] (powerOracleCost 1) 1 (1 / 2) 3 ∧
      IsOptimalAccuracySchedule ![1 / 16, 4 / 9, 16] ![1, 1, 1] (powerOracleCost 1) 1 (1 / 2) 3
        ![3, 3 / 2, 1 / 2] := by
  set a : Fin 3 → ℝ := ![1 / 16, 4 / 9, 16]; set b : Fin 3 → ℝ := ![1, 1, 1]
  set δStar : Fin 3 → ℝ := ![3, 3 / 2, 1 / 2]
  have ha : CoordLt 0 a := coordLt_iff.mpr fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : CoordLt 0 b := coordLt_iff.mpr fun i ↦ by fin_cases i <;> norm_num [b]
  have hfeas : δStar ∈ accuracyFeasibleSet b (powerOracleCost 1) 1 (1 / 2) 3 := by
    refine mem_accuracyFeasibleSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [δStar], ?_⟩
    simp only [oracleBudget_apply, powerOracleCost_of_pos zero_lt_one, Fin.sum_univ_three, b, δStar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, Real.rpow_neg_one]
    norm_num
  refine ⟨ha, hb, hfeas, isOptimalAccuracySchedule_of_clamped_powerOracleCost ha hb zero_le_one
    zero_lt_one (by norm_num) zero_lt_one hfeas fun i ↦ ?_⟩
  have hexp : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  fin_cases i
  · simp only [a, b, δStar, Fin.zero_eta, Matrix.cons_val_zero, one_mul, hexp,
      show (1 : ℝ) / (1 / 16) = 16 by norm_num,
      rpow_half_of_sq (x := 16) (y := 4) (by norm_num) (by norm_num)]; norm_num
  · simp only [a, b, δStar, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, hexp,
      show (1 : ℝ) / (4 / 9) = 9 / 4 by norm_num,
      rpow_half_of_sq (x := 9 / 4) (y := 3 / 2) (by norm_num) (by norm_num)]; norm_num
  · simp only [a, b, δStar, Fin.reduceFinMk, Matrix.cons_val, one_mul, hexp,
      rpow_half_of_sq (x := 1 / 16) (y := 1 / 4) (by norm_num) (by norm_num)]; norm_num

/-- Genuine-carrier counterexample showing that when $\delta^*_k$ lies on the boundary of
$[m \bar{\delta}, M \bar{\delta}]$, the online accuracy recursion can fail. -/
theorem exists_counterexample_boundary_accuracy_recursion :
    ∃ (a b : Fin 3 → ℝ) (r δBar m M : ℝ) (δStar : Fin 3 → ℝ) (k kHat : Fin 3),
      CoordLt 0 a ∧ CoordLt 0 b ∧ 0 < r ∧ 0 < δBar ∧ 0 < m ∧ m < 1 ∧ 1 < M ∧
      δStar ∈ accuracyFeasibleSet b (powerOracleCost r) δBar m M ∧
      IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M δStar ∧
      δStar k ∈ Set.Icc (m * δBar) (M * δBar) ∧
      δStar kHat ≠ max (m * δBar) (min (M * δBar)
        (((b kHat / a kHat) * (a k / b k)) ^ (1 / (r + 1)) * δStar k)) := by
  obtain ⟨ha, hb, hfeas, hopt⟩ := fin3_clamped_optimal_accuracy
  refine ⟨![1 / 16, 4 / 9, 16], ![1, 1, 1], 1, 1, 1 / 2, 3, ![3, 3 / 2, 1 / 2], 2, 1,
    ha, hb, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, hfeas, hopt,
    by norm_num, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show ((1 : ℝ) / (4 / 9) * (16 / 1)) = 36 by norm_num,
    show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    rpow_half_of_sq (x := 36) (y := 6) (by norm_num) (by norm_num)]; norm_num

/-- Non-vacuity and two-sided active-cutoff witness ($N = 3$, $N_\oplus = N_\ominus = 1$). -/
theorem exists_nontrivial_cutoff_optimalAccuracySchedule :
    ∃ (a b : Fin 3 → ℝ) (r δBar m M : ℝ) (ρ : Equiv.Perm (Fin 3))
        (Nplus Nminus : ℕ) (lamHat : ℝ),
      CoordLt 0 a ∧ CoordLt 0 b ∧ 0 < r ∧ 0 < δBar ∧ 0 < m ∧ m < 1 ∧ 1 < M ∧
      IsDescendingRank (fun k ↦ b k / a k) ρ ∧
      0 < Nplus ∧ 0 < Nminus ∧ Nplus + Nminus < 3 ∧ 0 < lamHat ∧
      lamHat = cutoffAccuracyMultiplier a b r δBar m M ρ Nplus Nminus ∧
      piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat ∈
        accuracyFeasibleSet b (powerOracleCost r) δBar m M ∧
      IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M
        (piecewisePowerAccuracySchedule a b r δBar m M ρ Nplus Nminus lamHat) := by
  obtain ⟨ha, hb, hfeas, hopt⟩ := fin3_clamped_optimal_accuracy
  set a : Fin 3 → ℝ := ![1 / 16, 4 / 9, 16]; set b : Fin 3 → ℝ := ![1, 1, 1]
  have hρ : IsDescendingRank (fun k ↦ b k / a k) (Equiv.refl (Fin 3)) := by
    rw [isDescendingRank_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a, b] <;> norm_num
  have hup : upperCutoffSet (Equiv.refl (Fin 3)) 1 = {0} := by
    ext i; fin_cases i <;> simp [mem_upperCutoffSet_iff]
  have htr : transientSet (Equiv.refl (Fin 3)) 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_transientSet_iff]
  have hlo : lowerCutoffSet (Equiv.refl (Fin 3)) 1 = {2} := by
    ext i; fin_cases i <;> simp [mem_lowerCutoffSet_iff]
  have hmult : (1 : ℝ) =
      cutoffAccuracyMultiplier a b 1 1 (1 / 2) 3 (Equiv.refl (Fin 3)) 1 1 := by
    rw [cutoffAccuracyMultiplier_of_pos _ _ zero_lt_one, hup, htr, hlo]
    simp only [Fin.sum_univ_three, Finset.sum_singleton, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one, mul_one, Real.rpow_neg_one,
      show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      rpow_half_of_sq (x := 4 / 9) (y := 2 / 3) (by norm_num) (by norm_num)]; norm_num
  have hpw : piecewisePowerAccuracySchedule a b 1 1 (1 / 2) 3 (Equiv.refl (Fin 3)) 1 1 1 =
      ![3, 3 / 2, 1 / 2] := by
    ext i; rw [piecewisePowerAccuracySchedule_apply]; fin_cases i
    · simp
    · simp only [Equiv.refl_apply, Fin.mk_one, Fin.val_one, lt_self_iff_false, ↓reduceIte,
        Nat.reduceAdd, Nat.lt_succ_self, one_mul, a, b, Matrix.cons_val_one, Matrix.cons_val_zero,
        show (1 : ℝ) / (4 / 9) = 9 / 4 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
        rpow_half_of_sq (x := 9 / 4) (y := 3 / 2) (by norm_num) (by norm_num)]
    · simp
  exact ⟨a, b, 1, 1, 1 / 2, 3, Equiv.refl (Fin 3), 1, 1, 1, ha, hb, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, hρ, zero_lt_one, zero_lt_one, by omega, zero_lt_one,
    hmult, hpw.symm ▸ hfeas, hpw.symm ▸ hopt⟩

end Papers.arxiv_2309_07787
