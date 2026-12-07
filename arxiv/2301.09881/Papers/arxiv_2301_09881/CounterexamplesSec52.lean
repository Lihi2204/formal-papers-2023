module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, Ittai Abraham, "Fever:
   Optimal Responsive View Synchronisation", arXiv:2301.09881, https://arxiv.org/abs/2301.09881.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09881.Witnesses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fever: Section 5.2 Synchrony-Restoration Boundary Counterexample (`Γ = 2Δ`)

This module constructs an explicit `DriftingFeverExecution params4` counterexample showing that
when `k = 3`, `x = 2` (`Γ = 2Δ`), and `x_vc = 2` (as literally assumed in Section 5.2,
`main.tex:514, 526`), synchronous intervals `[t_i, t_i + ℓ]` of length `ℓ ≥ 3(t + 3)Γ` need NOT
restore `(†_{(1 + ρ)Δ, τ})` (or `(†_{Δ, τ})`), refuting `main.tex:530` when `Γ = 2Δ`.

In the construction (`f = 1` Byzantine `{3}`, zero clock drift `ρ = 0`, `u = 1 / 100`):
* All correct processors `{0, 1, 2}` start synchronized at `0`.
* During the asynchronous interval `(24, 46)`, Byzantine `lead(21) = 3` delivers `QC(21)` to
  processor `0` at `42.01` and to `{1, 2}` at `44`, creating a permanent `1.99`-second clock offset
  between `0` and `{1, 2}` (`< 2 = Γ`).
* In every subsequent synchronous interval `[t_i, t_i + ℓ]` (`t_i = 46 + 24(i - 1)` for `i ≥ 1`),
  every view `3m + 2` (`m ≥ 8`) is exited by fast processor `0` in `0.01 < 2 = x_vc * Δ` seconds,
  so no honest `view` certificate or QC ever re-synchronizes `{0, 1, 2}` within `Δ = 1`.

## Main results

* `counterexample_section5_2_sync_restore_gamma_eq_two_delta`: Constructs a valid
  `DriftingFeverExecution params4` with `ρ = 0`, `u = 1 / 100`, `x_vc = 2`, `ℓ = 24 ≥ 3(t+3)Γ`,
  and `tMax = 48` such that `(†_{Γ, τ})` holds for all `τ ≥ 0`, yet `(†_{(1+ρ)Δ, τ})` fails
  at every time `τ ≥ 42.01`—in particular throughout every synchronous interval `[t_i, t_i + ℓ]`
  for `i ≥ 1`.
-/

public section

namespace Papers.arxiv_2301_09881

private theorem lead_not_byz_mod {v : ℕ}
    (hlead : params4.lead v ∉ ({3} : Finset (Fin params4.n))) :
    (v / 3) % 4 ≠ 3 := by
  intro hmod
  apply hlead
  rw [Finset.mem_singleton]
  have hval : (params4.lead v).val = 3 := by
    rw [params4.lead_val, params4_k]
    conv_lhs => rw [params4_n]
    exact hmod
  have h3 : (3 : Fin params4.n).val = 3 := by decide
  exact Fin.ext (hval.trans h3.symm)

private theorem mem_012_of_ne_three {q : Fin params4.n} (hq3 : q ≠ 3) :
    q ∈ ({0, 1, 2} : Finset (Fin params4.n)) := by
  fin_cases q
  · decide
  · decide
  · decide
  · exact absurd rfl hq3

private noncomputable def sec52ReachVal (p : Fin params4.n) (v : ℕ) : ℝ :=
  if p = 0 ∧ 22 ≤ v then 2 * (v : ℝ) - 199 / 100 else 2 * (v : ℝ)

private noncomputable def sec52Trace : DriftingTrace params4 where
  byzantine := {3}
  hwClock := fun p τ => if p = 3 then 0 else τ
  viewMsgSent := fun p v =>
    if v % 3 ≠ 0 ∨ p = 3 then none
    else some (sec52ReachVal p v)
  viewMsgRecv := fun p v =>
    if v % 3 ≠ 0 ∨ (v / 3) % 4 = 3 ∨ p = 3 then none
    else if p = 0 ∧ 24 ≤ v then some (2 * (v : ℝ) - 198 / 100)
    else some (2 * (v : ℝ) + 1 / 100)
  vcSent := fun v =>
    if v % 3 = 0 ∧ (v / 3) % 4 ≠ 3 then some (2 * (v : ℝ) + 1 / 100) else none
  vcRecv := fun _ v =>
    if v % 3 = 0 ∧ (v / 3) % 4 ≠ 3 then some (2 * (v : ℝ) + 2 / 100) else none
  qcProd := fun w =>
    if (w / 3) % 4 = 3 then none
    else if w % 3 = 2 ∧ 24 ≤ w then none
    else some (2 * (w : ℝ) + 19 / 10)
  qcRecv := fun p w =>
    if w = 21 then
      if p = 0 then some (42 + 1 / 100)
      else if p = 3 then none
      else some 44
    else if (w / 3) % 4 = 3 then none
    else if w % 3 = 2 ∧ 24 ≤ w then none
    else some (2 * (w : ℝ) + 2)
  nonZeno := fun τ => by
    obtain ⟨V, hV⟩ := exists_nat_gt_affine (a := (2 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨max V 22, ?_, ?_, ?_⟩
    · intro p u hu r hr
      split_ifs at hr with hmod
      · injection hr with hr_eq
        have h1 := hV u (le_trans (le_max_left V 22) hu)
        linarith
    · intro p u hu r hr
      have hu21 : u ≠ 21 := by have := le_max_right V 22; omega
      rw [ite_eq_right hu21] at hr
      split_ifs at hr with hbyz hlate
      · injection hr with hr_eq
        have h1 := hV u (le_trans (le_max_left V 22) hu)
        linarith
    · intro u hu r hr
      split_ifs at hr with hbyz hlate
      · injection hr with hr_eq
        have h1 := hV u (le_trans (le_max_left V 22) hu)
        linarith

private theorem sec52_hwClock_drift (p : Fin params4.n) (hp : p ∉ ({3} : Finset _))
    {τ₁ τ₂ : ℝ} (_hτ : τ₁ ≤ τ₂) :
    (1 - (0 : ℝ)) * (τ₂ - τ₁) ≤
        sec52Trace.hwClock p τ₂ - sec52Trace.hwClock p τ₁ ∧
      sec52Trace.hwClock p τ₂ - sec52Trace.hwClock p τ₁ ≤
        (1 + (0 : ℝ)) * (τ₂ - τ₁) := by
  rw [Finset.mem_singleton] at hp
  change (1 - 0) * (τ₂ - τ₁) ≤
      (if p = 3 then 0 else τ₂) - (if p = 3 then 0 else τ₁) ∧
    (if p = 3 then 0 else τ₂) - (if p = 3 then 0 else τ₁) ≤
      (1 + 0) * (τ₂ - τ₁)
  rw [ite_eq_right hp, ite_eq_right hp]
  constructor <;> linarith

private theorem sec52_clock_one_two (p : Fin params4.n) (hp0 : p ≠ 0) (hp3 : p ≠ 3) (τ : ℝ) :
    sec52Trace.clock p τ = τ := by
  apply le_antisymm
  · apply sec52Trace.clock_le_of_bounds
    · change (if p = 3 then 0 else τ) ≤ τ; rw [ite_eq_right hp3]
    · intro u r hvc hr
      dsimp only [sec52Trace] at hvc
      split_ifs at hvc with hmod
      · injection hvc with hr_eq
        have hhw_τ : sec52Trace.hwClock p τ = τ := by
          change (if p = 3 then 0 else τ) = τ; simp [hp3]
        have hhw_r : sec52Trace.hwClock p r = r := by
          change (if p = 3 then 0 else r) = r; simp [hp3]
        rw [hhw_τ, hhw_r, params4_viewClock, ← hr_eq]
        linarith
    · intro u r hqc hr
      dsimp only [sec52Trace] at hqc
      have hhw_τ : sec52Trace.hwClock p τ = τ := by
        change (if p = 3 then 0 else τ) = τ; simp [hp3]
      have hhw_r : sec52Trace.hwClock p r = r := by
        change (if p = 3 then 0 else r) = r; simp [hp3]
      rw [hhw_τ, hhw_r]
      by_cases hu21 : u = 21
      · subst hu21
        rw [ite_eq_left rfl, ite_eq_right hp0, ite_eq_right hp3] at hqc
        injection hqc with hr_eq
        rw [params4_viewClock, ← hr_eq]; norm_num
      · rw [ite_eq_right hu21] at hqc
        split_ifs at hqc with hbyz hlate
        · injection hqc with hr_eq
          rw [params4_viewClock, ← hr_eq]; push_cast; linarith
  · have h := sec52Trace.hwClock_le_clock p τ
    change (if p = 3 then 0 else τ) ≤ _ at h
    rw [ite_eq_right hp3] at h
    exact h

private theorem sec52_clock_zero_lt (τ : ℝ) (hτ : τ < 42 + 1 / 100) :
    sec52Trace.clock 0 τ = τ := by
  apply le_antisymm
  · apply sec52Trace.clock_le_of_bounds
    · change (if (0 : Fin params4.n) = 3 then 0 else τ) ≤ τ; simp
    · intro u r hvc hr
      dsimp only [sec52Trace] at hvc
      split_ifs at hvc with hmod
      · injection hvc with hr_eq
        have hhw_τ : sec52Trace.hwClock 0 τ = τ := by
          change (if (0 : Fin params4.n) = 3 then 0 else τ) = τ; simp
        have hhw_r : sec52Trace.hwClock 0 r = r := by
          change (if (0 : Fin params4.n) = 3 then 0 else r) = r; simp
        rw [hhw_τ, hhw_r, params4_viewClock, ← hr_eq]; linarith
    · intro u r hqc hr
      dsimp only [sec52Trace] at hqc
      have hhw_τ : sec52Trace.hwClock 0 τ = τ := by
        change (if (0 : Fin params4.n) = 3 then 0 else τ) = τ; simp
      have hhw_r : sec52Trace.hwClock 0 r = r := by
        change (if (0 : Fin params4.n) = 3 then 0 else r) = r; simp
      rw [hhw_τ, hhw_r]
      by_cases hu21 : u = 21
      · subst hu21
        rw [ite_eq_left rfl, ite_eq_left rfl] at hqc
        injection hqc with hr_eq; exfalso; linarith
      · rw [ite_eq_right hu21] at hqc
        split_ifs at hqc with hbyz hlate
        · injection hqc with hr_eq
          rw [params4_viewClock, ← hr_eq]; push_cast; linarith
  · have h := sec52Trace.hwClock_le_clock 0 τ
    change (if (0 : Fin params4.n) = 3 then 0 else τ) ≤ _ at h
    simpa using h

private theorem sec52_clock_zero_ge (τ : ℝ) (hτ : 42 + 1 / 100 ≤ τ) :
    sec52Trace.clock 0 τ = τ + 199 / 100 := by
  apply le_antisymm
  · apply sec52Trace.clock_le_of_bounds
    · change (if (0 : Fin params4.n) = 3 then 0 else τ) ≤ _; simp; linarith
    · intro u r hvc hr
      dsimp only [sec52Trace] at hvc
      split_ifs at hvc with hmod
      · injection hvc with hr_eq
        have hhw_τ : sec52Trace.hwClock 0 τ = τ := by
          change (if (0 : Fin params4.n) = 3 then 0 else τ) = τ; simp
        have hhw_r : sec52Trace.hwClock 0 r = r := by
          change (if (0 : Fin params4.n) = 3 then 0 else r) = r; simp
        rw [hhw_τ, hhw_r, params4_viewClock, ← hr_eq]; linarith
    · intro u r hqc hr
      dsimp only [sec52Trace] at hqc
      have hhw_τ : sec52Trace.hwClock 0 τ = τ := by
        change (if (0 : Fin params4.n) = 3 then 0 else τ) = τ; simp
      have hhw_r : sec52Trace.hwClock 0 r = r := by
        change (if (0 : Fin params4.n) = 3 then 0 else r) = r; simp
      rw [hhw_τ, hhw_r]
      by_cases hu21 : u = 21
      · subst hu21
        rw [ite_eq_left rfl, ite_eq_left rfl] at hqc
        injection hqc with hr_eq
        rw [params4_viewClock, ← hr_eq]; norm_num; linarith
      · rw [ite_eq_right hu21] at hqc
        split_ifs at hqc with hbyz hlate
        · injection hqc with hr_eq
          rw [params4_viewClock, ← hr_eq]; push_cast; linarith
  · have hqc : sec52Trace.qcRecv 0 21 = some (42 + 1 / 100) := rfl
    have hle := sec52Trace.qc_le_clock hqc hτ
    have hhw_τ : sec52Trace.hwClock 0 τ = τ := by
      change (if (0 : Fin params4.n) = 3 then 0 else τ) = τ; simp
    have hhw_r : sec52Trace.hwClock 0 (42 + 1 / 100) = 42 + 1 / 100 := by
      change (if (0 : Fin params4.n) = 3 then 0 else 42 + 1 / 100) = _; simp
    rw [hhw_τ, hhw_r, params4_viewClock] at hle
    norm_num at hle
    linarith

private theorem sec52_clock_zero_le_bound (τ : ℝ) :
    sec52Trace.clock 0 τ ≤ τ + 199 / 100 := by
  by_cases h : τ < 42 + 1 / 100
  · rw [sec52_clock_zero_lt τ h]; linarith
  · push Not at h; rw [sec52_clock_zero_ge τ h]

private theorem sec52_clock_ge_hw (p : Fin params4.n) (hp3 : p ≠ 3) (τ : ℝ) :
    τ ≤ sec52Trace.clock p τ := by
  have h := sec52Trace.hwClock_le_clock p τ
  change (if p = 3 then 0 else τ) ≤ _ at h
  rwa [ite_eq_right hp3] at h

private theorem sec52_clock_le_of_lt_24 {p : Fin params4.n} (hp3 : p ≠ 3) {τ : ℝ}
    (hτ : τ < 42 + 1 / 100) :
    sec52Trace.clock p τ = τ := by
  by_cases hp0 : p = 0
  · subst hp0; exact sec52_clock_zero_lt τ hτ
  · exact sec52_clock_one_two p hp0 hp3 τ

private theorem sec52_reachTime (p : Fin params4.n) (hp3 : p ≠ 3) (v : ℕ) :
    sec52Trace.reachTime p v = sec52ReachVal p v := by
  have hnonneg : 0 ≤ sec52ReachVal p v := by
    unfold sec52ReachVal
    split_ifs with h
    · have hv22 : (22 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h.2
      linarith
    · positivity
  have hclk_ge : params4.viewClock v ≤ sec52Trace.clock p (sec52ReachVal p v) := by
    rw [params4_viewClock]
    by_cases hp0 : p = 0
    · subst hp0
      unfold sec52ReachVal
      split_ifs with h
      · have hv22 : (22 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h.2
        rw [sec52_clock_zero_ge _ (by linarith)]; linarith
      · exact sec52_clock_ge_hw 0 hp3 (2 * (v : ℝ))
    · unfold sec52ReachVal; rw [ite_eq_right (fun h => hp0 h.1), sec52_clock_one_two p hp0 hp3]
  apply le_antisymm
  · exact sec52Trace.reachTime_le_of_clock_ge hnonneg hclk_ge
  · refine sec52Trace.le_reachTime_of_forall_lt ⟨sec52ReachVal p v, hnonneg, hclk_ge⟩ ?_
    intro τ _ hc
    rw [params4_viewClock] at hc
    by_cases hp0 : p = 0
    · subst hp0
      unfold sec52ReachVal
      split_ifs with h
      · have hbd := sec52_clock_zero_le_bound τ; linarith
      · have hv_lt : v < 22 := by
          by_contra hge; exact h ⟨rfl, by omega⟩
        have hlt_r : (v : ℝ) ≤ 21 := by exact_mod_cast (by omega : v ≤ 21)
        by_contra hlt
        push Not at hlt
        have hτ_lt : τ < 42 + 1 / 100 := by linarith
        rw [sec52_clock_zero_lt τ hτ_lt] at hc; linarith
    · unfold sec52ReachVal; rw [ite_eq_right (fun h => hp0 h.1)]
      rw [sec52_clock_one_two p hp0 hp3] at hc; exact hc

private theorem sec52_view_init (p : Fin params4.n) (hp3 : p ≠ 3) {v : ℕ}
    (hv : params4.IsInitial v) :
    sec52Trace.view p (sec52ReachVal p v) = some v := by
  have hclk : params4.viewClock v ≤ sec52Trace.clock p (sec52ReachVal p v) := by
    rw [params4_viewClock]
    by_cases hp0 : p = 0
    · subst hp0; unfold sec52ReachVal; split_ifs with h
      · have hv22 : (22 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h.2
        rw [sec52_clock_zero_ge _ (by linarith)]; linarith
      · exact sec52_clock_ge_hw 0 hp3 (2 * (v : ℝ))
    · unfold sec52ReachVal; rw [ite_eq_right (fun h => hp0 h.1), sec52_clock_one_two p hp0 hp3]
  obtain ⟨w, hw, hvw⟩ := sec52Trace.le_view_of_isInitial_clock_le hv hclk
  have hw_le : w ≤ v := by
    by_contra hgt
    push Not at hgt
    rcases sec52Trace.view_eq_some_cases hw with ⟨_, hcw⟩ | ⟨u, r, hwu, hqc, hr⟩
    · have hclk_eq : sec52Trace.clock p (sec52ReachVal p v) = 2 * (v : ℝ) := by
        by_cases hp0 : p = 0
        · subst hp0; unfold sec52ReachVal; split_ifs with h
          · have hv22 : (22 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h.2
            rw [sec52_clock_zero_ge _ (by linarith)]; linarith
          · have hlt22 : v < 22 := by by_contra hge; exact h ⟨rfl, by omega⟩
            have hv21_r : (v : ℝ) ≤ 21 := by exact_mod_cast (by omega : v ≤ 21)
            exact sec52_clock_zero_lt _ (by linarith)
        · unfold sec52ReachVal; rw [ite_eq_right (fun h => hp0 h.1), sec52_clock_one_two p hp0 hp3]
      rw [hclk_eq, params4_viewClock] at hcw
      have : (w : ℝ) ≤ (v : ℝ) := by linarith
      have : w ≤ v := by exact_mod_cast this
      omega
    · dsimp only [sec52Trace] at hqc
      have hu_ge : v ≤ u := by omega
      by_cases hu21 : u = 21
      · subst hu21
        have hvp : v ≤ 21 := by omega
        have hvp_r : (v : ℝ) ≤ 21 := by exact_mod_cast hvp
        rw [ite_eq_left rfl] at hqc
        by_cases hp0 : p = 0
        · subst hp0
          rw [ite_eq_left rfl] at hqc
          injection hqc with hr_eq
          unfold sec52ReachVal at hr
          rw [ite_eq_right (by omega)] at hr
          linarith
        · rw [ite_eq_right hp0, ite_eq_right hp3] at hqc
          injection hqc with hr_eq
          unfold sec52ReachVal at hr
          rw [ite_eq_right (fun h => hp0 h.1)] at hr
          linarith
      · rw [ite_eq_right hu21] at hqc
        split_ifs at hqc with hbyz hlate
        · injection hqc with hr_eq
          have huv_r : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
          by_cases hp0 : p = 0
          · subst hp0; unfold sec52ReachVal at hr
            split_ifs at hr <;> linarith
          · unfold sec52ReachVal at hr
            rw [ite_eq_right (fun h => hp0 h.1)] at hr; linarith
  rwa [le_antisymm hw_le hvw] at hw

private theorem sec52_view_active (p : Fin params4.n) (hp3 : p ≠ 3) {v : ℕ}
    (hv_ok : (v / 3) % 4 ≠ 3) (hnot_late : ¬ (v % 3 = 2 ∧ 24 ≤ v)) {τ : ℝ}
    (hlo : 2 * (v : ℝ) ≤ τ) (hhi : τ < 2 * (v : ℝ) + 1) :
    sec52Trace.view p τ = some v := by
  have hge_w : ∃ w, sec52Trace.view p τ = some w ∧ v ≤ w := by
    by_cases hinit : params4.IsInitial v
    · refine sec52Trace.le_view_of_isInitial_clock_le hinit ?_
      rw [params4_viewClock]
      exact le_trans hlo (sec52_clock_ge_hw p hp3 τ)
    · have hv_pos : 0 < v := by
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · exact absurd params4.isInitial_zero hinit
        · exact hpos
      have hdiv : (v - 1) / 3 = v / 3 := by rw [params4_isInitial_iff] at hinit; omega
      have hv1_ne21 : v - 1 ≠ 21 := by intro h; rw [h] at hdiv; norm_num at hdiv; omega
      have hv1_mod : (v - 1) % 3 ≠ 2 := by rw [params4_isInitial_iff] at hinit; omega
      have hqc : sec52Trace.qcRecv p (v - 1) = some (2 * ((v - 1 : ℕ) : ℝ) + 2) := by
        dsimp only [sec52Trace]
        rw [ite_eq_right hv1_ne21, hdiv, ite_eq_right hv_ok, ite_eq_right (fun h => hv1_mod h.1)]
      have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      have hr_le : 2 * ((v - 1 : ℕ) : ℝ) + 2 ≤ τ := by linarith
      have hclk : params4.viewClock ((v - 1) + 1) ≤ sec52Trace.clock p τ := by
        rw [show v - 1 + 1 = v by omega, params4_viewClock]
        exact le_trans hlo (sec52_clock_ge_hw p hp3 τ)
      have hres := sec52Trace.le_view_of_qcRecv_clock hqc hr_le hclk
      rwa [show v - 1 + 1 = v by omega] at hres
  obtain ⟨w, hw, hvw⟩ := hge_w
  have hw_le : w ≤ v := by
    by_contra hgt
    push Not at hgt
    rcases sec52Trace.view_eq_some_cases hw with ⟨hw_init, hcw⟩ | ⟨u, r, hwu, hqc, hr⟩
    · have hmod3 : 3 ∣ w := (params4_isInitial_iff w).mp hw_init
      have hmod_cases : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
      have hclk_bd : sec52Trace.clock p τ ≤ τ + 199 / 100 := by
        by_cases hp0 : p = 0
        · subst hp0; exact sec52_clock_zero_le_bound τ
        · rw [sec52_clock_one_two p hp0 hp3]; linarith
      rw [params4_viewClock] at hcw
      rcases hmod_cases with h0 | h1 | h2
      · have hw_ge : v + 3 ≤ w := by omega
        have : (v : ℝ) + 3 ≤ (w : ℝ) := by exact_mod_cast hw_ge
        linarith
      · have hw_ge : v + 2 ≤ w := by omega
        have : (v : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hw_ge
        linarith
      · have hv_lt24 : v < 24 := by by_contra hge; exact hnot_late ⟨h2, by omega⟩
        have hv20 : v ≤ 20 := by
          have : v % 3 = 2 := h2
          have : v ≠ 23 := by intro h23; subst h23; norm_num at hv_ok
          omega
        have hv20_r : (v : ℝ) ≤ 20 := by exact_mod_cast hv20
        have hτ_lt42 : τ < 42 + 1 / 100 := by linarith
        have hclk_exact : sec52Trace.clock p τ = τ := sec52_clock_le_of_lt_24 hp3 hτ_lt42
        have hw_ge : v + 1 ≤ w := hgt
        have : (v : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hw_ge
        by_cases hp0 : p = 0
        · subst hp0; rw [sec52_clock_zero_lt τ hτ_lt42] at hcw; linarith
        · rw [sec52_clock_one_two p hp0 hp3] at hcw; linarith
    · dsimp only [sec52Trace] at hqc
      have hu_ge : v ≤ u := by omega
      by_cases hu21 : u = 21
      · subst hu21
        have hv20 : v ≤ 20 := by
          have : v ≠ 21 := by intro h21; subst h21; norm_num at hv_ok
          omega
        have hv20_r : (v : ℝ) ≤ 20 := by exact_mod_cast hv20
        rw [ite_eq_left rfl] at hqc
        by_cases hp0 : p = 0
        · subst hp0; rw [ite_eq_left rfl] at hqc; injection hqc with hr_eq; linarith
        · rw [ite_eq_right hp0, ite_eq_right hp3] at hqc; injection hqc with hr_eq; linarith
      · rw [ite_eq_right hu21] at hqc
        split_ifs at hqc with hbyz hlate
        · injection hqc with hr_eq
          have huv_r : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
          linarith
  rwa [le_antisymm hw_le hvw] at hw

private noncomputable def sec52Execution : DriftingFeverExecution params4 where
  toDriftingTrace := sec52Trace
  hbyz := by
    change ({3} : Finset (Fin params4.n)).card ≤ params4.t
    rw [Finset.card_singleton, params4_t]
  ρ := 0
  hρ_nonneg := by norm_num
  hρ_lt_one := by norm_num
  u := 1 / 100
  hu_pos := by norm_num
  xVc := 2
  hx_vc := by norm_num
  ℓ := 24
  hℓ_nonneg := by norm_num
  tMax := 48
  hT_pos := by norm_num
  syncStart := fun i => if i = 0 then 0 else 46 + 24 * ((i - 1 : ℕ) : ℝ)
  hsync_zero_nonneg := by simp
  hsync_zero_lt := by simp
  hsync_step_ge := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp; norm_num
    · have hi0 : i ≠ 0 := by omega
      rw [ite_eq_right hi0, ite_eq_right (by omega : i + 1 ≠ 0)]
      have hcast : ((i + 1 - 1 : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show i + 1 - 1 = (i - 1) + 1 by omega)
      linarith
  hsync_step_lt := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp; norm_num
    · have hi0 : i ≠ 0 := by omega
      rw [ite_eq_right hi0, ite_eq_right (by omega : i + 1 ≠ 0)]
      have hcast : ((i + 1 - 1 : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show i + 1 - 1 = (i - 1) + 1 by omega)
      linarith
  hsync_unbounded := fun τ => by
    obtain ⟨i, hi⟩ := exists_nat_gt_affine (a := (24 : ℝ)) (b := -46) (τ := τ) (by norm_num)
    refine ⟨i + 1, ?_⟩
    rw [ite_eq_right (by omega : i + 1 ≠ 0)]
    have h1 := hi i (le_refl i)
    simp only [Nat.add_sub_cancel]
    linarith
  hinit_le := fun _ _ => by change (if _ = 3 then (0 : ℝ) else 0) ≤ 0; split_ifs <;> norm_num
  hinit_zero := ⟨0, by change (0 : Fin params4.n) ∉ ({3} : Finset _); decide,
    by change (if (0 : Fin params4.n) = 3 then (0 : ℝ) else 0) = 0; simp⟩
  hviewMsgSent_valid := fun p v ts h => by
    dsimp only [sec52Trace] at h
    split_ifs at h with hcond
    · push Not at hcond
      injection h with hts
      have hnn : 0 ≤ sec52ReachVal p v := by
        unfold sec52ReachVal; split_ifs with h22
        · have : (22 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h22.2
          linarith
        · positivity
      exact ⟨by linarith, (params4_isInitial_iff v).mpr (Nat.dvd_of_mod_eq_zero hcond.1)⟩
  hvcSent_valid := fun v ts h => by
    dsimp only [sec52Trace] at h
    split_ifs at h with hcond
    · injection h with hts
      exact ⟨by rw [← hts]; positivity,
        (params4_isInitial_iff v).mpr (Nat.dvd_of_mod_eq_zero hcond.1)⟩
  hvcRecv_valid := fun _ v r h => by
    dsimp only [sec52Trace] at h
    split_ifs at h with hcond
    · injection h with hr
      exact ⟨by rw [← hr]; positivity,
        (params4_isInitial_iff v).mpr (Nat.dvd_of_mod_eq_zero hcond.1)⟩
  hqcProd_nonneg := fun v tp h => by
    dsimp only [sec52Trace] at h
    split_ifs at h with h1 h2
    · injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun _ v r h => by
    dsimp only [sec52Trace] at h
    split_ifs at h with h0 h1 h2
    · injection h with hr; rw [← hr]; norm_num
    · injection h with hr; rw [← hr]; norm_num
    · injection h with hr; rw [← hr]; positivity
  hhwClock_drift := fun p hp _ _ _ hτ => sec52_hwClock_drift p hp hτ
  hinit_tight := by
    rw [partialClockSync_iff]
    intro p hp
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params4.n)) at hp
      simpa using hp
    have hsub : ({0, 1, 2} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ sec52Trace.byzantine ∧
            sec52Trace.clock p 0 - (1 + (0 : ℝ)) * params4.Δ ≤ sec52Trace.clock q 0 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Δ]
      have hq3 : q ≠ 3 := by rcases hq with rfl | rfl | rfl <;> decide
      have hq_corr : q ∉ sec52Trace.byzantine := by
        change q ∉ ({3} : Finset (Fin params4.n)); simpa using hq3
      have hq0 : sec52Trace.clock q 0 = 0 := sec52_clock_le_of_lt_24 hq3 (by norm_num)
      have hp0 : sec52Trace.clock p 0 = 0 := sec52_clock_le_of_lt_24 hp3 (by norm_num)
      refine ⟨hq_corr, ?_⟩
      rw [hp0, hq0]; norm_num
    have hcard := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin params4.n)).card = 3 := by decide
    rw [params4_t]; omega
  hviewMsg_rule := fun p v ts hp => by
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params4.n)) at hp
      simpa using hp
    constructor
    · intro h
      dsimp only [sec52Trace] at h
      split_ifs at h with hcond
      · push Not at hcond
        injection h with hts
        have hv : params4.IsInitial v :=
          (params4_isInitial_iff v).mpr (Nat.dvd_of_mod_eq_zero hcond.1)
        refine ⟨hv, ?_, ?_⟩
        · rw [sec52_reachTime p hp3 v, hts]
        · rw [← hts]; exact sec52_view_init p hp3 hv
    · rintro ⟨hv, hts, _⟩
      rw [params4_isInitial_iff] at hv
      rw [sec52_reachTime p hp3 v] at hts
      dsimp only [sec52Trace]
      have hmod : v % 3 = 0 := Nat.mod_eq_zero_of_dvd hv
      simp [hmod, hp3, hts]
  hviewMsg_auth := fun p v trv hp hlead hrecv => by
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params4.n)) at hp
      simpa using hp
    have hlead_mod := lead_not_byz_mod hlead
    dsimp only [sec52Trace] at hrecv
    split_ifs at hrecv with hcond h0
    · injection hrecv with htrv
      have hv_mod : v % 3 = 0 := by by_contra hne; exact hcond (Or.inl hne)
      have h22 : p = 0 ∧ 22 ≤ v := ⟨h0.1, by omega⟩
      refine ⟨sec52ReachVal p v, ?_, ?_⟩
      · dsimp only [sec52Trace]; simp [hv_mod, hp3]
      · unfold sec52ReachVal; rw [ite_eq_left h22, ← htrv]; linarith
    · injection hrecv with htrv
      have hv_mod : v % 3 = 0 := by by_contra hne; exact hcond (Or.inl hne)
      have h22 : ¬ (p = 0 ∧ 22 ≤ v) := fun h => h0 ⟨h.1, by omega⟩
      refine ⟨sec52ReachVal p v, ?_, ?_⟩
      · dsimp only [sec52Trace]; simp [hv_mod, hp3]
      · unfold sec52ReachVal; rw [ite_eq_right h22, ← htrv]; linarith
  hvc_form := fun v S τ hv hlead hSc hS => by
    rw [params4_isInitial_iff] at hv
    have hv_mod : v % 3 = 0 := Nat.mod_eq_zero_of_dvd hv
    have hlead_mod := lead_not_byz_mod hlead
    have hS_sub : S ⊆ {0, 1, 2} := by
      intro q hqS
      obtain ⟨trv, hrecv, _⟩ := hS q hqS
      dsimp only [sec52Trace] at hrecv
      by_cases hq3 : q = 3
      · subst hq3; simp at hrecv
      · exact mem_012_of_ne_three hq3
    have h12 : 1 ∈ S ∨ 2 ∈ S := by
      by_contra hnone
      push Not at hnone
      have hS_sub0 : S ⊆ {0} := by
        intro q hqS
        have hq012 := hS_sub hqS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq012 ⊢
        rcases hq012 with rfl | rfl | rfl
        · rfl
        · exact absurd hqS hnone.1
        · exact absurd hqS hnone.2
      have hle := Finset.card_le_card hS_sub0
      rw [Finset.card_singleton] at hle
      rw [params4_t] at hSc
      omega
    have hτ_ge : 2 * (v : ℝ) + 1 / 100 ≤ τ := by
      rcases h12 with h1 | h2
      · obtain ⟨trv, hrecv, htrv⟩ := hS 1 h1
        dsimp only [sec52Trace] at hrecv
        have h13 : (1 : Fin params4.n) ≠ 3 := by decide
        have h10 : (1 : Fin params4.n) ≠ 0 := by decide
        simp [hv_mod, hlead_mod, h13, h10] at hrecv
        linarith
      · obtain ⟨trv, hrecv, htrv⟩ := hS 2 h2
        dsimp only [sec52Trace] at hrecv
        have h23 : (2 : Fin params4.n) ≠ 3 := by decide
        have h20 : (2 : Fin params4.n) ≠ 0 := by decide
        simp [hv_mod, hlead_mod, h23, h20] at hrecv
        linarith
    refine ⟨2 * (v : ℝ) + 1 / 100, ?_, hτ_ge⟩
    dsimp only [sec52Trace]; simp [hv_mod, hlead_mod]
  hvc_sent_auth := fun v ts hlead hvc => by
    dsimp only [sec52Trace] at hvc
    split_ifs at hvc with hmod
    · injection hvc with hts
      refine ⟨{1, 2}, by rw [params4_t]; decide, fun q hqS => ?_⟩
      have hq3 : q ≠ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
        rcases hqS with rfl | rfl <;> decide
      have hq0 : q ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
        rcases hqS with rfl | rfl <;> decide
      refine ⟨2 * (v : ℝ) + 1 / 100, ?_, by linarith⟩
      dsimp only [sec52Trace]; simp [hmod.1, hmod.2, hq3, hq0]
  hvc_unforgeable := fun p v r _ hvc => by
    dsimp only [sec52Trace] at hvc
    split_ifs at hvc with hmod
    · injection hvc with hr
      refine ⟨{1, 2}, by rw [params4_t]; decide, fun q hqS hq_corr => ?_⟩
      have hq3 : q ≠ 3 := by
        change q ∉ ({3} : Finset (Fin params4.n)) at hq_corr
        simpa using hq_corr
      have hok : (v / 3) % 4 ≠ 3 := hmod.2
      have hnot_late : ¬ (v % 3 = 2 ∧ 24 ≤ v) := fun h => by omega
      refine ⟨2 * (v : ℝ), by positivity, by linarith, ?_⟩
      exact sec52_view_active q hq3 hok hnot_late (le_refl _) (by linarith)
  hqc_unforgeable := fun p v r _ hqc => by
    dsimp only [sec52Trace] at hqc
    refine ⟨{0, 1, 2}, by
        have hn : params4.n = 4 := params4_n
        have ht : params4.t = 1 := params4_t
        have h3 : ({0, 1, 2} : Finset (Fin params4.n)).card = 3 := by decide
        omega, fun q _ hq_corr => ?_⟩
    have hq3 : q ≠ 3 := by
      change q ∉ ({3} : Finset (Fin params4.n)) at hq_corr
      simpa using hq_corr
    by_cases hv21 : v = 21
    · subst hv21
      rw [ite_eq_left rfl] at hqc
      have hr42 : 42 + 1 / 100 ≤ r := by
        by_cases hp0 : p = 0
        · rw [ite_eq_left hp0] at hqc; injection hqc with hr; linarith
        · rw [ite_eq_right hp0] at hqc
          by_cases hp3 : p = 3
          · rw [ite_eq_left hp3] at hqc; cases hqc
          · rw [ite_eq_right hp3] at hqc; injection hqc with hr; linarith
      refine ⟨42, by norm_num, by linarith, ?_⟩
      have h42 : sec52ReachVal q 21 = 42 := by
        unfold sec52ReachVal; rw [ite_eq_right (fun h => by omega)]; norm_num
      rw [← h42]
      exact sec52_view_init q hq3 (v := 21) (by rw [params4_isInitial_iff]; norm_num)
    · rw [ite_eq_right hv21] at hqc
      split_ifs at hqc with hbyz hlate
      · injection hqc with hr
        refine ⟨2 * (v : ℝ) + 1 / 10, by positivity, by linarith, ?_⟩
        exact sec52_view_active q hq3 hbyz hlate (by linarith) (by linarith)
  hqc_min_formation_time := fun p v r _ hqc => by
    dsimp only [sec52Trace] at hqc
    by_cases hv21 : v = 21
    · subst hv21
      rw [ite_eq_left rfl] at hqc
      have hr42 : 42 + 1 / 100 ≤ r := by
        by_cases hp0 : p = 0
        · rw [ite_eq_left hp0] at hqc; injection hqc with hr; linarith
        · rw [ite_eq_right hp0] at hqc
          by_cases hp3 : p = 3
          · rw [ite_eq_left hp3] at hqc; cases hqc
          · rw [ite_eq_right hp3] at hqc; injection hqc with hr; linarith
      refine ⟨42, by norm_num, by linarith, {1, 2}, by rw [params4_t]; decide, fun q hqQ => ?_⟩
      have hq3 : q ≠ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqQ
        rcases hqQ with rfl | rfl <;> decide
      have hq_corr : q ∉ sec52Trace.byzantine := by
        change q ∉ ({3} : Finset (Fin params4.n)); simpa using hq3
      have h42 : sec52ReachVal q 21 = 42 := by
        unfold sec52ReachVal; rw [ite_eq_right (fun h => by omega)]; norm_num
      exact ⟨hq_corr,
        h42 ▸ sec52_view_init q hq3 (v := 21) (by rw [params4_isInitial_iff]; norm_num)⟩
    · rw [ite_eq_right hv21] at hqc
      split_ifs at hqc with hbyz hlate
      · injection hqc with hr
        refine ⟨2 * (v : ℝ) + 1 / 10, by positivity, by linarith, {1, 2},
          by rw [params4_t]; decide, fun q hqQ => ?_⟩
        have hq3 : q ≠ 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqQ
          rcases hqQ with rfl | rfl <;> decide
        have hq_corr : q ∉ sec52Trace.byzantine := by
          change q ∉ ({3} : Finset (Fin params4.n)); simpa using hq3
        exact ⟨hq_corr, sec52_view_active q hq3 hbyz hlate (by linarith) (by linarith)⟩
  hqc_honest_origin := fun p v r _ hlead hqc => by
    have hok := lead_not_byz_mod hlead
    have hv21 : v ≠ 21 := by intro h; rw [h] at hok; norm_num at hok
    dsimp only [sec52Trace] at hqc
    rw [ite_eq_right hv21, ite_eq_right hok] at hqc
    split_ifs at hqc with hlate
    · injection hqc with hr
      refine ⟨2 * (v : ℝ) + 19 / 10, ?_, by linarith⟩
      dsimp only [sec52Trace]; rw [ite_eq_right hok, ite_eq_right hlate]
  hqc_prod_auth := fun v tp hlead hprod => by
    have hok := lead_not_byz_mod hlead
    dsimp only [sec52Trace] at hprod
    rw [ite_eq_right hok] at hprod
    split_ifs at hprod with hlate
    · injection hprod with htp
      refine ⟨{0, 1, 2}, by
          have hn : params4.n = 4 := params4_n
          have ht : params4.t = 1 := params4_t
          have h3 : ({0, 1, 2} : Finset (Fin params4.n)).card = 3 := by decide
          omega, fun q _ hq_corr => ?_⟩
      have hq3 : q ≠ 3 := by
        change q ∉ ({3} : Finset (Fin params4.n)) at hq_corr
        simpa using hq_corr
      refine ⟨2 * (v : ℝ) + 1 / 10, by positivity, by linarith, ?_⟩
      exact sec52_view_active q hq3 hok hlate (by linarith) (by linarith)
  hviewMsg_delivery_sync := fun i p v ts hp hlead hsent _ _ => by
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params4.n)) at hp
      simpa using hp
    have hok := lead_not_byz_mod hlead
    dsimp only [sec52Trace] at hsent
    split_ifs at hsent with hcond
    · push Not at hcond
      injection hsent with hts
      have hmod : v % 3 = 0 := hcond.1
      by_cases h0 : p = 0 ∧ 24 ≤ v
      · have h22 : p = 0 ∧ 22 ≤ v := ⟨h0.1, by omega⟩
        refine ⟨2 * (v : ℝ) - 198 / 100, ?_, ?_, ?_⟩
        · dsimp only [sec52Trace]
          simp [hmod, hok, h0]
        · unfold sec52ReachVal at hts; rw [ite_eq_left h22] at hts; linarith
        · unfold sec52ReachVal at hts; rw [ite_eq_left h22] at hts; rw [params4_Δ]; linarith
      · have h22 : ¬ (p = 0 ∧ 22 ≤ v) := fun h => h0 ⟨h.1, by omega⟩
        refine ⟨2 * (v : ℝ) + 1 / 100, ?_, ?_, ?_⟩
        · dsimp only [sec52Trace]
          simp [hmod, hok, hp3, h0]
        · unfold sec52ReachVal at hts; rw [ite_eq_right h22] at hts; linarith
        · unfold sec52ReachVal at hts; rw [ite_eq_right h22] at hts; rw [params4_Δ]; linarith
  hvc_broadcast_sync := fun i v ts hlead hvc _ _ q _ => by
    dsimp only [sec52Trace] at hvc
    split_ifs at hvc with hmod
    · injection hvc with hts
      refine ⟨2 * (v : ℝ) + 2 / 100, ?_, by linarith, by rw [params4_Δ]; linarith⟩
      dsimp only [sec52Trace]; simp [hmod]
  hqc_prod_delivery_sync := fun i v tp hlead hprod _ _ q _ => by
    have hok := lead_not_byz_mod hlead
    have hv21 : v ≠ 21 := by intro h; rw [h] at hok; norm_num at hok
    dsimp only [sec52Trace] at hprod
    rw [ite_eq_right hok] at hprod
    split_ifs at hprod with hlate
    · injection hprod with htp
      refine ⟨2 * (v : ℝ) + 2, ?_, by linarith, by rw [params4_Δ]; linarith⟩
      dsimp only [sec52Trace]
      rw [ite_eq_right hv21, ite_eq_right hok, ite_eq_right hlate]
  hview_completion_sync := fun i v τ Q hlead hτ_ge _ hQc hQcorr hstay => by
    have hok := lead_not_byz_mod hlead
    have hv21 : v ≠ 21 := by intro h; rw [h] at hok; norm_num at hok
    have hQ_sub : Q ⊆ {0, 1, 2} := by
      intro q hqQ
      have hq_corr := hQcorr q hqQ
      have hq3 : q ≠ 3 := by
        change q ∉ ({3} : Finset (Fin params4.n)) at hq_corr
        simpa using hq_corr
      exact mem_012_of_ne_three hq3
    have h0_mem : (0 : Fin params4.n) ∈ Q := by
      by_contra h0
      have hsub : Q ⊆ {1, 2} := by
        intro q hqQ; have := hQ_sub hqQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hqQ h0
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle := Finset.card_le_card hsub
      have hnt : params4.n - params4.t = 3 := by rw [params4_n, params4_t]
      have h2 : ({1, 2} : Finset (Fin params4.n)).card = 2 := by decide
      omega
    have h1_mem : (1 : Fin params4.n) ∈ Q := by
      by_contra h1
      have hsub : Q ⊆ {0, 2} := by
        intro q hqQ; have := hQ_sub hqQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hqQ h1
        · exact Or.inr rfl
      have hle := Finset.card_le_card hsub
      have hnt : params4.n - params4.t = 3 := by rw [params4_n, params4_t]
      have h2 : ({0, 2} : Finset (Fin params4.n)).card = 2 := by decide
      omega
    by_cases hlate : v % 3 = 2 ∧ 24 ≤ v
    · exfalso
      have h13 : (1 : Fin params4.n) ≠ 3 := by decide
      have h10 : (1 : Fin params4.n) ≠ 0 := by decide
      have hv1 : sec52Trace.view 1 τ = some v := by
        refine hstay 1 h1_mem τ (le_refl _) (by rw [params4_Δ]; norm_num) ?_
        intro r hr; dsimp only [sec52Trace] at hr
        rw [ite_eq_right hv21, ite_eq_right hok, ite_eq_left hlate] at hr; cases hr
      have h2v_le_τ : 2 * (v : ℝ) ≤ τ := by
        rcases sec52Trace.view_eq_some_cases hv1 with ⟨hv_init, _⟩ | ⟨u, r, hvu, hqc, hr⟩
        · rw [params4_isInitial_iff] at hv_init; omega
        · have huv : u = v - 1 := by omega
          subst huv
          have hv1_ne21 : v - 1 ≠ 21 := by omega
          have hv1_div : (v - 1) / 3 = v / 3 := by omega
          dsimp only [sec52Trace] at hqc
          rw [ite_eq_right hv1_ne21, hv1_div, ite_eq_right hok,
            ite_eq_right (fun h => by omega)] at hqc
          injection hqc with hr_eq
          have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
            exact_mod_cast (show v - 1 + 1 = v by omega)
          linarith
      have hv0 : sec52Trace.view 0 (τ + 1 / 10) = some v := by
        refine hstay 0 h0_mem (τ + 1 / 10) (by linarith) (by rw [params4_Δ]; norm_num) ?_
        intro r hr; dsimp only [sec52Trace] at hr
        rw [ite_eq_right hv21, ite_eq_right hok, ite_eq_left hlate] at hr; cases hr
      have hτ_ge42 : 42 + 1 / 100 ≤ τ + 1 / 10 := by
        have hv24 : (24 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hlate.2
        linarith
      have hclk_ge : params4.viewClock (v + 1) ≤ sec52Trace.clock 0 (τ + 1 / 10) := by
        rw [sec52_clock_zero_ge _ hτ_ge42, params4_viewClock]
        push_cast; linarith
      have hv1_init : params4.IsInitial (v + 1) := by
        rw [params4_isInitial_iff]; omega
      obtain ⟨w, hw, hvw⟩ := sec52Trace.le_view_of_isInitial_clock_le hv1_init hclk_ge
      rw [hv0] at hw
      injection hw with hvw_eq
      omega
    · have h2v_bound : 2 * (v : ℝ) + 2 ≤ τ + 2 * params4.Δ := by
        by_contra hlt
        push Not at hlt
        rw [params4_Δ] at hlt
        have h13 : (1 : Fin params4.n) ≠ 3 := by decide
        have h10 : (1 : Fin params4.n) ≠ 0 := by decide
        have hv1 : sec52Trace.view 1 τ = some v := by
          refine hstay 1 h1_mem τ (le_refl _) (by rw [params4_Δ]; norm_num) ?_
          intro r hr; dsimp only [sec52Trace] at hr
          rw [ite_eq_right hv21, ite_eq_right hok, ite_eq_right hlate] at hr
          injection hr with hr_eq
          linarith
        rcases sec52Trace.view_eq_some_cases hv1 with ⟨_, hcw⟩ | ⟨u, r, hvu, hqc, hr⟩
        · rw [sec52_clock_one_two 1 h10 h13, params4_viewClock] at hcw
          linarith
        · have huv : u = v - 1 := by omega
          subst huv
          dsimp only [sec52Trace] at hqc
          have hv_pos : 0 < v := by omega
          by_cases hv22 : v - 1 = 21
          · rw [hv22] at hqc; simp [h10, h13] at hqc
            have hveq : v = 22 := by omega
            subst hveq; norm_num at hlt; linarith
          · rw [ite_eq_right hv22] at hqc
            split_ifs at hqc with hbyz1 hlate1
            · injection hqc with hr_eq
              have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
                exact_mod_cast (show v - 1 + 1 = v by omega)
              linarith
      refine ⟨2 * (v : ℝ) + 19 / 10, ?_, by linarith, fun q _ => ⟨2 * (v : ℝ) + 2, ?_, h2v_bound⟩⟩
      · dsimp only [sec52Trace]; rw [ite_eq_right hok, ite_eq_right hlate]
      · dsimp only [sec52Trace]; rw [ite_eq_right hv21, ite_eq_right hok, ite_eq_right hlate]

/-- **Counterexample 6 (Section 5.2 synchrony-restoration failure when `Γ = 2Δ`,
`main.tex:526, 530`)**:
There exists a valid `DriftingFeverExecution params4` (`n = 4, t = 1, k = 3, Δ = 1, Γ = 2Δ = 2`)
with zero drift (`ρ = 0`), `u = 1 / 100`, `x_vc = 2`, synchronous interval length
`ℓ = 24 ≥ ((t + 1) * k + 1) * Γ / (1 - ρ) + (x_vc + 3) * Δ` (so `ℓ ≥ 3(t + 3)Γ = 24`), and
asynchronous gap bound `tMax = 48` such that:
1. `(†_{Γ, τ})` holds for all `τ ≥ 0`, yet
2. `(†_{(1 + ρ)Δ, τ})` fails for all `τ ≥ 42.01`—and in particular throughout every
   synchronous interval `[t_i, t_i + ℓ]` for `i ≥ 1`.

This proves the strict condition `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`
used in `DriftingFeverExecution.sync_restore` and `partialClockSync_forever` is sharp and cannot
be relaxed to `Γ = 2Δ` (`main.tex:526`) even when `ρ = 0`. -/
theorem counterexample_section5_2_sync_restore_gamma_eq_two_delta :
    ∃ E : DriftingFeverExecution params4,
      E.ρ = 0 ∧
      E.u = 1 / 100 ∧
      E.xVc = 2 ∧
      ((params4.t + 1 : ℝ) * (params4.k : ℝ) + 1) * params4.Γ / (1 - E.ρ) +
        (E.xVc + 3) * params4.Δ ≤ E.ℓ ∧
      E.ℓ = 24 ∧
      E.tMax = 48 ∧
      (∀ τ, 0 ≤ τ → PartialClockSync params4 E.byzantine params4.Γ
        (fun p => E.toDriftingTrace.clock p τ)) ∧
      (∀ τ, 42 + 1 / 100 ≤ τ → ¬ PartialClockSync params4 E.byzantine ((1 + E.ρ) * params4.Δ)
        (fun p => E.toDriftingTrace.clock p τ)) ∧
      (∀ i ≥ 1, ∀ τ, E.syncStart i ≤ τ → τ ≤ E.syncStart i + E.ℓ →
        ¬ PartialClockSync params4 E.byzantine ((1 + E.ρ) * params4.Δ)
          (fun p => E.toDriftingTrace.clock p τ)) := by
  refine ⟨sec52Execution, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · change ((params4.t + 1 : ℝ) * (params4.k : ℝ) + 1) * params4.Γ / (1 - (0 : ℝ)) +
        (2 + 3) * params4.Δ ≤ 24
    rw [params4_t, params4_k, params4_Γ, params4_Δ]
    norm_num
  · intro τ _
    rw [partialClockSync_iff]
    intro p hp
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params4.n)) at hp
      simpa using hp
    have hp_ub : sec52Trace.clock p τ ≤ τ + 199 / 100 := by
      by_cases hp0 : p = 0
      · subst hp0; exact sec52_clock_zero_le_bound τ
      · rw [sec52_clock_one_two p hp0 hp3]; linarith
    have hsub : ({0, 1, 2} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ sec52Execution.byzantine ∧
            sec52Execution.toDriftingTrace.clock p τ - params4.Γ ≤
              sec52Execution.toDriftingTrace.clock q τ := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ]
      have hq3 : q ≠ 3 := by rcases hq with rfl | rfl | rfl <;> decide
      have hq_corr : q ∉ sec52Execution.byzantine := by
        change q ∉ ({3} : Finset (Fin params4.n)); simpa using hq3
      have hq_lb := sec52_clock_ge_hw q hq3 τ
      exact ⟨hq_corr, by change sec52Trace.clock p τ - 2 ≤ sec52Trace.clock q τ; linarith⟩
    have hcard := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin params4.n)).card = 3 := by decide
    rw [params4_t]; omega
  · intro τ hτ hsync
    rw [partialClockSync_iff] at hsync
    have h0 := hsync 0 (by change (0 : Fin params4.n) ∉ ({3} : Finset _); decide)
    have hsub : Finset.univ.filter (fun q =>
        q ∉ sec52Execution.byzantine ∧
          sec52Execution.toDriftingTrace.clock 0 τ - (1 + sec52Execution.ρ) * params4.Δ ≤
            sec52Execution.toDriftingTrace.clock q τ) ⊆ {0} := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hq_corr, hle⟩
      have hq3 : q ≠ 3 := by
        change q ∉ ({3} : Finset (Fin params4.n)) at hq_corr
        simpa using hq_corr
      by_cases hq0 : q = 0
      · simp [hq0]
      · exfalso
        have hclk0 : sec52Execution.toDriftingTrace.clock 0 τ = τ + 199 / 100 :=
          sec52_clock_zero_ge τ hτ
        have hclkq : sec52Execution.toDriftingTrace.clock q τ = τ :=
          sec52_clock_one_two q hq0 hq3 τ
        have hρ0 : sec52Execution.ρ = 0 := rfl
        rw [hclk0, hclkq, hρ0, params4_Δ] at hle
        linarith
    have hcard := Finset.card_le_card hsub
    have h1 : ({0} : Finset (Fin params4.n)).card = 1 := by decide
    have ht : params4.t = 1 := params4_t
    omega
  · intro i hi τ hτ_ge _ hsync
    have hsync_ge : 46 ≤ sec52Execution.syncStart i := by
      change 46 ≤ (if i = 0 then 0 else 46 + 24 * ((i - 1 : ℕ) : ℝ))
      rw [ite_eq_right (by omega)]
      have : (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h42 : 42 + 1 / 100 ≤ τ := by linarith
    rw [partialClockSync_iff] at hsync
    have h0 := hsync 0 (by change (0 : Fin params4.n) ∉ ({3} : Finset _); decide)
    have hsub : Finset.univ.filter (fun q =>
        q ∉ sec52Execution.byzantine ∧
          sec52Execution.toDriftingTrace.clock 0 τ - (1 + sec52Execution.ρ) * params4.Δ ≤
            sec52Execution.toDriftingTrace.clock q τ) ⊆ {0} := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hq_corr, hle⟩
      have hq3 : q ≠ 3 := by
        change q ∉ ({3} : Finset (Fin params4.n)) at hq_corr
        simpa using hq_corr
      by_cases hq0 : q = 0
      · simp [hq0]
      · exfalso
        have hclk0 : sec52Execution.toDriftingTrace.clock 0 τ = τ + 199 / 100 :=
          sec52_clock_zero_ge τ h42
        have hclkq : sec52Execution.toDriftingTrace.clock q τ = τ :=
          sec52_clock_one_two q hq0 hq3 τ
        have hρ0 : sec52Execution.ρ = 0 := rfl
        rw [hclk0, hclkq, hρ0, params4_Δ] at hle
        linarith
    have hcard := Finset.card_le_card hsub
    have h1 : ({0} : Finset (Fin params4.n)).card = 1 := by decide
    have ht : params4.t = 1 := params4_t
    omega

end Papers.arxiv_2301_09881
