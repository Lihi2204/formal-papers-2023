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
import Mathlib.Tactic.Ring

/-!
# Fever: Section 5.1 Word-Complexity Window Counterexample (`(tp, tp']` vs. `(tp + δ, tp']`)

Compiling `sorry`-free counterexample supporting `Papers/arxiv_2301_09881/README.md`
(`## Formalization Notes`):

## Main results

* `counterexample_section5_1_tp_window`: For every `M : ℕ`, constructs a valid `f = 0`
  `FeverExecution params4` and an initial view `v` with correct `lead(v)`, `t(v) ≥ GST`, and
  correct `lead(v + k)` such that at least `M` Fever protocol words are sent strictly inside
  `(tp, tp']` (where `qcProd v = some tp` and `qcProd (v + k) = some tp'`), proving the
  `O(f* * n + n)` word bound of Section 5.1 (`main.tex` L504–505) requires starting at `tp + δ`
  (as in `FeverExecution.section5_1_consecutive_honest_leaders`) rather than `tp`.
-/

public section

namespace Papers.arxiv_2301_09881

private theorem fin4_eq_three_of_not_lt {p : Fin params4.n} (hp : ¬ p.val < 3) : p = 3 := by
  ext
  have hlt : p.val < 4 := p.isLt
  have h3v : (3 : Fin params4.n).val = 3 := by decide
  rw [h3v]
  omega

private theorem fin4_card_ge_two_exists_lt_three {Q : Finset (Fin params4.n)}
    (hQ : 2 ≤ Q.card) : ∃ q ∈ Q, q.val < 3 := by
  by_contra h
  push Not at h
  have hsub : Q ⊆ ({3} : Finset (Fin params4.n)) := fun q hq => by
    simp only [Finset.mem_singleton]
    have hge := h q hq
    exact fin4_eq_three_of_not_lt (by omega)
  have hle := Finset.card_le_card hsub
  have h1 : ({3} : Finset (Fin params4.n)).card = 1 := Finset.card_singleton 3
  omega

private noncomputable def delayTime3 (m₀ j : ℕ) : ℝ :=
  6 * (m₀ : ℝ) + 1 / 2 + (j : ℝ) / (4 * (m₀ : ℝ))

private theorem delayTime3_bounds {m₀ j : ℕ} (hm0 : 0 < m₀) (hjm : j < m₀) :
    6 * (m₀ : ℝ) + 1 / 2 ≤ delayTime3 m₀ j ∧ delayTime3 m₀ j < 6 * (m₀ : ℝ) + 3 / 4 := by
  unfold delayTime3
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj_lt : (j : ℝ) < (m₀ : ℝ) := by exact_mod_cast hjm
  have h1 : 0 ≤ (j : ℝ) / (4 * (m₀ : ℝ)) := div_nonneg hj_nonneg (by linarith)
  have h2 : (j : ℝ) / (4 * (m₀ : ℝ)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨by linarith, by linarith⟩

private noncomputable def tPost (m₀ w : ℕ) : ℝ :=
  6 * (m₀ : ℝ) + ((w - 3 * m₀ : ℕ) : ℝ) / 2

private theorem exists_delayTime3_interval {m₀ k_lim : ℕ} (hm0 : 0 < m₀) (hk : k_lim ≤ m₀)
    {τ : ℝ} (hlo : 6 * (m₀ : ℝ) + 1 / 2 ≤ τ) (hhi : τ < 6 * (m₀ : ℝ) + 1)
    (hbound : k_lim < m₀ → τ < delayTime3 m₀ k_lim) :
    ∃ i < k_lim, delayTime3 m₀ i ≤ τ ∧
      τ < if i + 1 < m₀ then delayTime3 m₀ (i + 1) else 6 * (m₀ : ℝ) + 1 := by
  have hstep : ∀ n : ℕ, n ≤ k_lim →
      (∀ i < n, ¬ (delayTime3 m₀ i ≤ τ ∧
        τ < if i + 1 < m₀ then delayTime3 m₀ (i + 1) else 6 * (m₀ : ℝ) + 1)) →
      delayTime3 m₀ n ≤ τ := by
    intro n
    induction n with
    | zero => intro _ _; unfold delayTime3; simpa using hlo
    | succ n ih =>
      intro hn hno
      have hle := ih (by omega) (fun i hi => hno i (by omega))
      have hnot := hno n (by omega)
      split_ifs at hnot with hnext
      · push Not at hnot; exact hnot hle
      · exfalso; push Not at hnot; exact absurd (hnot hle) (not_le_of_gt hhi)
  by_contra hnone; push Not at hnone
  by_cases hkm : k_lim < m₀
  · have hge := hstep k_lim (le_refl _)
      fun i hi ⟨hle, hlt⟩ => absurd (hnone i hi hle) (not_le_of_gt hlt)
    linarith [hbound hkm]
  · have hkeq : k_lim = m₀ := by omega
    rw [hkeq] at hstep hnone
    have hle := hstep (m₀ - 1) (by omega)
      fun i hi ⟨hle, hlt⟩ => absurd (hnone i (by omega) hle) (not_le_of_gt hlt)
    have hm1 := hnone (m₀ - 1) (by omega) hle
    rw [ite_eq_right (by omega : ¬ (m₀ - 1 + 1 < m₀))] at hm1; linarith

private theorem exists_tPost_interval {m₀ : ℕ} {τ : ℝ} (hτ : 6 * (m₀ : ℝ) + 3 / 2 ≤ τ) :
    ∃ w, 3 * m₀ + 2 ≤ w ∧ tPost m₀ w + 1 / 2 ≤ τ ∧ τ < tPost m₀ (w + 1) + 1 / 2 := by
  have hex : ∃ n : ℕ, τ < tPost m₀ (3 * m₀ + 2 + n + 1) + 1 / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt_affine (a := (1 / 2 : ℝ)) (b := 0) (τ := τ - 6 * (m₀ : ℝ))
      (by norm_num)
    refine ⟨n, ?_⟩
    have hn' := hn n (le_refl n)
    unfold tPost
    rw [show 3 * m₀ + 2 + n + 1 - 3 * m₀ = n + 3 by omega]
    push_cast; linarith
  classical
  refine ⟨3 * m₀ + 2 + Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
  cases hfind : Nat.find hex with
  | zero =>
    unfold tPost; rw [show 3 * m₀ + 2 + 0 - 3 * m₀ = 2 by omega]; push_cast; linarith
  | succ k =>
    have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at hmin
    simpa [Nat.add_assoc] using hmin

private theorem nat_cast_sub_eq {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
  have := Nat.cast_sub (R := ℝ) h
  exact this

private noncomputable def tpWindowTrace (m₀ : ℕ) : RawTrace params4 where
  byzantine := ∅
  gst := 6 * (m₀ : ℝ)
  δ := 1
  initClock := fun p => if p.val < 3 then 0 else -6 * (m₀ : ℝ) - 1
  viewMsgSent := fun p v =>
    if ¬ params4.IsInitial v then none
    else if v < 3 * m₀ then
      if p.val < 3 then some (2 * (v : ℝ)) else some (delayTime3 m₀ (v / 3))
    else if v = 3 * m₀ then
      if p.val < 3 then some (6 * (m₀ : ℝ)) else none
    else some (tPost m₀ v)
  viewMsgRecv := fun p v =>
    if ¬ params4.IsInitial v then none
    else if v < 3 * m₀ then
      if p.val < 3 then some (2 * (v : ℝ) + 1 / 8)
      else some (delayTime3 m₀ (v / 3) + 1 / 8)
    else if v = 3 * m₀ then
      if p.val < 3 then some (6 * (m₀ : ℝ) + 1 / 8) else none
    else some (tPost m₀ v + 1 / 8)
  vcSent := fun v =>
    if ¬ params4.IsInitial v then none
    else if v < 3 * m₀ then some (2 * (v : ℝ) + 1 / 8)
    else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 1 / 8)
    else some (tPost m₀ v + 1 / 8)
  vcRecv := fun p v =>
    if ¬ params4.IsInitial v then none
    else if v < 3 * m₀ then
      if p.val < 3 then some (2 * (v : ℝ) + 1 / 4) else some (delayTime3 m₀ (v / 3))
    else if v = 3 * m₀ then
      if p.val < 3 then some (6 * (m₀ : ℝ) + 1 / 4) else some (6 * (m₀ : ℝ) + 1)
    else some (tPost m₀ v + 1 / 4)
  qcProd := fun w =>
    if w < 3 * m₀ then some (2 * (w : ℝ) + 3 / 2)
    else some (tPost m₀ w + 3 / 8)
  qcRecv := fun p w =>
    if w < 3 * m₀ then
      if p.val < 3 then some (2 * (w : ℝ) + 2) else some (6 * (m₀ : ℝ) + 1)
    else if p.val < 3 then some (tPost m₀ w + 1 / 2)
    else some (max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2))
  nonZeno := fun τ => by
    obtain ⟨V₀, hV₀⟩ := exists_nat_gt_affine (a := (1 / 2 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨3 * m₀ + V₀ + 1, ?_, ?_, ?_⟩
    · intro p v hv r hr
      have hnlt : ¬ v < 3 * m₀ := by omega
      have hne : v ≠ 3 * m₀ := by omega
      by_cases hi : params4.IsInitial v
      · rw [ite_eq_right (not_not.mpr hi), ite_eq_right hnlt, ite_eq_right hne] at hr
        injection hr with hr
        have h1 := hV₀ (v - 3 * m₀) (by omega)
        have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
        unfold tPost at hr; linarith
      · rw [ite_eq_left hi] at hr; cases hr
    · intro p w hw r hr
      have hnlt : ¬ w < 3 * m₀ := by omega
      rw [ite_eq_right hnlt] at hr
      have h1 := hV₀ (w - 3 * m₀) (by omega)
      have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
      split_ifs at hr <;> injection hr with hr <;> unfold tPost at hr
      · linarith
      · have := le_max_right (6 * (m₀ : ℝ) + 1) (6 * (m₀ : ℝ) + ((w - 3 * m₀ : ℕ) : ℝ) / 2 + 1 / 2)
        linarith
    · intro w hw r hr
      have hnlt : ¬ w < 3 * m₀ := by omega
      rw [ite_eq_right hnlt] at hr; injection hr with hr
      have h1 := hV₀ (w - 3 * m₀) (by omega)
      have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
      unfold tPost at hr; linarith

private theorem tp_init (m₀ : ℕ) (p : Fin params4.n) :
    (tpWindowTrace m₀).initClock p = if p.val < 3 then 0 else -6 * (m₀ : ℝ) - 1 := rfl

private theorem tp_vcRecv_cases {m₀ : ℕ} {p : Fin params4.n} {u : ℕ} {r : ℝ}
    (h : (tpWindowTrace m₀).vcRecv p u = some r) :
    params4.IsInitial u ∧
      ((u < 3 * m₀ ∧ p.val < 3 ∧ r = 2 * (u : ℝ) + 1 / 4) ∨
       (u < 3 * m₀ ∧ ¬ p.val < 3 ∧ r = delayTime3 m₀ (u / 3)) ∨
       (u = 3 * m₀ ∧ p.val < 3 ∧ r = 6 * (m₀ : ℝ) + 1 / 4) ∨
       (u = 3 * m₀ ∧ ¬ p.val < 3 ∧ r = 6 * (m₀ : ℝ) + 1) ∨
       (3 * m₀ < u ∧ r = tPost m₀ u + 1 / 4)) := by
  change (if ¬ params4.IsInitial u then none
    else if u < 3 * m₀ then
      if p.val < 3 then some (2 * (u : ℝ) + 1 / 4) else some (delayTime3 m₀ (u / 3))
    else if u = 3 * m₀ then
      if p.val < 3 then some (6 * (m₀ : ℝ) + 1 / 4) else some (6 * (m₀ : ℝ) + 1)
    else some (tPost m₀ u + 1 / 4)) = some r at h
  by_cases hi : params4.IsInitial u
  · rw [ite_eq_right (not_not.mpr hi)] at h
    refine ⟨hi, ?_⟩
    by_cases hlt : u < 3 * m₀
    · rw [ite_eq_left hlt] at h
      by_cases hp : p.val < 3
      · rw [ite_eq_left hp] at h; injection h with hr; exact Or.inl ⟨hlt, hp, hr.symm⟩
      · rw [ite_eq_right hp] at h; injection h with hr; exact Or.inr (Or.inl ⟨hlt, hp, hr.symm⟩)
    · rw [ite_eq_right hlt] at h
      by_cases heq : u = 3 * m₀
      · rw [ite_eq_left heq] at h
        by_cases hp : p.val < 3
        · rw [ite_eq_left hp] at h; injection h with hr
          exact Or.inr (Or.inr (Or.inl ⟨heq, hp, hr.symm⟩))
        · rw [ite_eq_right hp] at h; injection h with hr
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heq, hp, hr.symm⟩)))
      · rw [ite_eq_right heq] at h; injection h with hr
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hr.symm⟩)))
  · rw [ite_eq_left hi] at h; cases h

private theorem tp_qcRecv_cases {m₀ : ℕ} {p : Fin params4.n} {w : ℕ} {r : ℝ}
    (h : (tpWindowTrace m₀).qcRecv p w = some r) :
    (w < 3 * m₀ ∧ p.val < 3 ∧ r = 2 * (w : ℝ) + 2) ∨
    (w < 3 * m₀ ∧ ¬ p.val < 3 ∧ r = 6 * (m₀ : ℝ) + 1) ∨
    (3 * m₀ ≤ w ∧ p.val < 3 ∧ r = tPost m₀ w + 1 / 2) ∨
    (3 * m₀ ≤ w ∧ ¬ p.val < 3 ∧ r = max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)) := by
  change (if w < 3 * m₀ then
      if p.val < 3 then some (2 * (w : ℝ) + 2) else some (6 * (m₀ : ℝ) + 1)
    else if p.val < 3 then some (tPost m₀ w + 1 / 2)
    else some (max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2))) = some r at h
  by_cases hlt : w < 3 * m₀
  · rw [ite_eq_left hlt] at h
    by_cases hp : p.val < 3
    · rw [ite_eq_left hp] at h; injection h with hr; exact Or.inl ⟨hlt, hp, hr.symm⟩
    · rw [ite_eq_right hp] at h; injection h with hr; exact Or.inr (Or.inl ⟨hlt, hp, hr.symm⟩)
  · rw [ite_eq_right hlt] at h
    by_cases hp : p.val < 3
    · rw [ite_eq_left hp] at h; injection h with hr
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hp, hr.symm⟩))
    · rw [ite_eq_right hp] at h; injection h with hr
      exact Or.inr (Or.inr (Or.inr ⟨by omega, hp, hr.symm⟩))

private theorem tpWindowTrace_fast_clock_before {m₀ : ℕ} {p : Fin params4.n} (hp : p.val < 3)
    {τ : ℝ} (hτ : τ < 6 * (m₀ : ℝ) + 1 / 2) :
    (tpWindowTrace m₀).clock p τ = τ := by
  apply le_antisymm
  · rcases (tpWindowTrace m₀).clock_attained p τ with
        h | ⟨u, r, hvc, hr, h⟩ | ⟨w, r, hqc, hr, h⟩
    · rw [tp_init, ite_eq_left hp] at h; linarith
    · rcases tp_vcRecv_cases hvc with ⟨_, ⟨_, _, rfl⟩ | ⟨_, hnp, _⟩ |
          ⟨rfl, _, rfl⟩ | ⟨_, hnp, _⟩ | ⟨hgt, rfl⟩⟩
      · rw [params4_viewClock] at h; linarith
      · exact absurd hp hnp
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · exact absurd hp hnp
      · unfold tPost at hr
        have : (1 : ℝ) ≤ ((u - 3 * m₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u - 3 * m₀ by omega)
        linarith
    · rcases tp_qcRecv_cases hqc with ⟨_, _, rfl⟩ | ⟨_, hnp, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hnp, _⟩
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · exact absurd hp hnp
      · unfold tPost at hr
        have : (0 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · exact absurd hp hnp
  · have h := (tpWindowTrace m₀).initClock_add_le_clock p τ
    rw [tp_init, ite_eq_left hp] at h; linarith

private theorem tpWindowTrace_clock_ge_common {m₀ : ℕ} (hm0 : 0 < m₀) (p : Fin params4.n) {w : ℕ}
    (hw : 3 * m₀ ≤ w) (hw_slow : ¬ p.val < 3 → 3 * m₀ + 2 ≤ w) {τ : ℝ}
    (hlo : tPost m₀ w + 1 / 2 ≤ τ) (hhi : τ < tPost m₀ (w + 1) + 1 / 2) :
    (tpWindowTrace m₀).clock p τ = 2 * ((w + 1 : ℕ) : ℝ) + (τ - (tPost m₀ w + 1 / 2)) := by
  have hw_cast := nat_cast_sub_eq hw
  have hwm0 : 3 * (m₀ : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hτ_slow : ¬ p.val < 3 → 6 * (m₀ : ℝ) + 3 / 2 ≤ τ := by
    intro hp; have := hw_slow hp; unfold tPost at hlo
    have : (2 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ w - 3 * m₀ by omega)
    linarith
  apply le_antisymm
  · unfold tPost at *; push_cast at *
    rcases (tpWindowTrace m₀).clock_attained p τ with
        h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · rw [tp_init] at h
      have hm0_r : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg _
      split_ifs at h <;> linarith
    · rcases tp_vcRecv_cases hvc with ⟨_, ⟨hlt, _, rfl⟩ | ⟨hlt, hnp, rfl⟩ |
          ⟨rfl, _, rfl⟩ | ⟨rfl, hnp, rfl⟩ | ⟨hgt, rfl⟩⟩
      · rw [params4_viewClock] at h
        have : (u : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show u ≤ w by omega)
        linarith
      · rw [params4_viewClock] at h
        have hdb := (delayTime3_bounds hm0 (show u / 3 < m₀ by omega)).1
        have : (u : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast (le_of_lt hlt)
        linarith
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · rw [params4_viewClock] at h; push_cast at h
        have := hτ_slow hnp; linarith
      · unfold tPost at hr
        have hu_le : u ≤ w + 1 := by
          by_contra hgt'; push Not at hgt'
          have : ((w + 1 - 3 * m₀ : ℕ) : ℝ) + 1 ≤ ((u - 3 * m₀ : ℕ) : ℝ) := by
            exact_mod_cast (show w + 1 - 3 * m₀ + 1 ≤ u - 3 * m₀ by omega)
          linarith
        have huc := nat_cast_sub_eq (le_of_lt hgt)
        have hum0 : 3 * (m₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast (le_of_lt hgt)
        have : (u : ℝ) ≤ (w : ℝ) + 1 := by exact_mod_cast hu_le
        unfold tPost at h; rw [params4_viewClock, huc] at h; push_cast at h; linarith
    · rcases tp_qcRecv_cases hqc with
          ⟨hlt, _, rfl⟩ | ⟨hlt, hnp, rfl⟩ | ⟨hle, _, rfl⟩ | ⟨hle, hnp, rfl⟩
      · rw [params4_viewClock] at h
        have : (u : ℝ) + 1 ≤ (w : ℝ) + 1 := by exact_mod_cast (show u + 1 ≤ w + 1 by omega)
        push_cast at h; linarith
      · rw [params4_viewClock] at h
        have : (u : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        have := hτ_slow hnp; push_cast at h; linarith
      · unfold tPost at hr
        have hu_le : u ≤ w := by
          have : ((u - 3 * m₀ : ℕ) : ℝ) < ((w + 1 - 3 * m₀ : ℕ) : ℝ) := by linarith
          have : u - 3 * m₀ < w + 1 - 3 * m₀ := by exact_mod_cast this
          omega
        have huc := nat_cast_sub_eq hle
        have hum0 : 3 * (m₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle
        unfold tPost at h; rw [params4_viewClock, huc] at h; push_cast at h
        have : (u : ℝ) + 1 ≤ (w : ℝ) + 1 := by exact_mod_cast (by omega : u + 1 ≤ w + 1)
        linarith
      · have h1 := le_trans (le_max_right (6 * (m₀ : ℝ) + 1) (tPost m₀ u + 1 / 2)) hr
        unfold tPost at h1
        have hu_le : u ≤ w := by
          have : ((u - 3 * m₀ : ℕ) : ℝ) < ((w + 1 - 3 * m₀ : ℕ) : ℝ) := by linarith
          have : u - 3 * m₀ < w + 1 - 3 * m₀ := by exact_mod_cast this
          omega
        have huc := nat_cast_sub_eq hle
        have hum0 : 3 * (m₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle
        have h2 := le_max_right (6 * (m₀ : ℝ) + 1) (tPost m₀ u + 1 / 2)
        unfold tPost at h h2
        rw [params4_viewClock, huc] at h; rw [huc] at h2
        push_cast at h h2
        have : (u : ℝ) + 1 ≤ (w : ℝ) + 1 := by exact_mod_cast (by omega : u + 1 ≤ w + 1)
        linarith
  · by_cases hp : p.val < 3
    · have hqc : (tpWindowTrace m₀).qcRecv p w = some (tPost m₀ w + 1 / 2) := by
        change (if w < 3 * m₀ then _ else if p.val < 3 then some (tPost m₀ w + 1 / 2) else _) = _
        rw [ite_eq_right (by omega : ¬ w < 3 * m₀), ite_eq_left hp]
      have h := (tpWindowTrace m₀).qc_le_clock hqc hlo
      rwa [params4_viewClock] at h
    · have hqc : (tpWindowTrace m₀).qcRecv p w =
          some (max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)) := by
        change (if w < 3 * m₀ then _ else if p.val < 3 then _ else _) = _
        rw [ite_eq_right (by omega : ¬ w < 3 * m₀), ite_eq_right hp]
      have hmax : max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2) = tPost m₀ w + 1 / 2 := by
        apply max_eq_right; unfold tPost
        have := hw_slow hp
        have : (2 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ w - 3 * m₀ by omega)
        linarith
      rw [hmax] at hqc
      have h := (tpWindowTrace m₀).qc_le_clock hqc hlo
      rwa [params4_viewClock] at h

private theorem tpWindowTrace_slow_clock_before {m₀ : ℕ} (hm0 : 0 < m₀) {j : ℕ} (hjm : j < m₀)
    {τ : ℝ} (hlo : delayTime3 m₀ j ≤ τ)
    (hhi : τ < if j + 1 < m₀ then delayTime3 m₀ (j + 1) else 6 * (m₀ : ℝ) + 1) :
    (tpWindowTrace m₀).clock 3 τ = 6 * (j : ℝ) + (τ - delayTime3 m₀ j) := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  have hjb := delayTime3_bounds hm0 hjm
  have hτ_lt1 : τ < 6 * (m₀ : ℝ) + 1 := by
    split_ifs at hhi with hnext
    · exact lt_trans hhi (by linarith [(delayTime3_bounds hm0 hnext).2])
    · exact hhi
  apply le_antisymm
  · rcases (tpWindowTrace m₀).clock_attained 3 τ with
        h | ⟨u, r, hvc, hr, h⟩ | ⟨w, r, hqc, hr, h⟩
    · rw [tp_init, ite_eq_right h3not] at h
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    · rcases tp_vcRecv_cases hvc with ⟨hi, ⟨_, hp, _⟩ | ⟨hlt, _, rfl⟩ |
          ⟨_, hp, _⟩ | ⟨_, _, rfl⟩ | ⟨hgt, rfl⟩⟩
      · exact absurd hp h3not
      · have hu_le : u / 3 ≤ j := by
          by_contra hgt; push Not at hgt
          have hnext : j + 1 < m₀ := by
            rw [params4_isInitial_iff] at hi; rcases hi with ⟨q, rfl⟩; omega
          rw [ite_eq_left hnext] at hhi
          have h1 : delayTime3 m₀ (j + 1) ≤ delayTime3 m₀ (u / 3) := by
            unfold delayTime3
            have hle : ((j + 1 : ℕ) : ℝ) ≤ ((u / 3 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : j + 1 ≤ u / 3)
            have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
            have := div_le_div_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 4 * (m₀ : ℝ))
            linarith
          linarith
        have hu_eq : u = 3 * (u / 3) := by rw [params4_isInitial_iff] at hi; omega
        rw [params4_viewClock] at h
        rcases eq_or_lt_of_le hu_le with heq | hlt_j
        · have hu_eq' : (u : ℝ) = 3 * (j : ℝ) := by exact_mod_cast (by omega : u = 3 * j)
          rw [heq] at h; linarith
        · have hub := delayTime3_bounds hm0 (show u / 3 < m₀ by omega)
          have hu_r : (u : ℝ) + 3 ≤ 3 * (j : ℝ) := by exact_mod_cast (by omega : u + 3 ≤ 3 * j)
          linarith
      · exact absurd hp h3not
      · linarith
      · rw [params4_isInitial_iff] at hi; rcases hi with ⟨q, rfl⟩
        unfold tPost at hr
        have : (3 : ℝ) ≤ ((3 * q - 3 * m₀ : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ 3 * q - 3 * m₀ by omega)
        linarith
    · rcases tp_qcRecv_cases hqc with ⟨_, hp, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hp, _⟩ | ⟨_, _, rfl⟩
      · exact absurd hp h3not
      · linarith
      · exact absurd hp h3not
      · have := le_max_left (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2); linarith
  · have h3init : params4.IsInitial (3 * j) := by
      rw [params4_isInitial_iff]; exact dvd_mul_right 3 j
    have hvc : (tpWindowTrace m₀).vcRecv 3 (3 * j) = some (delayTime3 m₀ j) := by
      change (if ¬ params4.IsInitial (3 * j) then none
        else if 3 * j < 3 * m₀ then
          if (3 : Fin params4.n).val < 3 then _ else some (delayTime3 m₀ ((3 * j) / 3))
        else _) = _
      rw [ite_eq_right (not_not.mpr h3init), ite_eq_left (by omega : 3 * j < 3 * m₀),
        ite_eq_right h3not, show (3 * j) / 3 = j by omega]
    have h := (tpWindowTrace m₀).vc_le_clock hvc hlo
    rw [params4_viewClock] at h; push_cast at h; linarith

private theorem tpWindowTrace_slow_clock_lt_half {m₀ : ℕ} (hm0 : 0 < m₀) {τ : ℝ}
    (hτ : τ < 6 * (m₀ : ℝ) + 1 / 2) : (tpWindowTrace m₀).clock 3 τ < 0 := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  rcases (tpWindowTrace m₀).clock_attained 3 τ with
      h | ⟨u, r, hvc, hr, h⟩ | ⟨w, r, hqc, hr, h⟩
  · rw [tp_init, ite_eq_right h3not] at h; linarith
  · rcases tp_vcRecv_cases hvc with ⟨_, ⟨_, hp, _⟩ | ⟨hlt, _, rfl⟩ |
        ⟨_, hp, _⟩ | ⟨_, _, rfl⟩ | ⟨hgt, rfl⟩⟩
    · exact absurd hp h3not
    · have := (delayTime3_bounds hm0 (show u / 3 < m₀ by omega)).1; linarith
    · exact absurd hp h3not
    · linarith
    · unfold tPost at hr
      have : (1 : ℝ) ≤ ((u - 3 * m₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u - 3 * m₀ by omega)
      linarith
  · rcases tp_qcRecv_cases hqc with ⟨_, hp, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hp, _⟩ | ⟨_, _, rfl⟩
    · exact absurd hp h3not
    · linarith
    · exact absurd hp h3not
    · have := le_max_left (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2); linarith

private theorem tpWindowTrace_slow_clock_at_one {m₀ : ℕ} (hm0 : 0 < m₀) {τ : ℝ}
    (hlo : 6 * (m₀ : ℝ) + 1 ≤ τ) (hhi : τ < 6 * (m₀ : ℝ) + 3 / 2) :
    (tpWindowTrace m₀).clock 3 τ = 2 * ((3 * m₀ + 2 : ℕ) : ℝ) + (τ - (6 * (m₀ : ℝ) + 1)) := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  apply le_antisymm
  · push_cast
    rcases (tpWindowTrace m₀).clock_attained 3 τ with
        h | ⟨u, r, hvc, hr, h⟩ | ⟨w, r, hqc, hr, h⟩
    · rw [tp_init, ite_eq_right h3not] at h; linarith
    · rcases tp_vcRecv_cases hvc with ⟨hi, ⟨_, hp, _⟩ | ⟨hlt, _, rfl⟩ |
          ⟨_, hp, _⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩⟩
      · exact absurd hp h3not
      · have h0 := (delayTime3_bounds hm0 (show u / 3 < m₀ by omega)).1
        have hu : (u : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast (le_of_lt hlt)
        rw [params4_viewClock] at h; linarith
      · exact absurd hp h3not
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · rw [params4_isInitial_iff] at hi; rcases hi with ⟨q, rfl⟩
        unfold tPost at hr
        have : (3 : ℝ) ≤ ((3 * q - 3 * m₀ : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ 3 * q - 3 * m₀ by omega)
        linarith
    · rcases tp_qcRecv_cases hqc with ⟨_, hp, _⟩ | ⟨hlt, _, rfl⟩ | ⟨_, hp, _⟩ | ⟨hle, _, rfl⟩
      · exact absurd hp h3not
      · have hw : ((w + 1 : ℕ) : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        rw [params4_viewClock] at h; push_cast at hw h; linarith
      · exact absurd hp h3not
      · have hw_le : w ≤ 3 * m₀ + 1 := by
          have h1 := le_trans (le_max_right (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)) hr
          unfold tPost at h1
          have hlt_n : w - 3 * m₀ < 2 := by
            exact_mod_cast (by linarith : ((w - 3 * m₀ : ℕ) : ℝ) < 2)
          omega
        have hw1 : ((w + 1 : ℕ) : ℝ) ≤ ((3 * m₀ + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show w + 1 ≤ 3 * m₀ + 2 by omega)
        have h1 := le_max_left (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)
        rw [params4_viewClock] at h; push_cast at hw1 h; linarith
  · have hqc : (tpWindowTrace m₀).qcRecv 3 (3 * m₀ + 1) = some (6 * (m₀ : ℝ) + 1) := by
      change (if 3 * m₀ + 1 < 3 * m₀ then _ else if (3 : Fin params4.n).val < 3 then _
        else some (max (6 * (m₀ : ℝ) + 1) (tPost m₀ (3 * m₀ + 1) + 1 / 2))) = _
      rw [ite_eq_right (by omega : ¬ 3 * m₀ + 1 < 3 * m₀), ite_eq_right h3not]
      unfold tPost; rw [show 3 * m₀ + 1 - 3 * m₀ = 1 by omega]
      congr 1; exact max_eq_left (by push_cast; linarith)
    have h := (tpWindowTrace m₀).qc_le_clock hqc hlo
    rw [params4_viewClock] at h
    simpa [Nat.add_assoc] using h

private theorem tpWindowTrace_view_fast_before {m₀ : ℕ} {p : Fin params4.n} (hp : p.val < 3)
    {v : ℕ} (hv : v < 3 * m₀) {τ : ℝ}
    (hlo : 2 * (v : ℝ) ≤ τ) (hhi : τ < 2 * ((v + 1 : ℕ) : ℝ)) :
    (tpWindowTrace m₀).view p τ = some v := by
  have hτ_lt : τ < 6 * (m₀ : ℝ) + 1 / 2 := by
    have hv1 : ((v + 1 : ℕ) : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hv
    linarith
  have hclk := tpWindowTrace_fast_clock_before hp hτ_lt
  have hinit_le : params4.initView v ≤ v := params4.initView_le v
  obtain ⟨w, hw, hvw⟩ : ∃ w, (tpWindowTrace m₀).view p τ = some w ∧ v ≤ w := by
    rcases eq_or_lt_of_le hinit_le with heq | hlt
    · have hv_init : params4.IsInitial v := by rw [← heq]; exact params4.isInitial_initView v
      exact (tpWindowTrace m₀).le_view_of_isInitial_clock_le hv_init
        (by rw [hclk, params4_viewClock]; exact hlo)
    · have hqc_ge : (tpWindowTrace m₀).qcRecv p (v - 1) = some (2 * (v : ℝ)) := by
        change (if v - 1 < 3 * m₀ then if p.val < 3 then some (2 * ((v - 1 : ℕ) : ℝ) + 2) else _
          else _) = _
        rw [ite_eq_left (by omega : v - 1 < 3 * m₀), ite_eq_left hp]
        congr 1
        have : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by exact_mod_cast (show v - 1 + 1 = v by omega)
        linarith
      have h1 := (tpWindowTrace m₀).le_view_of_qcRecv hqc_ge hlo
      rwa [show v - 1 + 1 = v by omega] at h1
  have hclk_w := (tpWindowTrace m₀).view_eq_some_clock_ge hw
  rw [hclk, params4_viewClock] at hclk_w
  have hw_lt : w < v + 1 := by exact_mod_cast (by linarith : (w : ℝ) < ((v + 1 : ℕ) : ℝ))
  have hweq : w = v := by omega
  rwa [hweq] at hw

private theorem tpWindowTrace_view_fast_at_v0 {m₀ : ℕ} {p : Fin params4.n} (hp : p.val < 3)
    {τ : ℝ} (hlo : 6 * (m₀ : ℝ) ≤ τ) (hhi : τ < 6 * (m₀ : ℝ) + 1 / 2) :
    (tpWindowTrace m₀).view p τ = some (3 * m₀) := by
  have hv0 : params4.IsInitial (3 * m₀) := by rw [params4_isInitial_iff]; exact dvd_mul_right 3 m₀
  have hclk := tpWindowTrace_fast_clock_before hp hhi
  obtain ⟨w, hw, hvw⟩ := (tpWindowTrace m₀).le_view_of_isInitial_clock_le hv0
    (by rw [hclk, params4_viewClock]; push_cast; linarith)
  have hw_le : w ≤ 3 * m₀ := by
    refine (tpWindowTrace m₀).view_le_of_bounds hw (fun u _ hcu => ?_) (fun u r hqc hr => ?_)
    · rw [hclk, params4_viewClock] at hcu
      have : (u : ℝ) < ((3 * m₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : u < 3 * m₀ + 1 := by exact_mod_cast this
      omega
    · rcases tp_qcRecv_cases hqc with ⟨hlt, _, rfl⟩ | ⟨_, hnp, _⟩ |
          ⟨_, _, rfl⟩ | ⟨_, hnp, _⟩
      · omega
      · exact absurd hp hnp
      · unfold tPost at hr
        have : (0 : ℝ) ≤ ((u - 3 * m₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · exact absurd hp hnp
  have hweq : w = 3 * m₀ := by omega
  rwa [hweq] at hw

private theorem tpWindowTrace_view_ge_common {m₀ : ℕ} (hm0 : 0 < m₀) (p : Fin params4.n) {w : ℕ}
    (hw : 3 * m₀ ≤ w) (hw_slow : ¬ p.val < 3 → 3 * m₀ + 2 ≤ w) {τ : ℝ}
    (hlo : tPost m₀ w + 1 / 2 ≤ τ) (hhi : τ < tPost m₀ (w + 1) + 1 / 2) :
    (tpWindowTrace m₀).view p τ = some (w + 1) := by
  obtain ⟨w', hw', hww'⟩ : ∃ w', (tpWindowTrace m₀).view p τ = some w' ∧ w + 1 ≤ w' := by
    by_cases hp : p.val < 3
    · have hqc : (tpWindowTrace m₀).qcRecv p w = some (tPost m₀ w + 1 / 2) := by
        change (if w < 3 * m₀ then _ else if p.val < 3 then some (tPost m₀ w + 1 / 2) else _) = _
        rw [ite_eq_right (by omega : ¬ w < 3 * m₀), ite_eq_left hp]
      exact (tpWindowTrace m₀).le_view_of_qcRecv hqc hlo
    · have hqc : (tpWindowTrace m₀).qcRecv p w = some (tPost m₀ w + 1 / 2) := by
        change (if w < 3 * m₀ then _ else if p.val < 3 then _ else _) = _
        rw [ite_eq_right (by omega : ¬ w < 3 * m₀), ite_eq_right hp]
        have := hw_slow hp
        congr 1; apply max_eq_right; unfold tPost
        have : (2 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ w - 3 * m₀ by omega)
        linarith
      exact (tpWindowTrace m₀).le_view_of_qcRecv hqc hlo
  have hclk := tpWindowTrace_clock_ge_common hm0 p hw hw_slow hlo hhi
  have hw'_clk := (tpWindowTrace m₀).view_eq_some_clock_ge hw'
  rw [hclk, params4_viewClock] at hw'_clk
  have hdiff : τ - (tPost m₀ w + 1 / 2) < 1 / 2 := by
    unfold tPost at hhi ⊢
    have : ((w + 1 - 3 * m₀ : ℕ) : ℝ) = ((w - 3 * m₀ : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show w + 1 - 3 * m₀ = w - 3 * m₀ + 1 by omega)
    linarith
  have hw'_lt : w' < w + 2 := by
    have : (w' : ℝ) < ((w + 2 : ℕ) : ℝ) := by push_cast at hw'_clk ⊢; linarith
    exact_mod_cast this
  have heq : w' = w + 1 := by omega
  rwa [heq] at hw'

private theorem tpWindowTrace_view_slow_before {m₀ : ℕ} (hm0 : 0 < m₀) {j : ℕ} (hjm : j < m₀)
    {τ : ℝ} (hlo : delayTime3 m₀ j ≤ τ)
    (hhi : τ < if j + 1 < m₀ then delayTime3 m₀ (j + 1) else 6 * (m₀ : ℝ) + 1) :
    (tpWindowTrace m₀).view 3 τ = some (3 * j) := by
  have h3init : params4.IsInitial (3 * j) := by rw [params4_isInitial_iff]; exact dvd_mul_right 3 j
  have hclk := tpWindowTrace_slow_clock_before hm0 hjm hlo hhi
  obtain ⟨w, hw, hvw⟩ := (tpWindowTrace m₀).le_view_of_isInitial_clock_le h3init
    (by rw [hclk, params4_viewClock]; push_cast; linarith [hlo])
  have hτ_lt1 : τ < 6 * (m₀ : ℝ) + 1 := by
    split_ifs at hhi with hnext
    · exact lt_trans hhi (by linarith [(delayTime3_bounds hm0 hnext).2])
    · exact hhi
  have hw_le : w ≤ 3 * j := by
    refine (tpWindowTrace m₀).view_le_of_bounds hw (fun u _ hcu => ?_) (fun u r hqc hr => ?_)
    · rw [hclk, params4_viewClock] at hcu
      have : τ - delayTime3 m₀ j < 1 / 2 := by
        have := (delayTime3_bounds hm0 hjm).1; linarith
      have : (u : ℝ) < ((3 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : u < 3 * j + 1 := by exact_mod_cast this
      omega
    · have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
      rcases tp_qcRecv_cases hqc with ⟨_, hp, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hp, _⟩ | ⟨_, _, rfl⟩
      · exact absurd hp h3not
      · linarith
      · exact absurd hp h3not
      · have := le_max_left (6 * (m₀ : ℝ) + 1) (tPost m₀ u + 1 / 2); linarith
  have heq : w = 3 * j := by omega
  rwa [heq] at hw

private theorem tpWindowTrace_view_slow_at_one {m₀ : ℕ} (hm0 : 0 < m₀) {τ : ℝ}
    (hlo : 6 * (m₀ : ℝ) + 1 ≤ τ) (hhi : τ < 6 * (m₀ : ℝ) + 3 / 2) :
    (tpWindowTrace m₀).view 3 τ = some (3 * m₀ + 2) := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  have hqc : (tpWindowTrace m₀).qcRecv 3 (3 * m₀ + 1) = some (6 * (m₀ : ℝ) + 1) := by
    change (if 3 * m₀ + 1 < 3 * m₀ then _ else if (3 : Fin params4.n).val < 3 then _
      else some (max (6 * (m₀ : ℝ) + 1) (tPost m₀ (3 * m₀ + 1) + 1 / 2))) = _
    rw [ite_eq_right (by omega : ¬ 3 * m₀ + 1 < 3 * m₀), ite_eq_right h3not]
    unfold tPost; rw [show 3 * m₀ + 1 - 3 * m₀ = 1 by omega]
    congr 1; exact max_eq_left (by push_cast; linarith)
  obtain ⟨w, hw, hvw⟩ := (tpWindowTrace m₀).le_view_of_qcRecv hqc hlo
  have hclk := tpWindowTrace_slow_clock_at_one hm0 hlo hhi
  have hw_clk := (tpWindowTrace m₀).view_eq_some_clock_ge hw
  rw [hclk, params4_viewClock] at hw_clk
  have hw_lt : w < 3 * m₀ + 3 := by
    have : (w : ℝ) < ((3 * m₀ + 3 : ℕ) : ℝ) := by push_cast at hw_clk ⊢; linarith
    exact_mod_cast this
  have heq : w = 3 * m₀ + 2 := by omega
  rwa [heq] at hw

private theorem tpWindowTrace_clock_lt_viewClock_of_lt_tPost {m₀ : ℕ} (hm0 : 0 < m₀)
    (p : Fin params4.n) {w : ℕ} (hw : 3 * m₀ + 1 ≤ w)
    (hw_slow : ¬ p.val < 3 → 3 * m₀ + 3 ≤ w) {τ : ℝ} (hlt : τ < tPost m₀ w) :
    (tpWindowTrace m₀).clock p τ < params4.viewClock w := by
  rcases lt_or_ge τ (6 * (m₀ : ℝ) + 1 / 2) with hhalf | hge
  · by_cases hp : p.val < 3
    · rw [tpWindowTrace_fast_clock_before hp hhalf, params4_viewClock]
      have : (3 * m₀ + 1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith
    · have hp3 : p = 3 := fin4_eq_three_of_not_lt hp; subst hp3
      have := tpWindowTrace_slow_clock_lt_half hm0 hhalf
      have := params4.viewClock_nonneg w; linarith
  · rcases lt_or_ge τ (6 * (m₀ : ℝ) + 3 / 2) with h32 | hge32
    · by_cases hp : p.val < 3
      · rcases lt_or_ge τ (6 * (m₀ : ℝ) + 1) with h1' | h1'
        · have hw2 : 3 * m₀ + 2 ≤ w := by
            by_contra hlt_w
            have hweq : w = 3 * m₀ + 1 := by omega
            subst hweq; unfold tPost at hlt
            rw [show 3 * m₀ + 1 - 3 * m₀ = 1 by omega] at hlt; linarith
          have hlo0 : tPost m₀ (3 * m₀) + 1 / 2 ≤ τ := by
            unfold tPost; rw [show 3 * m₀ - 3 * m₀ = 0 by omega]; push_cast; linarith
          have hhi0 : τ < tPost m₀ (3 * m₀ + 1) + 1 / 2 := by
            unfold tPost; rw [show 3 * m₀ + 1 - 3 * m₀ = 1 by omega]; push_cast; linarith
          rw [tpWindowTrace_clock_ge_common hm0 p (le_refl _) (fun hnp => absurd hp hnp) hlo0 hhi0,
            params4_viewClock]
          have : (3 * m₀ + 2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
          unfold tPost; rw [show 3 * m₀ - 3 * m₀ = 0 by omega]; push_cast; linarith
        · have hw3 : 3 * m₀ + 3 ≤ w := by
            by_contra hlt_w
            have hle2 : w - 3 * m₀ ≤ 2 := by omega
            unfold tPost at hlt
            have : ((w - 3 * m₀ : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hle2
            linarith
          have hlo1 : tPost m₀ (3 * m₀ + 1) + 1 / 2 ≤ τ := by
            unfold tPost; rw [show 3 * m₀ + 1 - 3 * m₀ = 1 by omega]; push_cast; linarith
          have hhi1 : τ < tPost m₀ (3 * m₀ + 1 + 1) + 1 / 2 := by
            unfold tPost; rw [show 3 * m₀ + 1 + 1 - 3 * m₀ = 2 by omega]; push_cast; linarith
          rw [tpWindowTrace_clock_ge_common hm0 p (by omega) (fun hnp => absurd hp hnp) hlo1 hhi1,
            params4_viewClock]
          have : (3 * m₀ + 3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw3
          unfold tPost; rw [show 3 * m₀ + 1 - 3 * m₀ = 1 by omega]; push_cast; linarith
      · have hp3 : p = 3 := fin4_eq_three_of_not_lt hp; subst hp3
        have hw3 : 3 * m₀ + 3 ≤ w := hw_slow hp
        rcases lt_or_ge τ (6 * (m₀ : ℝ) + 1) with h1' | h1'
        · obtain ⟨i, him, hilo, hihi⟩ := exists_delayTime3_interval hm0 (le_refl m₀) hge h1'
            (fun h => absurd h (lt_irrefl m₀))
          rw [tpWindowTrace_slow_clock_before hm0 him hilo hihi, params4_viewClock]
          have hi_lt : (i : ℝ) < (m₀ : ℝ) := by exact_mod_cast him
          have hw_r : (3 * m₀ + 3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw3
          have hdiff : τ - delayTime3 m₀ i < 1 / 2 := by
            have := (delayTime3_bounds hm0 him).1; linarith
          linarith
        · rw [tpWindowTrace_slow_clock_at_one hm0 h1' h32, params4_viewClock]
          have : (3 * m₀ + 3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw3
          push_cast; linarith
    · obtain ⟨u, hu_ge, hlo_u, hhi_u⟩ := exists_tPost_interval hge32
      have hu_lt_w : u + 1 < w := by
        unfold tPost at hlt hlo_u
        have h1 : ((u + 1 - 3 * m₀ : ℕ) : ℝ) = ((u - 3 * m₀ : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show u + 1 - 3 * m₀ = u - 3 * m₀ + 1 by omega)
        have hlt_n : u + 1 - 3 * m₀ < w - 3 * m₀ := by exact_mod_cast (by linarith :
          ((u + 1 - 3 * m₀ : ℕ) : ℝ) < ((w - 3 * m₀ : ℕ) : ℝ))
        omega
      have hdiff_u : τ - (tPost m₀ u + 1 / 2) < 1 / 2 := by
        unfold tPost at hhi_u ⊢
        have : ((u + 1 - 3 * m₀ : ℕ) : ℝ) = ((u - 3 * m₀ : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show u + 1 - 3 * m₀ = u - 3 * m₀ + 1 by omega)
        linarith
      have hu1_r : (u : ℝ) + 1 + 1 ≤ (w : ℝ) := by exact_mod_cast (by omega : u + 2 ≤ w)
      rw [tpWindowTrace_clock_ge_common hm0 p (by omega) (fun _ => hu_ge) hlo_u hhi_u,
        params4_viewClock]
      push_cast; linarith

private theorem tpWindowTrace_reachTime_init {m₀ : ℕ} (hm0 : 0 < m₀) (p : Fin params4.n)
    {v : ℕ} (hv : params4.IsInitial v) :
    (tpWindowTrace m₀).reachTime p v =
      if v < 3 * m₀ then
        if p.val < 3 then 2 * (v : ℝ) else delayTime3 m₀ (v / 3)
      else if v = 3 * m₀ then
        if p.val < 3 then 6 * (m₀ : ℝ) else 6 * (m₀ : ℝ) + 1
      else tPost m₀ v := by
  by_cases hlt : v < 3 * m₀
  · rw [ite_eq_left hlt]
    by_cases hp : p.val < 3
    · rw [ite_eq_left hp]
      apply le_antisymm
      · refine (tpWindowTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
        have hlt' : 2 * (v : ℝ) < 6 * (m₀ : ℝ) + 1 / 2 := by
          have : (v : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
          linarith
        rw [tpWindowTrace_fast_clock_before hp hlt', params4_viewClock]
      · by_contra hlt_r; push Not at hlt_r
        have h1 := (tpWindowTrace m₀).viewClock_le_clock_reachTime p v
        have hlt' : (tpWindowTrace m₀).reachTime p v < 6 * (m₀ : ℝ) + 1 / 2 := by
          have : (v : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
          linarith
        rw [tpWindowTrace_fast_clock_before hp hlt', params4_viewClock] at h1
        linarith
    · rw [ite_eq_right hp]
      have hp3 : p = 3 := fin4_eq_three_of_not_lt hp
      subst hp3
      have hjm : v / 3 < m₀ := by omega
      have hvb := delayTime3_bounds hm0 hjm
      apply le_antisymm
      · refine (tpWindowTrace m₀).reachTime_le_of_clock_ge (by linarith [hvb.1]) ?_
        have hvc : (tpWindowTrace m₀).vcRecv 3 v = some (delayTime3 m₀ (v / 3)) := by
          change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
            if (3 : Fin params4.n).val < 3 then _ else some (delayTime3 m₀ (v / 3)) else _) = _
          rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_right hp]
        have h1 := (tpWindowTrace m₀).vc_le_clock hvc (le_refl _)
        linarith
      · by_contra hlt_r; push Not at hlt_r
        have h1 := (tpWindowTrace m₀).viewClock_le_clock_reachTime 3 v
        rcases lt_or_ge ((tpWindowTrace m₀).reachTime 3 v) (6 * (m₀ : ℝ) + 1 / 2) with hhalf | hge
        · have hneg := tpWindowTrace_slow_clock_lt_half hm0 hhalf
          have h0 : 0 ≤ params4.viewClock v := params4.viewClock_nonneg v
          linarith
        · rcases eq_or_lt_of_le (show 0 ≤ v / 3 by omega) with hj0 | _
          · have hv0 : v = 0 := by rw [params4_isInitial_iff] at hv; omega
            subst hv0
            have : delayTime3 m₀ (0 / 3) = 6 * (m₀ : ℝ) + 1 / 2 := by unfold delayTime3; simp
            linarith
          · obtain ⟨i, him, hilo, hihi⟩ := exists_delayTime3_interval hm0 (le_of_lt hjm) hge
              (lt_trans hlt_r (by linarith [hvb.2])) (fun _ => hlt_r)
            rw [tpWindowTrace_slow_clock_before hm0 (by omega) hilo hihi, params4_viewClock] at h1
            have hveq : v = 3 * (v / 3) := by rw [params4_isInitial_iff] at hv; omega
            have hi_lt : (i : ℝ) + 1 ≤ ((v / 3 : ℕ) : ℝ) := by
              exact_mod_cast (show i + 1 ≤ v / 3 by omega)
            have hdiff : (tpWindowTrace m₀).reachTime 3 v - delayTime3 m₀ i < 1 / 2 := by
              have hbound : (tpWindowTrace m₀).reachTime 3 v < 6 * (m₀ : ℝ) + 1 := by
                split_ifs at hihi with hnext
                · exact lt_trans hihi (by linarith [(delayTime3_bounds hm0 hnext).2])
                · exact hihi
              have := (delayTime3_bounds hm0 (by omega : i < m₀)).1
              linarith
            have hv_r : (v : ℝ) = 3 * ((v / 3 : ℕ) : ℝ) := by exact_mod_cast hveq
            linarith
  · rw [ite_eq_right hlt]
    by_cases heq : v = 3 * m₀
    · subst heq; rw [ite_eq_left rfl]
      by_cases hp : p.val < 3
      · rw [ite_eq_left hp]
        apply le_antisymm
        · refine (tpWindowTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
          rw [tpWindowTrace_fast_clock_before hp (by linarith), params4_viewClock]
          push_cast; linarith
        · by_contra hlt_r; push Not at hlt_r
          have h1 := (tpWindowTrace m₀).viewClock_le_clock_reachTime p (3 * m₀)
          rw [tpWindowTrace_fast_clock_before hp (by linarith), params4_viewClock] at h1
          push_cast at h1; linarith
      · rw [ite_eq_right hp]
        have hp3 : p = 3 := fin4_eq_three_of_not_lt hp
        subst hp3
        apply le_antisymm
        · refine (tpWindowTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
          rw [tpWindowTrace_slow_clock_at_one hm0 (le_refl _) (by linarith), params4_viewClock]
          push_cast; linarith
        · by_contra hlt_r; push Not at hlt_r
          have h1 := (tpWindowTrace m₀).viewClock_le_clock_reachTime 3 (3 * m₀)
          rcases lt_or_ge ((tpWindowTrace m₀).reachTime 3 (3 * m₀))
              (6 * (m₀ : ℝ) + 1 / 2) with hhalf | hge
          · have hneg := tpWindowTrace_slow_clock_lt_half hm0 hhalf
            have h0 : 0 ≤ params4.viewClock (3 * m₀) := params4.viewClock_nonneg _
            linarith
          · obtain ⟨i, him, hilo, hihi⟩ := exists_delayTime3_interval hm0 (le_refl m₀) hge hlt_r
              (fun h => absurd h (lt_irrefl m₀))
            rw [tpWindowTrace_slow_clock_before hm0 him hilo hihi, params4_viewClock] at h1
            have hdiff : (tpWindowTrace m₀).reachTime 3 (3 * m₀) - delayTime3 m₀ i < 1 / 2 := by
              have := (delayTime3_bounds hm0 him).1; linarith
            have hi_le : (i : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ m₀)
            push_cast at h1; linarith
    · rw [ite_eq_right heq]
      have hv3 : 3 * m₀ + 3 ≤ v := by
        rw [params4_isInitial_iff] at hv; rcases hv with ⟨q, rfl⟩; omega
      have hpost_ge : tPost m₀ v ≥ 6 * (m₀ : ℝ) + 3 / 2 := by
        unfold tPost
        have : (3 : ℝ) ≤ ((v - 3 * m₀ : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ v - 3 * m₀ by omega)
        linarith
      apply le_antisymm
      · refine (tpWindowTrace m₀).reachTime_le_of_clock_ge (by unfold tPost; positivity) ?_
        have heq_t : tPost m₀ (v - 1) + 1 / 2 = tPost m₀ v := by
          unfold tPost
          have : ((v - 3 * m₀ : ℕ) : ℝ) = ((v - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show v - 3 * m₀ = v - 1 - 3 * m₀ + 1 by omega)
          linarith
        have heq_t' : tPost m₀ v < tPost m₀ (v - 1 + 1) + 1 / 2 := by
          rw [show v - 1 + 1 = v by omega]; linarith
        have hclk := tpWindowTrace_clock_ge_common hm0 p (by omega) (fun _ => by omega)
          (le_of_eq heq_t) heq_t'
        rw [hclk, show v - 1 + 1 = v by omega, params4_viewClock]
        linarith
      · by_contra hlt_r; push Not at hlt_r
        have h1 := (tpWindowTrace m₀).viewClock_le_clock_reachTime p v
        have h2 := tpWindowTrace_clock_lt_viewClock_of_lt_tPost hm0 p (by omega)
          (fun _ => hv3) hlt_r
        linarith

private noncomputable def tpWindowExecution (m₀ : ℕ) (hm0 : 0 < m₀) :
    FeverExecution params4 where
  toRawTrace := tpWindowTrace m₀
  hbyz := by change (∅ : Finset (Fin params4.n)).card ≤ params4.t; simp
  hgst := by change (0 : ℝ) ≤ 6 * (m₀ : ℝ); positivity
  hδ_pos := by change (0 : ℝ) < 1; norm_num
  hδ_le := by change (1 : ℝ) ≤ params4.Δ; rw [params4_Δ]
  hinit_le := fun p _ => by rw [tp_init]; split_ifs <;> linarith [show (0 : ℝ) ≤ m₀ by positivity]
  hinit_zero := ⟨0, by change (0 : Fin params4.n) ∉ (∅ : Finset _); simp,
    by rw [tp_init, ite_eq_left (by decide)]⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ (tpWindowTrace m₀).byzantine ∧
            (tpWindowTrace m₀).initClock p - params4.Γ ≤ (tpWindowTrace m₀).initClock q := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ]
      refine ⟨by change q ∉ (∅ : Finset _); simp, ?_⟩
      rw [tp_init, tp_init]
      have h03 : (0 : Fin params4.n).val < 3 := by decide
      have h13 : (1 : Fin params4.n).val < 3 := by decide
      rcases hq with rfl | rfl
      · rw [ite_eq_left h03]; split_ifs <;> linarith [show (0 : ℝ) ≤ m₀ by positivity]
      · rw [ite_eq_left h13]; split_ifs <;> linarith [show (0 : ℝ) ≤ m₀ by positivity]
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hviewMsgSent_valid := fun p v ts h => by
    change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
      if p.val < 3 then some (2 * (v : ℝ)) else some (delayTime3 m₀ (v / 3))
      else if v = 3 * m₀ then if p.val < 3 then some (6 * (m₀ : ℝ)) else none
      else some (tPost m₀ v)) = some ts at h
    by_cases hi : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hi)] at h
      by_cases hlt : v < 3 * m₀
      · rw [ite_eq_left hlt] at h
        split_ifs at h <;> injection h with hts
        · exact ⟨by rw [← hts]; positivity, hi⟩
        · have := (delayTime3_bounds hm0 (show v / 3 < m₀ by omega)).1
          exact ⟨by linarith, hi⟩
      · rw [ite_eq_right hlt] at h
        by_cases heq : v = 3 * m₀
        · rw [ite_eq_left heq] at h
          split_ifs at h with hp
          · injection h with hts; exact ⟨by rw [← hts]; positivity, hi⟩
        · rw [ite_eq_right heq] at h; injection h with hts
          unfold tPost at hts; exact ⟨by rw [← hts]; positivity, hi⟩
    · rw [ite_eq_left hi] at h; cases h
  hvcSent_valid := fun v ts h => by
    change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then some (2 * (v : ℝ) + 1 / 8)
      else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 1 / 8) else some (tPost m₀ v + 1 / 8)) =
      some ts at h
    by_cases hi : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hi)] at h
      split_ifs at h <;> injection h with hts <;> unfold tPost at * <;>
        exact ⟨by rw [← hts]; positivity, hi⟩
    · rw [ite_eq_left hi] at h; cases h
  hvcRecv_valid := fun p v r h => by
    rcases tp_vcRecv_cases h with ⟨hi, ⟨_, _, rfl⟩ | ⟨hlt, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ⟨by positivity, hi⟩
    · have := (delayTime3_bounds hm0 (show v / 3 < m₀ by omega)).1; exact ⟨by linarith, hi⟩
    · exact ⟨by positivity, hi⟩
    · exact ⟨by positivity, hi⟩
    · unfold tPost; exact ⟨by positivity, hi⟩
  hqcProd_nonneg := fun w tp h => by
    change (if w < 3 * m₀ then some (2 * (w : ℝ) + 3 / 2) else some (tPost m₀ w + 3 / 8)) =
      some tp at h
    split_ifs at h <;> injection h with htp <;> unfold tPost at * <;> rw [← htp] <;> positivity
  hqcRecv_nonneg := fun p w r h => by
    rcases tp_qcRecv_cases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · positivity
    · positivity
    · unfold tPost; positivity
    · have := le_max_left (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)
      have : (0 : ℝ) ≤ 6 * (m₀ : ℝ) + 1 := by positivity
      linarith
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
        if p.val < 3 then some (2 * (v : ℝ)) else some (delayTime3 m₀ (v / 3))
        else if v = 3 * m₀ then if p.val < 3 then some (6 * (m₀ : ℝ)) else none
        else some (tPost m₀ v)) = some ts at h
      by_cases hi : params4.IsInitial v
      · rw [ite_eq_right (not_not.mpr hi)] at h
        refine ⟨hi, ?_, ?_⟩
        · rw [tpWindowTrace_reachTime_init hm0 p hi]
          by_cases hlt : v < 3 * m₀
          · rw [ite_eq_left hlt] at h ⊢
            split_ifs at h ⊢ <;> injection h with hts <;> exact hts.symm
          · rw [ite_eq_right hlt] at h ⊢
            by_cases heq : v = 3 * m₀
            · subst heq; rw [ite_eq_left rfl] at h ⊢
              by_cases hp : p.val < 3
              · rw [ite_eq_left hp] at h ⊢; injection h with hts; exact hts.symm
              · rw [ite_eq_right hp] at h; cases h
            · rw [ite_eq_right heq] at h ⊢; injection h with hts; exact hts.symm
        · by_cases hlt : v < 3 * m₀
          · rw [ite_eq_left hlt] at h
            by_cases hp : p.val < 3
            · rw [ite_eq_left hp] at h; injection h with hts; rw [← hts]
              exact tpWindowTrace_view_fast_before hp hlt (le_refl _) (by push_cast; linarith)
            · rw [ite_eq_right hp] at h; injection h with hts; rw [← hts]
              have hp3 : p = 3 := fin4_eq_three_of_not_lt hp; subst hp3
              have hjm : v / 3 < m₀ := by omega
              have hveq : v = 3 * (v / 3) := by rw [params4_isInitial_iff] at hi; omega
              have hhi : delayTime3 m₀ (v / 3) <
                  if v / 3 + 1 < m₀ then delayTime3 m₀ (v / 3 + 1) else 6 * (m₀ : ℝ) + 1 := by
                split_ifs with hnext
                · unfold delayTime3
                  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
                  have hlt_r : ((v / 3 : ℕ) : ℝ) < ((v / 3 + 1 : ℕ) : ℝ) := by push_cast; linarith
                  have := div_lt_div_of_pos_right hlt_r (by linarith : (0 : ℝ) < 4 * (m₀ : ℝ))
                  linarith
                · have := (delayTime3_bounds hm0 hjm).2; linarith
              simpa [← hveq] using tpWindowTrace_view_slow_before hm0 hjm (le_refl _) hhi
          · rw [ite_eq_right hlt] at h
            by_cases heq : v = 3 * m₀
            · subst heq; rw [ite_eq_left rfl] at h
              by_cases hp : p.val < 3
              · rw [ite_eq_left hp] at h; injection h with hts; rw [← hts]
                exact tpWindowTrace_view_fast_at_v0 hp (le_refl _) (by linarith)
              · rw [ite_eq_right hp] at h; cases h
            · rw [ite_eq_right heq] at h; injection h with hts; rw [← hts]
              have hv3 : 3 * m₀ + 3 ≤ v := by
                rw [params4_isInitial_iff] at hi; rcases hi with ⟨q, rfl⟩; omega
              have heq_t : tPost m₀ (v - 1) + 1 / 2 = tPost m₀ v := by
                unfold tPost
                have : ((v - 3 * m₀ : ℕ) : ℝ) = ((v - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show v - 3 * m₀ = v - 1 - 3 * m₀ + 1 by omega)
                linarith
              have heq_t' : tPost m₀ v < tPost m₀ (v - 1 + 1) + 1 / 2 := by
                rw [show v - 1 + 1 = v by omega]; linarith
              simpa [show v - 1 + 1 = v by omega] using
                tpWindowTrace_view_ge_common hm0 p (by omega) (fun _ => by omega)
                  (le_of_eq heq_t) heq_t'
      · rw [ite_eq_left hi] at h; cases h
    · rintro ⟨hi, hts, hview⟩
      rw [tpWindowTrace_reachTime_init hm0 p hi] at hts
      change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
        if p.val < 3 then some (2 * (v : ℝ)) else some (delayTime3 m₀ (v / 3))
        else if v = 3 * m₀ then if p.val < 3 then some (6 * (m₀ : ℝ)) else none
        else some (tPost m₀ v)) = some ts
      rw [ite_eq_right (not_not.mpr hi)]
      by_cases hlt : v < 3 * m₀
      · rw [ite_eq_left hlt] at hts ⊢
        split_ifs at hts ⊢ <;> exact congrArg some hts.symm
      · rw [ite_eq_right hlt] at hts ⊢
        by_cases heq : v = 3 * m₀
        · subst heq; rw [ite_eq_left rfl] at hts ⊢
          by_cases hp : p.val < 3
          · rw [ite_eq_left hp] at hts ⊢; exact congrArg some hts.symm
          · rw [ite_eq_right hp] at hts
            have hp3 : p = 3 := fin4_eq_three_of_not_lt hp; subst hp3
            rw [hts] at hview
            have h32 := tpWindowTrace_view_slow_at_one hm0 (le_refl _) (by linarith)
            rw [h32] at hview; injection hview with hveq; omega
        · rw [ite_eq_right heq] at hts ⊢; exact congrArg some hts.symm
  hviewMsg_delivery := fun p v ts _ _ hsent => by
    change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
      if p.val < 3 then some (2 * (v : ℝ)) else some (delayTime3 m₀ (v / 3))
      else if v = 3 * m₀ then if p.val < 3 then some (6 * (m₀ : ℝ)) else none
      else some (tPost m₀ v)) = some ts at hsent
    by_cases hi : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hi)] at hsent
      by_cases hlt : v < 3 * m₀
      · rw [ite_eq_left hlt] at hsent
        by_cases hp : p.val < 3
        · rw [ite_eq_left hp] at hsent; injection hsent with hts
          refine ⟨2 * (v : ℝ) + 1 / 8, ?_, by linarith, ?_⟩
          · dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_left hp]
          · change 2 * (v : ℝ) + 1 / 8 ≤ max (6 * (m₀ : ℝ)) ts + 1
            have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
        · rw [ite_eq_right hp] at hsent; injection hsent with hts
          refine ⟨delayTime3 m₀ (v / 3) + 1 / 8, ?_, by linarith, ?_⟩
          · dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_right hp]
          · change delayTime3 m₀ (v / 3) + 1 / 8 ≤ max (6 * (m₀ : ℝ)) ts + 1
            have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
      · rw [ite_eq_right hlt] at hsent
        by_cases heq : v = 3 * m₀
        · subst heq; rw [ite_eq_left rfl] at hsent
          by_cases hp : p.val < 3
          · rw [ite_eq_left hp] at hsent; injection hsent with hts
            refine ⟨6 * (m₀ : ℝ) + 1 / 8, ?_, by linarith, ?_⟩
            · dsimp only [tpWindowTrace]
              rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_left rfl, ite_eq_left hp]
            · change 6 * (m₀ : ℝ) + 1 / 8 ≤ max (6 * (m₀ : ℝ)) ts + 1
              have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
          · rw [ite_eq_right hp] at hsent; cases hsent
        · rw [ite_eq_right heq] at hsent; injection hsent with hts
          refine ⟨tPost m₀ v + 1 / 8, ?_, by linarith, ?_⟩
          · dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_right heq]
          · change tPost m₀ v + 1 / 8 ≤ max (6 * (m₀ : ℝ)) ts + 1
            have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
    · rw [ite_eq_left hi] at hsent; cases hsent
  hviewMsg_auth := fun p v trv _ _ hrecv => by
    change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
      if p.val < 3 then some (2 * (v : ℝ) + 1 / 8) else some (delayTime3 m₀ (v / 3) + 1 / 8)
      else if v = 3 * m₀ then if p.val < 3 then some (6 * (m₀ : ℝ) + 1 / 8) else none
      else some (tPost m₀ v + 1 / 8)) = some trv at hrecv
    by_cases hi : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hi)] at hrecv
      by_cases hlt : v < 3 * m₀
      · rw [ite_eq_left hlt] at hrecv
        by_cases hp : p.val < 3
        · rw [ite_eq_left hp] at hrecv; injection hrecv with htrv
          refine ⟨2 * (v : ℝ), ?_, by linarith⟩
          dsimp only [tpWindowTrace]
          rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_left hp]
        · rw [ite_eq_right hp] at hrecv; injection hrecv with htrv
          refine ⟨delayTime3 m₀ (v / 3), ?_, by linarith⟩
          dsimp only [tpWindowTrace]
          rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_right hp]
      · rw [ite_eq_right hlt] at hrecv
        by_cases heq : v = 3 * m₀
        · subst heq; rw [ite_eq_left rfl] at hrecv
          by_cases hp : p.val < 3
          · rw [ite_eq_left hp] at hrecv; injection hrecv with htrv
            refine ⟨6 * (m₀ : ℝ), ?_, by linarith⟩
            dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_left rfl, ite_eq_left hp]
          · rw [ite_eq_right hp] at hrecv; cases hrecv
        · rw [ite_eq_right heq] at hrecv; injection hrecv with htrv
          refine ⟨tPost m₀ v, ?_, by linarith⟩
          dsimp only [tpWindowTrace]
          rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_right heq]
    · rw [ite_eq_left hi] at hrecv; cases hrecv
  hvc_form := fun v S τ hv _ hSc hS => by
    rw [params4_t] at hSc
    by_cases hlt : v < 3 * m₀
    · obtain ⟨q, hqS, hq3⟩ := fin4_card_ge_two_exists_lt_three hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
      dsimp only [tpWindowTrace] at hrecv
      rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_left hq3] at hrecv
      injection hrecv with htrv
      refine ⟨2 * (v : ℝ) + 1 / 8, ?_, by linarith⟩
      dsimp only [tpWindowTrace]
      rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt]
    · by_cases heq : v = 3 * m₀
      · subst heq
        obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
        dsimp only [tpWindowTrace] at hrecv
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right hlt, ite_eq_left rfl] at hrecv
        split_ifs at hrecv with hq3
        · injection hrecv with htrv
          refine ⟨6 * (m₀ : ℝ) + 1 / 8, ?_, by linarith⟩
          dsimp only [tpWindowTrace]
          rw [ite_eq_right (not_not.mpr hv), ite_eq_right hlt, ite_eq_left rfl]
      · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
        dsimp only [tpWindowTrace] at hrecv
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right hlt, ite_eq_right heq] at hrecv
        injection hrecv with htrv
        refine ⟨tPost m₀ v + 1 / 8, ?_, by linarith⟩
        dsimp only [tpWindowTrace]
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right hlt, ite_eq_right heq]
  hvc_broadcast := fun v ts _ hvc => by
    change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then some (2 * (v : ℝ) + 1 / 8)
      else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 1 / 8) else some (tPost m₀ v + 1 / 8)) =
      some ts at hvc
    by_cases hi : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hi)] at hvc
      by_cases hlt : v < 3 * m₀
      · rw [ite_eq_left hlt] at hvc; injection hvc with hts
        refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq => ?_⟩,
          fun q _ => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
          refine ⟨2 * (v : ℝ) + 1 / 8, ?_, by linarith⟩
          dsimp only [tpWindowTrace]
          rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_left hq3]
        · by_cases hq3 : q.val < 3
          · refine ⟨2 * (v : ℝ) + 1 / 4, ?_, ?_⟩
            · dsimp only [tpWindowTrace]
              rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_left hq3]
            · change 2 * (v : ℝ) + 1 / 4 ≤ max (6 * (m₀ : ℝ)) ts + 1
              have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
          · refine ⟨delayTime3 m₀ (v / 3), ?_, ?_⟩
            · dsimp only [tpWindowTrace]
              rw [ite_eq_right (not_not.mpr hi), ite_eq_left hlt, ite_eq_right hq3]
            · change delayTime3 m₀ (v / 3) ≤ max (6 * (m₀ : ℝ)) ts + 1
              have h1 := le_max_left (6 * (m₀ : ℝ)) ts
              have h2 := (delayTime3_bounds hm0 (show v / 3 < m₀ by omega)).2
              linarith
      · rw [ite_eq_right hlt] at hvc
        by_cases heq : v = 3 * m₀
        · subst heq; rw [ite_eq_left rfl] at hvc; injection hvc with hts
          refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq => ?_⟩,
            fun q _ => ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
            refine ⟨6 * (m₀ : ℝ) + 1 / 8, ?_, by linarith⟩
            dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_left rfl, ite_eq_left hq3]
          · by_cases hq3 : q.val < 3
            · refine ⟨6 * (m₀ : ℝ) + 1 / 4, ?_, ?_⟩
              · dsimp only [tpWindowTrace]
                rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_left rfl,
                  ite_eq_left hq3]
              · change 6 * (m₀ : ℝ) + 1 / 4 ≤ max (6 * (m₀ : ℝ)) ts + 1
                have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
            · refine ⟨6 * (m₀ : ℝ) + 1, ?_, ?_⟩
              · dsimp only [tpWindowTrace]
                rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_left rfl,
                  ite_eq_right hq3]
              · change 6 * (m₀ : ℝ) + 1 ≤ max (6 * (m₀ : ℝ)) ts + 1
                have := le_max_left (6 * (m₀ : ℝ)) ts; linarith
        · rw [ite_eq_right heq] at hvc; injection hvc with hts
          refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q _ =>
            ⟨tPost m₀ v + 1 / 8, ?_, by linarith⟩⟩,
            fun q _ => ⟨tPost m₀ v + 1 / 4, ?_, ?_⟩⟩
          · dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_right heq]
          · dsimp only [tpWindowTrace]
            rw [ite_eq_right (not_not.mpr hi), ite_eq_right hlt, ite_eq_right heq]
          · change tPost m₀ v + 1 / 4 ≤ max (6 * (m₀ : ℝ)) ts + 1
            have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
    · rw [ite_eq_left hi] at hvc; cases hvc
  hvc_unforgeable := fun p v r _ hvc => by
    rcases tp_vcRecv_cases hvc with ⟨hi, ⟨hlt, _, rfl⟩ | ⟨hlt, _, rfl⟩ |
        ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩⟩
    · refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
      exact ⟨2 * (v : ℝ), by positivity, by linarith,
        tpWindowTrace_view_fast_before hq3 hlt (le_refl _) (by push_cast; linarith)⟩
    · refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
      have hv_lt : 2 * (v : ℝ) < delayTime3 m₀ (v / 3) := by
        have hv1 : (v : ℝ) ≤ 3 * (m₀ : ℝ) - 3 := by
          rw [params4_isInitial_iff] at hi; rcases hi with ⟨k, rfl⟩
          have h1 : 3 * k + 3 ≤ 3 * m₀ := by omega
          have h2 : (3 * k : ℝ) + 3 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast h1
          push_cast; linarith
        have := (delayTime3_bounds hm0 (show v / 3 < m₀ by omega)).1
        linarith
      exact ⟨2 * (v : ℝ), by positivity, hv_lt,
        tpWindowTrace_view_fast_before hq3 hlt (le_refl _) (by push_cast; linarith)⟩
    · refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
      exact ⟨6 * (m₀ : ℝ), by positivity, by linarith,
        tpWindowTrace_view_fast_at_v0 hq3 (le_refl _) (by linarith)⟩
    · refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
      exact ⟨6 * (m₀ : ℝ), by positivity, by linarith,
        tpWindowTrace_view_fast_at_v0 hq3 (le_refl _) (by linarith)⟩
    · have hv3 : 3 * m₀ + 3 ≤ v := by
        rw [params4_isInitial_iff] at hi; rcases hi with ⟨k, rfl⟩; omega
      refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl <;> decide
      have heq_t : tPost m₀ (v - 1) + 1 / 2 = tPost m₀ v := by
        unfold tPost
        have : ((v - 3 * m₀ : ℕ) : ℝ) = ((v - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show v - 3 * m₀ = v - 1 - 3 * m₀ + 1 by omega)
        linarith
      have heq_t' : tPost m₀ v < tPost m₀ (v - 1 + 1) + 1 / 2 := by
        rw [show v - 1 + 1 = v by omega]; linarith
      refine ⟨tPost m₀ v, by unfold tPost; positivity, by linarith, ?_⟩
      simpa [show v - 1 + 1 = v by omega] using
        tpWindowTrace_view_ge_common hm0 q (by omega) (fun hnp => absurd hq3 hnp)
          (le_of_eq heq_t) heq_t'
  hqc_unforgeable := fun p w r _ hqc => by
    have hq3_card : params4.n - params4.t ≤ ({0, 1, 2} : Finset (Fin params4.n)).card := by
      change 4 - params4.t ≤ _; rw [params4_t]; decide
    rcases tp_qcRecv_cases hqc with ⟨hlt, _, rfl⟩ | ⟨hlt, _, rfl⟩ | ⟨hle, _, rfl⟩ | ⟨hle, _, rfl⟩
    · refine ⟨({0, 1, 2} : Finset (Fin params4.n)), hq3_card, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl | rfl <;> decide
      exact ⟨2 * (w : ℝ) + 1, by positivity, by linarith,
        tpWindowTrace_view_fast_before hq3 hlt (by linarith) (by push_cast; linarith)⟩
    · refine ⟨({0, 1, 2} : Finset (Fin params4.n)), hq3_card, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl | rfl <;> decide
      have hw_lt : 2 * (w : ℝ) + 1 < 6 * (m₀ : ℝ) + 1 := by
        have : (w : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        linarith
      exact ⟨2 * (w : ℝ) + 1, by positivity, hw_lt,
        tpWindowTrace_view_fast_before hq3 hlt (by linarith) (by push_cast; linarith)⟩
    · refine ⟨({0, 1, 2} : Finset (Fin params4.n)), hq3_card, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl | rfl <;> decide
      rcases eq_or_lt_of_le hle with rfl | hgt
      · refine ⟨6 * (m₀ : ℝ) + 1 / 4, by positivity, ?_,
          tpWindowTrace_view_fast_at_v0 hq3 (by linarith) (by linarith)⟩
        unfold tPost; rw [show 3 * m₀ - 3 * m₀ = 0 by omega]; norm_num
      · refine ⟨tPost m₀ (w - 1) + 1 / 2 + 1 / 4, by unfold tPost; positivity, ?_, ?_⟩
        · unfold tPost
          have : ((w - 3 * m₀ : ℕ) : ℝ) = ((w - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show w - 3 * m₀ = w - 1 - 3 * m₀ + 1 by omega)
          linarith
        · have heq : w = (w - 1) + 1 := by omega
          have hhi : tPost m₀ (w - 1) + 1 / 2 + 1 / 4 < tPost m₀ (w - 1 + 1) + 1 / 2 := by
            unfold tPost
            have : ((w - 1 + 1 - 3 * m₀ : ℕ) : ℝ) = ((w - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show w - 1 + 1 - 3 * m₀ = w - 1 - 3 * m₀ + 1 by omega)
            linarith
          have hv := tpWindowTrace_view_ge_common hm0 q (by omega) (fun hnp => absurd hq3 hnp)
            (by linarith) hhi
          rwa [← heq] at hv
    · refine ⟨({0, 1, 2} : Finset (Fin params4.n)), hq3_card, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hq3 : q.val < 3 := by rcases hq with rfl | rfl | rfl <;> decide
      rcases eq_or_lt_of_le hle with rfl | hgt
      · refine ⟨6 * (m₀ : ℝ) + 1 / 4, by positivity, ?_,
          tpWindowTrace_view_fast_at_v0 hq3 (by linarith) (by linarith)⟩
        have := le_max_left (6 * (m₀ : ℝ) + 1) (tPost m₀ (3 * m₀) + 1 / 2)
        linarith
      · refine ⟨tPost m₀ (w - 1) + 1 / 2 + 1 / 4, by unfold tPost; positivity, ?_, ?_⟩
        · have h1 := le_max_right (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)
          unfold tPost at h1 ⊢
          have : ((w - 3 * m₀ : ℕ) : ℝ) = ((w - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show w - 3 * m₀ = w - 1 - 3 * m₀ + 1 by omega)
          linarith
        · have heq : w = (w - 1) + 1 := by omega
          have hhi : tPost m₀ (w - 1) + 1 / 2 + 1 / 4 < tPost m₀ (w - 1 + 1) + 1 / 2 := by
            unfold tPost
            have : ((w - 1 + 1 - 3 * m₀ : ℕ) : ℝ) = ((w - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show w - 1 + 1 - 3 * m₀ = w - 1 - 3 * m₀ + 1 by omega)
            linarith
          have hv := tpWindowTrace_view_ge_common hm0 q (by omega) (fun hnp => absurd hq3 hnp)
            (by linarith) hhi
          rwa [← heq] at hv
  hqc_honest_origin := fun p w r _ _ hqc => by
    rcases tp_qcRecv_cases hqc with ⟨hlt, _, rfl⟩ | ⟨hlt, _, rfl⟩ | ⟨hle, _, rfl⟩ | ⟨hle, _, rfl⟩
    · refine ⟨2 * (w : ℝ) + 3 / 2, ?_, by linarith⟩
      change (if w < 3 * m₀ then some _ else _) = _; rw [ite_eq_left hlt]
    · refine ⟨2 * (w : ℝ) + 3 / 2, ?_, ?_⟩
      · change (if w < 3 * m₀ then some _ else _) = _; rw [ite_eq_left hlt]
      · have : (w : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        linarith
    · refine ⟨tPost m₀ w + 3 / 8, ?_, by linarith⟩
      change (if w < 3 * m₀ then _ else some _) = _; rw [ite_eq_right (by omega : ¬ w < 3 * m₀)]
    · refine ⟨tPost m₀ w + 3 / 8, ?_, ?_⟩
      · change (if w < 3 * m₀ then _ else some _) = _; rw [ite_eq_right (by omega : ¬ w < 3 * m₀)]
      · rcases eq_or_lt_of_le hle with rfl | hgt
        · unfold tPost; rw [show 3 * m₀ - 3 * m₀ = 0 by omega, max_eq_left (by norm_num)]
          linarith
        · have : (1 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ w - 3 * m₀ by omega)
          have hge1 : 6 * (m₀ : ℝ) + 1 ≤ tPost m₀ w + 1 / 2 := by unfold tPost; linarith
          rw [max_eq_right hge1]
          linarith
  hqc_prod_valid := fun w tp _ hprod => by
    have hq3_card : params4.n - params4.t ≤ ({0, 1, 2} : Finset (Fin params4.n)).card := by
      change 4 - params4.t ≤ _; rw [params4_t]; decide
    change (if w < 3 * m₀ then some (2 * (w : ℝ) + 3 / 2) else some (tPost m₀ w + 3 / 8)) =
      some tp at hprod
    by_cases hlt : w < 3 * m₀
    · rw [ite_eq_left hlt] at hprod; injection hprod with htp
      refine ⟨⟨({0, 1, 2} : Finset (Fin params4.n)), hq3_card, fun q hq _ => ?_⟩, fun q _ => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        have hq3 : q.val < 3 := by rcases hq with rfl | rfl | rfl <;> decide
        exact ⟨2 * (w : ℝ) + 1, by positivity, by linarith,
          tpWindowTrace_view_fast_before hq3 hlt (by linarith) (by push_cast; linarith)⟩
      · by_cases hq3 : q.val < 3
        · refine ⟨2 * (w : ℝ) + 2, ?_, by linarith, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_left hlt, ite_eq_left hq3]
          · change 2 * (w : ℝ) + 2 ≤ max (6 * (m₀ : ℝ)) tp + 1
            have := le_max_right (6 * (m₀ : ℝ)) tp; linarith
        · refine ⟨6 * (m₀ : ℝ) + 1, ?_, ?_, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_left hlt, ite_eq_right hq3]
          · have : (w : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hlt
            linarith
          · change 6 * (m₀ : ℝ) + 1 ≤ max (6 * (m₀ : ℝ)) tp + 1
            have := le_max_left (6 * (m₀ : ℝ)) tp; linarith
    · rw [ite_eq_right hlt] at hprod; injection hprod with htp
      have hle : 3 * m₀ ≤ w := by omega
      refine ⟨⟨({0, 1, 2} : Finset (Fin params4.n)), hq3_card, fun q hq _ => ?_⟩, fun q _ => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        have hq3 : q.val < 3 := by rcases hq with rfl | rfl | rfl <;> decide
        rcases eq_or_lt_of_le hle with rfl | hgt
        · refine ⟨6 * (m₀ : ℝ) + 1 / 4, by positivity, ?_,
            tpWindowTrace_view_fast_at_v0 hq3 (by linarith) (by linarith)⟩
          unfold tPost at htp; rw [show 3 * m₀ - 3 * m₀ = 0 by omega] at htp; linarith
        · refine ⟨tPost m₀ (w - 1) + 1 / 2 + 1 / 4, by unfold tPost; positivity, ?_, ?_⟩
          · unfold tPost at htp ⊢
            have : ((w - 3 * m₀ : ℕ) : ℝ) = ((w - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show w - 3 * m₀ = w - 1 - 3 * m₀ + 1 by omega)
            linarith
          · have heq : w = (w - 1) + 1 := by omega
            have hhi : tPost m₀ (w - 1) + 1 / 2 + 1 / 4 < tPost m₀ (w - 1 + 1) + 1 / 2 := by
              unfold tPost
              have : ((w - 1 + 1 - 3 * m₀ : ℕ) : ℝ) = ((w - 1 - 3 * m₀ : ℕ) : ℝ) + 1 := by
                exact_mod_cast (show w - 1 + 1 - 3 * m₀ = w - 1 - 3 * m₀ + 1 by omega)
              linarith
            have hv := tpWindowTrace_view_ge_common hm0 q (by omega) (fun hnp => absurd hq3 hnp)
              (by linarith) hhi
            rwa [← heq] at hv
      · by_cases hq3 : q.val < 3
        · refine ⟨tPost m₀ w + 1 / 2, ?_, by linarith, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_right hlt, ite_eq_left hq3]
          · change tPost m₀ w + 1 / 2 ≤ max (6 * (m₀ : ℝ)) tp + 1
            have := le_max_right (6 * (m₀ : ℝ)) tp; linarith
        · refine ⟨max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2), ?_, ?_, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_right hlt, ite_eq_right hq3]
          · rcases eq_or_lt_of_le hle with rfl | hgt
            · unfold tPost at htp ⊢; rw [show 3 * m₀ - 3 * m₀ = 0 by omega] at htp ⊢
              rw [max_eq_left (by norm_num)]; linarith
            · have : (1 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ w - 3 * m₀ by omega)
              rw [max_eq_right (by unfold tPost; linarith)]; linarith
          · change max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2) ≤ max (6 * (m₀ : ℝ)) tp + 1
            have h1 := le_max_left (6 * (m₀ : ℝ)) tp
            have h2 := le_max_right (6 * (m₀ : ℝ)) tp
            exact max_le (by linarith) (by linarith)
  hview_completion := fun w τ Q _ hτ_gst hQc _ hstay => by
    have hτ : 6 * (m₀ : ℝ) ≤ τ := hτ_gst
    have hQ3 : 3 ≤ Q.card := by
      change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega
    by_cases hlt : w < 3 * m₀
    · refine ⟨2 * (w : ℝ) + 3 / 2, ?_, ?_, fun q _ => ?_⟩
      · change (if w < 3 * m₀ then some _ else _) = _; rw [ite_eq_left hlt]
      · have : (w : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        rw [params4_x]; change 2 * (w : ℝ) + 3 / 2 ≤ τ + 2 * 1; linarith
      · by_cases hq3 : q.val < 3
        · refine ⟨2 * (w : ℝ) + 2, ?_, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_left hlt, ite_eq_left hq3]
          · have : (w : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hlt
            rw [params4_x]; change 2 * (w : ℝ) + 2 ≤ τ + 2 * 1; linarith
        · refine ⟨6 * (m₀ : ℝ) + 1, ?_, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_left hlt, ite_eq_right hq3]
          · rw [params4_x]; change 6 * (m₀ : ℝ) + 1 ≤ τ + 2 * 1; linarith
    · have hle : 3 * m₀ ≤ w := by omega
      have hbound : max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2) ≤
          τ + params4.x * (tpWindowTrace m₀).δ := by
        rcases eq_or_lt_of_le hle with rfl | hgt
        · unfold tPost; rw [show 3 * m₀ - 3 * m₀ = 0 by omega, max_eq_left (by norm_num)]
          rw [params4_x]; change 6 * (m₀ : ℝ) + 1 ≤ τ + 2 * 1; linarith
        · have hge1 : (1 : ℝ) ≤ ((w - 3 * m₀ : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ w - 3 * m₀ by omega)
          rw [max_eq_right (by unfold tPost; linarith)]
          by_cases hle' : tPost m₀ w + 1 / 2 ≤ τ + 2
          · rw [params4_x]; change tPost m₀ w + 1 / 2 ≤ τ + 2 * 1; linarith
          · push Not at hle'
            obtain ⟨q, hqQ, hq3⟩ := fin4_card_ge_two_exists_lt_three (Q := Q) (by omega)
            have hvq := hstay q hqQ τ (le_refl _)
              (by rw [params4_x]; change τ < τ + 2 * 1; linarith)
              (fun r hr => by
                rcases tp_qcRecv_cases hr with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hp, _⟩
                · omega
                · omega
                · linarith
                · exact absurd hq3 hp)
            have hclk := (tpWindowTrace m₀).view_eq_some_clock_ge hvq
            have hlo : tPost m₀ w ≤ τ := by
              by_contra hlt_τ; push Not at hlt_τ
              have h2 := tpWindowTrace_clock_lt_viewClock_of_lt_tPost hm0 q hgt
                (fun hnp => absurd hq3 hnp) hlt_τ
              linarith
            rw [params4_x]; change tPost m₀ w + 1 / 2 ≤ τ + 2 * 1; linarith
      refine ⟨tPost m₀ w + 3 / 8, ?_, ?_, fun q _ => ?_⟩
      · change (if w < 3 * m₀ then _ else some _) = _; rw [ite_eq_right hlt]
      · have := le_trans (le_max_right (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2)) hbound
        linarith
      · by_cases hq3 : q.val < 3
        · refine ⟨tPost m₀ w + 1 / 2, ?_, ?_⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_right hlt, ite_eq_left hq3]
          · exact le_trans (le_max_right _ _) hbound
        · refine ⟨max (6 * (m₀ : ℝ) + 1) (tPost m₀ w + 1 / 2), ?_, hbound⟩
          · dsimp only [tpWindowTrace]; rw [ite_eq_right hlt, ite_eq_right hq3]

/-- **Counterexample 5 (Section 5.1 word-complexity window `(tp, tp']` vs. `(tp + δ, tp']`,
`main.tex` L504–505)**:
For EVERY natural number `M`, there exists a valid `f = 0` `FeverExecution params4`, an initial
view `v` with correct leader `lead(v)`, `t(v) ≥ GST`, and correct next leader `lead(v + k)`
(`f* = 0`), and a view bound `V` such that at least `M` Fever protocol words are sent strictly
inside `(tp, tp']` (where `qcProd v = some tp` and `qcProd (v + k) = some tp'`). This proves
the `O(f* * n + n)` word bound of Section 5.1 requires starting the counting window at `tp + δ`
(as in `FeverExecution.section5_1_consecutive_honest_leaders`) rather than `tp`. -/
theorem counterexample_section5_1_tp_window (M : ℕ) :
    ∃ (E : FeverExecution params4) (v V : ℕ) (tp tp' : ℝ),
      params4.IsInitial v ∧
      params4.lead v ∉ E.byzantine ∧
      E.gst ≤ E.tView v ∧
      params4.lead (v + params4.k) ∉ E.byzantine ∧
      E.qcProd v = some tp ∧
      E.qcProd (v + params4.k) = some tp' ∧
      M ≤ E.toRawTrace.feverWordCount tp tp' V := by
  classical
  set m₀ := M + 1
  have hm0 : 0 < m₀ := by omega
  let E := tpWindowExecution m₀ hm0
  set v := 3 * m₀
  have hv_init : params4.IsInitial v := by rw [params4_isInitial_iff]; exact dvd_mul_right 3 m₀
  have htv_eq : E.tView v = 6 * (m₀ : ℝ) := by
    apply le_antisymm
    · have h0 := E.tView_le (p := 0) (by change (0 : Fin params4.n) ∉ (∅ : Finset _); simp) v
      have hr0 := tpWindowTrace_reachTime_init hm0 0 hv_init
      rw [ite_eq_right (by omega : ¬ v < 3 * m₀), ite_eq_left rfl, ite_eq_left (by decide)] at hr0
      exact le_trans h0 (le_of_eq hr0)
    · obtain ⟨p, _, hp⟩ := E.exists_correct_reachTime_eq_tView v
      rw [← hp]
      have hrp := tpWindowTrace_reachTime_init hm0 p hv_init
      rw [ite_eq_right (by omega : ¬ v < 3 * m₀), ite_eq_left rfl] at hrp
      change 6 * (m₀ : ℝ) ≤ (tpWindowTrace m₀).reachTime p v
      rw [hrp]; split_ifs <;> linarith
  have hprod_v : E.qcProd v = some (6 * (m₀ : ℝ) + 3 / 8) := by
    change (if v < 3 * m₀ then _ else some (tPost m₀ v + 3 / 8)) = _
    rw [ite_eq_right (by omega : ¬ v < 3 * m₀)]
    unfold tPost; rw [show v - 3 * m₀ = 0 by omega]; simp
  have hprod_vk : E.qcProd (v + params4.k) = some (6 * (m₀ : ℝ) + 15 / 8) := by
    change (if v + params4.k < 3 * m₀ then _ else some (tPost m₀ (v + params4.k) + 3 / 8)) = _
    rw [ite_eq_right (by omega : ¬ v + params4.k < 3 * m₀)]
    unfold tPost; rw [params4_k, show 3 * m₀ + 3 - 3 * m₀ = 3 by omega]
    congr 1; push_cast; ring
  refine ⟨E, v, 3 * m₀, 6 * (m₀ : ℝ) + 3 / 8, 6 * (m₀ : ℝ) + 15 / 8, hv_init,
    (by change _ ∉ (∅ : Finset _); simp), le_of_eq htv_eq.symm,
    (by change _ ∉ (∅ : Finset _); simp), hprod_v, hprod_vk, ?_⟩
  rw [E.toRawTrace.feverWordCount_eq]
  refine le_trans ?_ (Nat.le_add_right _ _)
  let S := (Finset.range M).image fun j => ((3 : Fin params4.n), 3 * (j + 1))
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range M
    · intro a b hab
      have h2 := congrArg Prod.snd hab
      dsimp only at h2
      omega
  have hsub : S ⊆ (correctSet params4 E.byzantine ×ˢ Finset.range (3 * m₀)).filter
      (fun pq => ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧
        6 * (m₀ : ℝ) + 3 / 8 < ts ∧ ts ≤ 6 * (m₀ : ℝ) + 15 / 8) := by
    intro pq hpq
    simp only [S, Finset.mem_image, Finset.mem_range] at hpq
    rcases hpq with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_correctSet_iff, Finset.mem_range]
    have h3j_lt : 3 * (j + 1) < 3 * m₀ := by omega
    have h3j_init : params4.IsInitial (3 * (j + 1)) := by
      rw [params4_isInitial_iff]; exact dvd_mul_right 3 (j + 1)
    have h3_not : ¬ ((3 : Fin params4.n).val < 3) := by decide
    have hdiv : 3 * (j + 1) / 3 = j + 1 := by omega
    have hb := delayTime3_bounds hm0 (show j + 1 < m₀ by omega)
    refine ⟨⟨by change (3 : Fin params4.n) ∉ (∅ : Finset _); simp, h3j_lt⟩,
      delayTime3 m₀ (j + 1), ?_, ?_, ?_⟩
    · dsimp only [E, tpWindowExecution, tpWindowTrace]
      rw [ite_eq_right (not_not.mpr h3j_init), ite_eq_left h3j_lt, ite_eq_right h3_not, hdiv]
    · linarith [hb.1]
    · linarith [hb.2]
  rw [← hS_card]
  exact Finset.card_le_card hsub

end Papers.arxiv_2301_09881
