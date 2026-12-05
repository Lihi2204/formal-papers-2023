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
# Fever: Word-Complexity Window Counterexample (`GST + Δ` vs. `GST + 2 * Δ`)

Compiling `sorry`-free counterexample supporting `Papers/arxiv_2301_09881/README.md`
(`## Formalization Notes`):

## Main results

* `counterexample_word_complexity_gst_plus_delta`: For every `M : ℕ`, constructs a valid `f = 0`
  `FeverExecution params4` with `HasStartedByGST` sending at least `M` Fever protocol words in
  `(GST + Δ, t*]`, proving the `O(fn + n)` bound of Lemma 5 requires starting at `GST + 2 * δ`
  (or `GST + 2 * Δ`) rather than `GST + Δ` (`main.tex` L310, L490).
-/

public section

namespace Papers.arxiv_2301_09881

private theorem fin4_card_ge_three_exists_lt_two {Q : Finset (Fin params4.n)} (hQ : 3 ≤ Q.card) :
    ∃ q ∈ Q, q.val < 2 := by
  by_contra h
  push Not at h
  have hsub : Q ⊆ ({2, 3} : Finset (Fin params4.n)) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hge := h q hq
    have hlt : q.val < 4 := q.isLt
    have h2v : (2 : Fin params4.n).val = 2 := by decide
    have h3v : (3 : Fin params4.n).val = 3 := by decide
    have hval : q.val = 2 ∨ q.val = 3 := by omega
    rcases hval with h2 | h3
    · left; ext; rw [h2v]; exact h2
    · right; ext; rw [h3v]; exact h3
  have hle := Finset.card_le_card hsub
  have h23 : ({2, 3} : Finset (Fin params4.n)).card ≤ 2 := Finset.card_le_two
  omega

/-! ### Counterexample 3: Unbounded Words in `(GST + Δ, t*]` (`main.tex` L310, L490) -/

private noncomputable def delayTime (m₀ j : ℕ) : ℝ :=
  6 * (m₀ : ℝ) + 1 + (j : ℝ) / (2 * (m₀ : ℝ))

private theorem delayTime_bounds {m₀ j : ℕ} (hm0 : 0 < m₀) (hj1 : 1 ≤ j) (hjm : j < m₀) :
    6 * (m₀ : ℝ) + 1 < delayTime m₀ j ∧ delayTime m₀ j < 6 * (m₀ : ℝ) + 3 / 2 := by
  unfold delayTime
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj_lt : (j : ℝ) < (m₀ : ℝ) := by exact_mod_cast hjm
  have h1 : 0 < (j : ℝ) / (2 * (m₀ : ℝ)) := div_pos hj_pos (by linarith)
  have h2 : (j : ℝ) / (2 * (m₀ : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨by linarith, by linarith⟩

private noncomputable def burstTrace (m₀ : ℕ) : RawTrace params4 where
  byzantine := ∅
  gst := 6 * (m₀ : ℝ)
  δ := 1
  initClock := fun p => if p.val < 2 then 0 else -6 * (m₀ : ℝ)
  viewMsgSent := fun p v =>
    if ¬ params4.IsInitial v then none
    else if v < 3 * m₀ then
      if p.val < 2 then some (2 * (v : ℝ))
      else if v = 0 then some (6 * (m₀ : ℝ))
      else some (delayTime m₀ (v / 3))
    else if v = 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ)) else some (6 * (m₀ : ℝ) + 3 / 2)
    else some (2 * (v : ℝ))
  viewMsgRecv := fun p v =>
    if ¬ params4.IsInitial v then none
    else if v < 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ) + 1 / 2)
      else if v = 0 then some (6 * (m₀ : ℝ) + 1 / 2)
      else some (delayTime m₀ (v / 3) + 1 / 4)
    else if v = 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ) + 1 / 2) else some (6 * (m₀ : ℝ) + 7 / 4)
    else some (2 * (v : ℝ) + 1 / 4)
  vcSent := fun v =>
    if ¬ params4.IsInitial v then none
    else if v ≤ 3 * m₀ then some (6 * (m₀ : ℝ) + 1 / 2)
    else some (2 * (v : ℝ) + 1 / 4)
  vcRecv := fun p v =>
    if ¬ params4.IsInitial v then none
    else if v = 0 then some (6 * (m₀ : ℝ) + 1 / 2)
    else if v < 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ) + 1) else some (delayTime m₀ (v / 3))
    else if v = 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ) + 1) else some (6 * (m₀ : ℝ) + 3 / 2)
    else some (2 * (v : ℝ) + 1 / 2)
  qcProd := fun v =>
    if v < 3 * m₀ then none
    else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
    else some (2 * (v : ℝ) + 3 / 2)
  qcRecv := fun _ v =>
    if v < 3 * m₀ then none
    else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
    else some (2 * (v : ℝ) + 2)
  nonZeno := fun τ => by
    obtain ⟨V₀, hV₀⟩ := exists_nat_gt_affine (a := (2 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨max V₀ (3 * m₀ + 1), ?_, ?_, ?_⟩
    · intro p v hv r hr
      have hne0 : v ≠ 0 := by omega
      have hnlt : ¬ v < 3 * m₀ := by omega
      have hne : v ≠ 3 * m₀ := by omega
      by_cases hi : params4.IsInitial v
      · rw [ite_eq_right (not_not.mpr hi), ite_eq_right hne0, ite_eq_right hnlt,
          ite_eq_right hne] at hr
        injection hr with hr; have := hV₀ v (by omega); linarith
      · rw [ite_eq_left hi] at hr; cases hr
    · intro p v hv r hr
      have hnlt : ¬ v < 3 * m₀ := by omega
      have hne : v ≠ 3 * m₀ := by omega
      rw [ite_eq_right hnlt, ite_eq_right hne] at hr
      injection hr with hr; have := hV₀ v (by omega); linarith
    · intro v hv r hr
      have hnlt : ¬ v < 3 * m₀ := by omega
      have hne : v ≠ 3 * m₀ := by omega
      rw [ite_eq_right hnlt, ite_eq_right hne] at hr
      injection hr with hr; have := hV₀ v (by omega); linarith

private theorem bt_init (m₀ : ℕ) (p : Fin params4.n) :
    (burstTrace m₀).initClock p = if p.val < 2 then 0 else -6 * (m₀ : ℝ) := rfl

private theorem bt_vcRecv_cases {m₀ : ℕ} {p : Fin params4.n} {u : ℕ} {r : ℝ}
    (h : (burstTrace m₀).vcRecv p u = some r) :
    params4.IsInitial u ∧
      ((u = 0 ∧ r = 6 * (m₀ : ℝ) + 1 / 2) ∨
       (u ≠ 0 ∧ u < 3 * m₀ ∧ p.val < 2 ∧ r = 6 * (m₀ : ℝ) + 1) ∨
       (u ≠ 0 ∧ u < 3 * m₀ ∧ ¬ p.val < 2 ∧ r = delayTime m₀ (u / 3)) ∨
       (u = 3 * m₀ ∧ p.val < 2 ∧ r = 6 * (m₀ : ℝ) + 1) ∨
       (u = 3 * m₀ ∧ ¬ p.val < 2 ∧ r = 6 * (m₀ : ℝ) + 3 / 2) ∨
       (3 * m₀ < u ∧ r = 2 * (u : ℝ) + 1 / 2)) := by
  change (if ¬ params4.IsInitial u then none
    else if u = 0 then some (6 * (m₀ : ℝ) + 1 / 2)
    else if u < 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ) + 1) else some (delayTime m₀ (u / 3))
    else if u = 3 * m₀ then
      if p.val < 2 then some (6 * (m₀ : ℝ) + 1) else some (6 * (m₀ : ℝ) + 3 / 2)
    else some (2 * (u : ℝ) + 1 / 2)) = some r at h
  by_cases hi : params4.IsInitial u
  · rw [ite_eq_right (not_not.mpr hi)] at h
    refine ⟨hi, ?_⟩
    by_cases hu0 : u = 0
    · rw [ite_eq_left hu0] at h; injection h with hr; exact Or.inl ⟨hu0, hr.symm⟩
    · rw [ite_eq_right hu0] at h
      by_cases hlt : u < 3 * m₀
      · rw [ite_eq_left hlt] at h
        by_cases hp : p.val < 2
        · rw [ite_eq_left hp] at h; injection h with hr
          exact Or.inr (Or.inl ⟨hu0, hlt, hp, hr.symm⟩)
        · rw [ite_eq_right hp] at h; injection h with hr
          exact Or.inr (Or.inr (Or.inl ⟨hu0, hlt, hp, hr.symm⟩))
      · rw [ite_eq_right hlt] at h
        by_cases heq : u = 3 * m₀
        · rw [ite_eq_left heq] at h
          by_cases hp : p.val < 2
          · rw [ite_eq_left hp] at h; injection h with hr
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heq, hp, hr.symm⟩)))
          · rw [ite_eq_right hp] at h; injection h with hr
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heq, hp, hr.symm⟩))))
        · rw [ite_eq_right heq] at h; injection h with hr
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hr.symm⟩))))
  · rw [ite_eq_left hi] at h; cases h

private theorem bt_qcRecv_cases {m₀ : ℕ} {p : Fin params4.n} {u : ℕ} {r : ℝ}
    (h : (burstTrace m₀).qcRecv p u = some r) :
    (u = 3 * m₀ ∧ r = 6 * (m₀ : ℝ) + 2) ∨ (3 * m₀ < u ∧ r = 2 * (u : ℝ) + 2) := by
  change (if u < 3 * m₀ then none
    else if u = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
    else some (2 * (u : ℝ) + 2)) = some r at h
  by_cases hlt : u < 3 * m₀
  · rw [ite_eq_left hlt] at h; cases h
  · rw [ite_eq_right hlt] at h
    by_cases heq : u = 3 * m₀
    · rw [ite_eq_left heq] at h; injection h with hr; exact Or.inl ⟨heq, hr.symm⟩
    · rw [ite_eq_right heq] at h; injection h with hr; exact Or.inr ⟨by omega, hr.symm⟩

private theorem burstTrace_fast_clock {m₀ : ℕ} {p : Fin params4.n} (hp : p.val < 2) (τ : ℝ) :
    (burstTrace m₀).clock p τ = τ := by
  have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  apply le_antisymm
  · rcases (burstTrace m₀).clock_attained p τ with h | ⟨u, r, hvc, _, h⟩ | ⟨u, r, hqc, _, h⟩
    · rw [bt_init, ite_eq_left hp, zero_add] at h; linarith
    · rcases (bt_vcRecv_cases hvc).2 with
          ⟨rfl, rfl⟩ | ⟨_, hlt, _, rfl⟩ | ⟨_, _, hnp, _⟩ |
          ⟨rfl, _, rfl⟩ | ⟨_, hnp, _⟩ | ⟨_, rfl⟩
      · rw [params4.viewClock_zero] at h; linarith
      · rw [params4_viewClock] at h
        have : (u : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast (show u ≤ 3 * m₀ by omega)
        linarith
      · exact absurd hp hnp
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · exact absurd hp hnp
      · rw [params4_viewClock] at h; linarith
    · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · rw [params4_viewClock] at h; push_cast at h; linarith
  · have h := (burstTrace m₀).initClock_add_le_clock p τ
    rw [bt_init, ite_eq_left hp, zero_add] at h; exact h

private theorem burstTrace_slow_clock_ge_gst2 {m₀ : ℕ} {p : Fin params4.n} (hp : ¬ p.val < 2)
    {τ : ℝ} (hτ : 6 * (m₀ : ℝ) + 2 ≤ τ) :
    (burstTrace m₀).clock p τ = τ := by
  have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  apply le_antisymm
  · rcases (burstTrace m₀).clock_attained p τ with h | ⟨u, r, hvc, _, h⟩ | ⟨u, r, hqc, _, h⟩
    · rw [bt_init, ite_eq_right hp] at h; linarith
    · rcases (bt_vcRecv_cases hvc).2 with
          ⟨rfl, rfl⟩ | ⟨_, _, hp', _⟩ | ⟨_, hlt, _, rfl⟩ |
          ⟨_, hp', _⟩ | ⟨rfl, _, rfl⟩ | ⟨_, rfl⟩
      · rw [params4.viewClock_zero] at h; linarith
      · exact absurd hp' hp
      · rw [params4_viewClock] at h
        have : (u : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast (show u ≤ 3 * m₀ by omega)
        have hpos : 0 ≤ ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
        unfold delayTime at h; linarith
      · exact absurd hp' hp
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · rw [params4_viewClock] at h; linarith
    · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · rw [params4_viewClock] at h; push_cast at h; linarith
  · have hqc : (burstTrace m₀).qcRecv p (3 * m₀) = some (6 * (m₀ : ℝ) + 2) := by
      change (if 3 * m₀ < 3 * m₀ then none else if 3 * m₀ = 3 * m₀ then some _ else _) = _
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    have h := (burstTrace m₀).qc_le_clock hqc hτ
    rw [params4_viewClock] at h; push_cast at h; linarith

private theorem burstTrace_slow_clock_at_delay {m₀ : ℕ} (hm0 : 0 < m₀) {p : Fin params4.n}
    (hp : ¬ p.val < 2) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m₀) :
    (burstTrace m₀).clock p (delayTime m₀ j) = params4.viewClock (3 * j) := by
  have hb := delayTime_bounds hm0 hj1 hjm
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  apply le_antisymm
  · rcases (burstTrace m₀).clock_attained p (delayTime m₀ j) with
        h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · rw [bt_init, ite_eq_right hp] at h; rw [params4_viewClock]; push_cast; linarith
    · obtain ⟨hu_init, hcases⟩ := bt_vcRecv_cases hvc
      rcases hcases with
          ⟨rfl, rfl⟩ | ⟨_, _, hp', _⟩ | ⟨_, hlt, _, rfl⟩ |
          ⟨_, hp', _⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩
      · rw [params4.viewClock_zero] at h; rw [params4_viewClock]; push_cast; linarith
      · exact absurd hp' hp
      · have hu_eq : u = 3 * (u / 3) := by
          rw [params4_isInitial_iff] at hu_init; rcases hu_init with ⟨a, rfl⟩; omega
        have hdiv_le : u / 3 ≤ j := by
          unfold delayTime at hr
          have hdiv : ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) ≤ (j : ℝ) / (2 * (m₀ : ℝ)) := by linarith
          have hle_r : ((u / 3 : ℕ) : ℝ) ≤ (j : ℝ) :=
            le_of_mul_le_mul_right (by rwa [div_eq_mul_inv, div_eq_mul_inv] at hdiv)
              (inv_pos.mpr (by linarith))
          exact_mod_cast hle_r
        rw [params4_viewClock] at h; rw [params4_viewClock]
        have hu_le_3j : u ≤ 3 * j := by omega
        rcases eq_or_lt_of_le hu_le_3j with rfl | hlt_u
        · have hdiv_eq : 3 * j / 3 = j := by omega
          rw [hdiv_eq] at h; linarith
        · have hdiff : (u : ℝ) + 1 ≤ ((3 * j : ℕ) : ℝ) := by
            exact_mod_cast (show u + 1 ≤ 3 * j by omega)
          have hpos_div : 0 ≤ ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
          have hj_lt : (j : ℝ) / (2 * (m₀ : ℝ)) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
            have : (j : ℝ) < (m₀ : ℝ) := by exact_mod_cast hjm
            linarith
          unfold delayTime at h ⊢; push_cast at hdiff ⊢; linarith
      · exact absurd hp' hp
      · linarith
      · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
        linarith
    · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
      · linarith
      · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
        linarith
  · have h3j_init : params4.IsInitial (3 * j) := by
      rw [params4_isInitial_iff]; exact dvd_mul_right 3 j
    have hvc : (burstTrace m₀).vcRecv p (3 * j) = some (delayTime m₀ j) := by
      change (if ¬ params4.IsInitial (3 * j) then none
        else if 3 * j = 0 then _ else if 3 * j < 3 * m₀ then
          if p.val < 2 then _ else some (delayTime m₀ (3 * j / 3)) else _) = _
      rw [ite_eq_right (not_not.mpr h3j_init), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right hp, show 3 * j / 3 = j by omega]
    have h := (burstTrace m₀).vc_le_clock hvc (le_refl _)
    linarith

private theorem burstTrace_slow_clock_lt_delay {m₀ : ℕ} (hm0 : 0 < m₀) {p : Fin params4.n}
    (hp : ¬ p.val < 2) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m₀) {τ : ℝ}
    (hlt : τ < delayTime m₀ j) :
    (burstTrace m₀).clock p τ < params4.viewClock (3 * j) := by
  have hb := delayTime_bounds hm0 hj1 hjm
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  rcases (burstTrace m₀).clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [bt_init, ite_eq_right hp] at h; rw [params4_viewClock]; push_cast; linarith
  · obtain ⟨hu_init, hcases⟩ := bt_vcRecv_cases hvc
    rcases hcases with
        ⟨rfl, rfl⟩ | ⟨_, _, hp', _⟩ | ⟨_, hult, _, rfl⟩ |
        ⟨_, hp', _⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩
    · rw [params4.viewClock_zero] at h; rw [params4_viewClock]; push_cast; linarith
    · exact absurd hp' hp
    · have hu_eq : u = 3 * (u / 3) := by
        rw [params4_isInitial_iff] at hu_init; rcases hu_init with ⟨a, rfl⟩; omega
      have hdiv_lt : u / 3 < j := by
        have hr_lt : delayTime m₀ (u / 3) < delayTime m₀ j := by linarith
        unfold delayTime at hr_lt
        have hdiv : ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) < (j : ℝ) / (2 * (m₀ : ℝ)) := by linarith
        have hlt_r : ((u / 3 : ℕ) : ℝ) < (j : ℝ) :=
          lt_of_mul_lt_mul_right (by rwa [div_eq_mul_inv, div_eq_mul_inv] at hdiv)
            (inv_nonneg.mpr (by linarith))
        exact_mod_cast hlt_r
      rw [params4_viewClock] at h; rw [params4_viewClock]
      have hu_le : (u : ℝ) + 3 ≤ ((3 * j : ℕ) : ℝ) := by
        exact_mod_cast (show u + 3 ≤ 3 * j by omega)
      have hpos_div : 0 ≤ ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
      unfold delayTime at h
      have hlt_r : τ < 6 * (m₀ : ℝ) + 3 / 2 := lt_trans hlt hb.2
      push_cast at hu_le ⊢; linarith
    · exact absurd hp' hp
    · linarith
    · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
      linarith
  · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
    · linarith
    · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
      linarith

private theorem burstTrace_slow_clock_at_3m0 {m₀ : ℕ} (hm0 : 0 < m₀) {p : Fin params4.n}
    (hp : ¬ p.val < 2) {τ : ℝ} (hlo : 6 * (m₀ : ℝ) + 3 / 2 ≤ τ) (hhi : τ < 6 * (m₀ : ℝ) + 2) :
    (burstTrace m₀).clock p τ = 6 * (m₀ : ℝ) + (τ - (6 * (m₀ : ℝ) + 3 / 2)) := by
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0
  apply le_antisymm
  · rcases (burstTrace m₀).clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · rw [bt_init, ite_eq_right hp] at h; linarith
    · rcases (bt_vcRecv_cases hvc).2 with
          ⟨rfl, rfl⟩ | ⟨_, _, hp', _⟩ | ⟨_, hlt, _, rfl⟩ |
          ⟨_, hp', _⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩
      · rw [params4.viewClock_zero] at h; linarith
      · exact absurd hp' hp
      · rw [params4_viewClock] at h
        have hu_le : (u : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by
          exact_mod_cast (show u + 1 ≤ 3 * m₀ by omega)
        have hpos_div : 0 ≤ ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
        unfold delayTime at h; linarith
      · exact absurd hp' hp
      · rw [params4_viewClock] at h; push_cast at h; linarith
      · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
        linarith
    · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
      · linarith
      · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
        linarith
  · have h3m_init : params4.IsInitial (3 * m₀) := by
      rw [params4_isInitial_iff]; exact dvd_mul_right 3 m₀
    have hvc : (burstTrace m₀).vcRecv p (3 * m₀) = some (6 * (m₀ : ℝ) + 3 / 2) := by
      change (if ¬ params4.IsInitial (3 * m₀) then none
        else if 3 * m₀ = 0 then _ else if 3 * m₀ < 3 * m₀ then _
        else if 3 * m₀ = 3 * m₀ then if p.val < 2 then _ else some _ else _) = _
      rw [ite_eq_right (not_not.mpr h3m_init), ite_eq_right (by omega),
        ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right hp]
    have h := (burstTrace m₀).vc_le_clock hvc hlo
    rw [params4_viewClock] at h; push_cast at h; linarith

private theorem burstTrace_slow_clock_lt_3m0 {m₀ : ℕ} (hm0 : 0 < m₀) {p : Fin params4.n}
    (hp : ¬ p.val < 2) {τ : ℝ} (hlt : τ < 6 * (m₀ : ℝ) + 3 / 2) :
    (burstTrace m₀).clock p τ < params4.viewClock (3 * m₀) := by
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0
  rcases (burstTrace m₀).clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [bt_init, ite_eq_right hp] at h; rw [params4_viewClock]; push_cast; linarith
  · rcases (bt_vcRecv_cases hvc).2 with
        ⟨rfl, rfl⟩ | ⟨_, _, hp', _⟩ | ⟨_, hult, _, rfl⟩ |
        ⟨_, hp', _⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩
    · rw [params4.viewClock_zero] at h; rw [params4_viewClock]; push_cast; linarith
    · exact absurd hp' hp
    · rw [params4_viewClock] at h; rw [params4_viewClock]
      have hu_le : (u : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by
        exact_mod_cast (show u + 1 ≤ 3 * m₀ by omega)
      have hpos_div : 0 ≤ ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
      unfold delayTime at h; push_cast; linarith
    · exact absurd hp' hp
    · linarith
    · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
      linarith
  · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
    · linarith
    · have : (3 * m₀ + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ u by omega)
      linarith

private theorem burstTrace_slow_clock_at_gst {m₀ : ℕ} (hm0 : 0 < m₀) {p : Fin params4.n}
    (hp : ¬ p.val < 2) {τ : ℝ} (hτ : τ ≤ 6 * (m₀ : ℝ)) :
    (burstTrace m₀).clock p τ = τ - 6 * (m₀ : ℝ) := by
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  apply le_antisymm
  · rcases (burstTrace m₀).clock_attained p τ with h | ⟨u, r, hvc, hr, _⟩ | ⟨u, r, hqc, hr, _⟩
    · rw [bt_init, ite_eq_right hp] at h; linarith
    · rcases (bt_vcRecv_cases hvc).2 with
          ⟨rfl, rfl⟩ | ⟨_, _, hp', _⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, hp', _⟩ | ⟨rfl, _, rfl⟩ | ⟨hgt, rfl⟩
      · linarith
      · exact absurd hp' hp
      · have hpos_div : 0 ≤ ((u / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
        unfold delayTime at hr; linarith
      · exact absurd hp' hp
      · linarith
      · have : 3 * (m₀ : ℝ) < (u : ℝ) := by exact_mod_cast hgt
        linarith
    · rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
      · linarith
      · have : 3 * (m₀ : ℝ) < (u : ℝ) := by exact_mod_cast hgt
        linarith
  · have h := (burstTrace m₀).initClock_add_le_clock p τ
    rw [bt_init, ite_eq_right hp] at h; linarith

private theorem burstTrace_reachTime_init {m₀ : ℕ} (hm0 : 0 < m₀) (p : Fin params4.n) {v : ℕ}
    (hv : params4.IsInitial v) :
    (burstTrace m₀).reachTime p v =
      if v < 3 * m₀ then
        if p.val < 2 then 2 * (v : ℝ)
        else if v = 0 then 6 * (m₀ : ℝ) else delayTime m₀ (v / 3)
      else if v = 3 * m₀ then
        if p.val < 2 then 6 * (m₀ : ℝ) else 6 * (m₀ : ℝ) + 3 / 2
      else 2 * (v : ℝ) := by
  by_cases hp : p.val < 2
  · have hr : (burstTrace m₀).reachTime p v = 2 * (v : ℝ) := by
      apply le_antisymm
      · refine (burstTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
        rw [burstTrace_fast_clock hp, params4_viewClock]
      · have h := (burstTrace m₀).viewClock_le_clock_reachTime p v
        rw [burstTrace_fast_clock hp, params4_viewClock] at h; exact h
    rw [hr]
    by_cases h1 : v < 3 * m₀
    · rw [ite_eq_left h1, ite_eq_left hp]
    · rw [ite_eq_right h1]
      by_cases h2 : v = 3 * m₀
      · subst h2; rw [ite_eq_left rfl, ite_eq_left hp]; push_cast; ring
      · rw [ite_eq_right h2]
  · by_cases hlt : v < 3 * m₀
    · rw [ite_eq_left hlt, ite_eq_right hp]
      by_cases hv0 : v = 0
      · subst hv0; rw [ite_eq_left rfl]
        apply le_antisymm
        · refine (burstTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
          rw [burstTrace_slow_clock_at_gst hm0 hp (le_refl _), params4.viewClock_zero]; linarith
        · by_contra h; push Not at h
          have h1 := (burstTrace m₀).viewClock_le_clock_reachTime p 0
          rw [burstTrace_slow_clock_at_gst hm0 hp (le_of_lt h), params4.viewClock_zero] at h1
          linarith
      · rw [ite_eq_right hv0]
        have hv_eq : v = 3 * (v / 3) := by
          rw [params4_isInitial_iff] at hv; rcases hv with ⟨a, rfl⟩; omega
        have hj1 : 1 ≤ v / 3 := by omega
        have hjm : v / 3 < m₀ := by omega
        have hb := delayTime_bounds hm0 hj1 hjm
        apply le_antisymm
        · refine (burstTrace m₀).reachTime_le_of_clock_ge (by unfold delayTime; positivity) ?_
          have hclk := burstTrace_slow_clock_at_delay hm0 hp hj1 hjm
          rw [← hv_eq] at hclk
          rw [hclk]
        · by_contra h; push Not at h
          have h1 := (burstTrace m₀).viewClock_le_clock_reachTime p v
          have hvc : params4.viewClock v = params4.viewClock (3 * (v / 3)) := by rw [← hv_eq]
          rw [hvc] at h1
          have h2 := burstTrace_slow_clock_lt_delay hm0 hp hj1 hjm h
          linarith
    · rw [ite_eq_right hlt]
      by_cases hueq : v = 3 * m₀
      · subst hueq; rw [ite_eq_left rfl, ite_eq_right hp]
        apply le_antisymm
        · refine (burstTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
          rw [burstTrace_slow_clock_at_3m0 hm0 hp (le_refl _) (by linarith), params4_viewClock]
          push_cast; linarith
        · by_contra h; push Not at h
          have h1 := (burstTrace m₀).viewClock_le_clock_reachTime p (3 * m₀)
          have h2 := burstTrace_slow_clock_lt_3m0 hm0 hp h
          linarith
      · rw [ite_eq_right hueq]
        have hv_ge : 3 * m₀ + 1 ≤ v := by omega
        have h2v : 6 * (m₀ : ℝ) + 2 ≤ 2 * (v : ℝ) := by
          have : (3 * m₀ + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge
          linarith
        apply le_antisymm
        · refine (burstTrace m₀).reachTime_le_of_clock_ge (by positivity) ?_
          rw [burstTrace_slow_clock_ge_gst2 hp h2v, params4_viewClock]
        · by_contra h; push Not at h
          have h1 := (burstTrace m₀).viewClock_le_clock_reachTime p v
          by_cases hge : 6 * (m₀ : ℝ) + 2 ≤ (burstTrace m₀).reachTime p v
          · rw [burstTrace_slow_clock_ge_gst2 hp hge, params4_viewClock] at h1; linarith
          · push Not at hge
            by_cases h32 : 6 * (m₀ : ℝ) + 3 / 2 ≤ (burstTrace m₀).reachTime p v
            · rw [burstTrace_slow_clock_at_3m0 hm0 hp h32 hge, params4_viewClock] at h1; linarith
            · push Not at h32
              have h2 := burstTrace_slow_clock_lt_3m0 hm0 hp h32
              have h3 : params4.viewClock (3 * m₀) ≤ params4.viewClock v :=
                params4.viewClock_le_iff.mpr (by omega)
              linarith

private theorem burstTrace_view_of_clock_eq {m₀ : ℕ} {p : Fin params4.n} {v : ℕ} {τ : ℝ}
    (hv : params4.IsInitial v) (hclk : (burstTrace m₀).clock p τ = params4.viewClock v) :
    (burstTrace m₀).view p τ = some v := by
  obtain ⟨w, hw, hvw⟩ := (burstTrace m₀).le_view_of_isInitial_clock_le hv (le_of_eq hclk.symm)
  have hge := (burstTrace m₀).view_eq_some_clock_ge hw
  rw [hclk, params4_viewClock, params4_viewClock] at hge
  have hw_le : w ≤ v := by exact_mod_cast (show (w : ℝ) ≤ (v : ℝ) by linarith)
  have hweq : w = v := le_antisymm hw_le hvw
  rwa [hweq] at hw

private theorem burstTrace_view_post_gst {m₀ : ℕ} (hm0 : 0 < m₀) (p : Fin params4.n) {v : ℕ}
    (hv : 3 * m₀ ≤ v) {τ : ℝ}
    (hlo : (if v = 3 * m₀ then 6 * (m₀ : ℝ) + 3 / 2 else 2 * (v : ℝ)) ≤ τ)
    (hhi : τ < 2 * (v : ℝ) + 2) :
    (burstTrace m₀).view p τ = some v := by
  by_cases hv3m : v = 3 * m₀
  · subst hv3m
    rw [ite_eq_left rfl] at hlo
    have hinit : params4.IsInitial (3 * m₀) := by
      rw [params4_isInitial_iff]; exact dvd_mul_right 3 m₀
    have hclk_range : 6 * (m₀ : ℝ) ≤ (burstTrace m₀).clock p τ ∧
        (burstTrace m₀).clock p τ < 6 * (m₀ : ℝ) + 2 := by
      by_cases hp : p.val < 2
      · rw [burstTrace_fast_clock hp]; push_cast at hhi; constructor <;> linarith
      · rw [burstTrace_slow_clock_at_3m0 hm0 hp hlo (by push_cast at hhi; linarith)]
        push_cast at hhi; constructor <;> linarith
    obtain ⟨w, hw, hvw⟩ := (burstTrace m₀).le_view_of_isInitial_clock_le hinit
      (by rw [params4_viewClock]; push_cast; linarith)
    have hge := (burstTrace m₀).view_eq_some_clock_ge hw
    rw [params4_viewClock] at hge
    have hw_lt : w < 3 * m₀ + 1 := by
      have : (w : ℝ) < ((3 * m₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hweq : w = 3 * m₀ := by omega
    rwa [hweq] at hw
  · rw [ite_eq_right hv3m] at hlo
    have h2v_ge : 6 * (m₀ : ℝ) + 2 ≤ τ := by
      have : (3 * m₀ + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ v by omega)
      linarith
    have hclk : (burstTrace m₀).clock p τ = τ := by
      by_cases hp : p.val < 2
      · exact burstTrace_fast_clock hp τ
      · exact burstTrace_slow_clock_ge_gst2 hp h2v_ge
    have hqc : (burstTrace m₀).qcRecv p (v - 1) = some (2 * (v : ℝ)) := by
      have hnlt : ¬ v - 1 < 3 * m₀ := by omega
      change (if v - 1 < 3 * m₀ then none else if v - 1 = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
        else some (2 * ((v - 1 : ℕ) : ℝ) + 2)) = _
      rw [ite_eq_right hnlt]
      by_cases heq : v - 1 = 3 * m₀
      · rw [ite_eq_left heq]
        have hv_eq : v = 3 * m₀ + 1 := by omega
        subst hv_eq; push_cast; congr 1; ring
      · rw [ite_eq_right heq]
        have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
          exact_mod_cast (show v - 1 + 1 = v by omega)
        congr 1; linarith
    obtain ⟨w, hw, hvw⟩ := (burstTrace m₀).le_view_of_qcRecv (τ := τ) hqc hlo
    have hge := (burstTrace m₀).view_eq_some_clock_ge hw
    rw [hclk, params4_viewClock] at hge
    have hw_lt : w < v + 1 := by
      have : (w : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hweq : w = v := by omega
    rwa [hweq] at hw

private noncomputable def burstExecution (m₀ : ℕ) (hm0 : 0 < m₀) : FeverExecution params4 where
  toRawTrace := burstTrace m₀
  hbyz := by change (∅ : Finset (Fin params4.n)).card ≤ params4.t; simp
  hgst := by change (0 : ℝ) ≤ 6 * (m₀ : ℝ); positivity
  hδ_pos := by change (0 : ℝ) < 1; norm_num
  hδ_le := by change (1 : ℝ) ≤ params4.Δ; rw [params4_Δ]
  hinit_le := fun p _ => by
    rw [bt_init]
    split_ifs
    · norm_num
    · have : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀; linarith
  hinit_zero := ⟨0, by change (0 : Fin params4.n) ∉ (∅ : Finset _); simp,
    by rw [bt_init, ite_eq_left (by decide)]⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ (burstTrace m₀).byzantine ∧
            (burstTrace m₀).initClock p - params4.Γ ≤ (burstTrace m₀).initClock q := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ]
      have hm_nn : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
      refine ⟨by change q ∉ (∅ : Finset _); simp, ?_⟩
      have h0lt : (0 : Fin params4.n).val < 2 := by decide
      have h1lt : (1 : Fin params4.n).val < 2 := by decide
      rw [bt_init, bt_init]
      rcases hq with rfl | rfl
      · rw [ite_eq_left h0lt]; split_ifs <;> linarith
      · rw [ite_eq_left h1lt]; split_ifs <;> linarith
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hviewMsgSent_valid := fun p v ts h => by
    change (if ¬ params4.IsInitial v then none
      else if v < 3 * m₀ then
        if p.val < 2 then some (2 * (v : ℝ))
        else if v = 0 then some (6 * (m₀ : ℝ)) else some (delayTime m₀ (v / 3))
      else if v = 3 * m₀ then
        if p.val < 2 then some (6 * (m₀ : ℝ)) else some (6 * (m₀ : ℝ) + 3 / 2)
      else some (2 * (v : ℝ))) = some ts at h
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hv)] at h
      refine ⟨?_, hv⟩
      split_ifs at h <;> (injection h with hts; rw [← hts]; (try unfold delayTime); positivity)
    · rw [ite_eq_left hv] at h; cases h
  hvcSent_valid := fun v ts h => by
    change (if ¬ params4.IsInitial v then none
      else if v ≤ 3 * m₀ then some (6 * (m₀ : ℝ) + 1 / 2)
      else some (2 * (v : ℝ) + 1 / 4)) = some ts at h
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hv)] at h
      split_ifs at h <;> (injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩)
    · rw [ite_eq_left hv] at h; cases h
  hvcRecv_valid := fun p v r h => by
    obtain ⟨hv, hcases⟩ := bt_vcRecv_cases h
    refine ⟨?_, hv⟩
    rcases hcases with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> (try unfold delayTime) <;> positivity
  hqcProd_nonneg := fun v tp h => by
    change (if v < 3 * m₀ then none
      else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
      else some (2 * (v : ℝ) + 3 / 2)) = some tp at h
    by_cases hlt : v < 3 * m₀
    · rw [ite_eq_left hlt] at h; cases h
    · rw [ite_eq_right hlt] at h
      split_ifs at h <;> (injection h with htp; rw [← htp]; positivity)
  hqcRecv_nonneg := fun p v r h => by
    rcases bt_qcRecv_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if ¬ params4.IsInitial v then none
        else if v < 3 * m₀ then
          if p.val < 2 then some (2 * (v : ℝ))
          else if v = 0 then some (6 * (m₀ : ℝ)) else some (delayTime m₀ (v / 3))
        else if v = 3 * m₀ then
          if p.val < 2 then some (6 * (m₀ : ℝ)) else some (6 * (m₀ : ℝ) + 3 / 2)
        else some (2 * (v : ℝ))) = some ts at h
      by_cases hv : params4.IsInitial v
      · rw [ite_eq_right (not_not.mpr hv)] at h
        refine ⟨hv, ?_, ?_⟩
        · rw [burstTrace_reachTime_init hm0 p hv]
          split_ifs at h ⊢ <;> (injection h with hts; exact hts.symm)
        · split_ifs at h with hlt hp hv0 heq hp'
          · injection h with hts; rw [← hts]
            exact burstTrace_view_of_clock_eq hv
              (by rw [burstTrace_fast_clock hp, params4_viewClock])
          · subst hv0; injection h with hts; rw [← hts]
            exact burstTrace_view_of_clock_eq hv
              (by rw [burstTrace_slow_clock_at_gst hm0 hp (le_refl _), params4.viewClock_zero]
                  linarith)
          · injection h with hts; rw [← hts]
            have hv_eq : v = 3 * (v / 3) := by
              rw [params4_isInitial_iff] at hv; rcases hv with ⟨a, rfl⟩; omega
            have hj1 : 1 ≤ v / 3 := by omega
            have hjm : v / 3 < m₀ := by omega
            have hclk := burstTrace_slow_clock_at_delay hm0 hp hj1 hjm
            rw [← hv_eq] at hclk
            exact burstTrace_view_of_clock_eq hv hclk
          · subst heq; injection h with hts; rw [← hts]
            exact burstTrace_view_of_clock_eq hv
              (by rw [burstTrace_fast_clock hp', params4_viewClock]; push_cast; ring)
          · subst heq; injection h with hts; rw [← hts]
            exact burstTrace_view_of_clock_eq hv
              (by rw [burstTrace_slow_clock_at_3m0 hm0 hp' (le_refl _) (by linarith),
                    params4_viewClock]
                  push_cast; linarith)
          · injection h with hts; rw [← hts]
            have h2v : 6 * (m₀ : ℝ) + 2 ≤ 2 * (v : ℝ) := by
              have : (3 * m₀ + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 3 * m₀ + 1 ≤ v by omega)
              linarith
            by_cases hp2 : p.val < 2
            · exact burstTrace_view_of_clock_eq hv
                (by rw [burstTrace_fast_clock hp2, params4_viewClock])
            · exact burstTrace_view_of_clock_eq hv
                (by rw [burstTrace_slow_clock_ge_gst2 hp2 h2v, params4_viewClock])
      · rw [ite_eq_left hv] at h; cases h
    · rintro ⟨hv, hts, _⟩
      rw [burstTrace_reachTime_init hm0 p hv] at hts
      change (if ¬ params4.IsInitial v then none
        else if v < 3 * m₀ then
          if p.val < 2 then some (2 * (v : ℝ))
          else if v = 0 then some (6 * (m₀ : ℝ)) else some (delayTime m₀ (v / 3))
        else if v = 3 * m₀ then
          if p.val < 2 then some (6 * (m₀ : ℝ)) else some (6 * (m₀ : ℝ) + 3 / 2)
        else some (2 * (v : ℝ))) = some ts
      rw [ite_eq_right (not_not.mpr hv)]
      split_ifs at hts ⊢ <;> exact congrArg some hts.symm
  hviewMsg_delivery := fun p v ts _ _ hsent => by
    change (if ¬ params4.IsInitial v then none
      else if v < 3 * m₀ then
        if p.val < 2 then some (2 * (v : ℝ))
        else if v = 0 then some (6 * (m₀ : ℝ)) else some (delayTime m₀ (v / 3))
      else if v = 3 * m₀ then
        if p.val < 2 then some (6 * (m₀ : ℝ)) else some (6 * (m₀ : ℝ) + 3 / 2)
      else some (2 * (v : ℝ))) = some ts at hsent
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hv)] at hsent
      have hmaxL := le_max_left (6 * (m₀ : ℝ)) ts
      have hmaxR := le_max_right (6 * (m₀ : ℝ)) ts
      split_ifs at hsent with hlt hp hv0 heq hp'
      · injection hsent with hts
        have hv_lt : (v : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, by linarith,
          by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
        change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
          if p.val < 2 then some _ else _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_left hp]
      · subst hv0; injection hsent with hts
        refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, by linarith,
          by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
        change (if ¬ params4.IsInitial 0 then none else if 0 < 3 * m₀ then
          if p.val < 2 then _ else if (0 : ℕ) = 0 then some _ else _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_right hp, ite_eq_left rfl]
      · injection hsent with hts
        refine ⟨delayTime m₀ (v / 3) + 1 / 4, ?_, by linarith,
          by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
        change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
          if p.val < 2 then _ else if v = 0 then _ else some _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_right hp, ite_eq_right hv0]
      · subst heq; injection hsent with hts
        refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, by linarith,
          by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
        change (if ¬ params4.IsInitial (3 * m₀) then none else if 3 * m₀ < 3 * m₀ then _
          else if 3 * m₀ = 3 * m₀ then if p.val < 2 then some _ else _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
          ite_eq_left hp']
      · subst heq; injection hsent with hts
        refine ⟨6 * (m₀ : ℝ) + 7 / 4, ?_, by linarith,
          by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
        change (if ¬ params4.IsInitial (3 * m₀) then none else if 3 * m₀ < 3 * m₀ then _
          else if 3 * m₀ = 3 * m₀ then if p.val < 2 then _ else some _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
          ite_eq_right hp']
      · injection hsent with hts
        refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith,
          by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
        change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then _
          else if v = 3 * m₀ then _ else some _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right hlt, ite_eq_right heq]
    · rw [ite_eq_left hv] at hsent; cases hsent
  hviewMsg_auth := fun p v trv _ _ hrecv => by
    change (if ¬ params4.IsInitial v then none
      else if v < 3 * m₀ then
        if p.val < 2 then some (6 * (m₀ : ℝ) + 1 / 2)
        else if v = 0 then some (6 * (m₀ : ℝ) + 1 / 2) else some (delayTime m₀ (v / 3) + 1 / 4)
      else if v = 3 * m₀ then
        if p.val < 2 then some (6 * (m₀ : ℝ) + 1 / 2) else some (6 * (m₀ : ℝ) + 7 / 4)
      else some (2 * (v : ℝ) + 1 / 4)) = some trv at hrecv
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hv)] at hrecv
      split_ifs at hrecv with hlt hp hv0 heq hp'
      · injection hrecv with htrv
        have hv_lt : (v : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
        refine ⟨2 * (v : ℝ), ?_, by linarith⟩
        change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
          if p.val < 2 then some _ else _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_left hp]
      · subst hv0; injection hrecv with htrv
        refine ⟨6 * (m₀ : ℝ), ?_, by linarith⟩
        change (if ¬ params4.IsInitial 0 then none else if 0 < 3 * m₀ then
          if p.val < 2 then _ else if (0 : ℕ) = 0 then some _ else _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_right hp, ite_eq_left rfl]
      · injection hrecv with htrv
        refine ⟨delayTime m₀ (v / 3), ?_, by linarith⟩
        change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
          if p.val < 2 then _ else if v = 0 then _ else some _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_right hp, ite_eq_right hv0]
      · subst heq; injection hrecv with htrv
        refine ⟨6 * (m₀ : ℝ), ?_, by linarith⟩
        change (if ¬ params4.IsInitial (3 * m₀) then none else if 3 * m₀ < 3 * m₀ then _
          else if 3 * m₀ = 3 * m₀ then if p.val < 2 then some _ else _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
          ite_eq_left hp']
      · subst heq; injection hrecv with htrv
        refine ⟨6 * (m₀ : ℝ) + 3 / 2, ?_, by linarith⟩
        change (if ¬ params4.IsInitial (3 * m₀) then none else if 3 * m₀ < 3 * m₀ then _
          else if 3 * m₀ = 3 * m₀ then if p.val < 2 then _ else some _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
          ite_eq_right hp']
      · injection hrecv with htrv
        refine ⟨2 * (v : ℝ), ?_, by linarith⟩
        change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then _
          else if v = 3 * m₀ then _ else some _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_right hlt, ite_eq_right heq]
    · rw [ite_eq_left hv] at hrecv; cases hrecv
  hvc_form := fun v S τ hv _ hSc hS => by
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [params4_t] at hSc; omega)
    obtain ⟨q, hqS⟩ := hSne
    obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
    change (if ¬ params4.IsInitial v then none
      else if v < 3 * m₀ then
        if q.val < 2 then some (6 * (m₀ : ℝ) + 1 / 2)
        else if v = 0 then some (6 * (m₀ : ℝ) + 1 / 2) else some (delayTime m₀ (v / 3) + 1 / 4)
      else if v = 3 * m₀ then
        if q.val < 2 then some (6 * (m₀ : ℝ) + 1 / 2) else some (6 * (m₀ : ℝ) + 7 / 4)
      else some (2 * (v : ℝ) + 1 / 4)) = some trv at hrecv
    rw [ite_eq_right (not_not.mpr hv)] at hrecv
    by_cases hle : v ≤ 3 * m₀
    · refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, ?_⟩
      · change (if ¬ params4.IsInitial v then none else if v ≤ 3 * m₀ then some _ else _) = _
        rw [ite_eq_right (not_not.mpr hv), ite_eq_left hle]
      · split_ifs at hrecv with hlt hq2 hv0 heq hq2'
        · injection hrecv with htrv; linarith
        · injection hrecv with htrv; linarith
        · injection hrecv with htrv
          have hpos_div : 0 ≤ ((v / 3 : ℕ) : ℝ) / (2 * (m₀ : ℝ)) := by positivity
          unfold delayTime at htrv; linarith
        · injection hrecv with htrv; linarith
        · injection hrecv with htrv; linarith
        · omega
    · have hnlt : ¬ v < 3 * m₀ := by omega
      have hne : v ≠ 3 * m₀ := by omega
      rw [ite_eq_right hnlt, ite_eq_right hne] at hrecv; injection hrecv with htrv
      refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith⟩
      change (if ¬ params4.IsInitial v then none else if v ≤ 3 * m₀ then _ else some _) = _
      rw [ite_eq_right (not_not.mpr hv), ite_eq_right hle]
  hvc_broadcast := fun v ts _ hvc => by
    change (if ¬ params4.IsInitial v then none
      else if v ≤ 3 * m₀ then some (6 * (m₀ : ℝ) + 1 / 2)
      else some (2 * (v : ℝ) + 1 / 4)) = some ts at hvc
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_right (not_not.mpr hv)] at hvc
      by_cases hle : v ≤ 3 * m₀
      · rw [ite_eq_left hle] at hvc; injection hvc with hts
        refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq => ?_⟩,
          fun q _ => ?_⟩
        · have hq2 : q.val < 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> decide
          rcases lt_or_eq_of_le hle with hlt | rfl
          · refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, by linarith⟩
            change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then
              if q.val < 2 then some _ else _ else _) = _
            rw [ite_eq_right (not_not.mpr hv), ite_eq_left hlt, ite_eq_left hq2]
          · refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, by linarith⟩
            change (if ¬ params4.IsInitial (3 * m₀) then none else if 3 * m₀ < 3 * m₀ then _
              else if 3 * m₀ = 3 * m₀ then if q.val < 2 then some _ else _ else _) = _
            rw [ite_eq_right (not_not.mpr hv), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
              ite_eq_left hq2]
        · have hmax := le_max_right (6 * (m₀ : ℝ)) ts
          by_cases hv0 : v = 0
          · subst hv0
            refine ⟨6 * (m₀ : ℝ) + 1 / 2, ?_, by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
            dsimp only [burstTrace]; rw [ite_eq_right (not_not.mpr hv), ite_eq_left rfl]
          · rcases lt_or_eq_of_le hle with hlt | rfl
            · by_cases hq2 : q.val < 2
              · refine ⟨6 * (m₀ : ℝ) + 1, ?_, by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
                dsimp only [burstTrace]
                rw [ite_eq_right (not_not.mpr hv), ite_eq_right hv0, ite_eq_left hlt,
                  ite_eq_left hq2]
              · have hv_eq : v = 3 * (v / 3) := by
                  rw [params4_isInitial_iff] at hv; rcases hv with ⟨a, rfl⟩; omega
                have hb := delayTime_bounds hm0 (j := v / 3) (by omega) (by omega)
                refine ⟨delayTime m₀ (v / 3), ?_,
                  by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
                dsimp only [burstTrace]
                rw [ite_eq_right (not_not.mpr hv), ite_eq_right hv0, ite_eq_left hlt,
                  ite_eq_right hq2]
            · by_cases hq2 : q.val < 2
              · refine ⟨6 * (m₀ : ℝ) + 1, ?_, by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
                dsimp only [burstTrace]
                rw [ite_eq_right (not_not.mpr hv), ite_eq_right hv0, ite_eq_right (lt_irrefl _),
                  ite_eq_left rfl, ite_eq_left hq2]
              · refine ⟨6 * (m₀ : ℝ) + 3 / 2, ?_,
                  by change _ ≤ max (6 * (m₀ : ℝ)) ts + 1; linarith⟩
                dsimp only [burstTrace]
                rw [ite_eq_right (not_not.mpr hv), ite_eq_right hv0, ite_eq_right (lt_irrefl _),
                  ite_eq_left rfl, ite_eq_right hq2]
      · rw [ite_eq_right hle] at hvc; injection hvc with hts
        have hnlt : ¬ v < 3 * m₀ := by omega
        have hne : v ≠ 3 * m₀ := by omega
        have hne0 : v ≠ 0 := by omega
        refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q _ =>
          ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith⟩⟩,
          fun q _ => ⟨2 * (v : ℝ) + 1 / 2, ?_, ?_⟩⟩
        · change (if ¬ params4.IsInitial v then none else if v < 3 * m₀ then _
            else if v = 3 * m₀ then _ else some _) = _
          rw [ite_eq_right (not_not.mpr hv), ite_eq_right hnlt, ite_eq_right hne]
        · change (if ¬ params4.IsInitial v then none else if v = 0 then _
            else if v < 3 * m₀ then _ else if v = 3 * m₀ then _ else some _) = _
          rw [ite_eq_right (not_not.mpr hv), ite_eq_right hne0, ite_eq_right hnlt, ite_eq_right hne]
        · change 2 * (v : ℝ) + 1 / 2 ≤ max (6 * (m₀ : ℝ)) ts + 1
          have := le_max_right (6 * (m₀ : ℝ)) ts; linarith
    · rw [ite_eq_left hv] at hvc; cases hvc
  hvc_unforgeable := fun p v r _ hvc => by
    obtain ⟨hv, hcases⟩ := bt_vcRecv_cases hvc
    refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
    have hq2 : q.val < 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> decide
    refine ⟨2 * (v : ℝ), by positivity, ?_,
      burstTrace_view_of_clock_eq hv (by rw [burstTrace_fast_clock hq2, params4_viewClock])⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨_, hlt, _, rfl⟩ | ⟨hv0, hlt, _, rfl⟩ |
        ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨_, rfl⟩
    · have : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀; norm_num; linarith
    · have : (v : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
      linarith
    · have hv_eq : v = 3 * (v / 3) := by
        rw [params4_isInitial_iff] at hv; rcases hv with ⟨a, rfl⟩; omega
      have hb := delayTime_bounds hm0 (j := v / 3) (by omega) (by omega)
      have : (v : ℝ) < 3 * (m₀ : ℝ) := by exact_mod_cast hlt
      linarith
    · push_cast; linarith
    · push_cast; linarith
    · linarith
  hqc_unforgeable := fun p v r _ hqc => by
    rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
    · refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨6 * (m₀ : ℝ) + 7 / 4, by positivity, by linarith,
          burstTrace_view_post_gst hm0 q (le_refl _) (by rw [ite_eq_left rfl]; linarith)
            (by push_cast; linarith)⟩⟩
    · have hge : 3 * m₀ ≤ v := by omega
      have hne : v ≠ 3 * m₀ := by omega
      refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
          burstTrace_view_post_gst hm0 q hge (by rw [ite_eq_right hne]; linarith) (by linarith)⟩⟩
  hqc_honest_origin := fun p v r _ _ hqc => by
    rcases bt_qcRecv_cases hqc with ⟨rfl, rfl⟩ | ⟨hgt, rfl⟩
    · refine ⟨6 * (m₀ : ℝ) + 2, ?_, le_refl _⟩
      change (if 3 * m₀ < 3 * m₀ then none else if 3 * m₀ = 3 * m₀ then some _ else _) = _
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    · refine ⟨2 * (v : ℝ) + 3 / 2, ?_, by linarith⟩
      change (if v < 3 * m₀ then none else if v = 3 * m₀ then _ else some _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  hqc_prod_valid := fun v tp _ hprod => by
    change (if v < 3 * m₀ then none
      else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
      else some (2 * (v : ℝ) + 3 / 2)) = some tp at hprod
    by_cases hlt : v < 3 * m₀
    · rw [ite_eq_left hlt] at hprod; cases hprod
    · rw [ite_eq_right hlt] at hprod
      by_cases heq : v = 3 * m₀
      · subst heq; rw [ite_eq_left rfl] at hprod; injection hprod with htp
        refine ⟨⟨Finset.univ,
          by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
          fun q _ _ => ⟨6 * (m₀ : ℝ) + 7 / 4, by positivity, by linarith,
            burstTrace_view_post_gst hm0 q (le_refl _) (by rw [ite_eq_left rfl]; linarith)
              (by push_cast; linarith)⟩⟩,
          fun q _ => ⟨6 * (m₀ : ℝ) + 2, ?_, by linarith, ?_⟩⟩
        · change (if 3 * m₀ < 3 * m₀ then none else if 3 * m₀ = 3 * m₀ then some _ else _) = _
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        · change 6 * (m₀ : ℝ) + 2 ≤ max (6 * (m₀ : ℝ)) tp + 1
          have := le_max_right (6 * (m₀ : ℝ)) tp; linarith
      · rw [ite_eq_right heq] at hprod; injection hprod with htp
        have hge : 3 * m₀ ≤ v := by omega
        refine ⟨⟨Finset.univ,
          by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
          fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
            burstTrace_view_post_gst hm0 q hge (by rw [ite_eq_right heq]; linarith) (by linarith)⟩⟩,
          fun q _ => ⟨2 * (v : ℝ) + 2, ?_, by linarith, ?_⟩⟩
        · change (if v < 3 * m₀ then none else if v = 3 * m₀ then _ else some _) = _
          rw [ite_eq_right hlt, ite_eq_right heq]
        · change 2 * (v : ℝ) + 2 ≤ max (6 * (m₀ : ℝ)) tp + 1
          have := le_max_right (6 * (m₀ : ℝ)) tp; linarith
  hview_completion := fun v τ Q _ hτ_gst hQc _ hstay => by
    have hτ_ge : 6 * (m₀ : ℝ) ≤ τ := hτ_gst
    by_cases hlt : v < 3 * m₀
    · exfalso
      have hQ3 : 3 ≤ Q.card := by
        change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega
      obtain ⟨q, hqQ, hq2⟩ := fin4_card_ge_three_exists_lt_two hQ3
      have hvq := hstay q hqQ τ (le_refl _)
        (by rw [params4_x]; change τ < τ + 2 * 1; linarith)
        (fun r hr => by rcases bt_qcRecv_cases hr with ⟨rfl, _⟩ | ⟨hgt, _⟩ <;> omega)
      have hclk := (burstTrace m₀).view_eq_some_clock_lt_nextInit hvq
      rw [burstTrace_fast_clock hq2] at hclk
      have hnext_le : params4.nextInitView v ≤ 3 * m₀ :=
        params4.nextInitView_le_of_isInitial
          (by rw [params4_isInitial_iff]; exact dvd_mul_right 3 m₀) hlt
      have hvc : params4.viewClock (params4.nextInitView v) ≤ 6 * (m₀ : ℝ) := by
        have := params4.viewClock_le_iff.mpr hnext_le
        rw [params4_viewClock (3 * m₀)] at this; push_cast at this; linarith
      linarith
    · by_cases heq : v = 3 * m₀
      · subst heq
        refine ⟨6 * (m₀ : ℝ) + 2, ?_, by rw [params4_x]; change _ ≤ τ + 2 * 1; linarith,
          fun q _ => ⟨6 * (m₀ : ℝ) + 2, ?_, by rw [params4_x]; change _ ≤ τ + 2 * 1; linarith⟩⟩
        · change (if 3 * m₀ < 3 * m₀ then none else if 3 * m₀ = 3 * m₀ then some _ else _) = _
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        · change (if 3 * m₀ < 3 * m₀ then none else if 3 * m₀ = 3 * m₀ then some _ else _) = _
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      · have hbound : 2 * (v : ℝ) + 2 ≤ τ + params4.x * (burstTrace m₀).δ := by
          by_cases hle : 2 * (v : ℝ) + 2 ≤ τ
          · rw [params4_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
          · push Not at hle
            have hQ3 : 3 ≤ Q.card := by
              change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega
            obtain ⟨q, hqQ, hq2⟩ := fin4_card_ge_three_exists_lt_two hQ3
            have hvq := hstay q hqQ τ (le_refl _)
              (by rw [params4_x]; change τ < τ + 2 * 1; linarith)
              (fun r hr => by
                rcases bt_qcRecv_cases hr with ⟨h', _⟩ | ⟨_, rfl⟩
                · exact absurd h' heq
                · linarith)
            have hclk := (burstTrace m₀).view_eq_some_clock_ge hvq
            rw [burstTrace_fast_clock hq2, params4_viewClock] at hclk
            rw [params4_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
        refine ⟨2 * (v : ℝ) + 3 / 2, ?_, by linarith, fun q _ => ⟨2 * (v : ℝ) + 2, ?_, hbound⟩⟩
        · change (if v < 3 * m₀ then none else if v = 3 * m₀ then _ else some _) = _
          rw [ite_eq_right hlt, ite_eq_right heq]
        · change (if v < 3 * m₀ then none else if v = 3 * m₀ then _ else some _) = _
          rw [ite_eq_right hlt, ite_eq_right heq]

/-- **Counterexample 3 (Unbounded Fever words in `(GST + Δ, t*]`, `main.tex` L310 & L490)**:
For EVERY natural number `M`, there exists a valid `f = 0` `FeverExecution params4` with
`HasStartedByGST` and a view bound `V` such that at least `M` Fever protocol words are sent
strictly inside `(GST + Δ, t*]`. This shows the `O(fn + n)` bound of Lemma 5 requires starting the
counting window at `GST + 2 * δ` (or `GST + 2 * Δ`) rather than `GST + Δ`. -/
theorem counterexample_word_complexity_gst_plus_delta (M : ℕ) :
    ∃ (E : FeverExecution params4) (V : ℕ),
      E.toRawTrace.actualFaults = 0 ∧
      E.HasStartedByGST ∧
      M ≤ E.toRawTrace.feverWordCount (E.gst + params4.Δ) E.tStar V := by
  classical
  set m₀ := M + 1
  have hm0 : 0 < m₀ := by omega
  let E := burstExecution m₀ hm0
  refine ⟨E, 3 * m₀, ?_, ?_, ?_⟩
  · rw [E.toRawTrace.actualFaults_eq]; change (∅ : Finset (Fin params4.n)).card = 0; rfl
  · rw [FeverExecution.hasStartedByGST_iff]
    refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
      fun q _ => ⟨by change q ∉ (∅ : Finset _); simp, ?_⟩⟩
    change 0 ≤ (burstTrace m₀).clock q (6 * (m₀ : ℝ))
    have h := (burstTrace m₀).initClock_add_le_clock q (6 * (m₀ : ℝ))
    rw [bt_init] at h
    split_ifs at h <;> linarith
  · have htStar_ge : 6 * (m₀ : ℝ) + 2 ≤ E.tStar := by
      obtain ⟨v, _, hprod, _⟩ := E.tStar_attained
      change (if v < 3 * m₀ then none
        else if v = 3 * m₀ then some (6 * (m₀ : ℝ) + 2)
        else some (2 * (v : ℝ) + 3 / 2)) = some E.tStar at hprod
      by_cases hlt : v < 3 * m₀
      · rw [ite_eq_left hlt] at hprod; cases hprod
      · rw [ite_eq_right hlt] at hprod
        by_cases heq : v = 3 * m₀
        · rw [ite_eq_left heq] at hprod; injection hprod with h; linarith
        · rw [ite_eq_right heq] at hprod; injection hprod with h
          have hv_ge : (3 * m₀ + 1 : ℝ) ≤ (v : ℝ) := by
            exact_mod_cast (show 3 * m₀ + 1 ≤ v by omega)
          linarith
    rw [E.toRawTrace.feverWordCount_eq]
    refine le_trans ?_ (Nat.le_add_right _ _)
    let S := (Finset.range M).image fun i => ((2 : Fin params4.n), 3 * (i + 1))
    have hS_card : S.card = M := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range M
      · intro a b hab
        have h2 := congrArg Prod.snd hab
        dsimp only at h2
        omega
    have hsub : S ⊆ (correctSet params4 E.byzantine ×ˢ Finset.range (3 * m₀)).filter
        (fun pq => ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧
          E.gst + params4.Δ < ts ∧ ts ≤ E.tStar) := by
      intro pq hpq
      simp only [S, Finset.mem_image, Finset.mem_range] at hpq
      rcases hpq with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_correctSet_iff, Finset.mem_range]
      have h3i_lt : 3 * (i + 1) < 3 * m₀ := by omega
      have h3i_init : params4.IsInitial (3 * (i + 1)) := by
        rw [params4_isInitial_iff]; exact dvd_mul_right 3 (i + 1)
      have h3i_ne0 : 3 * (i + 1) ≠ 0 := by omega
      have h2_not : ¬ ((2 : Fin params4.n).val < 2) := by decide
      have hdiv : 3 * (i + 1) / 3 = i + 1 := by omega
      have hb := delayTime_bounds hm0 (show 1 ≤ i + 1 by omega) (show i + 1 < m₀ by omega)
      refine ⟨⟨by change (2 : Fin params4.n) ∉ (∅ : Finset _); simp, h3i_lt⟩,
        delayTime m₀ (i + 1), ?_, ?_, ?_⟩
      · dsimp only [E, burstExecution, burstTrace]
        rw [ite_eq_right (not_not.mpr h3i_init), ite_eq_left h3i_lt, ite_eq_right h2_not,
          ite_eq_right h3i_ne0, hdiv]
      · rw [params4_Δ]; change 6 * (m₀ : ℝ) + 1 < delayTime m₀ (i + 1); exact hb.1
      · linarith
    rw [← hS_card]
    exact Finset.card_le_card hsub

end Papers.arxiv_2301_09881
