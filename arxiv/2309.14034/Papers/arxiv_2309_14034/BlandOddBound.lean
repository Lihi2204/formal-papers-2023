module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.BlandBound

/-!
# Odd Canonical Phases 4–7 and Lemma 13

This module proves that Bland's pivot rule executes Phases 4–7 of Definition 11 on `blandMDP n hn`,
completing **Lemma 13** (`bland_applies_odd_can_phases`) together with Observation 15/16 odd-phase
reduced-cost and uniqueness bounds (`oddAfterPhase5_isBlandStep`, `oddAfterPhase3_isBlandStep`).

## Main declarations

* `oddAfterPhase4Prefix_isWeakUnichain`, `oddAfterPhase4_isWeakUnichain`,
  `oddAfterPhase5_isWeakUnichain`, `oddAfterPhase6Prefix_isWeakUnichain`,
  `oddAfterPhase6_isWeakUnichain`, `oddAfterPhase7_isWeakUnichain`,
  `oddPhase4Prefix_step_isBlandStep`, `oddAfterPhase5_isBlandStep`,
  `oddPhase6Prefix_step_isBlandStep`, `oddAfterPhase7_isBlandStep`, `OddStepSpec`,
  `oddCanonicalSwitches_traceStepAll`, `bland_applies_odd_can_phases` (Lemma 13).

## Source correspondence

* `main_arXiv.tex`: Lemma 13 (`lines 954-1400`), Observation 15
  (`lines 1412-1440`), and Observation 16 (`lines 1442-1453`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

section OddPhases4To7

private lemma bland_reaches_s {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (v : BlandVertex n) :
    ∃ t : ℕ, (policyNext π)^[t] v = .s := by
  obtain ⟨s', hs', hreach⟩ := ((blandMDP n hn).isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  cases hs'.eq (isSink_blandMDP n hn)
  obtain ⟨t, ht⟩ := hreach (Sum.inl v); rw [policyMatrix_pow_blandMDP] at ht
  exact ⟨t, by by_contra hne; simp [hne] at ht⟩

private lemma not_reach_self_bland {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) {v : BlandVertex n} (hv : v ≠ .s) (t : ℕ) :
    (policyNext π)^[t + 1] v ≠ v := by
  intro heq; obtain ⟨m, hm⟩ := bland_reaches_s hπ v
  have hcy : ∀ q : ℕ, (policyNext π)^[q * (t + 1)] v = v := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
  have hs : ∀ k : ℕ, (policyNext π)^[m + k] v = .s := fun k ↦ by
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih]
      exact policyNext_eq_of_eq_inl (π.apply_sink (isSink_blandMDP n hn))
  have h1 := hcy (m + 1)
  rw [show (m + 1) * (t + 1) = m + (m * t + t + 1) by ring, hs] at h1; exact hv h1.symm

private def IsAbove (ℓ : ℕ) {n : ℕ} : BlandVertex n → Prop
  | .d | .s => True
  | .t => False
  | .a i => ℓ < i.1
  | .b i => ℓ ≤ i.1

private lemma isAbove_step_of_phase2 {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {w : BlandVertex n} (hw : IsAbove (luz x) w)
    (hne : policyNext (oddAfterPhase2 n hn x hx1 hodd) w ≠ .t) :
    IsAbove (luz x) (policyNext (oddAfterPhase2 n hn x hx1 hodd) w) := by
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hnext := sum_inl_policyNext π₂ w
  cases w with
  | t => exact False.elim hw
  | d =>
    have hd : π₂ .d = Sum.inl .s := by
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]; simp
    rw [hd, Sum.inl.injEq] at hnext; rw [hnext]; trivial
  | s =>
    rw [π₂.apply_sink (isSink_blandMDP n hn), Sum.inl.injEq] at hnext; rw [hnext]; trivial
  | a i =>
    change luz x < i.1 at hw
    have hmem := π₂.mem_agentEdges (.a i); rw [← hnext] at hmem
    rcases (mem_agentEdges_a_iff i _).mp hmem with h | h | h
    · rw [Sum.inl.inj h]; exact hw.le
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · change luz x < i.1 + 1; omega
      · trivial
    · exact absurd (Sum.inl.inj h) hne
  | b i =>
    change luz x ≤ i.1 at hw
    have hmem := π₂.mem_agentEdges (.b i); rw [← hnext] at hmem
    rcases (mem_agentEdges_b_iff i _).mp hmem with h | h
    · rw [Sum.inl.inj h, bNext_def]; split_ifs
      · change luz x ≤ i.1 + 1; omega
      · trivial
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · change luz x < i.1 + 1; omega
      · trivial

private lemma oddPhase_above_values {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {σ : Policy (blandMDP n hn)} (hσ : (blandMDP n hn).IsWeakUnichain σ)
    (hagree : ∀ w : BlandVertex n, IsAbove (luz x) w → σ w = oddAfterPhase2 n hn x hx1 hodd w)
    (ht_eq : σ .t = Sum.inl (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
    (ha_eq : σ (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) =
      Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π₂ := oddAfterPhase2 n hn x hx1 hodd
    let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue σ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ ∧
      (blandMDP n hn).policyValue σ (Sum.inl (.a ⟨luz x, hln⟩)) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (blandMDP n hn).policyValue σ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (∀ i : Fin n, luz x < i.1 →
        (blandMDP n hn).policyValue σ (Sum.inl (.a i)) ≤
          (blandMDP n hn).policyValue σ (Sum.inl .t)) := by
  intro hln π₂ B₀
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have hspec := oddAfterPhase2_val_spec hn hx1 hodd; dsimp only at hspec
  obtain ⟨_, _, _, ht_val, _, _, hgt_le, _⟩ := hspec
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hσ
  have hb₂ := (blandMDP n hn).satisfiesBellman_policyValue hwu₂
  have htran : ∀ (m : ℕ) (w : BlandVertex n), IsAbove (luz x) w →
      (policyNext π₂)^[m] w = .s →
      ((∀ t, (policyNext π₂)^[t] w ≠ .t) →
        (blandMDP n hn).policyValue σ (Sum.inl w) =
          (blandMDP n hn).policyValue π₂ (Sum.inl w)) ∧
      (∀ k, (policyNext π₂)^[k] w = .t → (∀ r < k, (policyNext π₂)^[r] w ≠ .t) →
        (blandMDP n hn).policyValue σ (Sum.inl w) -
            (blandMDP n hn).policyValue σ (Sum.inl .t) =
          (blandMDP n hn).policyValue π₂ (Sum.inl w) -
            (blandMDP n hn).policyValue π₂ (Sum.inl .t)) := by
    intro m; induction m with
    | zero =>
      intro w _ hws; simp only [Function.iterate_zero, id_eq] at hws; subst hws
      exact ⟨fun _ ↦ by simp [isSink_blandMDP n hn], fun k hk _ ↦ by
        have hs : ∀ r, (policyNext π₂)^[r] .s = .s := fun r ↦ by
          induction r with | zero => rfl | succ r ih =>
            rw [Function.iterate_succ_apply', ih]
            exact policyNext_eq_of_eq_inl (π₂.apply_sink (isSink_blandMDP n hn))
        rw [hs] at hk; exact absurd hk (by simp)⟩
    | succ m ih =>
      intro w hw hws; rw [Function.iterate_succ_apply] at hws
      have hw1 := hb_σ.agent_eq w; have hw2 := hb₂.agent_eq w
      rw [hagree w hw, ← sum_inl_policyNext π₂ w] at hw1
      change (blandMDP n hn).policyValue π₂ (Sum.inl w) =
        (blandMDP n hn).reward w (π₂ w) + (blandMDP n hn).policyValue π₂ (π₂ w) at hw2
      rw [← sum_inl_policyNext π₂ w] at hw2
      by_cases hnt : policyNext π₂ w = .t
      · refine ⟨fun hno ↦ absurd hnt (hno 1), fun k hk hmin ↦ ?_⟩
        rcases k with _ | k
        · rw [Function.iterate_zero, id_eq] at hk; subst hk; exact False.elim hw
        · rcases k with _ | k
          · rw [hnt] at hw1 hw2; linarith
          · exact absurd hnt (hmin 1 (by omega))
      · have ih' := ih (policyNext π₂ w) (isAbove_step_of_phase2 hx1 hodd hw hnt) hws
        refine ⟨fun hno ↦ ?_, fun k hk hmin ↦ ?_⟩
        · have hno' : ∀ t, (policyNext π₂)^[t] (policyNext π₂ w) ≠ .t := fun t ↦ by
            simpa [Function.iterate_succ_apply] using hno (t + 1)
          rw [hw1, hw2, ih'.1 hno']
        · rcases k with _ | k
          · rw [Function.iterate_zero, id_eq] at hk; subst hk; exact False.elim hw
          · have hmin' : ∀ r < k, (policyNext π₂)^[r] (policyNext π₂ w) ≠ .t := fun r hr ↦ by
              simpa [Function.iterate_succ_apply] using hmin (r + 1) (by omega)
            rw [Function.iterate_succ_apply] at hk
            linarith [ih'.2 k hk hmin']
  have hbnr : ∀ k : ℕ, (policyNext π₂)^[k] (.b ⟨luz x, hln⟩) ≠ .t := by
    classical intro _ hex
    have hex' : ∃ k, (policyNext π₂)^[k] (.b ⟨luz x, hln⟩) = .t := ⟨_, hex⟩
    let k := Nat.find hex'
    have hkt : (policyNext π₂)^[k] (.b ⟨luz x, hln⟩) = .t := Nat.find_spec hex'
    have hkmin : ∀ r < k, (policyNext π₂)^[r] (.b ⟨luz x, hln⟩) ≠ .t :=
      fun r hr ↦ Nat.find_min hex' hr
    have ha_all : ∀ r < k, IsAbove (luz x) ((policyNext π₂)^[r] (.b ⟨luz x, hln⟩)) := by
      intro r hr; induction r with
      | zero => exact le_rfl
      | succ r' ihr =>
        rw [Function.iterate_succ_apply']
        exact isAbove_step_of_phase2 hx1 hodd (ihr (by omega))
          (by simpa [Function.iterate_succ_apply'] using hkmin (r' + 1) hr)
    have hrun : ∀ r ≤ k, (policyNext σ)^[r] (.b ⟨luz x, hln⟩) =
        (policyNext π₂)^[r] (.b ⟨luz x, hln⟩) := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr (by omega)]
        exact policyNext_eq_of_eq_inl
          (by rw [sum_inl_policyNext]; exact hagree _ (ha_all r hr))
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hp; · simp [h0] at hkt
      · exact hp
    have hcyc : (policyNext σ)^[k + 2] (.b ⟨luz x, hln⟩) = .b ⟨luz x, hln⟩ := by
      rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hrun k le_rfl, hkt,
        policyNext_eq_of_eq_inl ht_eq, policyNext_eq_of_eq_inl ha_eq]
    exact not_reach_self_bland hσ (by simp) (k + 1) hcyc
  obtain ⟨mb, hmb⟩ := bland_reaches_s hwu₂ (.b ⟨luz x, hln⟩)
  have hvb : (blandMDP n hn).policyValue σ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ :=
    (htran mb (.b ⟨luz x, hln⟩) le_rfl hmb).1 hbnr
  have hva : (blandMDP n hn).policyValue σ (Sum.inl (.a ⟨luz x, hln⟩)) =
      (2 : ℝ) ^ (luz x + 1) + B₀ := by
    have h := hb_σ.agent_eq (.a ⟨luz x, hln⟩)
    rw [ha_eq, reward_enter, hvb] at h; exact h
  have hvt : (blandMDP n hn).policyValue σ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ := by
    have h := hb_σ.agent_eq .t
    rw [ht_eq, reward_travel, zero_add, hva] at h; exact h
  refine ⟨hvb, hva, hvt, fun i hi ↦ ?_⟩
  obtain ⟨mi, hmi⟩ := bland_reaches_s hwu₂ (.a i)
  by_cases hhit : ∃ k, (policyNext π₂)^[k] (.a i) = .t
  · classical let k := Nat.find hhit
    have hdiff := (htran mi (.a i) hi hmi).2 k (Nat.find_spec hhit) fun r hr ↦ Nat.find_min hhit hr
    linarith [hgt_le i hi]
  · push Not at hhit
    have heq := (htran mi (.a i) hi hmi).1 hhit
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (luz x + 1) := by positivity
    linarith [hgt_le i hi]

/-- `oddAfterPhase4Prefix` is weak unichain for `k ≤ luz x - 1`. -/
lemma oddAfterPhase4Prefix_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 1) :
    (blandMDP n hn).IsWeakUnichain (oddAfterPhase4Prefix n hn x hx1 hodd k hk) := by
  induction k with
  | zero =>
    rw [oddAfterPhase4Prefix_zero]; exact oddAfterPhase3_isWeakUnichain hn hx1 hodd
  | succ k ih =>
    have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let πk := oddAfterPhase4Prefix n hn x hx1 hodd k (by omega)
    have hwu_k := ih (by omega)
    have hab : ∀ w : BlandVertex n, IsAbove (luz x) w →
        πk w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
      rw [oddAfterPhase4Prefix_eq]
      have hnex : ¬ ∃ j : Fin n, j.1 < k ∧ w = .a j := by
        rintro ⟨j, hj, rfl⟩; change luz x < j.1 at hw; omega
      rw [ite_eq_right (fun h ↦ absurd h hnex), oddAfterPhase3_eq]
      cases w with
      | t => exact False.elim hw
      | d | s | b _ => simp
      | a j =>
        have hne : j ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; change luz x < luz x at hw; omega
        simp [hne]
    have hkt_eq : πk .t = Sum.inl (.a ⟨luz x, hln⟩) := by
      rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨j, _, h⟩; cases h), oddAfterPhase3_eq]
      simp
    have hka_eq : πk (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
      rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
        oddAfterPhase3_eq]
      simp
    have hup := oddPhase_above_values hn hx1 hodd hwu_k hab hkt_eq hka_eq; dsimp only at hup
    obtain ⟨hvb, _, hvt, _⟩ := hup
    let idx : Fin n := ⟨k, by omega⟩
    let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
      (Sum.inl (.b ⟨luz x, hln⟩))
    have hval_ge : ∀ m : ℕ, ∀ j : Fin n, k ≤ j.1 → j.1 < luz x → luz x - j.1 = m →
        (blandMDP n hn).policyValue πk (Sum.inl (.a j)) =
          (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + (3 / 4 + B₀) := by
      intro m; induction m with
      | zero => intro j _ hjl hm; omega
      | succ m ihm =>
        intro j hkj hjl hm
        have hba : πk (.a j) = Sum.inl (.b j) := by
          rw [oddAfterPhase4Prefix_eq, ite_eq_right (by
              rintro ⟨r, hr, h⟩; obtain rfl := BlandVertex.a.inj h; omega),
            oddAfterPhase3_eq, ite_eq_right (by simp),
            ite_eq_right (by simp [Fin.ext_iff]; omega)]
          rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
          exact canonicalPolicy_a_enter (bitOf_of_lt_luz hjl)
        have hbell_a := ((blandMDP n hn).satisfiesBellman_policyValue hwu_k).agent_eq (.a j)
        rw [hba, reward_enter] at hbell_a
        by_cases hj_last : j.1 = luz x - 1
        · have hbb : πk (.b j) = Sum.inl (bNext j) := by
            rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
              oddAfterPhase3_eq]
            simp only [reduceCtorEq, ↓reduceIte,
              show j = ⟨luz x - 1, by omega⟩ from Fin.ext hj_last]
            exact oddAfterPhase2_b_pred n hn x hx1 hodd
          have hbell_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu_k).agent_eq (.b j)
          rw [hbb, reward_stay, bNext_of_lt (by omega),
            show (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
            hvb] at hbell_b
          have hp2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [← show j.1 + 1 = luz x by omega, pow_succ]; ring
          linarith
        · have hbb : πk (.b j) = Sum.inl (aNext j) := by
            rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
              oddAfterPhase3_eq]
            simp only [reduceCtorEq, ↓reduceIte]
            rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
            exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
          have hbell_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu_k).agent_eq (.b j)
          rw [hbb, reward_leave, zero_add, aNext_of_lt (by omega)] at hbell_b
          have hrec := ihm ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
          dsimp at hrec; linarith
    have ha_idx := hval_ge (luz x - k) idx le_rfl (by dsimp [idx]; omega) rfl
    have himp : (blandMDP n hn).IsImprovingSwitch πk (.a idx) (Sum.inl .t) := by
      rw [MDP.isImprovingSwitch_iff]; refine ⟨board_mem_agentEdges idx, ?_⟩
      rw [MDP.reducedCost_def, reward_board, hvt, ha_idx]; dsimp only [idx, B₀]; linarith
    rw [oddAfterPhase4Prefix_succ n hn x hx1 hodd hk]
    exact isWeakUnichain_applySwitch_blandMDP hwu_k himp

/-- `oddAfterPhase4` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase4_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase4 n hn x hx1 hodd) := by
  have heq : oddAfterPhase4 n hn x hx1 hodd =
      oddAfterPhase4Prefix n hn x hx1 hodd (luz x - 1) le_rfl := by
    ext w; rw [oddAfterPhase4_eq, oddAfterPhase4Prefix_eq]
  rw [heq]; exact oddAfterPhase4Prefix_isWeakUnichain hn hx1 hodd (luz x - 1) le_rfl

/-- `oddAfterPhase5` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase5_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase5 n hn x hx1 hodd) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₄ := oddAfterPhase4 n hn x hx1 hodd
  have hwu₄ := oddAfterPhase4_isWeakUnichain hn hx1 hodd
  have hab : ∀ w : BlandVertex n, IsAbove (luz x) w →
      π₄ w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [oddAfterPhase4_eq]
    have hnex : ¬ ∃ j : Fin n, j.1 < luz x - 1 ∧ w = .a j := by
      rintro ⟨j, _, rfl⟩; change luz x < j.1 at hw; omega
    rw [ite_eq_right (fun h ↦ absurd h hnex), oddAfterPhase3_eq]
    cases w with
    | t => exact False.elim hw
    | d | s | b _ => simp
    | a j =>
      have hne : j ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; change luz x < luz x at hw; omega
      simp [hne]
  have ht_eq : π₄ .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
  have ha_eq : π₄ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
      oddAfterPhase3_eq]; simp
  have hup := oddPhase_above_values hn hx1 hodd hwu₄ hab ht_eq ha_eq; dsimp only at hup
  obtain ⟨hvb, hva_l, _, _⟩ := hup
  let pred : Fin n := ⟨luz x - 1, by omega⟩
  have ha_pred : π₄ (.a pred) = Sum.inl (.b pred) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp [pred] at hj; omega),
      oddAfterPhase3_eq, ite_eq_right (by simp),
      ite_eq_right (by simp [pred, Fin.ext_iff]; omega)]
    rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
    exact canonicalPolicy_a_enter (bitOf_of_lt_luz (by dsimp [pred]; omega))
  have hb_pred : π₄ (.b pred) = Sum.inl (bNext pred) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
    simp only [reduceCtorEq, ↓reduceIte]; exact oddAfterPhase2_b_pred n hn x hx1 hodd
  have hbell_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu₄).agent_eq (.b pred)
  rw [hb_pred, reward_stay, bNext_of_lt (show pred.1 + 1 < n by dsimp [pred]; omega),
    show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp [pred]; omega),
    hvb] at hbell_b
  have hbell_a := ((blandMDP n hn).satisfiesBellman_policyValue hwu₄).agent_eq (.a pred)
  rw [ha_pred, reward_enter, show pred.1 + 1 = luz x by dsimp [pred]; omega] at hbell_a
  have himp : (blandMDP n hn).IsImprovingSwitch π₄ (.a pred) (Sum.inl (aNext pred)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨skip_mem_agentEdges pred, ?_⟩
    rw [MDP.reducedCost_def, reward_skip, zero_add, aNext_of_lt (by dsimp [pred]; omega),
      show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp [pred]; omega), hva_l]
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ luz x := pow_le_pow_right₀ (by norm_num) hlpos
    have hpow2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
    norm_num at hpow; linarith
  rw [oddAfterPhase5_eq_applySwitch]; exact isWeakUnichain_applySwitch_blandMDP hwu₄ himp

private lemma oddAfterPhase6_eq_prefix0 {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase6 n hn x hx1 hodd = oddAfterPhase6Prefix n hn x hx1 hodd 0 (Nat.zero_le _) := by
  ext w; rw [oddAfterPhase6_eq, oddAfterPhase6Prefix_eq]; cases w <;> simp

private lemma oddAfterPhase6Prefix_above_values {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) {k : ℕ} {hk : k ≤ luz x - 2}
    (hwu : (blandMDP n hn).IsWeakUnichain (oddAfterPhase6Prefix n hn x hx1 hodd k hk)) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π' := oddAfterPhase6Prefix n hn x hx1 hodd k hk
    let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
      (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue π' (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ ∧
      (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨luz x, hln⟩)) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (blandMDP n hn).policyValue π' (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (∀ i : Fin n, luz x < i.1 →
        (blandMDP n hn).policyValue π' (Sum.inl (.a i)) ≤
          (blandMDP n hn).policyValue π' (Sum.inl .t)) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π' := oddAfterPhase6Prefix n hn x hx1 hodd k hk
  have hab : ∀ w : BlandVertex n, IsAbove (luz x) w →
      π' w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [oddAfterPhase6Prefix_eq]; cases w with
    | t => exact False.elim hw
    | d | s =>
      dsimp only; rw [oddAfterPhase5_eq, ite_eq_right (by simp), oddAfterPhase4_eq,
        ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
    | a i =>
      change luz x < i.1 at hw; dsimp only
      have hne1 : BlandVertex.a i ≠ .a ⟨luz x - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hne2 : ¬ ∃ j : Fin n, j.1 < luz x - 1 ∧ BlandVertex.a i = .a j := by
        rintro ⟨j, _, h⟩; obtain rfl := BlandVertex.a.inj h; omega
      have hne3 : i ≠ ⟨luz x, hln⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [oddAfterPhase5_eq, ite_eq_right hne1, oddAfterPhase4_eq, ite_eq_right hne2,
        oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp [hne3])]
    | b i =>
      change luz x ≤ i.1 at hw; dsimp only
      rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
        oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
      simp
  have ht_eq : π' .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    rw [oddAfterPhase5_eq, ite_eq_right (by simp), oddAfterPhase4_eq,
      ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
  have ha_eq : π' (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    have hne : BlandVertex.a ⟨luz x, hln⟩ ≠ .a ⟨luz x - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [oddAfterPhase5_eq, ite_eq_right hne, oddAfterPhase4_eq,
      ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega), oddAfterPhase3_eq]
    simp
  exact oddPhase_above_values hn hx1 hodd hwu hab ht_eq ha_eq

/-- `oddAfterPhase6Prefix` is weak unichain for `k ≤ luz x - 2`. -/
lemma oddAfterPhase6Prefix_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 2) :
    (blandMDP n hn).IsWeakUnichain (oddAfterPhase6Prefix n hn x hx1 hodd k hk) := by
  have hrec : ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ luz x - 2) → luz x - 2 - k = d →
      (blandMDP n hn).IsWeakUnichain (oddAfterPhase6Prefix n hn x hx1 hodd k hk) := by
    intro d; induction d with
    | zero =>
      intro k hk hd
      have heq : k = luz x - 2 := by omega
      subst heq; rw [oddAfterPhase6Prefix_self]; exact oddAfterPhase5_isWeakUnichain hn hx1 hodd
    | succ d ih =>
      intro k hk hd
      have hk_lt : k < luz x - 2 := by omega
      have hwu_next := ih (k + 1) hk_lt (by omega)
      let π' := oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk_lt
      have hlpos := luz_pos_of_odd hodd
      have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
      have hup := oddAfterPhase6Prefix_above_values hn hx1 hodd hwu_next
      dsimp only at hup; obtain ⟨_, hva_l, hvt, _⟩ := hup
      let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
        (Sum.inl (.b ⟨luz x, hln⟩))
      have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hwu_next
      have ha_k1 : π' (.a ⟨k + 1, by omega⟩) = Sum.inl .t := by
        rw [oddAfterPhase6Prefix_eq]; dsimp only
        rw [oddAfterPhase5_eq, ite_eq_right (by simp [Fin.ext_iff]; omega), oddAfterPhase4_eq,
          ite_eq_left ⟨⟨k + 1, by omega⟩, by dsimp; omega, rfl⟩]
      have hval_ak1 : (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨k + 1, by omega⟩)) =
          (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (k + 2) + 5 / 4 + B₀ := by
        have h := hb_σ.agent_eq (.a ⟨k + 1, by omega⟩)
        rw [ha_k1, reward_board, hvt] at h; dsimp at h; linarith
      have hb_k : π' (.b ⟨k, by omega⟩) = Sum.inl (aNext ⟨k, by omega⟩) := by
        rw [oddAfterPhase6Prefix_eq]; dsimp only
        rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
          oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 ⟨k, by omega⟩ (by dsimp; omega) |>.2
      have hval_bk : (blandMDP n hn).policyValue π' (Sum.inl (.b ⟨k, by omega⟩)) =
          (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (k + 2) + 5 / 4 + B₀ := by
        have h := hb_σ.agent_eq (.b ⟨k, by omega⟩)
        rw [hb_k, reward_leave, zero_add, aNext_of_lt (by dsimp; omega), hval_ak1] at h; exact h
      have hval_b_ge : ∀ m : ℕ, ∀ j : Fin n, k + 1 ≤ j.1 → j.1 ≤ luz x - 2 →
          luz x - 2 - j.1 = m → (blandMDP n hn).policyValue π' (Sum.inl (.b j)) =
            (2 : ℝ) ^ (luz x + 1) + (3 / 4 : ℝ) * ((luz x - 2 - j.1 : ℕ) : ℝ) + B₀ := by
        intro m; induction m with
        | zero =>
          intro j _ hj2 hm
          have hjeq : j = ⟨luz x - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hb_act : π' (.b j) = Sum.inl (aNext j) := by
            rw [oddAfterPhase6Prefix_eq]; dsimp only
            rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
              oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
            simp only [reduceCtorEq, ↓reduceIte]
            rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
            exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
          have ha_p : π' (.a ⟨luz x - 1, by omega⟩) = Sum.inl (aNext ⟨luz x - 1, by omega⟩) := by
            rw [oddAfterPhase6Prefix_eq]; dsimp only; rw [oddAfterPhase5_eq, ite_eq_left rfl]
          have ha_p_val : (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨luz x - 1, by omega⟩)) =
              (2 : ℝ) ^ (luz x + 1) + B₀ := by
            have h := hb_σ.agent_eq (.a ⟨luz x - 1, by omega⟩)
            rw [ha_p, reward_skip, zero_add, aNext_of_lt (by dsimp; omega),
              show (⟨luz x - 1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
              hva_l] at h
            exact h
          have hb_j := hb_σ.agent_eq (.b j)
          rw [hb_act, reward_leave, zero_add, aNext_of_lt (by omega),
            show (⟨j.1 + 1, _⟩ : Fin n) = ⟨luz x - 1, by omega⟩ from
              Fin.ext (by dsimp; rw [hjeq]; dsimp; omega),
            ha_p_val] at hb_j
          rw [hb_j, hm, Nat.cast_zero, mul_zero, add_zero]
        | succ m ihm =>
          intro j hjk hj2 hm
          have hba : π' (.b j) = Sum.inl (bNext j) := by
            rw [oddAfterPhase6Prefix_eq]; simp [hjk, show j.1 < luz x - 2 by omega]
          have hrec := ihm ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega)
          have hb_j := hb_σ.agent_eq (.b j)
          rw [hba, reward_stay, bNext_of_lt (by omega), hrec] at hb_j
          have hcast : ((luz x - 2 - j.1 : ℕ) : ℝ) =
              ((luz x - 2 - (⟨j.1 + 1, by omega⟩ : Fin n).1 : ℕ) : ℝ) + 1 := by
            dsimp; rw [show luz x - 2 - j.1 = (luz x - 2 - (j.1 + 1)) + 1 by omega, Nat.cast_add,
              Nat.cast_one]
          rw [hb_j, hcast]; ring
      have hval_bk1 := hval_b_ge (luz x - 2 - (k + 1)) ⟨k + 1, by omega⟩ le_rfl (by dsimp; omega)
        rfl
      have himp : (blandMDP n hn).IsImprovingSwitch π' (.b ⟨k, by omega⟩)
          (Sum.inl (bNext ⟨k, by omega⟩)) := by
        rw [MDP.isImprovingSwitch_iff]; refine ⟨stay_mem_agentEdges _, ?_⟩
        rw [MDP.reducedCost_def, reward_stay, bNext_of_lt (by dsimp; omega), hval_bk1, hval_bk]
        have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
          have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ k + 2)
          norm_num at hp; exact hp
        have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((luz x - 2 - (k + 1) : ℕ) : ℝ) := by positivity
        linarith
      rw [oddAfterPhase6Prefix_step n hn x hx1 hodd hk_lt]
      exact isWeakUnichain_applySwitch_blandMDP hwu_next himp
  exact hrec (luz x - 2 - k) k hk rfl

/-- `oddAfterPhase6` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase6_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase6 n hn x hx1 hodd) := by
  have heq : oddAfterPhase6 n hn x hx1 hodd =
      oddAfterPhase6Prefix n hn x hx1 hodd 0 (Nat.zero_le _) := by
    ext w; rw [oddAfterPhase6_eq, oddAfterPhase6Prefix_eq]; cases w <;> simp
  rw [heq]; exact oddAfterPhase6Prefix_isWeakUnichain hn hx1 hodd 0 (Nat.zero_le _)

private lemma isBlandStep_odd_of_bounds {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hwu : (blandMDP n hn).IsWeakUnichain π) {u : BlandVertex n}
    {v : BlandVertex n ⊕ Empty} (himp : (blandMDP n hn).IsImprovingSwitch π u v)
    (ht_le : ∀ j : Fin n,
      (blandMDP n hn).policyValue π (Sum.inl (.a j)) ≤
        (blandMDP n hn).policyValue π (Sum.inl .t))
    (ha : ∀ r : Fin n, ∀ v' (h' : (blandMDP n hn).IsImprovingSwitch π (.a r) v'),
      blandOrder n hn ⟨(.a r, v'), h'.mem_agentEdges⟩ <
        blandOrder n hn ⟨(u, v), himp.mem_agentEdges⟩ → False)
    (hb : ∀ r : Fin n, ∀ v' (h' : (blandMDP n hn).IsImprovingSwitch π (.b r) v'),
      blandOrder n hn ⟨(.b r, v'), h'.mem_agentEdges⟩ <
        blandOrder n hn ⟨(u, v), himp.mem_agentEdges⟩ → False) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn) π
      ((blandMDP n hn).applySwitch π u v himp.mem_agentEdges) :=
  isBlandStep_of_min himp fun u' v' himp' he ↦ by
    cases u' with
    | d | s =>
      rcases not_isImprovingSwitch_d_or_s hwu v' with ⟨hd, hs⟩
      first | exact hd himp' | exact hs himp'
    | t =>
      obtain ⟨j, rfl⟩ := (mem_agentEdges_t_iff v').mp himp'.mem_agentEdges
      have hpos := himp'.reducedCost_pos
      rw [MDP.reducedCost_def, reward_travel, zero_add] at hpos
      linarith [ht_le j]
    | a r => exact False.elim (ha r v' himp' he)
    | b r => exact False.elim (hb r v' himp' he)

private lemma four_le_two_pow_add_two (r : ℕ) : (4 : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ r + 2)
  norm_num at hp; exact hp

private lemma two_pow_add_three (r : ℕ) : (2 : ℝ) ^ (r + 3) = 2 * (2 : ℝ) ^ (r + 2) := by
  rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]; ring

/-- Single step of Phase 4 (`board(k)`) is a valid Bland step. -/
lemma oddPhase4Prefix_step_isBlandStep {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) {k : ℕ} (hk : k + 1 ≤ luz x - 1) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase4Prefix n hn x hx1 hodd k (by omega))
      (oddAfterPhase4Prefix n hn x hx1 hodd (k + 1) hk) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let πk := oddAfterPhase4Prefix n hn x hx1 hodd k (by omega)
  have hwu := oddAfterPhase4Prefix_isWeakUnichain hn hx1 hodd k (by omega)
  let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
    (Sum.inl (.b ⟨luz x, hln⟩))
  have hab : ∀ w : BlandVertex n, IsAbove (luz x) w →
      πk w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [oddAfterPhase4Prefix_eq]
    have hnex : ¬ ∃ j : Fin n, j.1 < k ∧ w = .a j := by
      rintro ⟨j, _, rfl⟩; change luz x < j.1 at hw; omega
    rw [ite_eq_right (fun h ↦ absurd h hnex), oddAfterPhase3_eq]
    cases w with
    | t => exact False.elim hw
    | d | s | b _ => simp
    | a j =>
      have hne : j ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; change luz x < luz x at hw; omega
      simp [hne]
  have ht_eq : πk .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
    simp
  have ha_eq : πk (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
      oddAfterPhase3_eq]; simp
  have hup := oddPhase_above_values hn hx1 hodd hwu hab ht_eq ha_eq; dsimp only at hup
  obtain ⟨hvb, hva_l, hvt, ha_above_le⟩ := hup
  have hval_ge : ∀ m : ℕ, ∀ j : Fin n, k ≤ j.1 → j.1 < luz x → luz x - j.1 = m →
      (blandMDP n hn).policyValue πk (Sum.inl (.a j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + (3 / 4 + B₀) := by
    intro m; induction m with
    | zero => intro j _ hjl hm; omega
    | succ m ihm =>
      intro j hkj hjl hm
      have hba : πk (.a j) = Sum.inl (.b j) := by
        rw [oddAfterPhase4Prefix_eq, ite_eq_right (by
            rintro ⟨r, hr, h⟩; obtain rfl := BlandVertex.a.inj h; omega),
          oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp [Fin.ext_iff]; omega)]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
        exact canonicalPolicy_a_enter (bitOf_of_lt_luz hjl)
      have hbell_a := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.a j)
      rw [hba, reward_enter] at hbell_a
      by_cases hj_last : j.1 = luz x - 1
      · have hbb : πk (.b j) = Sum.inl (bNext j) := by
          rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
            oddAfterPhase3_eq]
          simp only [reduceCtorEq, ↓reduceIte,
            show j = ⟨luz x - 1, by omega⟩ from Fin.ext hj_last]
          exact oddAfterPhase2_b_pred n hn x hx1 hodd
        have hbell_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.b j)
        rw [hbb, reward_stay, bNext_of_lt (by omega),
          show (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
          hvb] at hbell_b
        have hp2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
          rw [← show j.1 + 1 = luz x by omega, pow_succ]; ring
        linarith
      · have hbb : πk (.b j) = Sum.inl (aNext j) := by
          rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
            oddAfterPhase3_eq]
          simp only [reduceCtorEq, ↓reduceIte]
          rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
          exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
        have hbell_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.b j)
        rw [hbb, reward_leave, zero_add, aNext_of_lt (by omega)] at hbell_b
        have hrec := ihm ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
          rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
        dsimp at hrec; linarith
  have hval_a_lt : ∀ j : Fin n, j.1 < k →
      (blandMDP n hn).policyValue πk (Sum.inl (.a j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + 5 / 4 + B₀ := fun j hj ↦ by
    have hba : πk (.a j) = Sum.inl .t := by rw [oddAfterPhase4Prefix_eq, ite_eq_left ⟨j, hj, rfl⟩]
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.a j)
    rw [hba, reward_board, hvt] at hbell; linarith
  have hval_b_lt : ∀ j : Fin n, j.1 < k →
      (blandMDP n hn).policyValue πk (Sum.inl (.b j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 2) +
          (if j.1 + 1 < k then 5 / 4 else 3 / 4) + B₀ := fun j hj ↦ by
    have hbb : πk (.b j) = Sum.inl (aNext j) := by
      rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
      simp only [reduceCtorEq, ↓reduceIte]
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
      exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.b j)
    rw [hbb, reward_leave, zero_add, aNext_of_lt (by omega)] at hbell
    split_ifs with hj1
    · rw [hval_a_lt ⟨j.1 + 1, by omega⟩ hj1] at hbell; exact hbell
    · have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin n).1 = k := by dsimp; omega
      rw [hval_ge (luz x - k) ⟨j.1 + 1, by omega⟩ hj_eq.ge (by dsimp; omega) (by dsimp; omega),
        show (⟨j.1 + 1, by omega⟩ : Fin n).1 + 1 = j.1 + 2 from rfl] at hbell
      dsimp only [B₀] at *; linarith
  let idx : Fin n := ⟨k, by omega⟩
  have ha_idx := hval_ge (luz x - k) idx le_rfl (by dsimp [idx]; omega) rfl
  have himp : (blandMDP n hn).IsImprovingSwitch πk (.a idx) (Sum.inl .t) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨board_mem_agentEdges idx, ?_⟩
    rw [MDP.reducedCost_def, reward_board, hvt, ha_idx]; dsimp only [idx, B₀]; linarith
  have ht_le : ∀ j : Fin n,
      (blandMDP n hn).policyValue πk (Sum.inl (.a j)) ≤
        (blandMDP n hn).policyValue πk (Sum.inl .t) := fun j ↦ by
    by_cases hjk : j.1 < k
    · rw [hval_a_lt j hjk, hvt]
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow; linarith
    · by_cases hjl : j.1 < luz x
      · rw [hval_ge (luz x - j.1) j (Nat.le_of_not_lt hjk) hjl rfl, hvt]
        have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at hpow; linarith
      · rcases eq_or_lt_of_le (Nat.le_of_not_lt hjl) with heq | hgt
        · rw [show j = ⟨luz x, hln⟩ from Fin.ext heq.symm, hva_l, hvt]
        · exact ha_above_le j hgt
  have hstep := isBlandStep_odd_of_bounds hwu himp ht_le
    (fun r v' himp' he ↦ by
      have hrk : r.1 ≤ k := Nat.lt_succ_iff.mp (r_lt_of_lt_n_add_one himp' (k + 1) (by
        rw [blandOrder_board idx] at he; dsimp [idx] at he; omega) r (Or.inl rfl))
      rcases eq_or_lt_of_le hrk with hr_eq | hrl
      · obtain rfl : r = idx := Fin.ext hr_eq
        have ha_act : πk (.a idx) = Sum.inl (.b idx) := by
          rw [oddAfterPhase4Prefix_eq, ite_eq_right (by
              rintro ⟨j, hj, h⟩; cases h; dsimp [idx] at hj; omega),
            oddAfterPhase3_eq, ite_eq_right (by simp),
            ite_eq_right (by simp [Fin.ext_iff]; omega)]
          rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
          exact canonicalPolicy_a_enter (bitOf_of_lt_luz (by dsimp [idx]; omega))
        rcases (mem_agentEdges_a_iff idx v').mp himp'.mem_agentEdges with rfl | rfl | rfl
        · exact not_isImprovingSwitch_of_active hwu ha_act himp'
        · have hpos := himp'.reducedCost_pos
          rw [MDP.reducedCost_def, reward_skip, zero_add, ha_idx,
            aNext_of_lt (by dsimp [idx]; omega),
            hval_ge (luz x - (k + 1)) ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) rfl]
            at hpos
          have hp2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          dsimp only [idx, B₀] at hpos hp2; linarith
        · rw [blandOrder_board idx] at he; exact lt_irrefl _ he
      · refine not_isImprovingSwitch_a_board hwu r
          (by rw [oddAfterPhase4Prefix_eq, ite_eq_left ⟨r, hrl, rfl⟩]) ?_ ?_ v' himp'
        · rw [hval_a_lt r hrl, hval_b_lt r hrl]
          have hp2 : (2 : ℝ) ^ (r.1 + 2) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
            rw [show r.1 + 2 = (r.1 + 1) + 1 by omega, pow_succ]; ring
          split_ifs <;> linarith
        · rw [hval_a_lt r hrl, aNext_of_lt (by omega)]
          have hp2 : (2 : ℝ) ^ (r.1 + 2) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
            rw [show r.1 + 2 = (r.1 + 1) + 1 by omega, pow_succ]; ring
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (r.1 + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 0 ≤ r.1 + 1)
          by_cases h1 : r.1 + 1 < k
          · rw [hval_a_lt ⟨r.1 + 1, by omega⟩ h1]; dsimp; linarith
          · have hr_eq : (⟨r.1 + 1, by omega⟩ : Fin n).1 = k := by dsimp; omega
            rw [hval_ge (luz x - k) ⟨r.1 + 1, by omega⟩ hr_eq.ge (by dsimp; omega)
              (by dsimp; omega),
              show (⟨r.1 + 1, by omega⟩ : Fin n).1 + 1 = r.1 + 2 from rfl]
            dsimp only [B₀] at *; linarith)
    (fun r v' himp' he ↦ by
      have hrk : r.1 < k := by
        have := (blandOrder_b_bounds himp'.mem_agentEdges).1
        rw [blandOrder_board idx] at he; dsimp [idx] at he; omega
      have hb_act : πk (.b r) = Sum.inl (aNext r) := by
        rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 r (by omega) |>.2
      refine not_isImprovingSwitch_b_leave hwu r hb_act ?_ v' himp'
      rw [hval_b_lt r hrk, bNext_of_lt (by omega)]
      have hpow := four_le_two_pow_add_two r.1
      have hp3 := two_pow_add_three r.1
      by_cases h1 : r.1 + 1 < k
      · rw [hval_b_lt ⟨r.1 + 1, by omega⟩ h1]; dsimp; split_ifs <;> linarith
      · have hr_eq : r.1 + 1 = k := by omega
        have ha_k1 : (blandMDP n hn).policyValue πk (Sum.inl (.b ⟨r.1 + 1, by omega⟩)) =
            (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (r.1 + 3) + 3 / 4 + B₀ := by
          by_cases hk_last : k = luz x - 1
          · omega
          · have hbb : πk (.b ⟨r.1 + 1, by omega⟩) = Sum.inl (aNext ⟨r.1 + 1, by omega⟩) := by
              rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
                oddAfterPhase3_eq]
              simp only [reduceCtorEq, ↓reduceIte]
              rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
                (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
              exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 ⟨r.1 + 1, by omega⟩
                (by dsimp; omega) |>.2
            have hb_j := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq
              (.b ⟨r.1 + 1, by omega⟩)
            rw [hbb, reward_leave, zero_add, aNext_of_lt (by dsimp; omega),
              hval_ge (luz x - (k + 1)) ⟨r.1 + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                (by dsimp; omega)] at hb_j
            rw [hb_j]; dsimp; rw [show r.1 + 2 + 1 = r.1 + 3 by omega]; ring
        rw [ha_k1]; simp [h1]; linarith)
  rw [oddAfterPhase4Prefix_succ n hn x hx1 hodd hk]; exact hstep

/-- Phase 5 (`skip(ℓ - 1)`) is a valid Bland step, and `skip(ℓ - 1)` has strictly higher reduced
cost than `board(ℓ - 1)` (Observation 15). -/
lemma oddAfterPhase5_isBlandStep {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase4 n hn x hx1 hodd) (oddAfterPhase5 n hn x hx1 hodd) ∧
    (blandMDP n hn).reducedCost (oddAfterPhase4 n hn x hx1 hodd)
        (.a ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩) (Sum.inl .t) <
      (blandMDP n hn).reducedCost (oddAfterPhase4 n hn x hx1 hodd)
        (.a ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩)
        (Sum.inl (aNext ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩)) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₄ := oddAfterPhase4 n hn x hx1 hodd
  have hwu := oddAfterPhase4_isWeakUnichain hn hx1 hodd
  let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
    (Sum.inl (.b ⟨luz x, hln⟩))
  have hab : ∀ w : BlandVertex n, IsAbove (luz x) w →
      π₄ w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [oddAfterPhase4_eq]
    have hnex : ¬ ∃ j : Fin n, j.1 < luz x - 1 ∧ w = .a j := by
      rintro ⟨j, _, rfl⟩; change luz x < j.1 at hw; omega
    rw [ite_eq_right (fun h ↦ absurd h hnex), oddAfterPhase3_eq]
    cases w with
    | t => exact False.elim hw
    | d | s | b _ => simp
    | a j =>
      have hne : j ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; change luz x < luz x at hw; omega
      simp [hne]
  have ht_eq : π₄ .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
  have ha_eq : π₄ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
      oddAfterPhase3_eq]; simp
  have hup := oddPhase_above_values hn hx1 hodd hwu hab ht_eq ha_eq; dsimp only at hup
  obtain ⟨hvb, hva_l, hvt, ha_above_le⟩ := hup
  let pred : Fin n := ⟨luz x - 1, by omega⟩
  have ha_pred_act : π₄ (.a pred) = Sum.inl (.b pred) := by
    rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp [pred] at hj; omega),
      oddAfterPhase3_eq, ite_eq_right (by simp),
      ite_eq_right (by simp [pred, Fin.ext_iff]; omega)]
    rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
    exact canonicalPolicy_a_enter (bitOf_of_lt_luz (by dsimp [pred]; omega))
  have hval_bpred : (blandMDP n hn).policyValue π₄ (Sum.inl (.b pred)) = 3 / 4 + B₀ := by
    have hb_act : π₄ (.b pred) = Sum.inl (bNext pred) := by
      rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
      simp only [reduceCtorEq, ↓reduceIte]; exact oddAfterPhase2_b_pred n hn x hx1 hodd
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.b pred)
    rw [hb_act, reward_stay, bNext_of_lt (show pred.1 + 1 < n by dsimp [pred]; omega),
      show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp [pred]; omega),
      hvb] at hbell
    exact hbell
  have hval_apred : (blandMDP n hn).policyValue π₄ (Sum.inl (.a pred)) =
      (2 : ℝ) ^ luz x + 3 / 4 + B₀ := by
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.a pred)
    rw [ha_pred_act, reward_enter, show pred.1 + 1 = luz x by dsimp [pred]; omega, hval_bpred]
      at hbell
    linarith
  have hval_a_lt : ∀ j : Fin n, j.1 < luz x - 1 →
      (blandMDP n hn).policyValue π₄ (Sum.inl (.a j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + 5 / 4 + B₀ := fun j hj ↦ by
    have hba : π₄ (.a j) = Sum.inl .t := by rw [oddAfterPhase4_eq, ite_eq_left ⟨j, hj, rfl⟩]
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.a j)
    rw [hba, reward_board, hvt] at hbell; linarith
  have hval_b_lt : ∀ j : Fin n, j.1 < luz x - 1 →
      (blandMDP n hn).policyValue π₄ (Sum.inl (.b j)) =
        if j.1 + 1 < luz x - 1 then (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 2) + 5 / 4 + B₀
        else (2 : ℝ) ^ luz x + 3 / 4 + B₀ := fun j hj ↦ by
    have hbb : π₄ (.b j) = Sum.inl (aNext j) := by
      rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
      simp only [reduceCtorEq, ↓reduceIte]
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
      exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j hj |>.2
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu).agent_eq (.b j)
    rw [hbb, reward_leave, zero_add, aNext_of_lt (by omega)] at hbell
    split_ifs with hj1
    · rw [hval_a_lt ⟨j.1 + 1, by omega⟩ hj1] at hbell; exact hbell
    · rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = pred from Fin.ext (by dsimp [pred]; omega),
        hval_apred] at hbell
      exact hbell
  have hrc_skip : (blandMDP n hn).reducedCost π₄ (.a pred) (Sum.inl (aNext pred)) =
      (2 : ℝ) ^ luz x - 3 / 4 := by
    rw [MDP.reducedCost_def, reward_skip, zero_add, aNext_of_lt (show pred.1 + 1 < n by
      dsimp [pred]; omega), show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
      Fin.ext (by dsimp [pred]; omega), hva_l, hval_apred,
      show (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x by rw [pow_succ]; ring]
    ring
  have hrc_board : (blandMDP n hn).reducedCost π₄ (.a pred) (Sum.inl .t) = 1 / 2 := by
    rw [MDP.reducedCost_def, reward_board, show pred.1 + 1 = luz x by dsimp [pred]; omega,
      hvt, hval_apred,
      show (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x by rw [pow_succ]; ring]
    ring
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ luz x := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlpos
  have himp : (blandMDP n hn).IsImprovingSwitch π₄ (.a pred) (Sum.inl (aNext pred)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨skip_mem_agentEdges pred, ?_⟩; linarith
  have ht_le : ∀ j : Fin n,
      (blandMDP n hn).policyValue π₄ (Sum.inl (.a j)) ≤
        (blandMDP n hn).policyValue π₄ (Sum.inl .t) := fun j ↦ by
    by_cases hjp : j.1 < luz x - 1
    · rw [hval_a_lt j hjp, hvt]
      have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hp; linarith
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hjp) with heq | hgt
      · rw [show j = pred from Fin.ext (by dsimp [pred]; omega), hval_apred, hvt,
          show (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x by rw [pow_succ]; ring]
        linarith
      · rcases eq_or_lt_of_le (show luz x ≤ j.1 by omega) with heql | hgtl
        · rw [show j = ⟨luz x, hln⟩ from Fin.ext heql.symm, hva_l, hvt]
        · exact ha_above_le j hgtl
  have hstep := isBlandStep_odd_of_bounds hwu himp ht_le
    (fun r v' himp' he ↦ by
      have hrl : r.1 ≤ luz x - 1 := by
        have hlt := r_lt_of_lt_n_add_one himp' (luz x) (by
          rw [blandOrder_skip pred] at he; dsimp [pred] at he; omega) r (Or.inl rfl)
        omega
      rcases eq_or_lt_of_le hrl with hrp | hrlt
      · obtain rfl : r = pred := Fin.ext hrp
        rcases (mem_agentEdges_a_iff pred v').mp himp'.mem_agentEdges with rfl | rfl | rfl
        · exact not_isImprovingSwitch_of_active hwu ha_pred_act himp'
        · rw [blandOrder_skip pred] at he; exact lt_irrefl _ he
        · rw [blandOrder_board pred, blandOrder_skip pred] at he; omega
      · refine not_isImprovingSwitch_a_board hwu r
          (by rw [oddAfterPhase4_eq, ite_eq_left ⟨r, hrlt, rfl⟩]) ?_ ?_ v' himp'
        · rw [hval_a_lt r hrlt, hval_b_lt r hrlt]
          have hp2 : (2 : ℝ) ^ (r.1 + 2) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
            rw [show r.1 + 2 = (r.1 + 1) + 1 by omega, pow_succ]; ring
          have hp3 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
          split_ifs with h1
          · linarith
          · rw [show r.1 + 2 = luz x by omega] at hp2; linarith
        · rw [hval_a_lt r hrlt, aNext_of_lt (by omega)]
          have hp2 : (2 : ℝ) ^ (r.1 + 2) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
            rw [show r.1 + 2 = (r.1 + 1) + 1 by omega, pow_succ]; ring
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r.1 + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 0 ≤ r.1 + 1)
          by_cases h1 : r.1 + 1 < luz x - 1
          · rw [hval_a_lt ⟨r.1 + 1, by omega⟩ h1]; dsimp; linarith
          · rw [show (⟨r.1 + 1, by omega⟩ : Fin n) = pred from
              Fin.ext (by dsimp [pred]; omega), hval_apred]
            have hp3 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
            rw [show r.1 + 2 = luz x by omega] at hp2; linarith)
    (fun r v' himp' he ↦ by
      have hrlt : r.1 < luz x - 1 := by
        have := (blandOrder_b_bounds himp'.mem_agentEdges).1
        rw [blandOrder_skip pred] at he; dsimp [pred] at he; omega
      have hb_act : π₄ (.b r) = Sum.inl (aNext r) := by
        rw [oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 r hrlt |>.2
      refine not_isImprovingSwitch_b_leave hwu r hb_act ?_ v' himp'
      rw [hval_b_lt r hrlt, bNext_of_lt (by omega)]
      have hpow := four_le_two_pow_add_two r.1
      have hp3 := two_pow_add_three r.1
      split_ifs with h1
      · rw [hval_b_lt ⟨r.1 + 1, by omega⟩ h1]; dsimp; split_ifs with h2
        · linarith
        · have hp_l : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
          rw [show r.1 + 3 = luz x by omega] at hp3; linarith
      · rw [show (⟨r.1 + 1, by omega⟩ : Fin n) = pred from Fin.ext (by dsimp [pred]; omega),
          hval_bpred]
        have hp_l : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
        have hp_r : (2 : ℝ) ^ luz x = (2 : ℝ) ^ (r.1 + 2) := by rw [show r.1 + 2 = luz x by omega]
        linarith)
  rw [oddAfterPhase5_eq_applySwitch]; exact ⟨hstep, by rw [hrc_board, hrc_skip]; linarith⟩

/-- Single step of Phase 6 (`stay(k)` for `k < luz x - 2`) is a valid Bland step. -/
lemma oddPhase6Prefix_step_isBlandStep {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) {k : ℕ} (hk : k < luz x - 2) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk)
      (oddAfterPhase6Prefix n hn x hx1 hodd k (by omega)) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π' := oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk
  have hwu := oddAfterPhase6Prefix_isWeakUnichain hn hx1 hodd (k + 1) hk
  let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
    (Sum.inl (.b ⟨luz x, hln⟩))
  have hup := oddAfterPhase6Prefix_above_values hn hx1 hodd hwu; dsimp only at hup
  obtain ⟨_, hva_l, hvt, ha_above_le⟩ := hup
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hwu
  have ha_act_lt : ∀ j : Fin n, j.1 < luz x - 1 → π' (.a j) = Sum.inl .t := fun j hj ↦ by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    rw [oddAfterPhase5_eq, ite_eq_right (by simp [Fin.ext_iff]; omega), oddAfterPhase4_eq,
      ite_eq_left ⟨j, hj, rfl⟩]
  have hval_a_lt : ∀ j : Fin n, j.1 < luz x - 1 →
      (blandMDP n hn).policyValue π' (Sum.inl (.a j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + 5 / 4 + B₀ := fun j hj ↦ by
    have h := hb_σ.agent_eq (.a j); rw [ha_act_lt j hj, reward_board, hvt] at h; linarith
  have ha_p : π' (.a ⟨luz x - 1, by omega⟩) = Sum.inl (aNext ⟨luz x - 1, by omega⟩) := by
    rw [oddAfterPhase6Prefix_eq]; dsimp only; rw [oddAfterPhase5_eq, ite_eq_left rfl]
  have hval_apred : (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨luz x - 1, by omega⟩)) =
      (2 : ℝ) ^ (luz x + 1) + B₀ := by
    have h := hb_σ.agent_eq (.a ⟨luz x - 1, by omega⟩)
    rw [ha_p, reward_skip, zero_add, aNext_of_lt (by dsimp; omega),
      show (⟨luz x - 1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
      hva_l] at h
    exact h
  have hb_act_le : ∀ j : Fin n, j.1 ≤ k → π' (.b j) = Sum.inl (aNext j) := fun j hjk ↦ by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
    simp only [reduceCtorEq, ↓reduceIte]
    rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
  have hval_b_le : ∀ j : Fin n, j.1 ≤ k →
      (blandMDP n hn).policyValue π' (Sum.inl (.b j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 2) + 5 / 4 + B₀ := fun j hjk ↦ by
    have h := hb_σ.agent_eq (.b j)
    rw [hb_act_le j hjk, reward_leave, zero_add, aNext_of_lt (by omega),
      hval_a_lt ⟨j.1 + 1, by omega⟩ (by dsimp; omega)] at h
    exact h
  have hval_b_ge : ∀ m : ℕ, ∀ j : Fin n, k + 1 ≤ j.1 → j.1 ≤ luz x - 2 → luz x - 2 - j.1 = m →
      (blandMDP n hn).policyValue π' (Sum.inl (.b j)) =
        (2 : ℝ) ^ (luz x + 1) + (3 / 4 : ℝ) * ((luz x - 2 - j.1 : ℕ) : ℝ) + B₀ := by
    intro m; induction m with
    | zero =>
      intro j _ hj2 hm
      have hjeq : j = ⟨luz x - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb_act : π' (.b j) = Sum.inl (aNext j) := by
        rw [oddAfterPhase6Prefix_eq]; dsimp only
        rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
          oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
      have hb_j := hb_σ.agent_eq (.b j)
      rw [hb_act, reward_leave, zero_add, aNext_of_lt (by omega),
        show (⟨j.1 + 1, _⟩ : Fin n) = ⟨luz x - 1, by omega⟩ from
          Fin.ext (by dsimp; rw [hjeq]; dsimp; omega),
        hval_apred] at hb_j
      rw [hb_j, hm, Nat.cast_zero, mul_zero, add_zero]
    | succ m ihm =>
      intro j hjk hj2 hm
      have hba : π' (.b j) = Sum.inl (bNext j) := by
        rw [oddAfterPhase6Prefix_eq]; simp [hjk, show j.1 < luz x - 2 by omega]
      have hrec := ihm ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      have hb_j := hb_σ.agent_eq (.b j)
      rw [hba, reward_stay, bNext_of_lt (by omega), hrec] at hb_j
      have hcast : ((luz x - 2 - j.1 : ℕ) : ℝ) =
          ((luz x - 2 - (⟨j.1 + 1, by omega⟩ : Fin n).1 : ℕ) : ℝ) + 1 := by
        dsimp; rw [show luz x - 2 - j.1 = (luz x - 2 - (j.1 + 1)) + 1 by omega,
          Nat.cast_add, Nat.cast_one]
      rw [hb_j, hcast]; ring
  let idx : Fin n := ⟨k, by omega⟩
  have hval_bk := hval_b_le idx le_rfl
  have hval_bk1 := hval_b_ge (luz x - 2 - (k + 1)) ⟨k + 1, by omega⟩ le_rfl (by dsimp; omega) rfl
  have himp : (blandMDP n hn).IsImprovingSwitch π' (.b idx) (Sum.inl (bNext idx)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨stay_mem_agentEdges _, ?_⟩
    rw [MDP.reducedCost_def, reward_stay, bNext_of_lt (by dsimp [idx]; omega), hval_bk1, hval_bk]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ k + 2)
      norm_num at hp; exact hp
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((luz x - 2 - (k + 1) : ℕ) : ℝ) := by positivity
    dsimp [idx, B₀] at *; linarith
  have ht_le : ∀ j : Fin n,
      (blandMDP n hn).policyValue π' (Sum.inl (.a j)) ≤
        (blandMDP n hn).policyValue π' (Sum.inl .t) := fun j ↦ by
    by_cases hj1 : j.1 < luz x - 1
    · rw [hval_a_lt j hj1, hvt]
      have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hp; linarith
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hj1) with heq | hgt
      · rw [show j = ⟨luz x - 1, by omega⟩ from Fin.ext heq.symm, hval_apred, hvt]
      · rcases eq_or_lt_of_le (show luz x ≤ j.1 by omega) with heql | hgtl
        · rw [show j = ⟨luz x, hln⟩ from Fin.ext heql.symm, hva_l, hvt]
        · exact ha_above_le j hgtl
  have hstep := isBlandStep_odd_of_bounds hwu himp ht_le
    (fun r v' himp' he ↦ by
      have hrk : r.1 ≤ k := Nat.lt_succ_iff.mp (r_lt_of_lt_n_add_one himp' (k + 1) (by
        rw [blandOrder_stay idx] at he; dsimp [idx] at he; omega) r (Or.inl rfl))
      refine not_isImprovingSwitch_a_board hwu r (ha_act_lt r (by omega)) ?_ ?_ v' himp'
      · rw [hval_a_lt r (by omega), hval_b_le r hrk]
        have hp2 : (2 : ℝ) ^ (r.1 + 2) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
          rw [show r.1 + 2 = (r.1 + 1) + 1 by omega, pow_succ]; ring
        linarith
      · rw [hval_a_lt r (by omega), aNext_of_lt (by omega),
          hval_a_lt ⟨r.1 + 1, by omega⟩ (by dsimp; omega)]
        have hp2 : (2 : ℝ) ^ (r.1 + 2) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
          rw [show r.1 + 2 = (r.1 + 1) + 1 by omega, pow_succ]; ring
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r.1 + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 0 ≤ r.1 + 1)
        dsimp; linarith)
    (fun r v' himp' he ↦ by
      have hrk : r.1 ≤ k := by
        have := (blandOrder_b_bounds himp'.mem_agentEdges).1
        rw [blandOrder_stay idx] at he; dsimp [idx] at he; omega
      rcases eq_or_lt_of_le hrk with hr_eq | hrl
      · obtain rfl : r = idx := Fin.ext hr_eq
        rcases (mem_agentEdges_b_iff idx v').mp himp'.mem_agentEdges with rfl | rfl
        · rw [blandOrder_stay idx] at he; exact lt_irrefl _ he
        · exact not_isImprovingSwitch_of_active hwu (hb_act_le idx le_rfl) himp'
      · refine not_isImprovingSwitch_b_leave hwu r (hb_act_le r hrl.le) ?_ v' himp'
        rw [hval_b_le r hrl.le, bNext_of_lt (by omega),
          hval_b_le ⟨r.1 + 1, by omega⟩ (by dsimp; omega)]
        have hpow := four_le_two_pow_add_two r.1
        have hp3 := two_pow_add_three r.1
        dsimp; linarith)
  rw [oddAfterPhase6Prefix_step n hn x hx1 hodd hk]; exact hstep

/-- Phase 7 (`leave(0)` when `luz x = 1`) is a valid Bland step from `oddAfterPhase6` to
`oddAfterPhase7`. -/
lemma oddAfterPhase7_isBlandStep {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hl1 : luz x = 1) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase6 n hn x hx1 hodd) (oddAfterPhase7 n hn x hx1 hodd) := by
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  have h4 : (2 : ℝ) ^ (luz x + 1) = 4 := by rw [hl1]; norm_num
  let π₆ := oddAfterPhase6 n hn x hx1 hodd
  have hwu := oddAfterPhase6_isWeakUnichain hn hx1 hodd
  let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
    (Sum.inl (.b ⟨luz x, hln⟩))
  have hup := oddAfterPhase6Prefix_above_values hn hx1 hodd
    (oddAfterPhase6_eq_prefix0 hn hx1 hodd ▸ hwu)
  simp only [← oddAfterPhase6_eq_prefix0 hn hx1 hodd] at hup
  obtain ⟨hvb, hva_l, hvt, ha_above_le⟩ := hup
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hwu
  have ha0_act : π₆ (.a ⟨0, hn⟩) = Sum.inl (aNext ⟨0, hn⟩) := by
    rw [oddAfterPhase6_eq]; dsimp only; rw [oddAfterPhase5_eq]
    rw [ite_eq_left (by simp [hl1])]; simp [hl1]
  have hval_a0 : (blandMDP n hn).policyValue π₆ (Sum.inl (.a ⟨0, hn⟩)) = 4 + B₀ := by
    have h := hb_σ.agent_eq (.a ⟨0, hn⟩)
    rw [ha0_act, reward_skip, zero_add, aNext_of_lt (by dsimp; omega),
      show (⟨1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega), hva_l, h4] at h
    exact h
  have hb0_act : π₆ (.b ⟨0, hn⟩) = Sum.inl (bNext ⟨0, hn⟩) := by
    rw [oddAfterPhase6_eq]; dsimp only
    rw [ite_eq_right (by omega), oddAfterPhase5_eq, ite_eq_right (by simp),
      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
    simp only [reduceCtorEq, ↓reduceIte,
      show (⟨0, hn⟩ : Fin n) = ⟨luz x - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact oddAfterPhase2_b_pred n hn x hx1 hodd
  have hval_b0 : (blandMDP n hn).policyValue π₆ (Sum.inl (.b ⟨0, hn⟩)) = 3 / 4 + B₀ := by
    have h := hb_σ.agent_eq (.b ⟨0, hn⟩)
    rw [hb0_act, reward_stay, bNext_of_lt (by dsimp; omega),
      show (⟨1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega), hvb] at h
    exact h
  have himp : (blandMDP n hn).IsImprovingSwitch π₆ (.b ⟨0, hn⟩) (Sum.inl (aNext ⟨0, hn⟩)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨leave_mem_agentEdges _, ?_⟩
    rw [MDP.reducedCost_def, reward_leave, zero_add, aNext_of_lt (by dsimp; omega),
      show (⟨1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
      hva_l, hval_b0, h4]
    dsimp only [B₀]; linarith
  have ht_le : ∀ j : Fin n,
      (blandMDP n hn).policyValue π₆ (Sum.inl (.a j)) ≤
        (blandMDP n hn).policyValue π₆ (Sum.inl .t) := fun j ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
    · rw [show j = ⟨0, hn⟩ from Fin.ext hj0.symm, hval_a0, hvt, h4]
    · rcases eq_or_lt_of_le (show 1 ≤ j.1 by omega) with hj1 | hgt1
      · rw [show j = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega), hva_l, hvt]
      · exact ha_above_le j (by omega)
  have hstep := isBlandStep_odd_of_bounds hwu himp ht_le
    (fun r v' himp' he ↦ by
      have hr0 : r = ⟨0, hn⟩ := Fin.ext <| Nat.lt_one_iff.mp <|
        r_lt_of_lt_n_add_one himp' 1 (by rw [blandOrder_leave ⟨0, hn⟩] at he; dsimp at he; omega)
          r (Or.inl rfl)
      subst hr0
      rcases (mem_agentEdges_a_iff ⟨0, hn⟩ v').mp himp'.mem_agentEdges with rfl | rfl | rfl
      · have hpos := himp'.reducedCost_pos
        rw [MDP.reducedCost_def, reward_enter, hval_a0, hval_b0] at hpos
        dsimp only [B₀] at hpos; linarith
      · exact not_isImprovingSwitch_of_active hwu ha0_act himp'
      · have hpos := himp'.reducedCost_pos
        rw [MDP.reducedCost_def, reward_board, hval_a0, hvt, h4] at hpos
        dsimp only [B₀] at hpos; norm_num at hpos)
    (fun r v' himp' he ↦ by
      have hr0 : r = ⟨0, hn⟩ := by
        have := (blandOrder_b_bounds himp'.mem_agentEdges).1
        rw [blandOrder_leave ⟨0, hn⟩] at he; exact Fin.ext (by dsimp at he ⊢; omega)
      subst hr0; rcases (mem_agentEdges_b_iff ⟨0, hn⟩ v').mp himp'.mem_agentEdges with rfl | rfl
      · exact not_isImprovingSwitch_of_active hwu hb0_act himp'
      · rw [blandOrder_leave ⟨0, hn⟩] at he; exact lt_irrefl _ he)
  rw [oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1]; exact hstep

/-- `oddAfterPhase7` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase7_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase7 n hn x hx1 hodd) := by
  by_cases hl1 : luz x = 1
  · have hstep := oddAfterPhase7_isBlandStep hn hx1 hodd hl1
    rw [oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1, MDP.isBlandStep_iff] at hstep
    obtain ⟨u, v, himp, heq, _⟩ := hstep
    rw [oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1, heq]
    exact isWeakUnichain_applySwitch_blandMDP (oddAfterPhase6_isWeakUnichain hn hx1 hodd) himp
  · rw [oddAfterPhase7_eq_phase6 n hn x hx1 hodd hl1]
    exact oddAfterPhase6_isWeakUnichain hn hx1 hodd

/-- Exact classification of every single Bland pivot step executed across Phases 1–7 of
`oddCanonicalSwitches` starting from `canonicalPolicy n hn x`. -/
def OddStepSpec (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1)
    (π : Policy (blandMDP n hn)) (e : (blandMDP n hn).AgentEdge)
    (π' : Policy (blandMDP n hn)) : Prop :=
  (blandMDP n hn).IsBlandStep (blandOrder n hn) π π' ∧
  (blandMDP n hn).IsWeakUnichain π ∧
  (blandMDP n hn).IsWeakUnichain π' ∧
  ((∃ (_ : bitOf x (luz x + 1) = true),
      π = canonicalPolicy n hn x (by omega) ∧
      e = leaveEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ ∧
      π' = oddAfterPhase1 n hn x hx1) ∨
   (∃ (_ : bitOf x (luz x + 1) = true ∨ msb x < luz x),
      π = oddAfterPhase1 n hn x hx1 ∧
      e = stayEdge (hn := hn) ⟨luz x - 1, by
        have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
        have := luz_pos_of_odd hodd; omega⟩ ∧
      π' = oddAfterPhase2 n hn x hx1 hodd) ∨
   (π = oddAfterPhase2 n hn x hx1 hodd ∧
      e = enterEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ ∧
      π' = oddAfterPhase3Enter n hn x hx1 hodd) ∨
   (π = oddAfterPhase3Enter n hn x hx1 hodd ∧
      e = travelEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ ∧
      π' = oddAfterPhase3 n hn x hx1 hodd) ∨
   (∃ (k : ℕ) (hk : k + 1 ≤ luz x - 1),
      π = oddAfterPhase4Prefix n hn x hx1 hodd k (by omega) ∧
      e = boardEdge (hn := hn) ⟨k, by
        have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩ ∧
      π' = oddAfterPhase4Prefix n hn x hx1 hodd (k + 1) hk) ∨
   (π = oddAfterPhase4 n hn x hx1 hodd ∧
      e = skipEdge (hn := hn) ⟨luz x - 1, by
        have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
        have := luz_pos_of_odd hodd; omega⟩ ∧
      π' = oddAfterPhase5 n hn x hx1 hodd) ∨
   (∃ (k : ℕ) (hk : k < luz x - 2),
      π = oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk ∧
      e = stayEdge (hn := hn) ⟨k, by
        have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩ ∧
      π' = oddAfterPhase6Prefix n hn x hx1 hodd k (by omega)) ∨
   (∃ (_ : luz x = 1),
      π = oddAfterPhase6 n hn x hx1 hodd ∧
      e = leaveEdge (hn := hn) ⟨0, hn⟩ ∧
      π' = oddAfterPhase7 n hn x hx1 hodd))

theorem oddStepSpec_iff (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1)
    (π : Policy (blandMDP n hn)) (e : (blandMDP n hn).AgentEdge)
    (π' : Policy (blandMDP n hn)) :
    OddStepSpec n hn x hx1 hodd π e π' ↔
      (blandMDP n hn).IsBlandStep (blandOrder n hn) π π' ∧
      (blandMDP n hn).IsWeakUnichain π ∧
      (blandMDP n hn).IsWeakUnichain π' ∧
      ((∃ (_ : bitOf x (luz x + 1) = true),
          π = canonicalPolicy n hn x (by omega) ∧
          e = leaveEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ ∧
          π' = oddAfterPhase1 n hn x hx1) ∨
       (∃ (_ : bitOf x (luz x + 1) = true ∨ msb x < luz x),
          π = oddAfterPhase1 n hn x hx1 ∧
          e = stayEdge (hn := hn) ⟨luz x - 1, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
            have := luz_pos_of_odd hodd; omega⟩ ∧
          π' = oddAfterPhase2 n hn x hx1 hodd) ∨
       (π = oddAfterPhase2 n hn x hx1 hodd ∧
          e = enterEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ ∧
          π' = oddAfterPhase3Enter n hn x hx1 hodd) ∨
       (π = oddAfterPhase3Enter n hn x hx1 hodd ∧
          e = travelEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ ∧
          π' = oddAfterPhase3 n hn x hx1 hodd) ∨
       (∃ (k : ℕ) (hk : k + 1 ≤ luz x - 1),
          π = oddAfterPhase4Prefix n hn x hx1 hodd k (by omega) ∧
          e = boardEdge (hn := hn) ⟨k, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩ ∧
          π' = oddAfterPhase4Prefix n hn x hx1 hodd (k + 1) hk) ∨
       (π = oddAfterPhase4 n hn x hx1 hodd ∧
          e = skipEdge (hn := hn) ⟨luz x - 1, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
            have := luz_pos_of_odd hodd; omega⟩ ∧
          π' = oddAfterPhase5 n hn x hx1 hodd) ∨
       (∃ (k : ℕ) (hk : k < luz x - 2),
          π = oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk ∧
          e = stayEdge (hn := hn) ⟨k, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩ ∧
          π' = oddAfterPhase6Prefix n hn x hx1 hodd k (by omega)) ∨
       (∃ (_ : luz x = 1),
          π = oddAfterPhase6 n hn x hx1 hodd ∧
          e = leaveEdge (hn := hn) ⟨0, hn⟩ ∧
          π' = oddAfterPhase7 n hn x hx1 hodd)) :=
  Iff.rfl

private lemma applySwitchList_oddPhase4Prefix {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 1) :
    applySwitchList (blandMDP n hn) (oddAfterPhase3 n hn x hx1 hodd)
      (oddPhase4Prefix n hn x hx1 k hk) = oddAfterPhase4Prefix n hn x hx1 hodd k hk := by
  induction k with
  | zero => rw [oddPhase4Prefix_zero, applySwitchList_nil, oddAfterPhase4Prefix_zero]
  | succ k ih =>
    rw [oddPhase4Prefix_succ n hn x hx1 hk, applySwitchList_append, applySwitchList_cons,
      applySwitchList_nil, ih (by omega), oddAfterPhase4Prefix_succ n hn x hx1 hodd hk]
    ext w; simp [boardEdge_val]

private lemma oddPhase4Prefix_traceStepAll {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 1) :
    TraceStepAll (blandMDP n hn) (oddAfterPhase3 n hn x hx1 hodd)
      (oddPhase4Prefix n hn x hx1 k hk) (OddStepSpec n hn x hx1 hodd) := by
  induction k with
  | zero => rw [oddPhase4Prefix_zero]; exact traceStepAll_nil _ _ _
  | succ k ih =>
    rw [oddPhase4Prefix_succ n hn x hx1 hk, traceStepAll_append]
    refine ⟨ih (by omega), ?_⟩
    rw [traceStepAll_singleton, applySwitchList_oddPhase4Prefix hn hx1 hodd k (by omega)]
    have heq : (blandMDP n hn).applySwitch (oddAfterPhase4Prefix n hn x hx1 hodd k (by omega))
        (boardEdge (hn := hn) ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩).1.1
        (boardEdge (hn := hn) ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩).1.2
        (boardEdge (hn := hn) ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩).2 =
        oddAfterPhase4Prefix n hn x hx1 hodd (k + 1) hk := by
      rw [oddAfterPhase4Prefix_succ n hn x hx1 hodd hk]; ext w; simp [boardEdge_val]
    rw [heq]
    exact ⟨oddPhase4Prefix_step_isBlandStep hn hx1 hodd hk,
      oddAfterPhase4Prefix_isWeakUnichain hn hx1 hodd k (by omega),
      oddAfterPhase4Prefix_isWeakUnichain hn hx1 hodd (k + 1) hk,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl, rfl, rfl⟩))))⟩

private lemma applySwitchList_oddPhase6Prefix {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 2) :
    applySwitchList (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
      (oddPhase6Prefix n hn x hx1 k hk) = oddAfterPhase6Prefix n hn x hx1 hodd k hk := by
  have hrec : ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ luz x - 2) → luz x - 2 - k = d →
      applySwitchList (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
        (oddPhase6Prefix n hn x hx1 k hk) = oddAfterPhase6Prefix n hn x hx1 hodd k hk := by
    intro d; induction d with
    | zero =>
      intro k hk hd; have heq : k = luz x - 2 := by omega
      subst heq; rw [oddPhase6Prefix_self, applySwitchList_nil, oddAfterPhase6Prefix_self]
    | succ d ih =>
      intro k hk hd; have hk_lt : k < luz x - 2 := by omega
      rw [oddPhase6Prefix_step n hn x hx1 hk_lt, applySwitchList_append, applySwitchList_cons,
        applySwitchList_nil, ih (k + 1) hk_lt (by omega),
        oddAfterPhase6Prefix_step n hn x hx1 hodd hk_lt]
      ext w; simp [stayEdge_val]
  exact hrec (luz x - 2 - k) k hk rfl

private lemma oddPhase6Prefix_traceStepAll {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 2) :
    TraceStepAll (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
      (oddPhase6Prefix n hn x hx1 k hk) (OddStepSpec n hn x hx1 hodd) := by
  have hrec : ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ luz x - 2) → luz x - 2 - k = d →
      TraceStepAll (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
        (oddPhase6Prefix n hn x hx1 k hk) (OddStepSpec n hn x hx1 hodd) := by
    intro d; induction d with
    | zero =>
      intro k hk hd
      have heq : k = luz x - 2 := by omega
      subst heq; rw [oddPhase6Prefix_self]; exact traceStepAll_nil _ _ _
    | succ d ih =>
      intro k hk hd
      have hk_lt : k < luz x - 2 := by omega
      rw [oddPhase6Prefix_step n hn x hx1 hk_lt, traceStepAll_append]
      refine ⟨ih (k + 1) hk_lt (by omega), ?_⟩
      rw [traceStepAll_singleton, applySwitchList_oddPhase6Prefix hn hx1 hodd (k + 1) hk_lt]
      have heq : (blandMDP n hn).applySwitch
          (oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk_lt)
          (stayEdge (hn := hn) ⟨k, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩).1.1
          (stayEdge (hn := hn) ⟨k, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩).1.2
          (stayEdge (hn := hn) ⟨k, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩).2 =
          oddAfterPhase6Prefix n hn x hx1 hodd k (by omega) := by
        rw [oddAfterPhase6Prefix_step n hn x hx1 hodd hk_lt]; ext w; simp [stayEdge_val]
      rw [heq]
      exact ⟨oddPhase6Prefix_step_isBlandStep hn hx1 hodd hk_lt,
        oddAfterPhase6Prefix_isWeakUnichain hn hx1 hodd (k + 1) hk_lt,
        oddAfterPhase6Prefix_isWeakUnichain hn hx1 hodd k (by omega),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk_lt, rfl, rfl, rfl⟩))))))⟩
  exact hrec (luz x - 2 - k) k hk rfl

/-- Every step in `oddCanonicalSwitches` starting from `canonicalPolicy n hn x` satisfies
`OddStepSpec` (in particular, is a valid Bland pivot step). -/
theorem oddCanonicalSwitches_traceStepAll (n : ℕ) (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    TraceStepAll (blandMDP n hn) (canonicalPolicy n hn x (by omega))
      (oddCanonicalSwitches n hn x hx1 hodd) (OddStepSpec n hn x hx1 hodd) := by
  have hx : x < 2 ^ n := by omega
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  have hp1 : applySwitchList (blandMDP n hn) (canonicalPolicy n hn x hx)
      (oddPhase1 n hn x hx1) = oddAfterPhase1 n hn x hx1 := by
    by_cases hb : bitOf x (luz x + 1) = true
    · rw [oddPhase1_def, ite_eq_left hb, applySwitchList_cons, applySwitchList_nil,
        oddAfterPhase1_eq_applySwitch n hn x hx1 hb]
      ext w; simp [leaveEdge_val]
    · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
      rw [oddPhase1_def, ite_eq_right (by simp [hbf]), applySwitchList_nil,
        oddAfterPhase1_eq_canon n hn x hx1 hbf]
  have hp2 : applySwitchList (blandMDP n hn) (oddAfterPhase1 n hn x hx1)
      (oddPhase2 n hn x hx1 hodd) = oddAfterPhase2 n hn x hx1 hodd := by
    by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
    · rw [oddPhase2_def, ite_eq_left hc, applySwitchList_cons, applySwitchList_nil,
        oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc]
      ext w; simp [stayEdge_val]
    · rw [oddPhase2_def, ite_eq_right (by simp [hc]), applySwitchList_nil,
        oddAfterPhase2_eq_phase1 n hn x hx1 hodd hc]
  have hp3 : applySwitchList (blandMDP n hn) (oddAfterPhase2 n hn x hx1 hodd)
      (oddPhase3 n hn x hx1) = oddAfterPhase3 n hn x hx1 hodd := by
    rw [oddPhase3_def, applySwitchList_cons, applySwitchList_cons, applySwitchList_nil,
      oddAfterPhase3_eq_applySwitch n hn x hx1 hodd]
    ext w; simp [oddAfterPhase3Enter_eq, enterEdge_val, travelEdge_val]
  have hp4 : applySwitchList (blandMDP n hn) (oddAfterPhase3 n hn x hx1 hodd)
      (oddPhase4 n hn x hx1) = oddAfterPhase4 n hn x hx1 hodd :=
    (oddAfterPhase4_eq_applySwitchList n hn x hx1 hodd).symm
  have hp5 : applySwitchList (blandMDP n hn) (oddAfterPhase4 n hn x hx1 hodd)
      (oddPhase5 n hn x hx1 hodd) = oddAfterPhase5 n hn x hx1 hodd := by
    rw [oddPhase5_def, applySwitchList_cons, applySwitchList_nil,
      oddAfterPhase5_eq_applySwitch n hn x hx1 hodd]
    ext w; simp [skipEdge_val]
  have hp6 : applySwitchList (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
      (oddPhase6 n hn x hx1) = oddAfterPhase6 n hn x hx1 hodd :=
    (oddAfterPhase6_eq_applySwitchList n hn x hx1 hodd).symm
  rw [oddCanonicalSwitches_def]
  simp only [traceStepAll_append, applySwitchList_append, hp1, hp2, hp3, hp4, hp5, hp6]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hb : bitOf x (luz x + 1) = true
    · rw [oddPhase1_def, ite_eq_left hb, traceStepAll_singleton]
      have heq : (blandMDP n hn).applySwitch (canonicalPolicy n hn x hx)
          (leaveEdge (hn := hn) ⟨luz x, hln⟩).1.1 (leaveEdge (hn := hn) ⟨luz x, hln⟩).1.2
          (leaveEdge (hn := hn) ⟨luz x, hln⟩).2 = oddAfterPhase1 n hn x hx1 := by
        rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb]; ext w; simp [leaveEdge_val]
      rw [heq]
      exact ⟨oddAfterPhase1_isBlandStep_of_bit hn hx1 hodd hb,
        canonicalPolicy_isWeakUnichain n hn x hx,
        oddAfterPhase1_isWeakUnichain hn hx1 hodd, Or.inl ⟨hb, rfl, rfl, rfl⟩⟩
    · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
      rw [oddPhase1_def, ite_eq_right (by simp [hbf])]; exact traceStepAll_nil _ _ _
  · by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
    · rw [oddPhase2_def, ite_eq_left hc, traceStepAll_singleton]
      have heq : (blandMDP n hn).applySwitch (oddAfterPhase1 n hn x hx1)
          (stayEdge (hn := hn) ⟨luz x - 1, by omega⟩).1.1
          (stayEdge (hn := hn) ⟨luz x - 1, by omega⟩).1.2
          (stayEdge (hn := hn) ⟨luz x - 1, by omega⟩).2 = oddAfterPhase2 n hn x hx1 hodd := by
        rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc]; ext w; simp [stayEdge_val]
      rw [heq]
      exact ⟨oddAfterPhase2_isBlandStep_of_cond hn hx1 hodd hc,
        oddAfterPhase1_isWeakUnichain hn hx1 hodd,
        oddAfterPhase2_isWeakUnichain hn hx1 hodd, Or.inr (Or.inl ⟨hc, rfl, rfl, rfl⟩)⟩
    · rw [oddPhase2_def, ite_eq_right (by simp [hc])]; exact traceStepAll_nil _ _ _
  · let eEn := enterEdge (hn := hn) ⟨luz x, hln⟩
    let eTr := travelEdge (hn := hn) ⟨luz x, hln⟩
    rw [oddPhase3_def, show [eEn, eTr] = [eEn] ++ [eTr] from rfl,
      traceStepAll_append, traceStepAll_singleton, traceStepAll_singleton]
    have h3e : applySwitchList (blandMDP n hn) (oddAfterPhase2 n hn x hx1 hodd) [eEn] =
        oddAfterPhase3Enter n hn x hx1 hodd := by
      rw [applySwitchList_cons, applySwitchList_nil]; ext w
      simp [eEn, oddAfterPhase3Enter_eq, enterEdge_val]
    have heq1 : (blandMDP n hn).applySwitch (oddAfterPhase2 n hn x hx1 hodd) eEn.1.1 eEn.1.2
        eEn.2 = oddAfterPhase3Enter n hn x hx1 hodd := by
      ext w; simp [eEn, oddAfterPhase3Enter_eq, enterEdge_val]
    have heq2 : (blandMDP n hn).applySwitch (oddAfterPhase3Enter n hn x hx1 hodd) eTr.1.1 eTr.1.2
        eTr.2 = oddAfterPhase3 n hn x hx1 hodd := by
      rw [oddAfterPhase3_eq_applySwitch n hn x hx1 hodd]; ext w; simp [eTr, travelEdge_val]
    rw [h3e, heq1, heq2]
    exact ⟨⟨(oddAfterPhase3Enter_isBlandStep hn hx1 hodd).1,
        oddAfterPhase2_isWeakUnichain hn hx1 hodd, oddAfterPhase3Enter_isWeakUnichain hn hx1 hodd,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩,
      ⟨(oddAfterPhase3_isBlandStep hn hx1 hodd).1,
        oddAfterPhase3Enter_isWeakUnichain hn hx1 hodd, oddAfterPhase3_isWeakUnichain hn hx1 hodd,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩⟩
  · rw [oddPhase4_eq_prefix]
    exact oddPhase4Prefix_traceStepAll hn hx1 hodd (luz x - 1) le_rfl
  · rw [oddPhase5_def, traceStepAll_singleton]
    have heq : (blandMDP n hn).applySwitch (oddAfterPhase4 n hn x hx1 hodd)
        (skipEdge (hn := hn) ⟨luz x - 1, by omega⟩).1.1
        (skipEdge (hn := hn) ⟨luz x - 1, by omega⟩).1.2
        (skipEdge (hn := hn) ⟨luz x - 1, by omega⟩).2 = oddAfterPhase5 n hn x hx1 hodd := by
      rw [oddAfterPhase5_eq_applySwitch n hn x hx1 hodd]; ext w; simp [skipEdge_val]
    rw [heq]
    exact ⟨(oddAfterPhase5_isBlandStep hn hx1 hodd).1,
      oddAfterPhase4_isWeakUnichain hn hx1 hodd, oddAfterPhase5_isWeakUnichain hn hx1 hodd,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
  · rw [← oddPhase6Prefix_zero n hn x hx1]
    exact oddPhase6Prefix_traceStepAll hn hx1 hodd 0 (Nat.zero_le _)
  · by_cases hl1 : luz x = 1
    · rw [oddPhase7_def, ite_eq_left hl1, traceStepAll_singleton]
      have heq : (blandMDP n hn).applySwitch (oddAfterPhase6 n hn x hx1 hodd)
          (leaveEdge (hn := hn) ⟨0, hn⟩).1.1 (leaveEdge (hn := hn) ⟨0, hn⟩).1.2
          (leaveEdge (hn := hn) ⟨0, hn⟩).2 = oddAfterPhase7 n hn x hx1 hodd := by
        rw [oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1]; ext w; simp [leaveEdge_val]
      rw [heq]
      exact ⟨oddAfterPhase7_isBlandStep hn hx1 hodd hl1,
        oddAfterPhase6_isWeakUnichain hn hx1 hodd, oddAfterPhase7_isWeakUnichain hn hx1 hodd,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl1, rfl, rfl, rfl⟩))))))⟩
    · rw [oddPhase7_def, ite_eq_right hl1]; exact traceStepAll_nil _ _ _

/-- **Lemma 13 (`\label{Bland applies odd can phases}`, `main_arXiv.tex:954-1400`)**:
starting from any odd canonical policy `π_x` (`x + 1 < 2 ^ n`), Bland's pivot rule executes all
7 phases of `oddCanonicalSwitches` to reach `π_{x+1}`. -/
theorem bland_applies_odd_can_phases {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    (switchTrace (blandMDP n hn) (canonicalPolicy n hn x (by omega))
        (oddCanonicalSwitches n hn x hx1 hodd)).IsChain
      ((blandMDP n hn).IsBlandStep (blandOrder n hn)) ∧
    (switchTrace (blandMDP n hn) (canonicalPolicy n hn x (by omega))
        (oddCanonicalSwitches n hn x hx1 hodd)).getLast
      (switchTrace_ne_nil _ _ _) = canonicalPolicy n hn (x + 1) hx1 := by
  refine ⟨isChain_switchTrace_of_traceStepAll
      (traceStepAll_mono (oddCanonicalSwitches_traceStepAll n hn hx1 hodd) fun _ _ _ h ↦ h.1), ?_⟩
  rw [switchTrace_getLast, oddPhases_result_in_next_canonical n hn hx1 hodd]

end OddPhases4To7

end Papers.arxiv_2309_14034
