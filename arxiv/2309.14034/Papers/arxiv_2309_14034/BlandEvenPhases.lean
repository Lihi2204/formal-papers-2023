module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v1),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.BlandMDP

/-!
# Canonical Policy Values, Lemma 9, and Lemma 10 (Even Canonical Phases)

This module proves that every canonical policy `canonicalPolicy n hn x hx` on `blandMDP n hn` is
weak unichain, characterizes its exact Bellman values and reduced costs, and formalizes **Lemma 9**
(`no_pointer_improving`) and **Lemma 10**
(`bland_applies_even_can_phases`) together with the even cases of **Observation 15** and
**Observation 16** from Disser and Mosis (`arXiv:2309.14034v1`, Section 3).

## Main declarations

* `canonicalPolicy_isWeakUnichain`: every canonical policy `π_x` (`x < 2 ^ n`) is weak unichain.
* Exact value equations and bounds for `(blandMDP n hn).policyValue (canonicalPolicy n hn x hx)`:
  `policyValue_canonicalPolicy_s`, `policyValue_canonicalPolicy_d`,
  `policyValue_canonicalPolicy_t`, `policyValue_canonicalPolicy_nonneg`,
  `policyValue_canonicalPolicy_a_enter`, `policyValue_canonicalPolicy_a_skip_of_msb_le`,
  `policyValue_canonicalPolicy_a_skip_of_succ`, `policyValue_canonicalPolicy_a_board`,
  `policyValue_canonicalPolicy_b_of_msb_le`, `policyValue_canonicalPolicy_b_stay`,
  `policyValue_canonicalPolicy_b_leave`, `policyValue_canonicalPolicy_a_msb`,
  `policyValue_canonicalPolicy_next_set`, `policyValue_canonicalPolicy_a_le_of_bitOf`,
  `policyValue_canonicalPolicy_a_lt_of_bitOf`, `policyValue_canonicalPolicy_a_le_t`,
  `policyValue_canonicalPolicy_a_prefix`, `policyValue_canonicalPolicy_b_zero_even`.
* `no_pointer_improving` (Lemma 9) and `reducedCost_canonicalPolicy_travel_nonpos`.
* `evenMidPolicy`, `evenMidPolicy_isWeakUnichain`, `policyValue_evenMidPolicy`,
  `isBlandStep_canonicalPolicy_zero`, `isBlandStep_canonicalPolicy_even_enter`,
  `isBlandStep_evenMidPolicy_travel`, `evenPhaseTrace`, `bland_applies_even_can_phases` (Lemma 10),
  plus even-phase reduced-cost inequalities for Observations 15 and 16.

## Source correspondence

* `main_arXiv.tex`: Lemma 9 (`\label{no pointer improving}`,
  lines 525-541), Lemma 10 (`\label{Bland applies even can phases}`, lines 546-573), and the
  even-phase cases of Observation 15 (`\label{red costs in ai}`, lines 1412-1440) and
  Observation 16 (`\label{only one point improving}`, lines 1442-1453).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Weak Unichainness of Canonical Policies -/

section CanonicalWeakUnichain

private def nonBoardingCanon {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx : x < 2 ^ n)
    (v : BlandVertex n) : Prop :=
  v ≠ .t ∧ ∀ i : Fin n, v = .a i → canonicalPolicy n hn x hx (.a i) ≠ Sum.inl .t

private lemma nonBoardingCanon_step {n : ℕ} {hn : 1 ≤ n} {x : ℕ}
    (hx : x < 2 ^ n) {v : BlandVertex n} (hv : nonBoardingCanon (hn := hn) hx v) :
    nonBoardingCanon (hn := hn) hx (policyNext (canonicalPolicy n hn x hx) v) ∧
      (v ≠ .s → blandVertexOrder n v <
        blandVertexOrder n (policyNext (canonicalPolicy n hn x hx) v)) := by
  have hnext := sum_inl_policyNext (canonicalPolicy n hn x hx) v
  cases v with
  | s =>
    rw [canonicalPolicy_s, Sum.inl.injEq] at hnext
    refine ⟨?_, fun h ↦ absurd rfl h⟩
    rw [hnext]; exact ⟨by simp, fun i hi ↦ by cases hi⟩
  | d =>
    rw [canonicalPolicy_d, Sum.inl.injEq] at hnext
    rw [hnext]
    exact ⟨⟨by simp, fun i hi ↦ by cases hi⟩, fun _ ↦ by simp⟩
  | t => exact absurd rfl hv.1
  | a i =>
    have hnot : canonicalPolicy n hn x hx (.a i) ≠ Sum.inl .t := hv.2 i rfl
    rw [canonicalPolicy_a] at hnext hnot
    split_ifs at hnext hnot with h1 h2
    · rw [Sum.inl.inj hnext]
      exact ⟨⟨by simp, fun j hj ↦ by cases hj⟩, fun _ ↦ by simp⟩
    · rw [Sum.inl.inj hnext]
      refine ⟨⟨aNext_ne_t i, fun j hj ↦ ?_⟩, fun _ ↦ blandVertexOrder_a_lt_aNext i⟩
      rw [aNext_def] at hj
      split_ifs at hj with hlt
      · obtain rfl := BlandVertex.a.inj hj
        rcases h2 with hmsb | hsucc
        · exact fun ht ↦ absurd ht (by
            rw [canonicalPolicy_a_skip_of_msb_le (bitOf_eq_false_of_msb_lt (by dsimp; omega))
              (by dsimp; omega)]; simp)
        · exact fun ht ↦ absurd ht (by
            rw [canonicalPolicy_a_enter (by simpa using hsucc)]; simp)
    · exact absurd rfl hnot
  | b i =>
    rw [canonicalPolicy_b] at hnext
    split_ifs at hnext with h1
    · rw [Sum.inl.inj hnext]
      exact ⟨⟨bNext_ne_t i, fun j hj ↦ absurd hj (bNext_ne_a i j)⟩,
        fun _ ↦ blandVertexOrder_b_lt_bNext i⟩
    · rw [Sum.inl.inj hnext]
      refine ⟨⟨aNext_ne_t i, fun j hj ↦ ?_⟩, fun _ ↦ blandVertexOrder_b_lt_aNext i⟩
      rw [aNext_def] at hj
      split_ifs at hj with hlt
      · obtain rfl := BlandVertex.a.inj hj
        by_cases hmsb : msb x ≤ i.1
        · exact fun ht ↦ absurd ht (by
            rw [canonicalPolicy_a_skip_of_msb_le (bitOf_eq_false_of_msb_lt (by dsimp; omega))
              (by dsimp; omega)]; simp)
        · have himsb : i.1 < msb x := Nat.lt_of_not_ge hmsb
          by_cases hbit1 : bitOf x (i.1 + 1) = true
          · exact fun ht ↦ absurd ht (by
              rw [canonicalPolicy_a_enter (by simpa using hbit1)]; simp)
          · have hf1 : bitOf x (i.1 + 1) = false := by cases h : bitOf x (i.1 + 1) <;> simp_all
            have hbit2 : bitOf x (i.1 + 2) = true := by
              by_contra hnt
              have hf2 : bitOf x (i.1 + 2) = false := by
                cases h : bitOf x (i.1 + 2) <;> simp_all
              exact h1 ⟨himsb, Or.inr ⟨hf1, hf2⟩⟩
            exact fun ht ↦ absurd ht (by
              rw [canonicalPolicy_a_skip_of_succ (by simpa using hf1)
                (by simpa [Nat.add_assoc] using hbit2)]
              simp)

private lemma nonBoardingCanon_reaches_s {n : ℕ} {hn : 1 ≤ n} {x : ℕ}
    (hx : x < 2 ^ n) {v : BlandVertex n} (hv : nonBoardingCanon (hn := hn) hx v) :
    ∃ t : ℕ, (policyNext (canonicalPolicy n hn x hx))^[t] v = .s := by
  have haux : ∀ k : ℕ, ∀ w : BlandVertex n, nonBoardingCanon (hn := hn) hx w →
      2 * n + 3 - blandVertexOrder n w ≤ k →
      ∃ t : ℕ, (policyNext (canonicalPolicy n hn x hx))^[t] w = .s := by
    intro k
    induction k with
    | zero =>
      intro w _ hk
      by_cases hws : w = .s
      · exact ⟨0, hws⟩
      · have := blandVertexOrder_le_of_ne_s hws; omega
    | succ k ih =>
      intro w hw hk
      by_cases hws : w = .s
      · exact ⟨0, hws⟩
      · obtain ⟨hnext, hlt⟩ := nonBoardingCanon_step hx hw
        have hord := hlt hws
        have hle := (blandVertexOrder_bounds n w).2
        obtain ⟨t, ht⟩ := ih _ hnext (by omega)
        exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
  exact haux (2 * n + 3) v hv (by omega)

/-- Every canonical policy `π_x` (`x < 2 ^ n`) is weak unichain on `blandMDP n hn`. -/
theorem canonicalPolicy_isWeakUnichain (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n) :
    (blandMDP n hn).IsWeakUnichain (canonicalPolicy n hn x hx) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · exact pi0_isWeakUnichain n hn
  · refine isWeakUnichain_blandMDP_of_forall_iterate fun u ↦ ?_
    let l : Fin n := ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩
    have hal : nonBoardingCanon (hn := hn) hx (.a l) := by
      refine ⟨by simp, fun j hj ↦ ?_⟩
      obtain rfl := BlandVertex.a.inj hj
      rw [canonicalPolicy_a_enter (bitOf_lsb hx0)]
      simp
    have ht_reach : ∃ t : ℕ, (policyNext (canonicalPolicy n hn x hx))^[t] .t = .s := by
      obtain ⟨t, ht⟩ := nonBoardingCanon_reaches_s hx hal
      have htn : policyNext (canonicalPolicy n hn x hx) .t = .a l :=
        policyNext_eq_of_eq_inl canonicalPolicy_t
      exact ⟨t + 1, by rw [Function.iterate_succ_apply, htn]; exact ht⟩
    cases u with
    | t => exact ht_reach
    | s | d | b _ =>
      exact nonBoardingCanon_reaches_s hx ⟨by simp, fun i hi ↦ by cases hi⟩
    | a i =>
      by_cases hu : nonBoardingCanon (hn := hn) hx (.a i)
      · exact nonBoardingCanon_reaches_s hx hu
      · have hu_next : policyNext (canonicalPolicy n hn x hx) (.a i) = .t := by
          by_contra hne
          apply hu
          refine ⟨by simp, fun j hj ht ↦ ?_⟩
          obtain rfl := BlandVertex.a.inj hj
          exact hne (policyNext_eq_of_eq_inl ht)
        obtain ⟨t, ht⟩ := ht_reach
        exact ⟨t + 1, by rw [Function.iterate_succ_apply, hu_next]; exact ht⟩

end CanonicalWeakUnichain

/-! ### Part 2: Exact Bellman Values and Bounds for Canonical Policies -/

section CanonicalValues

private noncomputable def canonTail (n x i : ℕ) : ℝ × ℝ :=
  if hi : i < n then
    let next := canonTail n x (i + 1)
    let valB :=
      if i < msb x ∧ ((0 < i ∧ bitOf x i = false ∧ bitOf x (i + 1) = true) ∨
          (bitOf x (i + 1) = false ∧ bitOf x (i + 2) = false)) then
        3 / 4 + next.2
      else next.1
    let valA :=
      if bitOf x i then (2 : ℝ) ^ (i + 1) + valB
      else if msb x ≤ i ∨ bitOf x (i + 1) then next.1
      else 0
    (valA, valB)
  else (0, 0)
termination_by n - i

private noncomputable def canonVal (n x : ℕ) : BlandVertex n ⊕ Empty → ℝ
  | Sum.inl .t => if x = 0 then 0 else (canonTail n x (lsb x)).1
  | Sum.inl (.a i) =>
    if x = 0 then 0
    else if ¬ bitOf x i.1 ∧ i.1 < msb x ∧ ¬ bitOf x (i.1 + 1) then
      -(2 : ℝ) ^ (i.1 + 1) + 5 / 4 + (canonTail n x (lsb x)).1
    else (canonTail n x i.1).1
  | Sum.inl (.b i) => if x = 0 then 0 else (canonTail n x i.1).2
  | Sum.inl .d => 0
  | Sum.inl .s => 0
  | Sum.inr e => e.elim

private lemma canonTail_ge (n x i : ℕ) (hi : n ≤ i) : canonTail n x i = (0, 0) := by
  have hnot : ¬ i < n := not_lt_of_ge hi
  rw [canonTail]; simp [hnot]

private lemma canonTail_lt (n x i : ℕ) (hi : i < n) :
    canonTail n x i =
      let next := canonTail n x (i + 1)
      let valB :=
        if i < msb x ∧ ((0 < i ∧ bitOf x i = false ∧ bitOf x (i + 1) = true) ∨
            (bitOf x (i + 1) = false ∧ bitOf x (i + 2) = false)) then
          3 / 4 + next.2
        else next.1
      let valA :=
        if bitOf x i then (2 : ℝ) ^ (i + 1) + valB
        else if msb x ≤ i ∨ bitOf x (i + 1) then next.1
        else 0
      (valA, valB) := by
  conv_lhs => rw [canonTail]
  simp [hi]

private lemma canonTail_nonneg (n x i : ℕ) :
    0 ≤ (canonTail n x i).1 ∧ 0 ≤ (canonTail n x i).2 := by
  have haux : ∀ k : ℕ, ∀ j : ℕ, n - j ≤ k →
      0 ≤ (canonTail n x j).1 ∧ 0 ≤ (canonTail n x j).2 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      by_cases hlt : j < n
      · omega
      · rw [canonTail_ge n x j (Nat.le_of_not_lt hlt)]; simp
    | succ k ih =>
      intro j hj
      by_cases hlt : j < n
      · obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
        rw [canonTail_lt n x j hlt]
        dsimp only
        have hb : 0 ≤
            if j < msb x ∧ ((0 < j ∧ bitOf x j = false ∧ bitOf x (j + 1) = true) ∨
                (bitOf x (j + 1) = false ∧ bitOf x (j + 2) = false)) then
              3 / 4 + (canonTail n x (j + 1)).2
            else (canonTail n x (j + 1)).1 := by
          split_ifs <;> linarith
        refine ⟨?_, hb⟩
        have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by positivity
        split_ifs <;> linarith
      · rw [canonTail_ge n x j (Nat.le_of_not_lt hlt)]; simp
  exact haux n i (Nat.sub_le n i)

private lemma canonTail_zero_of_msb_lt (n x i : ℕ) (hi : msb x < i) :
    canonTail n x i = (0, 0) := by
  have haux : ∀ k : ℕ, ∀ j : ℕ, n - j ≤ k → msb x < j → canonTail n x j = (0, 0) := by
    intro k
    induction k with
    | zero =>
      intro j hj _
      by_cases hlt : j < n
      · omega
      · exact canonTail_ge n x j (Nat.le_of_not_lt hlt)
    | succ k ih =>
      intro j hj hmsb
      by_cases hlt : j < n
      · have hnext := ih (j + 1) (by omega) (by omega)
        rw [canonTail_lt n x j hlt, hnext]
        have hfalse : ¬ bitOf x j = true := by
          rw [bitOf_eq_false_of_msb_lt hmsb]; decide
        have hnot : ¬ j < msb x := by omega
        have hle : msb x ≤ j := hmsb.le
        simp [hfalse, hnot, hle]
      · exact canonTail_ge n x j (Nat.le_of_not_lt hlt)
  exact haux n i (Nat.sub_le n i) hi

private lemma canonTail_msb {n x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ n) :
    canonTail n x (msb x) = ((2 : ℝ) ^ (msb x + 1), 0) := by
  have hlt : msb x < n := msb_lt_of_lt_two_pow hx0 hx
  have hnext := canonTail_zero_of_msb_lt n x (msb x + 1) (Nat.lt_succ_self _)
  rw [canonTail_lt n x (msb x) hlt, hnext]
  simp [bitOf_msb hx0]

private lemma canonTail_a_eq_of_bitOf {n x i : ℕ} (hi : i < n) (hbi : bitOf x i = true) :
    (canonTail n x i).1 = (2 : ℝ) ^ (i + 1) + (canonTail n x i).2 := by
  rw [canonTail_lt n x i hi]
  simp [hbi]

private lemma canonVal_of_nonBoarding {n : ℕ} {x : ℕ} (hx0 : 0 < x) (i : Fin n)
    (hnb : bitOf x i.1 = true ∨ msb x ≤ i.1 ∨ bitOf x (i.1 + 1) = true) :
    canonVal n x (Sum.inl (.a i)) = (canonTail n x i.1).1 := by
  have hne : x ≠ 0 := hx0.ne'
  simp only [canonVal, hne, ↓reduceIte]
  rcases hnb with h | h | h
  · simp [h]
  · simp [Nat.not_lt_of_ge h]
  · simp [h]

private lemma canonVal_aNext_of_nonBoarding {n x : ℕ} (hx0 : 0 < x) (i : Fin n)
    (hnb : i.1 + 1 < n → bitOf x (i.1 + 1) = true ∨ msb x ≤ i.1 + 1 ∨
      bitOf x (i.1 + 2) = true) :
    canonVal n x (Sum.inl (aNext i)) = (canonTail n x (i.1 + 1)).1 := by
  rw [aNext_def]
  split_ifs with hlt
  · exact canonVal_of_nonBoarding hx0 ⟨i.1 + 1, hlt⟩ (hnb hlt)
  · rw [canonTail_ge n x (i.1 + 1) (Nat.le_of_not_lt hlt)]
    rfl

private lemma satisfiesBellman_canonVal (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n) :
    (blandMDP n hn).SatisfiesBellman (canonicalPolicy n hn x hx) (canonVal n x) := by
  rw [MDP.satisfiesBellman_iff]
  refine ⟨fun u ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos x with rfl | hx0
    · cases u with
      | t | d | s => simp [canonVal]
      | a i =>
        rw [canonicalPolicy_zero_a rfl i, reward_skip, zero_add, aNext_def]
        split_ifs <;> simp [canonVal]
      | b i =>
        rw [canonicalPolicy_zero_b rfl i, reward_leave, zero_add, aNext_def]
        split_ifs <;> simp [canonVal]
    · have hne : x ≠ 0 := hx0.ne'
      cases u with
      | s => simp [canonVal]
      | d => simp [canonVal]
      | t =>
        rw [canonicalPolicy_t, reward_travel, zero_add]
        simp only [canonVal, hne, ↓reduceIte, bitOf_lsb hx0, not_true_eq_false, false_and]
      | a i =>
        rw [canonicalPolicy_a]
        split_ifs with h1 h2
        · rw [reward_enter, canonVal_of_nonBoarding hx0 i (Or.inl h1),
            canonTail_a_eq_of_bitOf i.isLt h1]
          simp [canonVal, hne]
        · rw [reward_skip, zero_add, canonVal_of_nonBoarding hx0 i (Or.inr h2),
            canonVal_aNext_of_nonBoarding hx0 i (fun _ ↦ by
              rcases h2 with hmsb | hsucc
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inl hsucc)]
          have h1f : bitOf x i.1 = false := by cases h : bitOf x i.1 <;> simp_all
          rw [canonTail_lt n x i.1 i.isLt]
          simp [h1f, h2]
        · rw [reward_board]
          have h1f : bitOf x i.1 = false := by cases h : bitOf x i.1 <;> simp_all
          push Not at h2
          simp only [canonVal, hne, ↓reduceIte, h1f, Bool.false_eq_true, not_false_eq_true,
            h2.1, h2.2, and_self]
      | b i =>
        rw [canonicalPolicy_b]
        split_ifs with hcond
        · rw [reward_stay]
          have hlt : i.1 + 1 < n := by have := msb_lt_of_lt_two_pow hx0 hx; omega
          rw [bNext_of_lt hlt]
          simp only [canonVal, hne, ↓reduceIte]
          rw [canonTail_lt n x i.1 i.isLt]
          simp [hcond]
        · rw [reward_leave, zero_add]
          have hnb' : i.1 + 1 < n → bitOf x (i.1 + 1) = true ∨ msb x ≤ i.1 + 1 ∨
              bitOf x (i.1 + 2) = true := by
            intro _
            by_cases hmsb : msb x ≤ i.1
            · exact Or.inr (Or.inl (by omega))
            · have himsb : i.1 < msb x := Nat.lt_of_not_ge hmsb
              by_cases hbit1 : bitOf x (i.1 + 1) = true
              · exact Or.inl hbit1
              · have hf1 : bitOf x (i.1 + 1) = false := by
                  cases h : bitOf x (i.1 + 1) <;> simp_all
                by_contra hcon
                push Not at hcon
                have hf2 : bitOf x (i.1 + 2) = false := by
                  cases h : bitOf x (i.1 + 2) <;> simp_all
                exact hcond ⟨himsb, Or.inr ⟨hf1, hf2⟩⟩
          rw [canonVal_aNext_of_nonBoarding hx0 i hnb']
          simp only [canonVal, hne, ↓reduceIte]
          rw [canonTail_lt n x i.1 i.isLt]
          simp [hcond]
  · cases hs'.eq (isSink_blandMDP n hn)
    simp [canonVal]

private lemma policyValue_canonicalPolicy_eq_canonVal {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx : x < 2 ^ n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) = canonVal n x :=
  (MDP.eq_policyValue_of_satisfiesBellman (canonicalPolicy_isWeakUnichain n hn x hx)
    (satisfiesBellman_canonVal n hn x hx)).symm

/-- Value of `.s` under any canonical policy `π_x` is `0`. -/
@[simp]
theorem policyValue_canonicalPolicy_s {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .s) = 0 := by
  rw [policyValue_canonicalPolicy_eq_canonVal hn hx]; rfl

/-- Value of `.d` under any canonical policy `π_x` is `0`. -/
@[simp]
theorem policyValue_canonicalPolicy_d {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .d) = 0 := by
  rw [policyValue_canonicalPolicy_eq_canonVal hn hx]; rfl

/-- Value of `.t` under `π_x` equals `Val_{π_x}(a_{lsb x})`. -/
theorem policyValue_canonicalPolicy_t {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) =
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
        (Sum.inl (.a ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩)) := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  rw [hbell.agent_eq .t, canonicalPolicy_t, reward_travel, zero_add]

/-- Value of `.a i` when `bitOf x i = true`. -/
theorem policyValue_canonicalPolicy_a_enter {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (hi : bitOf x i.1 = true) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a i)) =
      (2 : ℝ) ^ (i.1 + 1) +
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b i)) := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  rw [hbell.agent_eq (.a i), canonicalPolicy_a_enter hi, reward_enter]

/-- Value of `.a i` is `0` above `msb x` (or for all `i` when `x = 0`). -/
theorem policyValue_canonicalPolicy_a_skip_of_msb_le {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx : x < 2 ^ n) {i : Fin n} (hbit : bitOf x i.1 = false) (hle : msb x ≤ i.1) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a i)) = 0 := by
  rw [policyValue_canonicalPolicy_eq_canonVal hn hx]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [canonVal]
  · have hlt : msb x < i.1 := lt_of_le_of_ne hle fun heq ↦ by
      have hm := bitOf_msb hx0
      rw [heq, hbit] at hm
      exact absurd hm (by decide)
    rw [canonVal_of_nonBoarding hx0 i (Or.inr (Or.inl hle)), canonTail_zero_of_msb_lt n x i.1 hlt]

/-- Value of `.a i` when skipping to `a_{i+1}` (`bitOf x i = false`, `bitOf x (i + 1) = true`). -/
theorem policyValue_canonicalPolicy_a_skip_of_succ {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (hbit : bitOf x i.1 = false) (hsucc : bitOf x (i.1 + 1) = true) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a i)) =
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (aNext i)) := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  rw [hbell.agent_eq (.a i), canonicalPolicy_a_skip_of_succ hbit hsucc, reward_skip, zero_add]

/-- Value of `.a i` when boarding `.t`. -/
theorem policyValue_canonicalPolicy_a_board {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (hbit : bitOf x i.1 = false) (hlt : i.1 < msb x)
    (hsucc : bitOf x (i.1 + 1) = false) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a i)) =
      -(2 : ℝ) ^ (i.1 + 1) + 5 / 4 +
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  rw [hbell.agent_eq (.a i), canonicalPolicy_a_board hbit hlt hsucc, reward_board]

/-- Value of `.b i` is `0` at or above `msb x`. -/
theorem policyValue_canonicalPolicy_b_of_msb_le {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (hle : msb x ≤ i.1) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b i)) = 0 := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  have hb : canonicalPolicy n hn x hx (.b i) = Sum.inl (aNext i) :=
    canonicalPolicy_b_leave_of_msb_le hle
  rw [hbell.agent_eq (.b i), hb, reward_leave, zero_add, aNext_def]
  split_ifs with hlt
  · exact policyValue_canonicalPolicy_a_skip_of_msb_le hn hx
      (bitOf_eq_false_of_msb_lt (by dsimp; omega)) (by dsimp; omega)
  · exact policyValue_canonicalPolicy_s hn hx

/-- Value of `.b i` when `stay(i)` is active. -/
theorem policyValue_canonicalPolicy_b_stay {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (h : canonicalPolicy n hn x hx (.b i) = Sum.inl (bNext i)) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b i)) =
      3 / 4 + (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (bNext i)) := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  rw [hbell.agent_eq (.b i), h, reward_stay]

/-- Value of `.b i` when `leave(i)` is active. -/
theorem policyValue_canonicalPolicy_b_leave {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (h : canonicalPolicy n hn x hx (.b i) = Sum.inl (aNext i)) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b i)) =
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (aNext i)) := by
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  rw [hbell.agent_eq (.b i), h, reward_leave, zero_add]

/-- Exact value of `a_{msb x}` when `0 < x < 2 ^ n`. -/
theorem policyValue_canonicalPolicy_a_msb {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx : x < 2 ^ n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
        (Sum.inl (.a ⟨msb x, msb_lt_of_lt_two_pow hx0 hx⟩)) =
      (2 : ℝ) ^ (msb x + 1) := by
  rw [policyValue_canonicalPolicy_a_enter hn hx (bitOf_msb hx0),
    policyValue_canonicalPolicy_b_of_msb_le hn hx le_rfl, add_zero]

private lemma canonTail_next_step {n x : ℕ} {k l : ℕ} (hl : l < n)
    (hkl : k < l) (hbl : bitOf x l = true) (hbetween : ∀ r, k < r → r < l → bitOf x r = false)
    (hcond : l = k + 1 → k = 0 ∨ bitOf x k = true) :
    (canonTail n x k).2 =
      (3 / 4 : ℝ) * ((l - k - 2 : ℕ) : ℝ) + (canonTail n x l).1 := by
  have hlt : k < n := lt_trans hkl hl
  have hlm : l ≤ msb x := le_msb_of_bitOf hbl
  by_cases h1 : l = k + 1
  · subst h1
    have hnot : ¬ (k < msb x ∧ ((0 < k ∧ bitOf x k = false ∧ bitOf x (k + 1) = true) ∨
        (bitOf x (k + 1) = false ∧ bitOf x (k + 2) = false))) := by
      rintro ⟨_, ⟨hk0, hkf, _⟩ | ⟨hk1, _⟩⟩
      · rcases hcond rfl with rfl | hkt
        · omega
        · rw [hkt] at hkf; exact absurd hkf (by decide)
      · rw [hbl] at hk1; exact absurd hk1 (by decide)
    rw [canonTail_lt n x k hlt]
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    norm_num
  · by_cases h2 : l = k + 2
    · subst h2
      have h1f : bitOf x (k + 1) = false := hbetween (k + 1) (by omega) (by omega)
      have hnot : ¬ (k < msb x ∧ ((0 < k ∧ bitOf x k = false ∧ bitOf x (k + 1) = true) ∨
          (bitOf x (k + 1) = false ∧ bitOf x (k + 2) = false))) := by
        rintro ⟨_, ⟨_, _, ht⟩ | ⟨_, hf2⟩⟩
        · rw [h1f] at ht; exact absurd ht (by decide)
        · rw [hbl] at hf2; exact absurd hf2 (by decide)
      have hnext_lt : k + 1 < n := by omega
      have hnext_a : (canonTail n x (k + 1)).1 = (canonTail n x (k + 2)).1 := by
        rw [canonTail_lt n x (k + 1) hnext_lt]
        simp [h1f, hbl]
      rw [canonTail_lt n x k hlt]
      simp only [hnot, ↓reduceIte, hnext_a]
      rw [show k + 2 - k - 2 = 0 by omega]
      norm_num
    · have haux : ∀ d : ℕ, ∀ j : ℕ, k ≤ j → j + 2 ≤ l → l - j - 2 = d →
          (canonTail n x j).2 = (3 / 4 : ℝ) * (d : ℝ) + (canonTail n x l).1 := by
        intro d
        induction d with
        | zero =>
          intro j hkj hj2 hd
          have hjeq : l = j + 2 := by omega
          subst hjeq
          have hjlt : j < n := by omega
          have h1f : bitOf x (j + 1) = false := hbetween (j + 1) (by omega) (by omega)
          have hnot : ¬ (j < msb x ∧ ((0 < j ∧ bitOf x j = false ∧ bitOf x (j + 1) = true) ∨
              (bitOf x (j + 1) = false ∧ bitOf x (j + 2) = false))) := by
            rintro ⟨_, ⟨_, _, ht⟩ | ⟨_, hf2⟩⟩
            · rw [h1f] at ht; exact absurd ht (by decide)
            · rw [hbl] at hf2; exact absurd hf2 (by decide)
          have hnext_lt : j + 1 < n := by omega
          have hnext_a : (canonTail n x (j + 1)).1 = (canonTail n x (j + 2)).1 := by
            rw [canonTail_lt n x (j + 1) hnext_lt]
            simp [h1f, hbl]
          rw [canonTail_lt n x j hjlt]
          simp only [hnot, ↓reduceIte, hnext_a, Nat.cast_zero, mul_zero, zero_add]
        | succ d ih =>
          intro j hkj hj2 hd
          have hjlt : j < n := by omega
          have h1f : bitOf x (j + 1) = false := hbetween (j + 1) (by omega) (by omega)
          have h2f : bitOf x (j + 2) = false := hbetween (j + 2) (by omega) (by omega)
          have hcond_j : j < msb x ∧ ((0 < j ∧ bitOf x j = false ∧ bitOf x (j + 1) = true) ∨
              (bitOf x (j + 1) = false ∧ bitOf x (j + 2) = false)) :=
            ⟨by omega, Or.inr ⟨h1f, h2f⟩⟩
          have ihj := ih (j + 1) (by omega) (by omega) (by omega)
          rw [canonTail_lt n x j hjlt]
          change (if j < msb x ∧ ((0 < j ∧ bitOf x j = false ∧ bitOf x (j + 1) = true) ∨
              (bitOf x (j + 1) = false ∧ bitOf x (j + 2) = false)) then
              3 / 4 + (canonTail n x (j + 1)).2 else (canonTail n x (j + 1)).1) = _
          split_ifs
          · rw [ihj]; push_cast; ring
      exact haux (l - k - 2) k le_rfl (by omega) rfl

/-- Value equations between successive set bits `k < l` (`bitOf x k = bitOf x l = true`, with no
set bit strictly between `k` and `l`). -/
theorem policyValue_canonicalPolicy_next_set {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {k l : Fin n} (hkl : k.1 < l.1) (hbk : bitOf x k.1 = true) (hbl : bitOf x l.1 = true)
    (hbetween : ∀ r : ℕ, k.1 < r → r < l.1 → bitOf x r = false) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b k)) =
        (3 / 4 : ℝ) * ((l.1 - k.1 - 2 : ℕ) : ℝ) +
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a l)) ∧
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a k)) =
        (2 : ℝ) ^ (k.1 + 1) + (3 / 4 : ℝ) * ((l.1 - k.1 - 2 : ℕ) : ℝ) +
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a l)) := by
  have hx0 : 0 < x := pos_of_bitOf hbk
  have hstep := canonTail_next_step l.isLt hkl hbl hbetween (fun _ ↦ Or.inr hbk)
  have hb_eq : (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b k)) =
      (3 / 4 : ℝ) * ((l.1 - k.1 - 2 : ℕ) : ℝ) +
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a l)) := by
    rw [policyValue_canonicalPolicy_eq_canonVal hn hx]
    simp only [canonVal, hx0.ne', ↓reduceIte, hbl, not_true_eq_false, false_and]
    rw [hstep]
  refine ⟨hb_eq, ?_⟩
  rw [policyValue_canonicalPolicy_a_enter hn hx hbk, hb_eq]
  ring

private lemma canonTail_a_le_of_bitOf {n x : ℕ} {k l : Fin n}
    (hkl : k.1 ≤ l.1) (hbk : bitOf x k.1 = true) (hbl : bitOf x l.1 = true) :
    (canonTail n x l.1).1 ≤ (canonTail n x k.1).1 := by
  have haux : ∀ d : ℕ, ∀ a : Fin n, l.1 - a.1 = d → a.1 ≤ l.1 → bitOf x a.1 = true →
      (canonTail n x l.1).1 ≤ (canonTail n x a.1).1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a hd hal hba
      by_cases heq : a.1 = l.1
      · rw [heq]
      · have halt : a.1 < l.1 := lt_of_le_of_ne hal heq
        let S : Finset ℕ := (Finset.range n).filter fun r ↦ a.1 < r ∧ bitOf x r = true
        have hS : S.Nonempty := ⟨l.1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr l.isLt, halt, hbl⟩⟩
        let m := S.min' hS
        have hmf := Finset.mem_filter.mp (Finset.min'_mem S hS)
        have hmn : m < n := Finset.mem_range.mp hmf.1
        have ham : a.1 < m := hmf.2.1
        have hbm : bitOf x m = true := hmf.2.2
        have hml : m ≤ l.1 := S.min'_le l.1 (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr l.isLt, halt, hbl⟩)
        have hbet : ∀ r, a.1 < r → r < m → bitOf x r = false := by
          intro r hr1 hr2
          by_contra hnt
          have hrt : bitOf x r = true := by cases h : bitOf x r <;> simp_all
          have hle := S.min'_le r (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_trans hr2 hmn), hr1, hrt⟩)
          change m ≤ r at hle
          omega
        have hstep := canonTail_next_step hmn ham hbm hbet (fun _ ↦ Or.inr hba)
        have ha_eq : (canonTail n x a.1).1 = (2 : ℝ) ^ (a.1 + 1) +
            (3 / 4 : ℝ) * ((m - a.1 - 2 : ℕ) : ℝ) + (canonTail n x m).1 := by
          rw [canonTail_a_eq_of_bitOf a.isLt hba, hstep]; ring
        have ihm := ih (l.1 - m) (by omega) ⟨m, hmn⟩ rfl hml hbm
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (a.1 + 1) + (3 / 4 : ℝ) * ((m - a.1 - 2 : ℕ) : ℝ) := by
          positivity
        linarith
  exact haux (l.1 - k.1) k rfl hkl hbk

/-- Monotonicity of `Val_{π_x}(a_i)` across set bits: if `k ≤ l` and `x_k = x_l = 1`, then
`Val_{π_x}(a_l) ≤ Val_{π_x}(a_k)`. -/
theorem policyValue_canonicalPolicy_a_le_of_bitOf {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {k l : Fin n} (hkl : k.1 ≤ l.1) (hbk : bitOf x k.1 = true) (hbl : bitOf x l.1 = true) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a l)) ≤
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a k)) := by
  have hx0 : 0 < x := pos_of_bitOf hbk
  rw [policyValue_canonicalPolicy_eq_canonVal hn hx,
    canonVal_of_nonBoarding hx0 l (Or.inl hbl),
    canonVal_of_nonBoarding hx0 k (Or.inl hbk)]
  exact canonTail_a_le_of_bitOf hkl hbk hbl

/-- Strict monotonicity of `Val_{π_x}(a_i)` across distinct set bits `k < l`. -/
theorem policyValue_canonicalPolicy_a_lt_of_bitOf {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {k l : Fin n} (hkl : k.1 < l.1) (hbk : bitOf x k.1 = true) (hbl : bitOf x l.1 = true) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a l)) <
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a k)) := by
  let S : Finset ℕ := (Finset.range n).filter fun r ↦ k.1 < r ∧ bitOf x r = true
  have hS : S.Nonempty := ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l.isLt, hkl, hbl⟩⟩
  let m : Fin n := ⟨S.min' hS, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1⟩
  have hmf := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hkm : k.1 < m.1 := hmf.2.1
  have hbm : bitOf x m.1 = true := hmf.2.2
  have hml : m.1 ≤ l.1 := S.min'_le l.1 (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr l.isLt, hkl, hbl⟩)
  have hbet : ∀ r, k.1 < r → r < m.1 → bitOf x r = false := by
    intro r hr1 hr2
    by_contra hnt
    have hrt : bitOf x r = true := by cases h : bitOf x r <;> simp_all
    have hle := S.min'_le r (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_trans hr2 m.isLt), hr1, hrt⟩)
    change m.1 ≤ r at hle
    omega
  have hstep := (policyValue_canonicalPolicy_next_set hn hx hkm hbk hbm hbet).2
  have hle := policyValue_canonicalPolicy_a_le_of_bitOf hn hx hml hbm hbl
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 1) := by positivity
  have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((m.1 - k.1 - 2 : ℕ) : ℝ) := by positivity
  linarith

/-- Every vertex value under any canonical policy `π_x` (`x < 2 ^ n`) is nonnegative. -/
theorem policyValue_canonicalPolicy_nonneg {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    (v : BlandVertex n ⊕ Empty) :
    0 ≤ (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) v := by
  rw [policyValue_canonicalPolicy_eq_canonVal hn hx]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rcases v with w | e
    · cases w <;> simp [canonVal]
    · exact e.elim
  · rcases v with w | e
    · cases w with
      | t =>
        simp only [canonVal, hx0.ne', ↓reduceIte]
        exact (canonTail_nonneg n x (lsb x)).1
      | a i =>
        simp only [canonVal, hx0.ne', ↓reduceIte]
        split_ifs with hb
        · obtain ⟨hif, him, his⟩ := hb
          have hsf : bitOf x (i.1 + 1) = false := by
            cases h : bitOf x (i.1 + 1) <;> simp_all
          have hm_ne : msb x ≠ i.1 + 1 := fun h ↦ by
            have := bitOf_msb hx0; rw [h, hsf] at this; exact absurd this (by decide)
          have hgap : i.1 + 3 ≤ msb x + 1 := by omega
          have hpow_le : (2 : ℝ) ^ (i.1 + 3) ≤ (2 : ℝ) ^ (msb x + 1) :=
            pow_le_pow_right₀ (by norm_num) hgap
          have hpow_eq : (2 : ℝ) ^ (i.1 + 3) = 4 * (2 : ℝ) ^ (i.1 + 1) := by
            rw [show i.1 + 3 = (i.1 + 1) + 2 by omega, pow_add]; ring
          have hle_lsb : (canonTail n x (msb x)).1 ≤ (canonTail n x (lsb x)).1 :=
            canonTail_a_le_of_bitOf (k := ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩)
              (l := ⟨msb x, msb_lt_of_lt_two_pow hx0 hx⟩) (lsb_le_msb hx0)
              (bitOf_lsb hx0) (bitOf_msb hx0)
          rw [canonTail_msb hx0 hx] at hle_lsb
          have hpos : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hpos
          linarith
        · exact (canonTail_nonneg n x i.1).1
      | b i =>
        simp only [canonVal, hx0.ne', ↓reduceIte]
        exact (canonTail_nonneg n x i.1).2
      | d | s => simp [canonVal]
    · exact e.elim

/-- For every canonical policy `π_x` (`x < 2 ^ n`) and every `i : Fin n`,
`Val_{π_x}(a_i) ≤ Val_{π_x}(t)`. -/
theorem policyValue_canonicalPolicy_a_le_t {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    (i : Fin n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a i)) ≤
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) := by
  rw [policyValue_canonicalPolicy_t hn hx]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [policyValue_pi0 n hn]
  · by_cases hbit : bitOf x i.1 = true
    · exact policyValue_canonicalPolicy_a_le_of_bitOf hn hx (lsb_le_of_bitOf hbit)
        (bitOf_lsb hx0) hbit
    · have hf : bitOf x i.1 = false := by cases h : bitOf x i.1 <;> simp_all
      by_cases hmsb : msb x ≤ i.1
      · rw [policyValue_canonicalPolicy_a_skip_of_msb_le hn hx hf hmsb]
        exact policyValue_canonicalPolicy_nonneg hn hx _
      · have hilt : i.1 < msb x := Nat.lt_of_not_ge hmsb
        by_cases hsucc : bitOf x (i.1 + 1) = true
        · rw [policyValue_canonicalPolicy_a_skip_of_succ hn hx hf hsucc]
          have hlt1 : i.1 + 1 ≤ msb x := le_msb_of_bitOf hsucc
          have hin : i.1 + 1 < n := lt_of_le_of_lt hlt1 (msb_lt_of_lt_two_pow hx0 hx)
          rw [aNext_of_lt hin]
          exact policyValue_canonicalPolicy_a_le_of_bitOf hn hx
            (lsb_le_of_bitOf hsucc) (bitOf_lsb hx0) hsucc
        · have hsf : bitOf x (i.1 + 1) = false := by cases h : bitOf x (i.1 + 1) <;> simp_all
          rw [policyValue_canonicalPolicy_a_board hn hx hf hilt hsf,
            policyValue_canonicalPolicy_t hn hx]
          have hpos : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hpos
          linarith

/-- Prefix value formula: if `bitOf x r = true` for all `r < m` (`1 ≤ m ≤ n`), then for any
`j < m`, `Val_{π_x}(a_j) = 2^{m+1} - 2^{j+1} + Val_{π_x}(b_{m-1})`, and if `j < m - 1`,
`Val_{π_x}(b_j) = 2^{m+1} - 2^{j+2} + Val_{π_x}(b_{m-1})`. -/
theorem policyValue_canonicalPolicy_a_prefix {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hbits : ∀ r : ℕ, r < m → bitOf x r = true) :
    (∀ j : Fin n, j.1 < m →
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a j)) =
        (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (j.1 + 1) +
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
            (Sum.inl (.b ⟨m - 1, by omega⟩))) ∧
    (∀ j : Fin n, j.1 < m - 1 →
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b j)) =
        (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (j.1 + 2) +
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
            (Sum.inl (.b ⟨m - 1, by omega⟩))) := by
  have ha : ∀ d : ℕ, ∀ j : Fin n, m - 1 - j.1 = d → j.1 < m →
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a j)) =
        (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (j.1 + 1) +
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
            (Sum.inl (.b ⟨m - 1, by omega⟩)) := by
    intro d
    induction d with
    | zero =>
      intro j hjd hjm
      have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq, policyValue_canonicalPolicy_a_enter hn hx (hbits (m - 1) (by omega)),
        show (⟨m - 1, by omega⟩ : Fin n).1 + 1 = m by dsimp; omega, pow_succ (2 : ℝ) m]
      ring
    | succ d ih =>
      intro j hjd hjm
      have hj1 : j.1 + 1 < m := by omega
      have hstep := policyValue_canonicalPolicy_next_set hn hx (k := j) (l := ⟨j.1 + 1, by omega⟩)
        (by dsimp; omega) (hbits j.1 hjm) (hbits (j.1 + 1) hj1)
        (fun r h1 h2 ↦ by dsimp at h2; omega)
      have hrec := ih ⟨j.1 + 1, by omega⟩ (by dsimp; omega) hj1
      have hsub : ((⟨j.1 + 1, by omega⟩ : Fin n).1 - j.1 - 2 : ℕ) = 0 := by dsimp; omega
      rw [hstep.2, hsub, Nat.cast_zero, mul_zero, add_zero, hrec]
      rw [show (⟨j.1 + 1, by omega⟩ : Fin n).1 + 1 = j.1 + 2 by rfl,
        show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ (2 : ℝ) (j.1 + 1)]
      ring
  refine ⟨fun j hjm ↦ ha (m - 1 - j.1) j rfl hjm, fun j hjm ↦ ?_⟩
  have hstep := (policyValue_canonicalPolicy_next_set hn hx (k := j) (l := ⟨j.1 + 1, by omega⟩)
    (by dsimp; omega) (hbits j.1 (by omega)) (hbits (j.1 + 1) (by omega))
    (fun r h1 h2 ↦ by dsimp at h2; omega)).1
  have hsub : ((⟨j.1 + 1, by omega⟩ : Fin n).1 - j.1 - 2 : ℕ) = 0 := by dsimp; omega
  have hrec := ha (m - 1 - (j.1 + 1)) ⟨j.1 + 1, by omega⟩ rfl (by dsimp; omega)
  dsimp at hrec
  rw [hstep, hsub, Nat.cast_zero, mul_zero, zero_add, hrec]

/-- Exact value of `b_0` when `0 < x < 2 ^ n` is even:
`Val_{π_x}(b_0) = (3 / 4) * (lsb x - 2) + Val_{π_x}(t)`, and in particular
`Val_{π_x}(t) ≤ Val_{π_x}(b_0)`. -/
theorem policyValue_canonicalPolicy_b_zero_even {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx : x < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b ⟨0, hn⟩)) =
        (3 / 4 : ℝ) * ((lsb x - 2 : ℕ) : ℝ) +
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) ∧
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) ≤
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b ⟨0, hn⟩)) := by
  have hlsb_pos : 0 < lsb x := by
    by_contra h0
    have heq0 : lsb x = 0 := by omega
    rw [lsb_eq_zero_iff hx0] at heq0
    omega
  have hstep := canonTail_next_step (lsb_lt_of_lt_two_pow hn hx) hlsb_pos (bitOf_lsb hx0)
    (fun r _ hr2 ↦ bitOf_eq_false_of_lt_lsb hr2) (fun _ ↦ Or.inl rfl)
  have heq : (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.b ⟨0, hn⟩)) =
      (3 / 4 : ℝ) * ((lsb x - 2 : ℕ) : ℝ) +
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) := by
    rw [policyValue_canonicalPolicy_t hn hx, policyValue_canonicalPolicy_eq_canonVal hn hx]
    simp only [canonVal, hx0.ne', ↓reduceIte, bitOf_lsb hx0, not_true_eq_false, false_and]
    rw [hstep]
    simp
  refine ⟨heq, ?_⟩
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((lsb x - 2 : ℕ) : ℝ) := by positivity
  linarith

end CanonicalValues

/-! ### Part 3: Lemma 9 (`no pointer improving`) -/

section Lemma9

/-- Every `travel(i)` edge has nonpositive reduced cost under any canonical policy `π_x`. -/
theorem reducedCost_canonicalPolicy_travel_nonpos {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx : x < 2 ^ n) (i : Fin n) :
    (blandMDP n hn).reducedCost (canonicalPolicy n hn x hx) .t (Sum.inl (.a i)) ≤ 0 := by
  rw [MDP.reducedCost_def, reward_travel, zero_add]
  linarith [policyValue_canonicalPolicy_a_le_t hn hx i]

/-- **Lemma 9 (`\label{no pointer improving}`, `main_arXiv.tex:525-541`)**: no `travel(i)` edge
is an improving switch for any canonical policy `π_x` (`x < 2 ^ n`). -/
theorem no_pointer_improving {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n) (i : Fin n) :
    ¬ (blandMDP n hn).IsImprovingSwitch (canonicalPolicy n hn x hx) .t (Sum.inl (.a i)) := by
  intro himp
  exact not_lt_of_ge (reducedCost_canonicalPolicy_travel_nonpos hn hx i) himp.reducedCost_pos

end Lemma9

/-! ### Part 4: Lemma 10 (`Bland applies even can phases`) -/

section Lemma10

/-- The intermediate policy between `π_x` and `π_{x+1}` for positive even `x`, obtained from `π_x`
by applying `enter(1)` (`enterEdge ⟨0, hn⟩`). -/
noncomputable def evenMidPolicy (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n) :
    Policy (blandMDP n hn) :=
  (blandMDP n hn).applySwitch (canonicalPolicy n hn x hx) (.a ⟨0, hn⟩) (Sum.inl (.b ⟨0, hn⟩))
    (enter_mem_agentEdges ⟨0, hn⟩)

theorem evenMidPolicy_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n) :
    evenMidPolicy n hn x hx =
      (blandMDP n hn).applySwitch (canonicalPolicy n hn x hx) (.a ⟨0, hn⟩) (Sum.inl (.b ⟨0, hn⟩))
        (enter_mem_agentEdges ⟨0, hn⟩) := by
  rfl

@[simp, grind =]
theorem evenMidPolicy_apply {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n) (w : BlandVertex n) :
    evenMidPolicy n hn x hx w =
      if w = .a ⟨0, hn⟩ then Sum.inl (.b ⟨0, hn⟩) else canonicalPolicy n hn x hx w :=
  MDP.applySwitch_apply (blandMDP n hn) (canonicalPolicy n hn x hx) (.a ⟨0, hn⟩)
    (Sum.inl (.b ⟨0, hn⟩)) (enter_mem_agentEdges ⟨0, hn⟩) w

/-- Applying `enterEdge ⟨0, hn⟩` to `π_0` produces `π_1`. -/
theorem applySwitch_canonicalPolicy_zero_enter (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).applySwitch (canonicalPolicy n hn 0 (by positivity)) (.a ⟨0, hn⟩)
        (Sum.inl (.b ⟨0, hn⟩)) (enter_mem_agentEdges ⟨0, hn⟩) =
      canonicalPolicy n hn 1 (Nat.one_lt_two_pow (by omega)) := by
  ext v
  cases v with
  | d => simp
  | s => simp
  | t =>
    rw [MDP.applySwitch_apply]
    simp only [show (.t : BlandVertex n) ≠ .a ⟨0, hn⟩ by simp, ↓reduceIte,
      canonicalPolicy_t, lsb_two_mul_add_one 0, lsb_zero]
  | a i =>
    rw [MDP.applySwitch_apply, canonicalPolicy_a]
    by_cases hi0 : i.1 = 0
    · have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
      subst hi'
      simp [show bitOf 1 0 = true from bitOf_two_mul_add_one_zero 0]
    · have hine : i ≠ ⟨0, hn⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      have hb0 : bitOf 1 i.1 = false := by
        rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k, hk⟩
        rw [hk, show (1 : ℕ) = 2 * 0 + 1 by rfl, bitOf_two_mul_add_one_succ, bitOf_zero]
      simp [hine, hb0]
  | b i =>
    rw [MDP.applySwitch_apply, canonicalPolicy_b]
    simp

/-- Applying `enterEdge ⟨0, hn⟩` to `π_x` produces `evenMidPolicy n hn x hx`. -/
theorem applySwitch_canonicalPolicy_even_enter {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n) :
    (blandMDP n hn).applySwitch (canonicalPolicy n hn x hx) (.a ⟨0, hn⟩)
        (Sum.inl (.b ⟨0, hn⟩)) (enter_mem_agentEdges ⟨0, hn⟩) =
      evenMidPolicy n hn x hx := by
  rfl

/-- Applying `travelEdge ⟨0, hn⟩` to `evenMidPolicy n hn x hx` for positive even `x` produces
`π_{x+1}`. -/
theorem applySwitch_evenMidPolicy_travel {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).applySwitch (evenMidPolicy n hn x (by omega)) .t
        (Sum.inl (.a ⟨0, hn⟩)) (travel_mem_agentEdges ⟨0, hn⟩) =
      canonicalPolicy n hn (x + 1) hx1 := by
  have hmsb : msb (x + 1) = msb x := msb_add_one_of_even hx0 heven
  have hbit0 := bitOf_add_one_zero_of_even heven
  have hluz : luz x = 0 := luz_eq_zero_of_even heven
  have hlsb : lsb (x + 1) = 0 := by rw [lsb_add_one_eq_luz, hluz]
  ext v
  cases v with
  | d => simp
  | s => simp
  | t => simp [hlsb]
  | a i =>
    rw [MDP.applySwitch_apply]
    simp only [show (BlandVertex.a i) ≠ .t by simp, ↓reduceIte, evenMidPolicy_apply]
    by_cases hi0 : i.1 = 0
    · have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
      subst hi'
      simp [hbit0.2]
    · have hine : i ≠ ⟨0, hn⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k, hk⟩
      have hb1 : bitOf (x + 1) i.1 = bitOf x i.1 := by
        rw [hk]; exact bitOf_add_one_succ_of_even heven
      have hb2 : bitOf (x + 1) (i.1 + 1) = bitOf x (i.1 + 1) :=
        bitOf_add_one_succ_of_even heven
      simp [hine, hmsb, hb1, hb2]
  | b i =>
    rw [MDP.applySwitch_apply]
    simp only [show (BlandVertex.b i) ≠ .t by simp, ↓reduceIte, evenMidPolicy_apply,
      show (BlandVertex.b i) ≠ .a ⟨0, hn⟩ by simp, canonicalPolicy_b]
    have hb1 : bitOf (x + 1) (i.1 + 1) = bitOf x (i.1 + 1) := bitOf_add_one_succ_of_even heven
    have hb2 : bitOf (x + 1) (i.1 + 2) = bitOf x (i.1 + 2) := bitOf_add_one_succ_of_even heven
    rw [hmsb, hb1, hb2]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k, hk⟩
      have hb0 : bitOf (x + 1) i.1 = bitOf x i.1 := by
        rw [hk]; exact bitOf_add_one_succ_of_even heven
      rw [hb0]

private lemma evenMidPolicy_ne_a_zero {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx0 : 0 < x)
    (hx : x < 2 ^ n) (heven : x % 2 = 0) (u : BlandVertex n) :
    evenMidPolicy n hn x hx u ≠ Sum.inl (.a ⟨0, hn⟩) := by
  have hlsb_ne : lsb x ≠ 0 := by
    intro h0; rw [lsb_eq_zero_iff hx0] at h0; omega
  cases u with
  | t =>
    simp only [evenMidPolicy_apply, reduceCtorEq, ↓reduceIte, canonicalPolicy_t, ne_eq,
      Sum.inl.injEq, BlandVertex.a.injEq, Fin.ext_iff]
    exact hlsb_ne
  | d => simp
  | s => simp
  | b i =>
    simp only [evenMidPolicy_apply, reduceCtorEq, ↓reduceIte, canonicalPolicy_b]
    split_ifs
    · exact fun h ↦ bNext_ne_a i _ (Sum.inl.inj h)
    · rw [aNext_def]
      split_ifs <;> simp
  | a i =>
    rw [evenMidPolicy_apply]
    split_ifs with hi
    · simp
    · rw [canonicalPolicy_a]
      split_ifs
      · simp
      · rw [aNext_def]
        split_ifs <;> simp
      · simp

/-- `enterEdge ⟨0, hn⟩` is an improving switch for `π_x` whenever `x` is even and
`x + 1 < 2 ^ n`. -/
theorem isImprovingSwitch_canonicalPolicy_enter_zero {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).IsImprovingSwitch (canonicalPolicy n hn x (by omega)) (.a ⟨0, hn⟩)
      (Sum.inl (.b ⟨0, hn⟩)) := by
  have hx : x < 2 ^ n := by omega
  rw [MDP.isImprovingSwitch_iff]
  refine ⟨enter_mem_agentEdges ⟨0, hn⟩, ?_⟩
  rw [MDP.reducedCost_def, reward_enter, zero_add, pow_one]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [policyValue_pi0 n hn]
  · have hls : 0 < lsb x := by
      by_contra h0
      have heq0 : lsb x = 0 := by omega
      rw [lsb_eq_zero_iff hx0] at heq0
      omega
    have hb0 := (policyValue_canonicalPolicy_b_zero_even hn hx0 hx heven).2
    by_cases hlsb1 : lsb x = 1
    · have ha0 : (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a ⟨0, hn⟩)) =
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) := by
        have hx1_bit : bitOf x 1 = true := hlsb1 ▸ bitOf_lsb hx0
        have hx0_bit : bitOf x 0 = false := (bitOf_add_one_zero_of_even heven).1
        have ha_eq := policyValue_canonicalPolicy_a_skip_of_succ hn hx (i := ⟨0, hn⟩)
          hx0_bit hx1_bit
        have hin : 0 + 1 < n := by have := lsb_lt_of_lt_two_pow hn hx; omega
        rw [aNext_of_lt hin] at ha_eq
        rw [ha_eq, policyValue_canonicalPolicy_t hn hx]
        simp [hlsb1]
      linarith
    · have h0f : bitOf x 0 = false := (bitOf_add_one_zero_of_even heven).1
      have h1f : bitOf x 1 = false := bitOf_eq_false_of_lt_lsb (by omega)
      have hmsb : 0 < msb x := lt_of_lt_of_le hls (lsb_le_msb hx0)
      have ha0 := policyValue_canonicalPolicy_a_board hn hx (i := ⟨0, hn⟩) h0f hmsb h1f
      norm_num at ha0
      linarith

/-- `evenMidPolicy n hn x hx` is weak unichain whenever `x` is even and `x + 1 < 2 ^ n`. -/
theorem evenMidPolicy_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (heven : x % 2 = 0) :
    (blandMDP n hn).IsWeakUnichain (evenMidPolicy n hn x (by omega)) :=
  MDP.isWeakUnichain_applySwitch_of_exists_optimal
    (canonicalPolicy_isWeakUnichain n hn x (by omega))
    ⟨optBlandPolicy n hn, optBlandPolicy_isWeakUnichain n hn, optBlandPolicy_isOptimalPolicy n hn⟩
    (isImprovingSwitch_canonicalPolicy_enter_zero hn hx1 heven)

/-- Exact vertex values under `evenMidPolicy n hn x hx` for positive even `x` with
`x + 1 < 2 ^ n`. -/
theorem policyValue_evenMidPolicy {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) (v : BlandVertex n ⊕ Empty) :
    (blandMDP n hn).policyValue (evenMidPolicy n hn x (by omega)) v =
      if v = Sum.inl (.a ⟨0, hn⟩) then
        (2 : ℝ) + (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega))
          (Sum.inl (.b ⟨0, hn⟩))
      else (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega)) v := by
  have hx : x < 2 ^ n := by omega
  let π := canonicalPolicy n hn x hx
  let π' := evenMidPolicy n hn x hx
  let val : BlandVertex n ⊕ Empty → ℝ := fun w ↦
    if w = Sum.inl (.a ⟨0, hn⟩) then (2 : ℝ) + (blandMDP n hn).policyValue π (Sum.inl (.b ⟨0, hn⟩))
    else (blandMDP n hn).policyValue π w
  have hbell_π := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  have hbell_val : (blandMDP n hn).SatisfiesBellman π' val := by
    rw [MDP.satisfiesBellman_iff]
    refine ⟨fun u ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
    · by_cases hu0 : u = .a ⟨0, hn⟩
      · subst hu0
        simp [val, π', reward_enter, pow_one]
      · have hne_target : π' u ≠ Sum.inl (.a ⟨0, hn⟩) :=
          evenMidPolicy_ne_a_zero hx0 hx heven u
        have hpi : π' u = canonicalPolicy n hn x hx u := by simp [π', hu0]
        have hne_π : canonicalPolicy n hn x hx u ≠ Sum.inl (.a ⟨0, hn⟩) := hpi ▸ hne_target
        dsimp only [val, π]
        simp only [Sum.inl.injEq, hu0, ↓reduceIte, hpi, hne_π]
        exact hbell_π.agent_eq u
    · cases hs'.eq (isSink_blandMDP n hn)
      simp [val, π, policyValue_canonicalPolicy_s hn hx]
  have heq := (MDP.eq_policyValue_of_satisfiesBellman
    (evenMidPolicy_isWeakUnichain hn hx1 heven) hbell_val).symm
  exact congrFun heq v

private lemma isBlandStep_of_enter_zero {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 ^ n)
    (himp : (blandMDP n hn).IsImprovingSwitch (canonicalPolicy n hn x hx) (.a ⟨0, hn⟩)
      (Sum.inl (.b ⟨0, hn⟩))) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn) (canonicalPolicy n hn x hx)
      ((blandMDP n hn).applySwitch (canonicalPolicy n hn x hx) (.a ⟨0, hn⟩)
        (Sum.inl (.b ⟨0, hn⟩)) (enter_mem_agentEdges ⟨0, hn⟩)) := by
  rw [MDP.isBlandStep_iff]
  refine ⟨.a ⟨0, hn⟩, Sum.inl (.b ⟨0, hn⟩), himp, rfl, fun u' v' h' ↦ ?_⟩
  rw [blandOrder_enter ⟨0, hn⟩]
  cases u' with
  | t =>
    obtain ⟨j, rfl⟩ := (mem_agentEdges_t_iff v').mp h'.mem_agentEdges
    exact absurd h' (no_pointer_improving hn hx j)
  | a i =>
    rcases (mem_agentEdges_a_iff i v').mp h'.mem_agentEdges with rfl | rfl | rfl
    · rw [blandOrder_enter i]; dsimp; omega
    · rw [blandOrder_skip i]; dsimp; omega
    · rw [blandOrder_board i]; dsimp; omega
  | b i =>
    rcases (mem_agentEdges_b_iff i v').mp h'.mem_agentEdges with rfl | rfl
    · rw [blandOrder_stay i]; dsimp; omega
    · rw [blandOrder_leave i]; dsimp; omega
  | d =>
    obtain rfl := (mem_agentEdges_d_iff v').mp h'.mem_agentEdges
    rw [blandOrder_dummy]; dsimp; omega
  | s =>
    obtain rfl := (mem_agentEdges_s_iff v').mp h'.mem_agentEdges
    rw [blandOrder_sink]; dsimp; omega

/-- For `x = 0`, `Bland` takes one step from `π_0` to `π_1`. -/
theorem isBlandStep_canonicalPolicy_zero (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (canonicalPolicy n hn 0 (by positivity))
      (canonicalPolicy n hn 1 (Nat.one_lt_two_pow (by omega))) := by
  have h1 : (0 : ℕ) + 1 < 2 ^ n := by simpa using Nat.one_lt_two_pow (show n ≠ 0 by omega)
  have himp := isImprovingSwitch_canonicalPolicy_enter_zero hn h1 rfl
  rw [← applySwitch_canonicalPolicy_zero_enter n hn]
  exact isBlandStep_of_enter_zero hn (by positivity) himp

/-- For even `x` with `x + 1 < 2 ^ n`, `Bland` first steps from `π_x` to
`evenMidPolicy n hn x hx`. -/
theorem isBlandStep_canonicalPolicy_even_enter {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (canonicalPolicy n hn x (by omega)) (evenMidPolicy n hn x (by omega)) := by
  have himp := isImprovingSwitch_canonicalPolicy_enter_zero hn hx1 heven
  rw [← applySwitch_canonicalPolicy_even_enter hn (by omega)]
  exact isBlandStep_of_enter_zero hn (by omega) himp

/-- At `evenMidPolicy n hn x hx` (`0 < x`, `x` even), `travelEdge ⟨0, hn⟩` is improving. -/
theorem isImprovingSwitch_evenMidPolicy_travel_zero {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).IsImprovingSwitch (evenMidPolicy n hn x (by omega)) .t
      (Sum.inl (.a ⟨0, hn⟩)) := by
  have hx : x < 2 ^ n := by omega
  rw [MDP.isImprovingSwitch_iff]
  refine ⟨travel_mem_agentEdges ⟨0, hn⟩, ?_⟩
  rw [MDP.reducedCost_def, reward_travel, zero_add,
    policyValue_evenMidPolicy hn hx0 hx1 heven (Sum.inl (.a ⟨0, hn⟩)),
    policyValue_evenMidPolicy hn hx0 hx1 heven (Sum.inl .t)]
  simp only [↓reduceIte, Sum.inl.injEq, reduceCtorEq]
  have hb0 := (policyValue_canonicalPolicy_b_zero_even hn hx0 hx heven).2
  linarith

/-- At `evenMidPolicy n hn x hx` (`0 < x`, `x` even, `x + 1 < 2 ^ n`), `Bland` takes `travel(0)`
to reach `π_{x+1}`. -/
theorem isBlandStep_evenMidPolicy_travel {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (evenMidPolicy n hn x (by omega)) (canonicalPolicy n hn (x + 1) hx1) := by
  have himp := isImprovingSwitch_evenMidPolicy_travel_zero hn hx0 hx1 heven
  rw [← applySwitch_evenMidPolicy_travel hn hx0 hx1 heven, MDP.isBlandStep_iff]
  refine ⟨.t, Sum.inl (.a ⟨0, hn⟩), himp, rfl, fun u' v' h' ↦ ?_⟩
  rw [blandOrder_travel ⟨0, hn⟩]
  exact (blandOrder_bounds ⟨(u', v'), h'.mem_agentEdges⟩).1

/-- Even-phase case of **Observation 15**: at `π_x` (`x` even,
`x + 1 < 2 ^ n`), `enter(0)` has strictly higher reduced cost than `skip(0)`. -/
theorem reducedCost_canonicalPolicy_even_enter_gt_skip {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).reducedCost (canonicalPolicy n hn x (by omega)) (.a ⟨0, hn⟩)
        (Sum.inl (aNext ⟨0, hn⟩)) <
      (blandMDP n hn).reducedCost (canonicalPolicy n hn x (by omega)) (.a ⟨0, hn⟩)
        (Sum.inl (.b ⟨0, hn⟩)) := by
  have hx : x < 2 ^ n := by omega
  rw [MDP.reducedCost_def, MDP.reducedCost_def, reward_skip, reward_enter, zero_add, pow_one]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [policyValue_pi0 n hn]
  · have hb0 := (policyValue_canonicalPolicy_b_zero_even hn hx0 hx heven).2
    have han_le :
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (aNext ⟨0, hn⟩)) ≤
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl .t) := by
      rw [aNext_def]
      split_ifs with hlt
      · exact policyValue_canonicalPolicy_a_le_t hn hx ⟨1, hlt⟩
      · rw [policyValue_canonicalPolicy_s]; exact policyValue_canonicalPolicy_nonneg hn hx _
    linarith

/-- Even-phase case of **Observation 15**: at `π_x` (`x` even,
`x + 1 < 2 ^ n`), `enter(0)` has strictly higher reduced cost than `board(0)`. -/
theorem reducedCost_canonicalPolicy_even_enter_gt_board {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) :
    (blandMDP n hn).reducedCost (canonicalPolicy n hn x (by omega)) (.a ⟨0, hn⟩) (Sum.inl .t) <
      (blandMDP n hn).reducedCost (canonicalPolicy n hn x (by omega)) (.a ⟨0, hn⟩)
        (Sum.inl (.b ⟨0, hn⟩)) := by
  have hx : x < 2 ^ n := by omega
  rw [MDP.reducedCost_def, MDP.reducedCost_def, reward_board, reward_enter, pow_one]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [policyValue_pi0 n hn]; norm_num
  · have hb0 := (policyValue_canonicalPolicy_b_zero_even hn hx0 hx heven).2
    linarith

/-- Even-phase case of **Observation 16**: at
`evenMidPolicy n hn x hx` (`0 < x`, `x` even), `travel(0)` is the unique improving travel edge. -/
theorem not_isImprovingSwitch_evenMidPolicy_travel_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx0 : 0 < x) (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    ¬ (blandMDP n hn).IsImprovingSwitch (evenMidPolicy n hn x (by omega)) .t
      (Sum.inl (.a i)) := by
  intro himp
  have hpos := himp.reducedCost_pos
  have hne_ai : (Sum.inl (.a i) : BlandVertex n ⊕ Empty) ≠ Sum.inl (.a ⟨0, hn⟩) := by
    intro h; exact hi (BlandVertex.a.inj (Sum.inl.inj h))
  rw [MDP.reducedCost_def, reward_travel, zero_add,
    policyValue_evenMidPolicy hn hx0 hx1 heven (Sum.inl (.a i)),
    policyValue_evenMidPolicy hn hx0 hx1 heven (Sum.inl .t)] at hpos
  simp only [hne_ai, ↓reduceIte, Sum.inl.injEq, reduceCtorEq] at hpos
  have hle := policyValue_canonicalPolicy_a_le_t hn (show x < 2 ^ n by omega) i
  linarith

/-- The sequence of policies visited by Bland's pivot rule from `π_x` to `π_{x+1}` for even `x`
with `x + 1 < 2 ^ n` (length `2` if `x = 0`, length `3` if `x > 0`). -/
noncomputable def evenPhaseTrace (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    List (Policy (blandMDP n hn)) :=
  if x = 0 then
    [canonicalPolicy n hn 0 (by omega), canonicalPolicy n hn 1 (by omega)]
  else
    [canonicalPolicy n hn x (by omega), evenMidPolicy n hn x (by omega),
      canonicalPolicy n hn (x + 1) hx1]

theorem evenPhaseTrace_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    evenPhaseTrace n hn x hx1 =
      if x = 0 then
        [canonicalPolicy n hn 0 (by omega), canonicalPolicy n hn 1 (by omega)]
      else
        [canonicalPolicy n hn x (by omega), evenMidPolicy n hn x (by omega),
          canonicalPolicy n hn (x + 1) hx1] := by
  rfl

theorem evenPhaseTrace_zero (n : ℕ) (hn : 1 ≤ n) (hx1 : 1 < 2 ^ n) :
    evenPhaseTrace n hn 0 hx1 =
      [canonicalPolicy n hn 0 (by omega), canonicalPolicy n hn 1 hx1] := by
  simp [evenPhaseTrace_def]

theorem evenPhaseTrace_pos {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x) (hx1 : x + 1 < 2 ^ n) :
    evenPhaseTrace n hn x hx1 =
      [canonicalPolicy n hn x (by omega), evenMidPolicy n hn x (by omega),
        canonicalPolicy n hn (x + 1) hx1] := by
  simp [evenPhaseTrace_def, hx0.ne']

theorem evenPhaseTrace_ne_nil (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    evenPhaseTrace n hn x hx1 ≠ [] := by
  rw [evenPhaseTrace_def]; split_ifs <;> simp

@[simp]
theorem evenPhaseTrace_head (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    (evenPhaseTrace n hn x hx1).head (evenPhaseTrace_ne_nil n hn x hx1) =
      canonicalPolicy n hn x (by omega) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [evenPhaseTrace_zero]
  · simp [evenPhaseTrace_pos hn hx0 hx1]

@[simp]
theorem evenPhaseTrace_getLast (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    (evenPhaseTrace n hn x hx1).getLast (evenPhaseTrace_ne_nil n hn x hx1) =
      canonicalPolicy n hn (x + 1) hx1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [evenPhaseTrace_zero]
  · simp [evenPhaseTrace_pos hn hx0 hx1]

theorem evenPhaseTrace_length_zero (n : ℕ) (hn : 1 ≤ n) (hx1 : 1 < 2 ^ n) :
    (evenPhaseTrace n hn 0 hx1).length = 2 := by
  simp [evenPhaseTrace_zero]

theorem evenPhaseTrace_length_pos {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) :
    (evenPhaseTrace n hn x hx1).length = 3 := by
  simp [evenPhaseTrace_pos hn hx0 hx1]

/-- **Lemma 10 (`\label{Bland applies even can phases}`, `main_arXiv.tex:546-573`)**: for every
even `x` with `x + 1 < 2 ^ n`, every consecutive pair in `evenPhaseTrace n hn x hx1` is a valid
Bland pivot step from `π_x` to `π_{x+1}`. -/
theorem bland_applies_even_can_phases {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (heven : x % 2 = 0) :
    (evenPhaseTrace n hn x hx1).IsChain ((blandMDP n hn).IsBlandStep (blandOrder n hn)) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rw [evenPhaseTrace_zero, List.isChain_cons_cons]
    exact ⟨isBlandStep_canonicalPolicy_zero n hn, List.isChain_singleton _⟩
  · rw [evenPhaseTrace_pos hn hx0 hx1, List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨isBlandStep_canonicalPolicy_even_enter hn hx1 heven,
      isBlandStep_evenMidPolicy_travel hn hx0 hx1 heven, List.isChain_singleton _⟩

end Lemma10

end Papers.arxiv_2309_14034
