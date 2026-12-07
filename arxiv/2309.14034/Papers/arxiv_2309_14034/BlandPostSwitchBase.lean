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

public import Papers.arxiv_2309_14034.BlandStability

/-!
# Post-Switch Stability Helpers and Even-Phase Post-Switch Bounds on `\mathcal{B}_n`

This module provides the suffix-transfer, above-`luz` potential, and even-phase / odd-phase value
lemmas used to establish post-switch reduced-cost negativity in `BlandPostSwitch.lean`.

## Main declarations

* `canon_above_a0_not_reaches_t_or_board`: vertices `.a r` (`0 < r`) either keep their canonical
  value or are bounded by the boarding inequality at `.t` under suffix agreement above `.a 0`.
* `aboveLuz_step_of_phase2`, `aboveLuz_policyValue_transfer`, `abovePotential_le_of_phase2`,
  `odd_aboveLuz_skip_not_reaches_or_board`: above-`luz` value transfer and potential bounds.
* `blandPostSwitch_even_enter0`, `blandPostSwitch_even_travel_canon`: post-switch reduced-cost
  negativity and canonical value comparison for positive even `x` (`enter(0)` and `travel(0)`).
* `oddAfterPhase4Prefix_val_t_eq`, `oddAfterPhase5_val_eq`: exact `policyValue` formulas after
  Phase 4 prefixes and Phase 5 of odd canonical transitions.

## Source correspondence

* `main_arXiv.tex`: supporting stability bounds for Lemma 24
  (`\label{xv before succeeding}`, lines 1693–1743 of `arXiv:2309.14034v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

section PostSwitchBase

private lemma bland_reaches_s_base {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (v : BlandVertex n) :
    ∃ t : ℕ, (policyNext π)^[t] v = .s := by
  obtain ⟨s', hs', hreach⟩ := ((blandMDP n hn).isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  cases hs'.eq (isSink_blandMDP n hn)
  obtain ⟨t, ht⟩ := hreach (Sum.inl v)
  rw [policyMatrix_pow_blandMDP] at ht
  exact ⟨t, by by_contra hne; simp [hne] at ht⟩

/-- Stepping from `AboveLuz (luz x)` under `oddAfterPhase2` stays in `AboveLuz (luz x)` unless
reaching `.t`. -/
lemma aboveLuz_step_of_phase2 {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {w : BlandVertex n} (hw : AboveLuz (luz x) w)
    (hne : policyNext (oddAfterPhase2 n hn x hx1 hodd) w ≠ .t) :
    AboveLuz (luz x) (policyNext (oddAfterPhase2 n hn x hx1 hodd) w) := by
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hnext := sum_inl_policyNext π₂ w
  rw [aboveLuz_def] at hw
  cases w with
  | t => exact False.elim hw
  | d =>
    have hd : π₂ .d = Sum.inl .s := by
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]; simp
    rw [hd, Sum.inl.injEq] at hnext; rw [hnext, aboveLuz_def]; trivial
  | s =>
    rw [π₂.apply_sink (isSink_blandMDP n hn), Sum.inl.injEq] at hnext
    rw [hnext, aboveLuz_def]; trivial
  | a i =>
    have hwi : luz x < i.1 := hw
    have hmem := π₂.mem_agentEdges (.a i); rw [← hnext] at hmem
    rcases (mem_agentEdges_a_iff i _).mp hmem with h | h | h
    · rw [Sum.inl.inj h, aboveLuz_def]; exact hwi.le
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · rw [aboveLuz_def]; dsimp; omega
      · rw [aboveLuz_def]; trivial
    · exact absurd (Sum.inl.inj h) hne
  | b i =>
    have hwi : luz x ≤ i.1 := hw
    have hmem := π₂.mem_agentEdges (.b i); rw [← hnext] at hmem
    rcases (mem_agentEdges_b_iff i _).mp hmem with h | h
    · rw [Sum.inl.inj h, bNext_def]; split_ifs
      · rw [aboveLuz_def]; dsimp; omega
      · rw [aboveLuz_def]; trivial
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · rw [aboveLuz_def]; dsimp; omega
      · rw [aboveLuz_def]; trivial

/-- Any `.a r` (`0 < r.1`) under a weak unichain policy agreeing with `π_x` strictly above `.a 0`
either keeps its canonical value or satisfies the boarding bound at `.t`. -/
lemma canon_above_a0_not_reaches_t_or_board {n : ℕ} {hn : 1 ≤ n} {x : ℕ}
    (hx : x < 2 ^ n) {τ : Policy (blandMDP n hn)} (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hagree : ∀ z : BlandVertex n, blandVertexOrder n (.a ⟨0, hn⟩) < blandVertexOrder n z →
      τ z = canonicalPolicy n hn x hx z)
    {r : Fin n} (hr : 0 < r.1) :
    ((blandMDP n hn).policyValue τ (Sum.inl (.a r)) =
        (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl (.a r)) ∧
      ∀ k : ℕ, (policyNext (canonicalPolicy n hn x hx))^[k] (.a r) ≠ .t) ∨
    ((blandMDP n hn).policyValue τ (Sum.inl (.a r)) ≤
        -(2 : ℝ) ^ (r.1 + 1) + 5 / 4 + (blandMDP n hn).policyValue τ (Sum.inl .t) ∧
      ∃ k : ℕ, (policyNext (canonicalPolicy n hn x hx))^[k] (.a r) = .t) := by
  let π := canonicalPolicy n hn x hx
  have hgt : ∀ j : Fin n, 0 < j.1 →
      blandVertexOrder n (.a ⟨0, hn⟩) < blandVertexOrder n (.a j) := fun j hj ↦ by
    simp only [blandVertexOrder_a]; omega
  by_cases hhit : ∃ k : ℕ, (policyNext π)^[k] (.a r) = .t
  · right
    classical
    let k := Nat.find hhit
    have hkt : (policyNext π)^[k] (.a r) = .t := Nat.find_spec hhit
    have hbτ := (blandMDP n hn).satisfiesBellman_policyValue hτ
    have hchain : ∀ m ≤ k, ∀ j : Fin n, r.1 ≤ j.1 →
        (policyNext π)^[k - m] (.a r) = .a j →
        (blandMDP n hn).policyValue τ (Sum.inl (.a j)) ≤
          -(2 : ℝ) ^ (j.1 + 1) + 5 / 4 + (blandMDP n hn).policyValue τ (Sum.inl .t) := by
      intro m; induction m with
      | zero => intro _ j _ heq; rw [Nat.sub_zero, hkt] at heq; cases heq
      | succ m ih =>
        intro hm j hjr heq
        have hag : τ (.a j) = π (.a j) := hagree (.a j) (hgt j (by omega))
        have hnxt_eq : (policyNext π)^[k - m] (.a r) = policyNext π (.a j) := by
          rw [show k - m = (k - (m + 1)) + 1 by omega, Function.iterate_succ_apply', heq]
        rcases (mem_agentEdges_a_iff j (π (.a j))).mp (π.mem_agentEdges (.a j)) with
          hact | hact | hact
        · exfalso
          have hnb : (BlandVertex.b j : BlandVertex n) ≠ .t ∧
              ∀ i : Fin n, (BlandVertex.b j : BlandVertex n) = .a i → π (.a i) ≠ Sum.inl .t :=
            ⟨by simp, fun _ h ↦ by cases h⟩
          have hspec := canonicalPolicy_nonBoarding_above_not_reaches_t hn hx (.a ⟨0, hn⟩)
            hagree (by simp only [blandVertexOrder_a, blandVertexOrder_b]; omega) hnb
          have hnrt : (policyNext π)^[m] (.b j) ≠ .t := by
            have := (hspec m).2.2
            rwa [(hspec m).1] at this
          have hkt' : (policyNext π)^[m + 1] (.a j) = .t := by
            rw [← heq, ← Function.iterate_add_apply, show m + 1 + (k - (m + 1)) = k by omega, hkt]
          rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hact] at hkt'
          exact hnrt hkt'
        · have hlt_n : j.1 + 1 < n := by
            by_contra hge
            have hns : (BlandVertex.s : BlandVertex n) ≠ .t ∧
                ∀ i : Fin n, (BlandVertex.s : BlandVertex n) = .a i → π (.a i) ≠ Sum.inl .t :=
              ⟨by simp, fun _ h ↦ by cases h⟩
            have hspec := canonicalPolicy_nonBoarding_above_not_reaches_t hn hx (.a ⟨0, hn⟩)
              hagree (by simp only [blandVertexOrder_a, blandVertexOrder_s]; omega) hns
            have hkt' : (policyNext π)^[m + 1] (.a j) = .t := by
              rw [← heq, ← Function.iterate_add_apply, show m + 1 + (k - (m + 1)) = k by omega, hkt]
            rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hact, aNext_of_eq hge] at hkt'
            exact (hspec m).2.2 (by rwa [(hspec m).1])
          have hb := hbτ.agent_eq (.a j)
          rw [hag, hact, reward_skip, zero_add, aNext_of_lt hlt_n] at hb
          rw [aNext_of_lt hlt_n] at hact
          have heq_next : (policyNext π)^[k - m] (.a r) = .a ⟨j.1 + 1, hlt_n⟩ := by
            rw [hnxt_eq, policyNext_eq_of_eq_inl hact]
          have hrec := ih (by omega) ⟨j.1 + 1, hlt_n⟩ (by dsimp; omega) heq_next
          have hpow : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ (j.1 + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          dsimp at hrec; linarith
        · have hb := hbτ.agent_eq (.a j)
          rw [hag, hact, reward_board] at hb
          linarith
    exact ⟨hchain k le_rfl r le_rfl (by simp), hhit⟩
  · left
    push Not at hhit
    have heq := policyValue_eq_canon_of_agree_gt_nonBoarding hn hx (.a ⟨0, hn⟩)
      hagree (hgt r hr) ⟨by simp, fun i hi hact ↦ by
        obtain rfl := BlandVertex.a.inj hi
        have hact' : π (.a r) = Sum.inl .t := hact
        exact hhit 1 (by rw [Function.iterate_one]; exact policyNext_eq_of_eq_inl hact')⟩ hτ
    exact ⟨heq, hhit⟩

/-- Value transfer on `AboveLuz (luz x)` from `oddAfterPhase2`. -/
lemma aboveLuz_policyValue_transfer {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {π_ref τ : Policy (blandMDP n hn)}
    (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hπ_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      π_ref w = oddAfterPhase2 n hn x hx1 hodd w)
    (hagree : ∀ w : BlandVertex n, AboveLuz (luz x) w → τ w = π_ref w)
    {w : BlandVertex n} (hw : AboveLuz (luz x) w) :
    ((∀ t : ℕ, (policyNext (oddAfterPhase2 n hn x hx1 hodd))^[t] w ≠ .t) →
      (blandMDP n hn).policyValue τ (Sum.inl w) =
        (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl w)) ∧
    ((∃ t : ℕ, (policyNext (oddAfterPhase2 n hn x hx1 hodd))^[t] w = .t) →
      (blandMDP n hn).policyValue τ (Sum.inl w) -
          (blandMDP n hn).policyValue τ (Sum.inl .t) =
        (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl w) -
          (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl .t)) := by
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  obtain ⟨m, hm⟩ := bland_reaches_s_base hwu₂ w
  have hb_τ := (blandMDP n hn).satisfiesBellman_policyValue hτ
  have hb₂ := (blandMDP n hn).satisfiesBellman_policyValue hwu₂
  induction m generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hm; subst hm
    exact ⟨fun _ ↦ by simp [isSink_blandMDP n hn], fun ⟨t, ht⟩ ↦ by
      have hs : ∀ r, (policyNext π₂)^[r] .s = .s := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih]
          exact policyNext_eq_of_eq_inl (π₂.apply_sink (isSink_blandMDP n hn))
      rw [hs] at ht; exact absurd ht (by simp)⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hm
    have hw1 := hb_τ.agent_eq w
    have hw2 := hb₂.agent_eq w
    rw [hagree w hw, hπ_ab w hw, ← sum_inl_policyNext π₂ w] at hw1
    rw [← sum_inl_policyNext π₂ w] at hw2
    by_cases hnt : policyNext π₂ w = .t
    · refine ⟨fun hno ↦ absurd hnt (hno 1), fun _ ↦ ?_⟩
      rw [hnt] at hw1 hw2; linarith
    · have ih' := ih (aboveLuz_step_of_phase2 hx1 hodd hw hnt) hm
      refine ⟨fun hno ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
      · have hno' : ∀ r, (policyNext π₂)^[r] (policyNext π₂ w) ≠ .t := fun r ↦ by
          simpa [Function.iterate_succ_apply] using hno (r + 1)
        rw [hw1, hw2, ih'.1 hno']
      · rcases t with _ | t
        · rw [Function.iterate_zero, id_eq] at ht; subst ht
          rw [aboveLuz_def] at hw; exact False.elim hw
        · rw [Function.iterate_succ_apply] at ht
          linarith [ih'.2 ⟨t, ht⟩]

/-- Upper bound `abovePotential π_ref C (.a j) ≤ C` for `luz x < j.1` when `π_ref` is weak
unichain, agrees with `oddAfterPhase2` on `AboveLuz (luz x)`, and `Val_{π₂}(t) ≤ C`. -/
lemma abovePotential_le_of_phase2 {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {π_ref : Policy (blandMDP n hn)}
    (hπ_ref : (blandMDP n hn).IsWeakUnichain π_ref)
    (hπ_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      π_ref w = oddAfterPhase2 n hn x hx1 hodd w)
    (C : ℝ) (hC : (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl .t) ≤ C)
    {j : Fin n} (hj : luz x < j.1) :
    abovePotential π_ref C (.a j) ≤ C := by
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hjab : AboveLuz (luz x) (.a j) := (aboveLuz_def (luz x) (.a j)).mpr hj
  have htr := aboveLuz_policyValue_transfer hx1 hodd hπ_ref hπ_ab (fun _ _ ↦ rfl) hjab
  have hgt_le := (oddAfterPhase2_val_spec hn hx1 hodd).2.2.2.2.2.2.1 j hj
  by_cases hhit : ∃ t : ℕ, (policyNext π_ref)^[t] (.a j) = .t
  · classical
    let k := Nat.find hhit
    have hkt : (policyNext π_ref)^[k] (.a j) = .t := Nat.find_spec hhit
    have hkmin : ∀ r < k, (policyNext π_ref)^[r] (.a j) ≠ .t := fun r hr ↦ Nat.find_min hhit hr
    have hrun : ∀ r ≤ k, (policyNext π₂)^[r] (.a j) = (policyNext π_ref)^[r] (.a j) ∧
        (r < k → AboveLuz (luz x) ((policyNext π₂)^[r] (.a j))) := by
      intro r hr; induction r with
      | zero => exact ⟨rfl, fun _ ↦ hjab⟩
      | succ r ihr =>
        obtain ⟨heq, hab⟩ := ihr (by omega)
        have hstep : policyNext π₂ ((policyNext π₂)^[r] (.a j)) =
            policyNext π_ref ((policyNext π_ref)^[r] (.a j)) := by
          rw [heq]; refine policyNext_eq_of_eq_inl ?_
          rw [sum_inl_policyNext, ← heq]; exact (hπ_ab _ (hab hr)).symm
        refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep],
          fun hr1 ↦ ?_⟩
        rw [Function.iterate_succ_apply']
        refine aboveLuz_step_of_phase2 hx1 hodd (hab hr) ?_
        have hnt := hkmin (r + 1) hr1
        rw [Function.iterate_succ_apply', ← hstep] at hnt; exact hnt
    have hhit₂ : ∃ t : ℕ, (policyNext π₂)^[t] (.a j) = .t := ⟨k, (hrun k le_rfl).1.trans hkt⟩
    have hdiff := htr.2 hhit₂
    rw [abovePotential_def]; simp only [hhit, ↓reduceIte]; linarith
  · have hno₂ : ∀ t : ℕ, (policyNext π₂)^[t] (.a j) ≠ .t := fun t ht ↦ by
      classical
      have hex' : ∃ t : ℕ, (policyNext π₂)^[t] (.a j) = .t := ⟨t, ht⟩
      let k := Nat.find hex'
      have hkt : (policyNext π₂)^[k] (.a j) = .t := Nat.find_spec hex'
      have hkmin : ∀ r < k, (policyNext π₂)^[r] (.a j) ≠ .t := fun r hr ↦ Nat.find_min hex' hr
      have hrun : ∀ r ≤ k, (policyNext π_ref)^[r] (.a j) = (policyNext π₂)^[r] (.a j) ∧
          (r < k → AboveLuz (luz x) ((policyNext π₂)^[r] (.a j))) := by
        intro r hr; induction r with
        | zero => exact ⟨rfl, fun _ ↦ hjab⟩
        | succ r ihr =>
          obtain ⟨heq, hab⟩ := ihr (by omega)
          have hstep : policyNext π_ref ((policyNext π_ref)^[r] (.a j)) =
              policyNext π₂ ((policyNext π₂)^[r] (.a j)) := by
            rw [heq]; exact policyNext_eq_of_eq_inl
              (by rw [sum_inl_policyNext]; exact hπ_ab _ (hab hr))
          refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep],
            fun hr1 ↦ ?_⟩
          rw [Function.iterate_succ_apply']
          exact aboveLuz_step_of_phase2 hx1 hodd (hab hr)
            (by simpa [Function.iterate_succ_apply'] using hkmin (r + 1) hr1)
      exact hhit ⟨k, (hrun k le_rfl).1.trans hkt⟩
    rw [abovePotential_of_not_reaches π_ref C (fun t ht ↦ hhit ⟨t, ht⟩), htr.1 hno₂]
    linarith

/-- For `luz x < r.1`, under any weak unichain `τ` agreeing with `oddAfterPhase2` on
`AboveLuz (luz x)`, either `Val_τ(.a r) = Val_{π₂}(.a r)` or `a_r` reaches `.t` under `π₂` and
satisfies the boarding inequality `Val_τ(.a r) ≤ -2^(r+1) + 5/4 + Val_τ(.t)`. -/
lemma odd_aboveLuz_skip_not_reaches_or_board {n : ℕ} {hn : 1 ≤ n} {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) {τ : Policy (blandMDP n hn)}
    (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hagree : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      τ w = oddAfterPhase2 n hn x hx1 hodd w)
    {r : Fin n} (hr : luz x < r.1) :
    ((blandMDP n hn).policyValue τ (Sum.inl (.a r)) =
        (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl (.a r)) ∧
      ∀ k : ℕ, (policyNext (oddAfterPhase2 n hn x hx1 hodd))^[k] (.a r) ≠ .t) ∨
    ((blandMDP n hn).policyValue τ (Sum.inl (.a r)) ≤
        -(2 : ℝ) ^ (r.1 + 1) + 5 / 4 + (blandMDP n hn).policyValue τ (Sum.inl .t) ∧
      ∃ k : ℕ, (policyNext (oddAfterPhase2 n hn x hx1 hodd))^[k] (.a r) = .t) := by
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  by_cases hhit : ∃ k : ℕ, (policyNext π₂)^[k] (.a r) = .t
  · right
    classical
    let k := Nat.find hhit
    have hkt : (policyNext π₂)^[k] (.a r) = .t := Nat.find_spec hhit
    have hbτ := (blandMDP n hn).satisfiesBellman_policyValue hτ
    have hchain : ∀ m ≤ k, ∀ j : Fin n, r.1 ≤ j.1 →
        (policyNext π₂)^[k - m] (.a r) = .a j →
        (blandMDP n hn).policyValue τ (Sum.inl (.a j)) ≤
          -(2 : ℝ) ^ (j.1 + 1) + 5 / 4 + (blandMDP n hn).policyValue τ (Sum.inl .t) := by
      intro m; induction m with
      | zero => intro _ j _ heq; rw [Nat.sub_zero, hkt] at heq; cases heq
      | succ m ih =>
        intro hm j hjr heq
        have hjab : AboveLuz (luz x) (.a j) :=
          (aboveLuz_def _ _).mpr (lt_of_lt_of_le hr hjr)
        have hag : τ (.a j) = π₂ (.a j) := hagree (.a j) hjab
        have hnxt_eq : (policyNext π₂)^[k - m] (.a r) = policyNext π₂ (.a j) := by
          rw [show k - m = (k - (m + 1)) + 1 by omega, Function.iterate_succ_apply', heq]
        rcases (mem_agentEdges_a_iff j (π₂ (.a j))).mp (π₂.mem_agentEdges (.a j)) with
          hact | hact | hact
        · exfalso
          have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
          have hstep1 : policyNext π₂ (.a j) = .b j := policyNext_eq_of_eq_inl hact
          have hag_b : ∀ z : BlandVertex n,
              blandVertexOrder n (.b ⟨luz x, hln⟩) < blandVertexOrder n z →
              π₂ z = canonicalPolicy n hn x (by omega) z := fun z hz ↦
            oddAfterPhase2_eq_canon_of_ne hx1 hodd
              (by rintro rfl; exact lt_irrefl _ hz)
              (by rintro rfl; simp only [blandVertexOrder_b] at hz; omega)
          have hnr_b : ∀ t : ℕ, (policyNext π₂)^[t] (.b j) ≠ .t := by
            have hnb : (BlandVertex.b j : BlandVertex n) ≠ .t ∧
                ∀ i : Fin n, (BlandVertex.b j : BlandVertex n) = .a i →
                  canonicalPolicy n hn x (by omega) (.a i) ≠ Sum.inl .t :=
              ⟨by simp, fun _ h ↦ by cases h⟩
            have hspec := canonicalPolicy_nonBoarding_above_not_reaches_t hn (by omega)
              (.b ⟨luz x, hln⟩) hag_b (by simp only [blandVertexOrder_b]; omega) hnb
            intro t ht
            have heq_t : ∀ s ≤ t, (policyNext (canonicalPolicy n hn x (by omega)))^[s] (.b j) =
                (policyNext π₂)^[s] (.b j) := fun s hs ↦ by
              induction s with
              | zero => rfl
              | succ s ihs =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihs (by omega)]
                have hgt : blandVertexOrder n (.b ⟨luz x, hln⟩) <
                    blandVertexOrder n ((policyNext π₂)^[s] (.b j)) := by
                  rw [← ihs (by omega), ← (hspec s).1]; exact (hspec s).2.1
                exact policyNext_eq_of_eq_inl
                  (by rw [sum_inl_policyNext]; exact (hag_b _ hgt).symm)
            rw [← heq_t t le_rfl] at ht
            exact (hspec t).2.2 (by rwa [(hspec t).1])
          have hkt' : (policyNext π₂)^[m + 1] (.a j) = .t := by
            rw [← heq, ← Function.iterate_add_apply, show m + 1 + (k - (m + 1)) = k by omega, hkt]
          rw [Function.iterate_succ_apply, hstep1] at hkt'
          exact hnr_b m hkt'
        · have hlt_n : j.1 + 1 < n := by
            by_contra hge
            have hs_eq : policyNext π₂ (.a j) = .s := by
              rw [policyNext_eq_of_eq_inl hact, aNext_of_eq hge]
            have hkt' : (policyNext π₂)^[m + 1] (.a j) = .t := by
              rw [← heq, ← Function.iterate_add_apply, show m + 1 + (k - (m + 1)) = k by omega, hkt]
            rw [Function.iterate_succ_apply, hs_eq] at hkt'
            have hs_fix : ∀ q : ℕ, (policyNext π₂)^[q] .s = .s := fun q ↦ by
              induction q with
              | zero => rfl
              | succ q ihq =>
                rw [Function.iterate_succ_apply', ihq]
                exact policyNext_eq_of_eq_inl (π₂.apply_sink (isSink_blandMDP n hn))
            rw [hs_fix] at hkt'; cases hkt'
          have hb := hbτ.agent_eq (.a j)
          rw [hag, hact, reward_skip, zero_add, aNext_of_lt hlt_n] at hb
          rw [aNext_of_lt hlt_n] at hact
          have heq_next : (policyNext π₂)^[k - m] (.a r) = .a ⟨j.1 + 1, hlt_n⟩ := by
            rw [hnxt_eq, policyNext_eq_of_eq_inl hact]
          have hrec := ih (by omega) ⟨j.1 + 1, hlt_n⟩ (by dsimp; omega) heq_next
          have hpow : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ (j.1 + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          dsimp at hrec; linarith
        · have hb := hbτ.agent_eq (.a j)
          rw [hag, hact, reward_board] at hb
          linarith
    exact ⟨hchain k le_rfl r le_rfl (by simp), hhit⟩
  · left
    push Not at hhit
    have htr := aboveLuz_policyValue_transfer hx1 hodd hτ (fun _ _ ↦ rfl) hagree
      ((aboveLuz_def (luz x) (.a r)).mpr hr)
    exact ⟨htr.1 hhit, hhit⟩

/-- Post-switch reduced-cost negativity for `enter(0)` at any positive even canonical policy
`π_x` (`0 < x`, `x + 1 < 2 ^ n`). -/
lemma blandPostSwitch_even_enter0 {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) {τ : Policy (blandMDP n hn)}
    (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hagree : ∀ z : BlandVertex n, blandVertexOrder n (.a ⟨0, hn⟩) ≤ blandVertexOrder n z →
      τ z = evenMidPolicy n hn x (by omega) z) :
    ∀ dst : BlandVertex n ⊕ Empty, (.a ⟨0, hn⟩, dst) ∈ (blandMDP n hn).agentEdges →
      dst ≠ evenMidPolicy n hn x (by omega) (.a ⟨0, hn⟩) →
      (blandMDP n hn).reducedCost τ (.a ⟨0, hn⟩) dst < 0 := by
  have hx : x < 2 ^ n := by omega
  let π := canonicalPolicy n hn x hx
  let πm := evenMidPolicy n hn x hx
  have hb₀_nr : ∀ w : BlandVertex n, blandVertexOrder n (.a ⟨0, hn⟩) < blandVertexOrder n w →
      πm w = π w := fun w hw ↦ by
    have hne : w ≠ .a ⟨0, hn⟩ := fun h ↦ by rw [h] at hw; exact lt_irrefl _ hw
    simp [πm, π, evenMidPolicy_apply, hne]
  have hag_canon : ∀ z : BlandVertex n, blandVertexOrder n (.a ⟨0, hn⟩) < blandVertexOrder n z →
      τ z = π z := fun z hz ↦ (hagree z hz.le).trans (hb₀_nr z hz)
  have hb0_eq : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨0, hn⟩)) =
      (blandMDP n hn).policyValue π (Sum.inl (.b ⟨0, hn⟩)) :=
    policyValue_eq_canon_of_agree_gt_nonBoarding hn hx (.a ⟨0, hn⟩) hag_canon
      (by simp [blandVertexOrder_a, blandVertexOrder_b]) ⟨by simp, fun _ h ↦ by cases h⟩ hτ
  have ha0_eq : (blandMDP n hn).policyValue τ (Sum.inl (.a ⟨0, hn⟩)) =
      (2 : ℝ) + (blandMDP n hn).policyValue π (Sum.inl (.b ⟨0, hn⟩)) := by
    have hb := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.a ⟨0, hn⟩)
    have ha : τ (.a ⟨0, hn⟩) = Sum.inl (.b ⟨0, hn⟩) := by rw [hagree _ le_rfl]; simp
    rw [ha, reward_enter, pow_one, hb0_eq] at hb; exact hb
  have hb0_ge_t := (policyValue_canonicalPolicy_b_zero_even hn hx0 hx heven).2
  have ht_le_a0 : (blandMDP n hn).policyValue τ (Sum.inl .t) ≤
      (blandMDP n hn).policyValue τ (Sum.inl (.a ⟨0, hn⟩)) := by
    obtain ⟨j, hj⟩ := (mem_agentEdges_t_iff (τ .t)).mp (τ.mem_agentEdges .t)
    have hbt := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq .t
    rw [hj, reward_travel, zero_add] at hbt
    by_cases hj0 : j = ⟨0, hn⟩
    · subst hj0; linarith
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      rcases canon_above_a0_not_reaches_t_or_board hx hτ hag_canon hj_pos with
        ⟨heq, _⟩ | ⟨hle, _⟩
      · have hle_t := policyValue_canonicalPolicy_a_le_t hn hx j
        linarith
      · have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (j.1 + 1) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ j.1 + 1 by omega)
          norm_num at this; exact this
        linarith
  intro dst hmem hne
  have hact : πm (.a ⟨0, hn⟩) = Sum.inl (.b ⟨0, hn⟩) := by simp [πm]
  rcases (mem_agentEdges_a_iff ⟨0, hn⟩ dst).mp hmem with rfl | rfl | rfl
  · exact absurd hact.symm hne
  · rw [MDP.reducedCost_def, reward_skip, zero_add, aNext_def]
    split_ifs with h1
    · rcases canon_above_a0_not_reaches_t_or_board hx hτ hag_canon (r := ⟨1, h1⟩)
        (by dsimp; omega) with ⟨heq, _⟩ | ⟨hle, _⟩
      · have hle_t := policyValue_canonicalPolicy_a_le_t hn hx ⟨1, h1⟩
        linarith
      · have hpow : (4 : ℝ) = (2 : ℝ) ^ ((⟨1, h1⟩ : Fin n).1 + 1) := by norm_num
        linarith
    · rw [(blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn)]
      have hnn := policyValue_canonicalPolicy_nonneg hn hx (Sum.inl (.b ⟨0, hn⟩))
      linarith
  · rw [MDP.reducedCost_def, reward_board]; norm_num; linarith

/-- Under `π_{x+1}` for positive even `x`, `Val_{π_{x+1}}(.a i) < Val_{π_{x+1}}(.t)` for every
`i ≠ 0`. -/
lemma blandPostSwitch_even_travel_canon {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx0 : 0 < x)
    (hx1 : x + 1 < 2 ^ n) (heven : x % 2 = 0) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn (x + 1) hx1) (Sum.inl (.a i)) <
      (blandMDP n hn).policyValue (canonicalPolicy n hn (x + 1) hx1) (Sum.inl .t) := by
  let π' := canonicalPolicy n hn (x + 1) hx1
  have hwu' := canonicalPolicy_isWeakUnichain n hn (x + 1) hx1
  have hb0 := (policyValue_canonicalPolicy_b_zero_even hn hx0 (by omega : x < 2 ^ n) heven).2
  have hle_t := policyValue_canonicalPolicy_a_le_t hn (show x < 2 ^ n by omega) i
  have hag_canon : ∀ z : BlandVertex n, blandVertexOrder n (.a ⟨0, hn⟩) < blandVertexOrder n z →
      π' z = canonicalPolicy n hn x (by omega) z := fun z hz ↦ by
    cases z with
    | t => simp at hz
    | d | s => simp [π']
    | a j =>
      have hj : 0 < j.1 := by simp [blandVertexOrder_a] at hz; omega
      rcases Nat.exists_eq_succ_of_ne_zero hj.ne' with ⟨k, hjk⟩
      simp [π', canonicalPolicy_a, hjk, bitOf_add_one_succ_of_even heven,
        msb_add_one_of_even hx0 heven]
    | b j =>
      simp only [π', canonicalPolicy_b, bitOf_add_one_succ_of_even heven,
        msb_add_one_of_even hx0 heven]
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨k, hjk⟩
        simp [hjk, bitOf_add_one_succ_of_even heven]
  have ht_eq : (blandMDP n hn).policyValue π' (Sum.inl .t) =
      (2 : ℝ) + (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega))
        (Sum.inl (.b ⟨0, hn⟩)) := by
    rw [policyValue_canonicalPolicy_t hn hx1,
      show (⟨lsb (x + 1), lsb_lt_of_lt_two_pow hn hx1⟩ : Fin n) = ⟨0, hn⟩ from
        Fin.ext (by dsimp only; rw [lsb_add_one_eq_luz, luz_eq_zero_of_even heven])]
    have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hwu').agent_eq (.a ⟨0, hn⟩)
    rw [canonicalPolicy_a_enter (by simp [bitOf_add_one_zero_of_even heven]), reward_enter,
      pow_one] at hbell
    have hbeq : (blandMDP n hn).policyValue π' (Sum.inl (.b ⟨0, hn⟩)) =
        (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega)) (Sum.inl (.b ⟨0, hn⟩)) :=
      policyValue_eq_canon_of_agree_gt_nonBoarding hn (by omega) (.a ⟨0, hn⟩) hag_canon
        (by simp [blandVertexOrder_a, blandVertexOrder_b]) ⟨by simp, fun _ h ↦ by cases h⟩ hwu'
    linarith
  have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
  rcases canon_above_a0_not_reaches_t_or_board (by omega : x < 2 ^ n) hwu' hag_canon hi_pos with
    ⟨heq, _⟩ | ⟨hle, _⟩
  · linarith
  · have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ i.1 + 1 by omega)
      norm_num at this; exact this
    linarith

/-- Exact value of `.t` under any prefix `oddAfterPhase4Prefix`. -/
lemma oddAfterPhase4Prefix_val_t_eq {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {k : ℕ} (hk : k ≤ luz x - 1) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
      (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue (oddAfterPhase4Prefix n hn x hx1 hodd k hk) (Sum.inl .t) =
      (2 : ℝ) ^ (luz x + 1) + B₀ := by
  intro hln B₀
  let πk := oddAfterPhase4Prefix n hn x hx1 hodd k hk
  have hwu := oddAfterPhase4Prefix_isWeakUnichain hn hx1 hodd k hk
  have hab : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      πk w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [aboveLuz_def] at hw
    rw [oddAfterPhase4Prefix_eq]
    have hnex : ¬ ∃ j : Fin n, j.1 < k ∧ w = .a j := by
      rintro ⟨j, _, rfl⟩; dsimp at hw; omega
    rw [ite_eq_right (fun h ↦ absurd h hnex), oddAfterPhase3_eq]
    cases w with
    | t => exact False.elim hw
    | d | s | b _ => simp
    | a j =>
      have hne : j ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; dsimp at hw; omega
      simp [hne]
  have ha_eq : πk (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
      oddAfterPhase3_eq]; simp
  have ht_eq : πk .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase4Prefix_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
    simp
  exact (oddPhase_above_values_of_agree hn hx1 hodd hwu hab ha_eq ht_eq).2.2.1

/-- Exact values around level `luz x - 1` and `luz x` after Phase 5 (`skip(luz x - 1)`), valid for
all odd `x` with `x + 1 < 2 ^ n` (including `luz x = 1`). -/
lemma oddAfterPhase5_val_eq {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    let hlpos : 0 < luz x := luz_pos_of_odd hodd
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π₅ := oddAfterPhase5 n hn x hx1 hodd
    let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
      (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue π₅ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ ∧
      (blandMDP n hn).policyValue π₅ (Sum.inl (.a ⟨luz x, hln⟩)) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (blandMDP n hn).policyValue π₅ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (blandMDP n hn).policyValue π₅ (Sum.inl (.a ⟨luz x - 1, by omega⟩)) =
        (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (blandMDP n hn).policyValue π₅ (Sum.inl (.b ⟨luz x - 1, by omega⟩)) = 3 / 4 + B₀ := by
  intro hlpos hln π₅ B₀
  have hwu := oddAfterPhase5_isWeakUnichain hn hx1 hodd
  have hab : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      π₅ w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [aboveLuz_def] at hw
    rw [oddAfterPhase5_eq,
      ite_eq_right (by rintro rfl; dsimp at hw; omega),
      oddAfterPhase4_eq,
      ite_eq_right (by rintro ⟨j, _, rfl⟩; dsimp at hw; omega),
      oddAfterPhase3_eq]
    cases w with
    | t => exact False.elim hw
    | d | s | b _ => simp
    | a j =>
      have hne : j ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; dsimp at hw; omega
      simp [hne]
  have ha_eq : π₅ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase5_eq, ite_eq_right (by simp [Fin.ext_iff]; omega),
      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
      oddAfterPhase3_eq]; simp
  have ht_eq : π₅ .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase5_eq, ite_eq_right (by simp),
      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
  obtain ⟨hvb, hva, hvt, _⟩ := oddPhase_above_values_of_agree hn hx1 hodd hwu hab ha_eq ht_eq
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hwu
  have hap : π₅ (.a ⟨luz x - 1, by omega⟩) = Sum.inl (aNext ⟨luz x - 1, by omega⟩) := by
    rw [oddAfterPhase5_eq, ite_eq_left rfl]
  have hvp_a : (blandMDP n hn).policyValue π₅ (Sum.inl (.a ⟨luz x - 1, by omega⟩)) =
      (2 : ℝ) ^ (luz x + 1) + B₀ := by
    have h := hb_σ.agent_eq (.a ⟨luz x - 1, by omega⟩)
    rw [hap, reward_skip, zero_add, aNext_of_lt (by dsimp; omega),
      show (⟨luz x - 1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega), hva] at h
    exact h
  have hbp : π₅ (.b ⟨luz x - 1, by omega⟩) = Sum.inl (bNext ⟨luz x - 1, by omega⟩) := by
    rw [oddAfterPhase5_eq, ite_eq_right (by simp),
      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
    simp only [reduceCtorEq, ↓reduceIte]; exact oddAfterPhase2_b_pred n hn x hx1 hodd
  have hvp_b :
      (blandMDP n hn).policyValue π₅ (Sum.inl (.b ⟨luz x - 1, by omega⟩)) = 3 / 4 + B₀ := by
    have h := hb_σ.agent_eq (.b ⟨luz x - 1, by omega⟩)
    rw [hbp, reward_stay, bNext_of_lt (by dsimp; omega),
      show (⟨luz x - 1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega), hvb] at h
    exact h
  exact ⟨hvb, hva, hvt, hvp_a, hvp_b⟩

end PostSwitchBase

end Papers.arxiv_2309_14034
