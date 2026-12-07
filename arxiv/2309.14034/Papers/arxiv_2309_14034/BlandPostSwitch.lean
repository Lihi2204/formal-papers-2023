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

public import Papers.arxiv_2309_14034.BlandPostSwitchBase

/-!
# Post-Switch Reduced-Cost Stability and Vertex Revisit Property on `\mathcal{B}_n`

This module establishes the post-switch non-improving reduced-cost stability property along
`blandFullSwitches` on `blandMDP` and deduces the higher-vertex revisit property (each switch at
a previously switched vertex must be preceded by switching a strictly higher vertex in
`blandVertexOrder`).

## Main declarations

* `blandPostSwitch_reducedCost_neg`: any non-active edge out of `e.1.1` remains strictly negative
  in reduced cost under weak unichain `τ` agreeing with `πNext` on `{z | N_V(e.1.1) ≤ N_V(z)}`
  whenever `Val_{πNext}(.t) ≤ Val_τ(.t)`.
* `blandFullSwitches_revisit_higher_vertex`: between any two switches in `blandFullSwitches n hn`
  originating at the same vertex `v`, some intermediate switch originates at a vertex `u` with
  `blandVertexOrder n v < blandVertexOrder n u`.
* `blandFullSwitches_src_ne_s`, `policyValue_canon_mem_blandFullTrace_nonneg`: non-sink source and
  value nonnegativity along `blandFullTrace n hn`.

## Source correspondence

* `main_arXiv.tex`: post-switch stability and revisit arguments
  supporting Lemma 24 (`\label{xv before succeeding}`, lines 1693–1743) and Lemma
  `\label{pr conditions}` (lines 1747–1772 of `arXiv:2309.14034v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Post-Switch Non-Improving Stability on `\mathcal{B}_n` -/

section PostSwitchStability

private lemma bland_reaches_s_post {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (v : BlandVertex n) :
    ∃ t : ℕ, (policyNext π)^[t] v = .s := by
  obtain ⟨s', hs', hreach⟩ := ((blandMDP n hn).isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  cases hs'.eq (isSink_blandMDP n hn)
  obtain ⟨t, ht⟩ := hreach (Sum.inl v)
  rw [policyMatrix_pow_blandMDP] at ht
  exact ⟨t, by by_contra hne; simp [hne] at ht⟩

private lemma policyValue_eq_of_reach_agree {n : ℕ} {hn : 1 ≤ n}
    {π' τ : Policy (blandMDP n hn)} (hπ' : (blandMDP n hn).IsWeakUnichain π')
    (hτ : (blandMDP n hn).IsWeakUnichain τ) (S : BlandVertex n → Prop)
    (hS : ∀ w : BlandVertex n, S w → τ w = π' w ∧ S (policyNext π' w))
    {w : BlandVertex n} (hw : S w) :
    (blandMDP n hn).policyValue τ (Sum.inl w) =
      (blandMDP n hn).policyValue π' (Sum.inl w) := by
  obtain ⟨t, ht⟩ := bland_reaches_s_post hπ' w
  have hb_π := (blandMDP n hn).satisfiesBellman_policyValue hπ'
  have hb_τ := (blandMDP n hn).satisfiesBellman_policyValue hτ
  induction t generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at ht; subst ht
    rw [(blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn),
      (blandMDP n hn).policyValue_sink π' (isSink_blandMDP n hn)]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    obtain ⟨heq, hnxt⟩ := hS w hw
    have h1 := hb_τ.agent_eq w; have h2 := hb_π.agent_eq w
    rw [heq] at h1; rw [← sum_inl_policyNext π' w] at h1 h2
    rw [h1, h2, ih hnxt ht]

private lemma oddAfterPhase6Prefix_vals {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {k : ℕ} (hk : k < luz x - 2) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π' := oddAfterPhase6Prefix n hn x hx1 hodd k hk.le
    let B₀ := (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
      (Sum.inl (.b ⟨luz x, hln⟩))
    (∀ w : BlandVertex n, AboveLuz (luz x) w →
      π' w = oddAfterPhase2 n hn x hx1 hodd w) ∧
    (∀ t : ℕ, (policyNext π')^[t] (.b ⟨luz x, hln⟩) ≠ .t) ∧
    (∀ t : ℕ, (policyNext π')^[t] (.a ⟨luz x, hln⟩) ≠ .t) ∧
    (∀ t : ℕ, (policyNext π')^[t] (.a ⟨luz x - 1, by omega⟩) ≠ .t) ∧
    (blandMDP n hn).policyValue π' (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ ∧
    (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨luz x, hln⟩)) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
    (blandMDP n hn).policyValue π' (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
    (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨luz x - 1, by omega⟩)) =
      (2 : ℝ) ^ (luz x + 1) + B₀ ∧
    (∀ j : Fin n, j.1 < luz x - 1 → π' (.a j) = Sum.inl .t) ∧
    (∀ j : Fin n, k ≤ j.1 → j.1 ≤ luz x - 2 →
      (∀ t : ℕ, (policyNext π')^[t] (.b j) ≠ .t) ∧
      (blandMDP n hn).policyValue π' (Sum.inl (.b j)) =
        (2 : ℝ) ^ (luz x + 1) + (3 / 4 : ℝ) * ((luz x - 2 - j.1 : ℕ) : ℝ) + B₀) := by
  intro hln π' B₀
  have hwu := oddAfterPhase6Prefix_isWeakUnichain hn hx1 hodd k hk.le
  have hab : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      π' w = oddAfterPhase2 n hn x hx1 hodd w := fun w hw ↦ by
    rw [aboveLuz_def] at hw; rw [oddAfterPhase6Prefix_eq]
    cases w with
    | t => exact False.elim hw
    | d | s =>
      dsimp only; rw [oddAfterPhase5_eq, ite_eq_right (by simp), oddAfterPhase4_eq,
        ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
    | a i =>
      dsimp only
      have hne1 : BlandVertex.a i ≠ .a ⟨luz x - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hne2 : ¬ ∃ j : Fin n, j.1 < luz x - 1 ∧ BlandVertex.a i = .a j := by
        rintro ⟨j, _, h⟩; obtain rfl := BlandVertex.a.inj h; omega
      have hne3 : i ≠ ⟨luz x, hln⟩ := fun h ↦ by subst h; dsimp at hw; omega
      rw [oddAfterPhase5_eq, ite_eq_right hne1, oddAfterPhase4_eq, ite_eq_right hne2,
        oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp [hne3])]
    | b i =>
      dsimp only; rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
        oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
  have ha_eq : π' (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    have hne : BlandVertex.a ⟨luz x, hln⟩ ≠ .a ⟨luz x - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [oddAfterPhase5_eq, ite_eq_right hne, oddAfterPhase4_eq,
      ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega), oddAfterPhase3_eq]; simp
  have ht_eq : π' .t = Sum.inl (.a ⟨luz x, hln⟩) := by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    rw [oddAfterPhase5_eq, ite_eq_right (by simp), oddAfterPhase4_eq,
      ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp
  obtain ⟨hvb, hva, hvt, _⟩ := oddPhase_above_values_of_agree hn hx1 hodd hwu hab ha_eq ht_eq
  have hbnr : ∀ t : ℕ, (policyNext π')^[t] (.b ⟨luz x, hln⟩) ≠ .t :=
    not_reaches_t_of_agree_aboveLuz hn hx1 hodd hab
  have hanr : ∀ t : ℕ, (policyNext π')^[t] (.a ⟨luz x, hln⟩) ≠ .t := fun t ↦ by
    cases t with
    | zero => simp
    | succ t =>
      rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl ha_eq]
      exact hbnr t
  have ha_p : π' (.a ⟨luz x - 1, by omega⟩) = Sum.inl (aNext ⟨luz x - 1, by omega⟩) := by
    rw [oddAfterPhase6Prefix_eq]; dsimp only; rw [oddAfterPhase5_eq, ite_eq_left rfl]
  have hap_nr : ∀ t : ℕ, (policyNext π')^[t] (.a ⟨luz x - 1, by omega⟩) ≠ .t := fun t ↦ by
    cases t with
    | zero => simp
    | succ t =>
      rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl ha_p, aNext_of_lt (by dsimp; omega),
        show (⟨luz x - 1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega)]
      exact hanr t
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hwu
  have hvap : (blandMDP n hn).policyValue π' (Sum.inl (.a ⟨luz x - 1, by omega⟩)) =
      (2 : ℝ) ^ (luz x + 1) + B₀ := by
    have h := hb_σ.agent_eq (.a ⟨luz x - 1, by omega⟩)
    rw [ha_p, reward_skip, zero_add, aNext_of_lt (by dsimp; omega),
      show (⟨luz x - 1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega), hva] at h
    exact h
  have ha_lt : ∀ j : Fin n, j.1 < luz x - 1 → π' (.a j) = Sum.inl .t := fun j hj ↦ by
    rw [oddAfterPhase6Prefix_eq]; dsimp only
    rw [oddAfterPhase5_eq, ite_eq_right (by simp [Fin.ext_iff]; omega), oddAfterPhase4_eq,
      ite_eq_left ⟨j, hj, rfl⟩]
  have hb_ge : ∀ m : ℕ, ∀ j : Fin n, k ≤ j.1 → j.1 ≤ luz x - 2 → luz x - 2 - j.1 = m →
      (∀ t : ℕ, (policyNext π')^[t] (.b j) ≠ .t) ∧
      (blandMDP n hn).policyValue π' (Sum.inl (.b j)) =
        (2 : ℝ) ^ (luz x + 1) + (3 / 4 : ℝ) * ((luz x - 2 - j.1 : ℕ) : ℝ) + B₀ := by
    intro m; induction m with
    | zero =>
      intro j _ hj2 hm
      have hjeq : j = ⟨luz x - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hba : π' (.b j) = Sum.inl (aNext j) := by
        rw [oddAfterPhase6Prefix_eq]; dsimp only
        rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
          oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
      refine ⟨fun t ↦ by
        cases t with
        | zero => simp
        | succ t =>
          rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hba, aNext_of_lt (by omega),
            show (⟨j.1 + 1, _⟩ : Fin n) = ⟨luz x - 1, by omega⟩ from
              Fin.ext (by dsimp; rw [hjeq]; dsimp; omega)]
          exact hap_nr t, ?_⟩
      have h := hb_σ.agent_eq (.b j)
      rw [hba, reward_leave, zero_add, aNext_of_lt (by omega),
        show (⟨j.1 + 1, _⟩ : Fin n) = ⟨luz x - 1, by omega⟩ from
          Fin.ext (by dsimp; rw [hjeq]; dsimp; omega), hvap] at h
      rw [h, hm, Nat.cast_zero, mul_zero, add_zero]
    | succ m ih =>
      intro j hkj hj2 hm
      have hba : π' (.b j) = Sum.inl (bNext j) := by
        rw [oddAfterPhase6Prefix_eq]; simp [hkj, show j.1 < luz x - 2 by omega]
      obtain ⟨hnr, hval⟩ := ih ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)
      refine ⟨fun t ↦ by
        cases t with
        | zero => simp
        | succ t =>
          rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hba, bNext_of_lt (by omega)]
          exact hnr t, ?_⟩
      have h := hb_σ.agent_eq (.b j)
      rw [hba, reward_stay, bNext_of_lt (by omega), hval] at h
      have hcast : ((luz x - 2 - j.1 : ℕ) : ℝ) =
          ((luz x - 2 - (⟨j.1 + 1, by omega⟩ : Fin n).1 : ℕ) : ℝ) + 1 := by
        dsimp; rw [show luz x - 2 - j.1 = (luz x - 2 - (j.1 + 1)) + 1 by omega,
          Nat.cast_add, Nat.cast_one]
      rw [h, hcast]; ring
  exact ⟨hab, hbnr, hanr, hap_nr, hvb, hva, hvt, hvap, ha_lt,
    fun j hj1 hj2 ↦ hb_ge (luz x - 2 - j.1) j hj1 hj2 rfl⟩

private lemma blandPostSwitch_odd_step {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {π : Policy (blandMDP n hn)} {e : (blandMDP n hn).AgentEdge}
    {πNext : Policy (blandMDP n hn)} (hspec : OddStepSpec n hn x hx1 hodd π e πNext)
    {τ : Policy (blandMDP n hn)} (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hagree : ∀ z : BlandVertex n, blandVertexOrder n e.1.1 ≤ blandVertexOrder n z →
      τ z = πNext z)
    (ht_ge : (blandMDP n hn).policyValue πNext (Sum.inl .t) ≤
      (blandMDP n hn).policyValue τ (Sum.inl .t)) :
    ∀ dst : BlandVertex n ⊕ Empty, (e.1.1, dst) ∈ (blandMDP n hn).agentEdges →
      dst ≠ πNext e.1.1 → (blandMDP n hn).reducedCost τ e.1.1 dst < 0 := by
  have hx : x < 2 ^ n := by omega
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have h2spec := oddAfterPhase2_val_spec hn hx1 hodd; dsimp only at h2spec
  rw [oddStepSpec_iff] at hspec
  rcases hspec.2.2.2 with ⟨hb, rfl, he_eq, rfl⟩ | ⟨hc, rfl, he_eq, rfl⟩ |
      ⟨rfl, he_eq, rfl⟩ | ⟨rfl, he_eq, rfl⟩ | ⟨k, hk, rfl, he_eq, rfl⟩ |
      ⟨rfl, he_eq, rfl⟩ | ⟨k, hk, rfl, he_eq, rfl⟩ | ⟨hl1, rfl, he_eq, rfl⟩
  · -- Phase 1: `leave(luz x)` at `.b (luz x)`
    intro dst hmem hne
    have hs : e.1.1 = .b ⟨luz x, hln⟩ := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    have hact : oddAfterPhase1 n hn x hx1 (.b ⟨luz x, hln⟩) = Sum.inl (aNext ⟨luz x, hln⟩) := by
      rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb, MDP.applySwitch_apply]; simp
    rcases (mem_agentEdges_b_iff ⟨luz x, hln⟩ dst).mp hmem with rfl | rfl
    · have hag_gt : ∀ z : BlandVertex n,
          blandVertexOrder n (.b ⟨luz x, hln⟩) < blandVertexOrder n z →
          τ z = canonicalPolicy n hn x hx z := fun z hz ↦ by
        rw [hagree z hz.le, oddAfterPhase1_eq_applySwitch n hn x hx1 hb, MDP.applySwitch_apply,
          ite_eq_right (fun h ↦ by rw [h] at hz; exact lt_irrefl _ hz)]
      have hnb_a : aNext ⟨luz x, hln⟩ ≠ .t ∧ ∀ i : Fin n, aNext ⟨luz x, hln⟩ = .a i →
          canonicalPolicy n hn x hx (.a i) ≠ Sum.inl .t := by
        refine ⟨aNext_ne_t _, fun i hi ↦ ?_⟩
        rw [aNext_def] at hi; split_ifs at hi with hlt
        · obtain rfl := BlandVertex.a.inj hi
          exact fun ht ↦ absurd (canonicalPolicy_a_enter (by simpa using hb) |>.symm.trans ht)
            (by simp)
      have hnb_b : bNext ⟨luz x, hln⟩ ≠ .t ∧ ∀ i : Fin n, bNext ⟨luz x, hln⟩ = .a i →
          canonicalPolicy n hn x hx (.a i) ≠ Sum.inl .t :=
        ⟨bNext_ne_t _, fun i h ↦ absurd h (bNext_ne_a _ i)⟩
      have hval_b : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨luz x, hln⟩)) =
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
            (Sum.inl (aNext ⟨luz x, hln⟩)) := by
        have h1 := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.b ⟨luz x, hln⟩)
        rw [hagree _ le_rfl, hact, reward_leave, zero_add] at h1; rw [h1]
        exact policyValue_eq_canon_of_agree_gt_nonBoarding hn hx (.b ⟨luz x, hln⟩) hag_gt
          (blandVertexOrder_b_lt_aNext _) hnb_a hτ
      have hval_bn : (blandMDP n hn).policyValue τ (Sum.inl (bNext ⟨luz x, hln⟩)) =
          (blandMDP n hn).policyValue (canonicalPolicy n hn x hx)
            (Sum.inl (bNext ⟨luz x, hln⟩)) :=
        policyValue_eq_canon_of_agree_gt_nonBoarding hn hx (.b ⟨luz x, hln⟩) hag_gt
          (blandVertexOrder_b_lt_bNext _) hnb_b hτ
      rw [MDP.reducedCost_def, reward_stay, hval_b, hval_bn]
      have hlt_imp := oddAfterPhase1_isBlandStep_of_bit hn hx1 hodd hb
      obtain ⟨u, v, himp, heq, _⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hlt_imp
      have hu : u = .b ⟨luz x, hln⟩ := by
        by_contra hnu
        have h1 := congrFun (congrArg Policy.toFun heq) u
        rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb, MDP.applySwitch_apply,
          ite_eq_right hnu, MDP.applySwitch_apply, ite_eq_left rfl] at h1
        exact absurd himp (not_isImprovingSwitch_of_active
          (canonicalPolicy_isWeakUnichain n hn x hx) h1)
      subst hu
      have hv : v = Sum.inl (aNext ⟨luz x, hln⟩) := by
        have h1 := congrFun (congrArg Policy.toFun heq) (.b ⟨luz x, hln⟩)
        rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb, MDP.applySwitch_apply,
          MDP.applySwitch_apply, ite_eq_left rfl, ite_eq_left rfl] at h1
        exact h1.symm
      subst hv
      have hrc := himp.reducedCost_pos
      rw [MDP.reducedCost_def, reward_leave, zero_add] at hrc
      have hlt1 : luz x + 1 < n := by
        by_contra hge
        have hf := bitOf_eq_false_of_le hx (Nat.le_of_not_lt hge)
        rw [hb] at hf; exact absurd hf (by decide)
      have hb_can : canonicalPolicy n hn x hx (.b ⟨luz x, hln⟩) =
          Sum.inl (bNext ⟨luz x, hln⟩) := by
        have hmsb : luz x < msb x := lt_of_lt_of_le (Nat.lt_succ_self _) (le_msb_of_bitOf hb)
        rw [canonicalPolicy_b]; simp [hmsb, hlpos.ne', bitOf_luz x, hb]
      have hbell := ((blandMDP n hn).satisfiesBellman_policyValue
        (canonicalPolicy_isWeakUnichain n hn x hx)).agent_eq (.b ⟨luz x, hln⟩)
      rw [hb_can, reward_stay] at hbell; linarith
    · exact absurd hact.symm hne
  · -- Phase 2: `stay(luz x - 1)` at `.b (luz x - 1)`
    intro dst hmem hne
    have hs : e.1.1 = .b ⟨luz x - 1, by omega⟩ := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    have hact : π₂ (.b ⟨luz x - 1, by omega⟩) = Sum.inl (bNext ⟨luz x - 1, by omega⟩) :=
      oddAfterPhase2_b_pred n hn x hx1 hodd
    rcases (mem_agentEdges_b_iff ⟨luz x - 1, by omega⟩ dst).mp hmem with rfl | rfl
    · exact absurd hact.symm hne
    · have hag_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → τ w = π₂ w := fun w hw ↦
        hagree w ((by simp only [blandVertexOrder_b, blandVertexOrder_a]; omega :
          blandVertexOrder n (.b ⟨luz x - 1, by omega⟩) ≤
            blandVertexOrder n (.a ⟨luz x, hln⟩)).trans (ge_a_of_aboveLuz le_rfl hln hw))
      have hvb : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ :=
        oddAfterPhase2_b_luz_value_eq_of_agree hn hx1 hodd hτ hag_ab
      have hval_pred : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨luz x - 1, by omega⟩)) =
          3 / 4 + B₀ := by
        have h1 := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq
          (.b ⟨luz x - 1, by omega⟩)
        rw [hagree _ le_rfl, hact, reward_stay, bNext_of_lt (by dsimp; omega),
          show (⟨(⟨luz x - 1, by omega⟩ : Fin n).1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
            Fin.ext (by dsimp; omega), hvb] at h1
        exact h1
      have ha_eq2 : π₂ (.a ⟨luz x, hln⟩) = Sum.inl (aNext ⟨luz x, hln⟩) := by
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
        rcases hc with hbit | hmsb
        · exact canonicalPolicy_a_skip_of_succ (bitOf_luz x) hbit
        · exact canonicalPolicy_a_skip_of_msb_le (bitOf_luz x) hmsb.le
      have han_ab : AboveLuz (luz x) (aNext ⟨luz x, hln⟩) := by
        rw [aNext_def, aboveLuz_def]; split_ifs with hlt
        · dsimp; omega
        · trivial
      have han_nr : ∀ t : ℕ, (policyNext π₂)^[t] (aNext ⟨luz x, hln⟩) ≠ .t := fun t ht ↦ by
        have hbl : π₂ (.b ⟨luz x, hln⟩) = Sum.inl (aNext ⟨luz x, hln⟩) := by
          rw [oddAfterPhase2_eq, ite_eq_right (by simp [Fin.ext_iff]; omega)]
          by_cases hbit : bitOf x (luz x + 1) = true
          · rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hbit, MDP.applySwitch_apply,
              ite_eq_left rfl]
          · have hbf : bitOf x (luz x + 1) = false := by
              cases h : bitOf x (luz x + 1) <;> simp_all
            have hmsb : msb x < luz x := hc.elim (fun h ↦ absurd h hbit) id
            rw [oddAfterPhase1_eq_canon n hn x hx1 hbf]
            exact canonicalPolicy_b_leave_of_msb_le hmsb.le
        have hstep : (policyNext π₂)^[t + 1] (.b ⟨luz x, hln⟩) = .t := by
          rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hbl, ht]
        exact oddAfterPhase2_b_luz_not_reaches_t hn hx1 hodd (t + 1) hstep
      have htr := (aboveLuz_policyValue_transfer hx1 hodd hτ (fun _ _ ↦ rfl) hag_ab han_ab).1
        han_nr
      have hval_an2 : (blandMDP n hn).policyValue π₂ (Sum.inl (aNext ⟨luz x, hln⟩)) = B₀ := by
        have h2 := ((blandMDP n hn).satisfiesBellman_policyValue hwu₂).agent_eq (.a ⟨luz x, hln⟩)
        rw [ha_eq2, reward_skip, zero_add] at h2; linarith [h2spec.2.1]
      have hval_al : (blandMDP n hn).policyValue τ (Sum.inl (.a ⟨luz x, hln⟩)) = B₀ := by
        have h1 := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.a ⟨luz x, hln⟩)
        have ha_act : τ (.a ⟨luz x, hln⟩) = Sum.inl (aNext ⟨luz x, hln⟩) := by
          rw [hagree _ (by simp [blandVertexOrder_a, blandVertexOrder_b]; omega), ha_eq2]
        rw [ha_act, reward_skip, zero_add, htr, hval_an2] at h1; exact h1
      rw [MDP.reducedCost_def, reward_leave, zero_add, aNext_of_lt (by dsimp; omega),
        show (⟨(⟨luz x - 1, by omega⟩ : Fin n).1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
          Fin.ext (by dsimp; omega), hval_pred, hval_al]
      norm_num
  · -- Phase 3.1: `enter(luz x)` at `.a (luz x)`
    intro dst hmem hne
    have hs : e.1.1 = .a ⟨luz x, hln⟩ := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    let π₃E := oddAfterPhase3Enter n hn x hx1 hodd
    have hwu₃E := oddAfterPhase3Enter_isWeakUnichain hn hx1 hodd
    have hag_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → τ w = π₂ w := fun w hw ↦ by
      rw [hagree w (ge_a_of_aboveLuz le_rfl hln hw), oddAfterPhase3Enter_eq,
        ite_eq_right (by rintro rfl; rw [aboveLuz_def] at hw; dsimp at hw; omega)]
    have hπ_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → π₃E w = π₂ w := fun w hw ↦ by
      rw [oddAfterPhase3Enter_eq,
        ite_eq_right (by rintro rfl; rw [aboveLuz_def] at hw; dsimp at hw; omega)]
    have ha_act : π₃E (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
      rw [oddAfterPhase3Enter_eq]; simp
    have hτa_act : τ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
      rw [hagree _ le_rfl, ha_act]
    obtain ⟨hvb_τ, hva_τ⟩ := oddPhase_a_luz_value_eq_of_agree hn hx1 hodd hτ hag_ab hτa_act
    obtain ⟨hvb_r, hva_r⟩ := oddPhase_a_luz_value_eq_of_agree hn hx1 hodd hwu₃E hπ_ab ha_act
    let C : ℝ := 2 * (2 : ℝ) ^ (luz x + 1) - 2 + B₀
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (luz x + 1) := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ luz x + 1)
      norm_num at hp; exact hp
    have hbnr : ∀ t : ℕ, (policyNext π₃E)^[t] (.b ⟨luz x, hln⟩) ≠ .t :=
      not_reaches_t_of_agree_aboveLuz hn hx1 hodd hπ_ab
    have hanr : ∀ t : ℕ, (policyNext π₃E)^[t] (.a ⟨luz x, hln⟩) ≠ .t := fun t ↦ by
      cases t with
      | zero => simp
      | succ t =>
        rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl ha_act]; exact hbnr t
    have hvt_le : (blandMDP n hn).policyValue τ (Sum.inl .t) ≤ C := by
      refine policyValue_t_le_of_prefix_superharmonic π₃E hwu₃E hτ (luz x) hln C hagree
        (fun j hj ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
      · rcases eq_or_lt_of_le hj with heq | hgt
        · rw [show j = ⟨luz x, hln⟩ from Fin.ext heq.symm,
            abovePotential_of_not_reaches π₃E C hanr, hva_r]
          dsimp only [C]; linarith
        · exact abovePotential_le_of_phase2 hx1 hodd hwu₃E hπ_ab C
            (by dsimp only [C]; linarith [h2spec.2.2.2.1]) hgt
      · rw [abovePotential_of_not_reaches π₃E C hanr, hva_r]; dsimp only [C]; linarith
      · rw [abovePotential_of_not_reaches π₃E C hbnr, hvb_r]; dsimp only [C]; linarith
    rcases (mem_agentEdges_a_iff ⟨luz x, hln⟩ dst).mp hmem with rfl | rfl | rfl
    · exact absurd ha_act.symm hne
    · rw [MDP.reducedCost_def, reward_skip, zero_add, hva_τ, aNext_def]
      split_ifs with hlt
      · rcases odd_aboveLuz_skip_not_reaches_or_board hx1 hodd hτ hag_ab
            (r := ⟨luz x + 1, hlt⟩) (by dsimp; omega) with ⟨heq, _⟩ | ⟨hle, _⟩
        · have hlt2 := h2spec.2.2.2.2.2.2.1 ⟨luz x + 1, hlt⟩ (by dsimp; omega)
          linarith [h2spec.2.2.2.1]
        · have hp2 : (2 : ℝ) ^ (luz x + 2) = 2 * (2 : ℝ) ^ (luz x + 1) := by
            rw [show luz x + 2 = (luz x + 1) + 1 by omega, pow_succ]; ring
          dsimp at hle; linarith
      · rw [(blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn)]
        linarith [h2spec.1]
    · rw [MDP.reducedCost_def, reward_board, hva_τ]; dsimp only [C] at hvt_le; linarith
  · -- Phase 3.2: `travel(luz x)` at `.t`
    intro dst hmem hne
    have hs : e.1.1 = .t := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    have hτ_eq : τ = oddAfterPhase3 n hn x hx1 hodd := by
      ext w; exact hagree w (by simp [blandVertexOrder_bounds])
    obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff dst).mp hmem
    have hti : oddAfterPhase3 n hn x hx1 hodd .t =
        Sum.inl (.a ⟨luz x, hln⟩) := by rw [oddAfterPhase3_eq]; simp
    have hi : i ≠ ⟨luz x, hln⟩ := fun h ↦ hne (hti ▸ congrArg (Sum.inl ∘ BlandVertex.a) h)
    rw [hτ_eq, MDP.reducedCost_def, reward_travel, zero_add]
    linarith [oddAfterPhase3_val_a_lt_t hn hx1 hodd i hi]
  · -- Phase 4: `board(k)` at `.a k` (`k + 1 ≤ luz x - 1`)
    intro dst hmem hne
    have hs : e.1.1 = .a ⟨k, by omega⟩ := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    let πk1 := oddAfterPhase4Prefix n hn x hx1 hodd (k + 1) hk
    have ha_act : πk1 (.a ⟨k, by omega⟩) = Sum.inl .t := by
      rw [oddAfterPhase4Prefix_eq, ite_eq_left ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩]
    have hag_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → τ w = π₂ w := fun w hw ↦ by
      rw [hagree w ((by simp only [blandVertexOrder_a]; omega :
        blandVertexOrder n (.a ⟨k, by omega⟩) ≤
          blandVertexOrder n (.a ⟨luz x, hln⟩)).trans (ge_a_of_aboveLuz le_rfl hln hw)),
        oddAfterPhase4Prefix_eq]
      have hnex : ¬ ∃ j : Fin n, j.1 < k + 1 ∧ w = .a j := by
        rintro ⟨j, hj, rfl⟩; rw [aboveLuz_def] at hw; dsimp at hw; omega
      rw [ite_eq_right hnex, oddAfterPhase3_eq]
      cases w with
      | t => rw [aboveLuz_def] at hw; exact False.elim hw
      | d | s | b _ => simp; rfl
      | a j =>
        have hj : j ≠ ⟨luz x, hln⟩ := fun h ↦ by
          subst h; rw [aboveLuz_def] at hw; dsimp at hw; omega
        simp [hj]; rfl
    have hvb_τ : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ :=
      oddAfterPhase2_b_luz_value_eq_of_agree hn hx1 hodd hτ hag_ab
    have hbell_τ := (blandMDP n hn).satisfiesBellman_policyValue hτ
    have hval_gt : ∀ d : ℕ, ∀ j : Fin n, k < j.1 → j.1 < luz x → luz x - j.1 = d →
        (blandMDP n hn).policyValue τ (Sum.inl (.a j)) =
          (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + 3 / 4 + B₀ := by
      intro d; induction d with
      | zero => intro j _ hjl hm; omega
      | succ d ih =>
        intro j hkj hjl hm
        have hj_ge : blandVertexOrder n (.a ⟨k, by omega⟩) ≤ blandVertexOrder n (.a j) := by
          simp only [blandVertexOrder_a]; omega
        have hba : τ (.a j) = Sum.inl (.b j) := by
          rw [hagree _ hj_ge, oddAfterPhase4Prefix_eq,
            ite_eq_right (by rintro ⟨r, hr, h⟩; obtain rfl := BlandVertex.a.inj h; omega),
            oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp [Fin.ext_iff]; omega),
            oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
          exact canonicalPolicy_a_enter (bitOf_of_lt_luz hjl)
        have h1 := hbell_τ.agent_eq (.a j); rw [hba, reward_enter] at h1
        have hbj_ge : blandVertexOrder n (.a ⟨k, by omega⟩) ≤ blandVertexOrder n (.b j) := by
          simp only [blandVertexOrder_a, blandVertexOrder_b]; omega
        by_cases hj_last : j.1 = luz x - 1
        · have hbb : τ (.b j) = Sum.inl (bNext j) := by
            rw [hagree _ hbj_ge, oddAfterPhase4Prefix_eq,
              ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
            simp only [reduceCtorEq, ↓reduceIte,
              show j = ⟨luz x - 1, by omega⟩ from Fin.ext hj_last]
            exact oddAfterPhase2_b_pred n hn x hx1 hodd
          have h2 := hbell_τ.agent_eq (.b j)
          rw [hbb, reward_stay, bNext_of_lt (by omega),
            show (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
            hvb_τ] at h2
          have hp2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [← show j.1 + 1 = luz x by omega, pow_succ]; ring
          linarith
        · have hbb : τ (.b j) = Sum.inl (aNext j) := by
            rw [hagree _ hbj_ge, oddAfterPhase4Prefix_eq,
              ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
            simp only [reduceCtorEq, ↓reduceIte]
            rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
            exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
          have h2 := hbell_τ.agent_eq (.b j)
          rw [hbb, reward_leave, zero_add, aNext_of_lt (by omega)] at h2
          have hrec := ih ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
          dsimp at hrec; linarith
    have hval_ak1 := hval_gt (luz x - (k + 1)) ⟨k + 1, by omega⟩ (by dsimp; omega)
      (by dsimp; omega) rfl
    have hval_bk : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨k, by omega⟩)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (k + 2) + 3 / 4 + B₀ := by
      have hbk_act : τ (.b ⟨k, by omega⟩) = Sum.inl (aNext ⟨k, by omega⟩) := by
        rw [hagree _ (by simp [blandVertexOrder_a, blandVertexOrder_b]), oddAfterPhase4Prefix_eq,
          ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 ⟨k, by omega⟩ (by dsimp; omega) |>.2
      have h := hbell_τ.agent_eq (.b ⟨k, by omega⟩)
      rw [hbk_act, reward_leave, zero_add, aNext_of_lt (by dsimp; omega), hval_ak1] at h
      exact h
    have hval_ak : (blandMDP n hn).policyValue τ (Sum.inl (.a ⟨k, by omega⟩)) =
        -(2 : ℝ) ^ (k + 1) + 5 / 4 + (blandMDP n hn).policyValue τ (Sum.inl .t) := by
      have h := hbell_τ.agent_eq (.a ⟨k, by omega⟩)
      rw [hagree _ le_rfl, ha_act, reward_board] at h; linarith
    have hvt_ge : (2 : ℝ) ^ (luz x + 1) + B₀ ≤ (blandMDP n hn).policyValue τ (Sum.inl .t) := by
      have := @oddAfterPhase4Prefix_val_t_eq n hn x hx1 hodd (k + 1) hk
      dsimp only at this ht_ge; linarith
    have hp2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rcases (mem_agentEdges_a_iff ⟨k, by omega⟩ dst).mp hmem with rfl | rfl | rfl
    · rw [MDP.reducedCost_def, reward_enter, hval_bk, hval_ak]; dsimp at hp2 ⊢; linarith
    · rw [MDP.reducedCost_def, reward_skip, zero_add, aNext_of_lt (by dsimp; omega),
        hval_ak1, hval_ak]; dsimp at hp2 ⊢; linarith
    · exact absurd ha_act.symm hne
  · -- Phase 5: `skip(luz x - 1)` at `.a (luz x - 1)`
    intro dst hmem hne
    let π₅ := oddAfterPhase5 n hn x hx1 hodd
    let pred : Fin n := ⟨luz x - 1, by omega⟩
    have hs : e.1.1 = .a pred := by rw [he_eq]; simp [pred]
    rw [hs] at hagree hmem hne ⊢
    have hwu₅ := oddAfterPhase5_isWeakUnichain hn hx1 hodd
    have h5 := @oddAfterPhase5_val_eq n hn x hx1 hodd; dsimp only at h5
    obtain ⟨hvb_5, hva_5, hvt_5, hvap_5, hvbp_5⟩ := h5
    have ha_act : oddAfterPhase5 n hn x hx1 hodd (.a pred) = Sum.inl (aNext pred) := by
      rw [oddAfterPhase5_eq, ite_eq_left rfl]
    have hag_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → τ w = π₂ w := fun w hw ↦ by
      rw [hagree w ((by simp only [pred, blandVertexOrder_a]; omega :
        blandVertexOrder n (.a pred) ≤ blandVertexOrder n (.a ⟨luz x, hln⟩)).trans
          (ge_a_of_aboveLuz le_rfl hln hw)),
        oddAfterPhase5_eq,
        ite_eq_right (by rintro rfl; rw [aboveLuz_def] at hw; dsimp at hw; omega),
        oddAfterPhase4_eq,
        ite_eq_right (by rintro ⟨j, _, rfl⟩; rw [aboveLuz_def] at hw; dsimp at hw; omega),
        oddAfterPhase3_eq]
      cases w with
      | t => rw [aboveLuz_def] at hw; exact False.elim hw
      | d | s | b _ => simp [π₂]
      | a j =>
        have hj : j ≠ ⟨luz x, hln⟩ := fun h ↦ by
          subst h; rw [aboveLuz_def] at hw; dsimp at hw; omega
        simp [hj]; rfl
    have hπ_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → π₅ w = π₂ w := fun w hw ↦ by
      dsimp only [π₅]
      rw [oddAfterPhase5_eq,
        ite_eq_right (by rintro rfl; rw [aboveLuz_def] at hw; dsimp at hw; omega),
        oddAfterPhase4_eq,
        ite_eq_right (by rintro ⟨j, _, rfl⟩; rw [aboveLuz_def] at hw; dsimp at hw; omega),
        oddAfterPhase3_eq]
      cases w with
      | t => rw [aboveLuz_def] at hw; exact False.elim hw
      | d | s | b _ => simp [π₂]
      | a j =>
        have hj : j ≠ ⟨luz x, hln⟩ := fun h ↦ by
          subst h; rw [aboveLuz_def] at hw; dsimp at hw; omega
        simp [hj]; rfl
    have ha_l_act : π₅ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
      dsimp only [π₅]
      rw [oddAfterPhase5_eq, ite_eq_right (by simp [Fin.ext_iff]; omega),
        oddAfterPhase4_eq, ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
        oddAfterPhase3_eq]; simp
    have hτa_l_act : τ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
      rw [hagree _ (by simp [pred, blandVertexOrder_a])]; exact ha_l_act
    obtain ⟨hvb_τ, hva_τ⟩ := oddPhase_a_luz_value_eq_of_agree hn hx1 hodd hτ hag_ab hτa_l_act
    have hbell_τ := (blandMDP n hn).satisfiesBellman_policyValue hτ
    have hvap_τ : (blandMDP n hn).policyValue τ (Sum.inl (.a pred)) =
        (2 : ℝ) ^ (luz x + 1) + B₀ := by
      have h := hbell_τ.agent_eq (.a pred)
      rw [hagree _ le_rfl, ha_act, reward_skip, zero_add, aNext_of_lt (by dsimp [pred]; omega),
        show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
          Fin.ext (by dsimp [pred]; omega), hva_τ] at h
      exact h
    have hvbp_τ : (blandMDP n hn).policyValue τ (Sum.inl (.b pred)) = 3 / 4 + B₀ := by
      have hbp_act : oddAfterPhase5 n hn x hx1 hodd (.b pred) = Sum.inl (bNext pred) := by
        rw [oddAfterPhase5_eq, ite_eq_right (by simp),
          oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]; exact oddAfterPhase2_b_pred n hn x hx1 hodd
      have h := hbell_τ.agent_eq (.b pred)
      rw [hagree _ (by simp [pred, blandVertexOrder_a, blandVertexOrder_b]), hbp_act, reward_stay,
        bNext_of_lt (by dsimp [pred]; omega),
        show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
          Fin.ext (by dsimp [pred]; omega), hvb_τ] at h
      exact h
    have hbnr : ∀ t : ℕ, (policyNext π₅)^[t] (.b ⟨luz x, hln⟩) ≠ .t :=
      not_reaches_t_of_agree_aboveLuz hn hx1 hodd hπ_ab
    have hanr : ∀ t : ℕ, (policyNext π₅)^[t] (.a ⟨luz x, hln⟩) ≠ .t := fun t ↦ by
      cases t with
      | zero => simp
      | succ t =>
        rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl ha_l_act]; exact hbnr t
    have hapnr : ∀ t : ℕ, (policyNext π₅)^[t] (.a pred) ≠ .t := fun t ↦ by
      cases t with
      | zero => simp
      | succ t =>
        rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl ha_act,
          aNext_of_lt (by dsimp [pred]; omega),
          show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
            Fin.ext (by dsimp [pred]; omega)]
        exact hanr t
    have hbpnr : ∀ t : ℕ, (policyNext π₅)^[t] (.b pred) ≠ .t := fun t ↦ by
      have hbp_act : π₅ (.b pred) = Sum.inl (bNext pred) := by
        dsimp only [π₅]
        rw [oddAfterPhase5_eq, ite_eq_right (by simp),
          oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp only [reduceCtorEq, ↓reduceIte]; exact oddAfterPhase2_b_pred n hn x hx1 hodd
      cases t with
      | zero => simp
      | succ t =>
        rw [Function.iterate_succ_apply, policyNext_eq_of_eq_inl hbp_act,
          bNext_of_lt (by dsimp [pred]; omega),
          show (⟨pred.1 + 1, _⟩ : Fin n) = ⟨luz x, hln⟩ from
            Fin.ext (by dsimp [pred]; omega)]
        exact hbnr t
    let C : ℝ := (2 : ℝ) ^ (luz x + 1) + (2 : ℝ) ^ luz x - 2 + B₀
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ luz x := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlpos
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (luz x + 1) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ luz x + 1)
      norm_num at this; exact this
    have hvt_le : (blandMDP n hn).policyValue τ (Sum.inl .t) ≤ C := by
      refine policyValue_t_le_of_prefix_superharmonic π₅ hwu₅ hτ pred.1 pred.isLt C hagree
        (fun j hj ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
      · rcases eq_or_lt_of_le hj with heq | hgt
        · rw [show j = pred from Fin.ext heq.symm, abovePotential_of_not_reaches π₅ C hapnr,
            hvap_5]
          dsimp only [C]; linarith
        · rcases eq_or_lt_of_le (show luz x ≤ j.1 by dsimp [pred] at hgt; omega) with heql | hgtl
          · rw [show j = ⟨luz x, hln⟩ from Fin.ext heql.symm,
              abovePotential_of_not_reaches π₅ C hanr, hva_5]
            dsimp only [C]; linarith
          · exact abovePotential_le_of_phase2 hx1 hodd hwu₅ hπ_ab C
              (by dsimp only [C]; linarith [h2spec.2.2.2.1]) hgtl
      · rw [abovePotential_of_not_reaches π₅ C hapnr, hvap_5]
        dsimp only [C, pred]; rw [show luz x - 1 + 1 = luz x by omega]; linarith
      · rw [abovePotential_of_not_reaches π₅ C hbpnr, hvbp_5]
        dsimp only [C, pred]; rw [show luz x - 1 + 1 = luz x by omega]; linarith
    rcases (mem_agentEdges_a_iff pred dst).mp hmem with rfl | rfl | rfl
    · rw [MDP.reducedCost_def, reward_enter, hvap_τ, hvbp_τ]
      dsimp only [pred]; rw [show luz x - 1 + 1 = luz x by omega]
      have hp2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
      linarith [hp2, hpow2]
    · exact absurd ha_act.symm hne
    · rw [MDP.reducedCost_def, reward_board, hvap_τ]
      dsimp only [pred, C] at hvt_le ⊢
      rw [show luz x - 1 + 1 = luz x by omega]; linarith
  · -- Phase 6: `stay(k)` at `.b k` (`k < luz x - 2`)
    intro dst hmem hne
    have hs : e.1.1 = .b ⟨k, by omega⟩ := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    let π' := oddAfterPhase6Prefix n hn x hx1 hodd k hk.le
    have hwu' := oddAfterPhase6Prefix_isWeakUnichain hn hx1 hodd k hk.le
    obtain ⟨hπ_ab, hbnr, hanr, hap_nr, _, hva_l, hvt_6, hvap_6, ha_lt_6, hb_ge_6⟩ :=
      oddAfterPhase6Prefix_vals hx1 hodd hk
    have hbk_act : oddAfterPhase6Prefix n hn x hx1 hodd k hk.le (.b ⟨k, by omega⟩) =
        Sum.inl (bNext ⟨k, by omega⟩) := by
      rw [oddAfterPhase6Prefix_eq]; simp [show k < luz x - 2 by omega]
    have hval_bk : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨k, by omega⟩)) =
        (2 : ℝ) ^ (luz x + 1) + (3 / 4 : ℝ) * ((luz x - 2 - k : ℕ) : ℝ) + B₀ := by
      have heq : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨k, by omega⟩)) =
          (blandMDP n hn).policyValue π' (Sum.inl (.b ⟨k, by omega⟩)) := by
        refine policyValue_eq_of_reach_agree hwu' hτ
          (fun w ↦ blandVertexOrder n (.b ⟨k, by omega⟩) ≤ blandVertexOrder n w ∧
            ∀ t : ℕ, (policyNext π')^[t] w ≠ .t)
          (fun w ⟨hw_ord, hw_nr⟩ ↦ ?_)
          ⟨le_rfl, (hb_ge_6 ⟨k, by omega⟩ le_rfl (by dsimp; omega)).1⟩
        refine ⟨hagree w hw_ord, ?_,
          fun t ht ↦ hw_nr (t + 1) (by rw [Function.iterate_succ_apply]; exact ht)⟩
        by_cases hws : w = .s
        · subst hws
          rw [policyNext_eq_of_eq_inl (π'.apply_sink (isSink_blandMDP n hn))]
          exact hw_ord
        · cases w with
          | s => exact absurd rfl hws
          | d =>
            have hd : π' .d = Sum.inl .s := by
              rw [hπ_ab .d ((aboveLuz_def _ _).mpr trivial),
                oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
              simp
            rw [policyNext_eq_of_eq_inl hd]
            simp only [blandVertexOrder_b, blandVertexOrder_s]; omega
          | t => exact absurd (hw_nr 0) (by simp)
          | a i =>
            by_cases hi_lt : i.1 < luz x - 1
            · exfalso; have := hw_nr 1
              rw [Function.iterate_one, policyNext_eq_of_eq_inl (ha_lt_6 i hi_lt)] at this
              exact this rfl
            · rcases eq_or_lt_of_le (Nat.le_of_not_lt hi_lt) with heq | hgt
              · have hieq : i = ⟨luz x - 1, by omega⟩ := Fin.ext heq.symm
                have hap_6 : π' (.a ⟨luz x - 1, by omega⟩) =
                    Sum.inl (aNext ⟨luz x - 1, by omega⟩) := by
                  dsimp only [π']
                  rw [oddAfterPhase6Prefix_eq]; dsimp only; rw [oddAfterPhase5_eq, ite_eq_left rfl]
                rw [hieq, policyNext_eq_of_eq_inl hap_6, aNext_of_lt (by dsimp; omega)]
                simp only [blandVertexOrder_b, blandVertexOrder_a]; omega
              · rcases eq_or_lt_of_le (show luz x ≤ i.1 by omega) with heql | hgtl
                · have hieq : i = ⟨luz x, hln⟩ := Fin.ext heql.symm
                  have ha_l6 : π' (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
                    dsimp only [π']
                    rw [oddAfterPhase6Prefix_eq]; dsimp only
                    have hne' : BlandVertex.a ⟨luz x, hln⟩ ≠ .a ⟨luz x - 1, by omega⟩ := by
                      simp [Fin.ext_iff]; omega
                    rw [oddAfterPhase5_eq, ite_eq_right hne', oddAfterPhase4_eq,
                      ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega),
                      oddAfterPhase3_eq]; simp
                  rw [hieq, policyNext_eq_of_eq_inl ha_l6]
                  simp only [blandVertexOrder_b]; omega
                · have hiab : AboveLuz (luz x) (.a i) := (aboveLuz_def _ _).mpr hgtl
                  have hstep2 : policyNext π' (.a i) = policyNext π₂ (.a i) := by
                    apply Sum.inl.inj
                    rw [sum_inl_policyNext, sum_inl_policyNext, hπ_ab (.a i) hiab]
                  have hnt : policyNext π₂ (.a i) ≠ .t := by
                    rw [← hstep2]
                    simpa [Function.iterate_one] using hw_nr 1
                  rw [hstep2]
                  exact (by simp only [blandVertexOrder_b, blandVertexOrder_a]; omega :
                    blandVertexOrder n (.b ⟨k, by omega⟩) ≤
                      blandVertexOrder n (.a ⟨luz x, hln⟩)).trans
                    (ge_a_of_aboveLuz le_rfl hln (aboveLuz_step_of_phase2 hx1 hodd hiab hnt))
          | b i =>
            by_cases hil : i.1 < luz x
            · have hk_le_i : k ≤ i.1 := by
                simp only [blandVertexOrder_b] at hw_ord; omega
              by_cases hilt2 : i.1 < luz x - 2
              · have hst : π' (.b i) = Sum.inl (bNext i) := by
                  dsimp only [π']; rw [oddAfterPhase6Prefix_eq]; simp [hk_le_i, hilt2]
                rw [policyNext_eq_of_eq_inl hst, bNext_of_lt (by omega)]
                simp only [blandVertexOrder_b]; omega
              · by_cases hi_pred : i.1 = luz x - 1
                · have hieq : i = ⟨luz x - 1, by omega⟩ := Fin.ext hi_pred
                  rw [hieq]
                  have hbp : π' (.b ⟨luz x - 1, by omega⟩) =
                      Sum.inl (bNext ⟨luz x - 1, by omega⟩) := by
                    dsimp only [π']; rw [oddAfterPhase6Prefix_eq]; dsimp only
                    rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
                      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
                      oddAfterPhase3_eq]
                    simp only [reduceCtorEq, ↓reduceIte]
                    exact oddAfterPhase2_b_pred n hn x hx1 hodd
                  rw [policyNext_eq_of_eq_inl hbp, bNext_of_lt (by dsimp; omega)]
                  simp only [blandVertexOrder_b]; omega
                · have hieq : i = ⟨luz x - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hieq]
                  have hlv : π' (.b ⟨luz x - 2, by omega⟩) =
                      Sum.inl (aNext ⟨luz x - 2, by omega⟩) := by
                    dsimp only [π']; rw [oddAfterPhase6Prefix_eq]; dsimp only
                    rw [ite_eq_right (by intro h; omega), oddAfterPhase5_eq, ite_eq_right (by simp),
                      oddAfterPhase4_eq, ite_eq_right (by rintro ⟨_, _, h⟩; cases h),
                      oddAfterPhase3_eq]
                    simp only [reduceCtorEq, ↓reduceIte]
                    rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
                      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
                    exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 ⟨luz x - 2, by omega⟩
                      (by dsimp; omega) |>.2
                  rw [policyNext_eq_of_eq_inl hlv, aNext_of_lt (by dsimp; omega)]
                  simp only [blandVertexOrder_b, blandVertexOrder_a]; omega
            · have hiab : AboveLuz (luz x) (.b i) :=
                (aboveLuz_def _ _).mpr (Nat.le_of_not_lt hil)
              have hstep2 : policyNext π' (.b i) = policyNext π₂ (.b i) := by
                apply Sum.inl.inj
                rw [sum_inl_policyNext, sum_inl_policyNext, hπ_ab (.b i) hiab]
              have hnt : policyNext π₂ (.b i) ≠ .t := by
                rw [← hstep2]
                simpa [Function.iterate_one] using hw_nr 1
              rw [hstep2]
              exact (by simp only [blandVertexOrder_b, blandVertexOrder_a]; omega :
                blandVertexOrder n (.b ⟨k, by omega⟩) ≤
                  blandVertexOrder n (.a ⟨luz x, hln⟩)).trans
                (ge_a_of_aboveLuz le_rfl hln (aboveLuz_step_of_phase2 hx1 hodd hiab hnt))
      exact heq.trans (hb_ge_6 ⟨k, by omega⟩ le_rfl (by dsimp; omega)).2
    let C : ℝ := (2 : ℝ) ^ (luz x + 1) + (2 : ℝ) ^ (k + 2) - 2 +
      (3 / 4 : ℝ) * ((luz x - 2 - k : ℕ) : ℝ) + B₀
    have hag_a : ∀ w : BlandVertex n, blandVertexOrder n (.a ⟨k + 1, by omega⟩) ≤
        blandVertexOrder n w → τ w = π' w := fun w hw ↦
      hagree w ((by simp only [blandVertexOrder_b, blandVertexOrder_a]; omega :
        blandVertexOrder n (.b ⟨k, by omega⟩) ≤
          blandVertexOrder n (.a ⟨k + 1, by omega⟩)).trans hw)
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ k + 2)
      norm_num at this; exact this
    have hnn34 : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((luz x - 2 - k : ℕ) : ℝ) := by positivity
    have hap_lt : ∀ j : Fin n, k + 1 ≤ j.1 → j.1 < luz x - 1 →
        abovePotential π' C (.a j) = -(2 : ℝ) ^ (j.1 + 1) + 5 / 4 + C := by
      classical
      intro j _ hj2
      have hhit : ∃ t : ℕ, (policyNext π')^[t] (.a j) = .t :=
        ⟨1, by rw [Function.iterate_one, policyNext_eq_of_eq_inl (ha_lt_6 j hj2)]⟩
      have h1 := ((blandMDP n hn).satisfiesBellman_policyValue hwu').agent_eq (.a j)
      rw [ha_lt_6 j hj2, reward_board] at h1
      rw [abovePotential_def]; split_ifs; linarith
    have hvt_le : (blandMDP n hn).policyValue τ (Sum.inl .t) ≤ C := by
      refine policyValue_t_le_of_prefix_superharmonic π' hwu' hτ (k + 1) (by omega) C hag_a
        (fun j hj ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
      · by_cases hj2 : j.1 < luz x - 1
        · rw [hap_lt j hj hj2]
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j.1 + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ j.1 + 1)
          linarith
        · rcases eq_or_lt_of_le (Nat.le_of_not_lt hj2) with heqp | hgtp
          · rw [show j = ⟨luz x - 1, by omega⟩ from Fin.ext heqp.symm,
              abovePotential_of_not_reaches π' C hap_nr, hvap_6]
            dsimp only [C]; linarith
          · rcases eq_or_lt_of_le (show luz x ≤ j.1 by omega) with heql | hgtl
            · rw [show j = ⟨luz x, hln⟩ from Fin.ext heql.symm,
                abovePotential_of_not_reaches π' C hanr, hva_l]
              dsimp only [C]; linarith
            · exact abovePotential_le_of_phase2 hx1 hodd hwu' hπ_ab C
                (by dsimp only [C]; linarith [h2spec.2.2.2.1]) hgtl
      · rw [hap_lt ⟨k + 1, by omega⟩ le_rfl (by dsimp; omega)]; dsimp; linarith
      · obtain ⟨hnr1, hval1⟩ := hb_ge_6 ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [abovePotential_of_not_reaches π' C hnr1, hval1]
        have hcast : ((luz x - 2 - k : ℕ) : ℝ) =
            ((luz x - 2 - (⟨k + 1, by omega⟩ : Fin n).1 : ℕ) : ℝ) + 1 := by
          dsimp; rw [show luz x - 2 - k = (luz x - 2 - (k + 1)) + 1 by omega,
            Nat.cast_add, Nat.cast_one]
        dsimp only [C]; rw [hcast]; linarith
    have hval_ak1 : (blandMDP n hn).policyValue τ (Sum.inl (aNext ⟨k, by omega⟩)) =
        -(2 : ℝ) ^ (k + 2) + 5 / 4 + (blandMDP n hn).policyValue τ (Sum.inl .t) := by
      rw [aNext_of_lt (by dsimp; omega)]
      have h := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.a ⟨k + 1, by omega⟩)
      rw [hag_a _ le_rfl, ha_lt_6 ⟨k + 1, by omega⟩ (by dsimp; omega), reward_board] at h
      dsimp at h; linarith
    rcases (mem_agentEdges_b_iff ⟨k, by omega⟩ dst).mp hmem with rfl | rfl
    · exact absurd hbk_act.symm hne
    · rw [MDP.reducedCost_def, reward_leave, zero_add, hval_bk, hval_ak1]
      dsimp only [C] at hvt_le; linarith
  · -- Phase 7: `leave(0)` at `.b 0` (`hl1 : luz x = 1`)
    intro dst hmem hne
    have hs : e.1.1 = .b ⟨0, hn⟩ := by rw [he_eq]; simp
    rw [hs] at hagree hmem hne ⊢
    have hb0_act : oddAfterPhase7 n hn x hx1 hodd (.b ⟨0, hn⟩) =
        Sum.inl (aNext ⟨0, hn⟩) := by
      rw [oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1, MDP.applySwitch_apply]; simp
    have hag_ab : ∀ w : BlandVertex n, AboveLuz (luz x) w → τ w = π₂ w := fun w hw ↦ by
      rw [hagree w ((by simp only [blandVertexOrder_b, blandVertexOrder_a, hl1]; norm_num :
        blandVertexOrder n (.b ⟨0, hn⟩) ≤ blandVertexOrder n (.a ⟨luz x, hln⟩)).trans
          (ge_a_of_aboveLuz le_rfl hln hw)),
        oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1, MDP.applySwitch_apply,
        ite_eq_right (by rintro rfl; rw [aboveLuz_def] at hw; dsimp at hw; omega),
        oddAfterPhase6_eq]
      cases w with
      | t => rw [aboveLuz_def] at hw; exact False.elim hw
      | d | s =>
        dsimp only; rw [oddAfterPhase5_eq, ite_eq_right (by simp), oddAfterPhase4_eq,
          ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]; simp; rfl
      | a i =>
        dsimp only
        have hne1 : BlandVertex.a i ≠ .a ⟨luz x - 1, by omega⟩ := by
          simp [Fin.ext_iff]; rw [aboveLuz_def] at hw; dsimp at hw; omega
        have hne2 : ¬ ∃ j : Fin n, j.1 < luz x - 1 ∧ BlandVertex.a i = .a j := by
          rintro ⟨j, hj, h⟩; cases h; rw [aboveLuz_def] at hw; dsimp at hw; omega
        have hne3 : i ≠ ⟨luz x, hln⟩ := fun h ↦ by
          subst h; rw [aboveLuz_def] at hw; dsimp at hw; omega
        rw [oddAfterPhase5_eq, ite_eq_right hne1, oddAfterPhase4_eq, ite_eq_right hne2,
          oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp [hne3])]
      | b i =>
        dsimp only
        rw [ite_eq_right (by intro h; rw [aboveLuz_def] at hw; dsimp at hw; omega),
          oddAfterPhase5_eq, ite_eq_right (by simp), oddAfterPhase4_eq,
          ite_eq_right (by rintro ⟨_, _, h⟩; cases h), oddAfterPhase3_eq]
        simp; rfl
    have ha1_act : τ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by
      rw [hagree _ (by simp [blandVertexOrder_b, blandVertexOrder_a, hl1]),
        oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1, MDP.applySwitch_apply,
        ite_eq_right (by simp), oddAfterPhase6_eq]
      dsimp only
      have hne1 : BlandVertex.a ⟨luz x, hln⟩ ≠ .a ⟨luz x - 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      rw [oddAfterPhase5_eq, ite_eq_right hne1, oddAfterPhase4_eq,
        ite_eq_right (by rintro ⟨j, hj, h⟩; cases h; dsimp at hj; omega), oddAfterPhase3_eq]
      simp
    obtain ⟨hvb_τ, hva_τ⟩ := oddPhase_a_luz_value_eq_of_agree hn hx1 hodd hτ hag_ab ha1_act
    have hval_b0 : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨0, hn⟩)) = 4 + B₀ := by
      have h := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.b ⟨0, hn⟩)
      rw [hagree _ le_rfl, hb0_act, reward_leave, zero_add, aNext_of_lt (by dsimp; omega),
        show (⟨1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext hl1.symm, hva_τ,
        show (2 : ℝ) ^ (luz x + 1) = 4 by rw [hl1]; norm_num] at h
      exact h
    rcases (mem_agentEdges_b_iff ⟨0, hn⟩ dst).mp hmem with rfl | rfl
    · rw [MDP.reducedCost_def, reward_stay, bNext_of_lt (by dsimp; omega),
        show (⟨1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext hl1.symm, hvb_τ, hval_b0]
      linarith
    · exact absurd hb0_act.symm hne

/-- **Post-switch reduced-cost negativity on `\mathcal{B}_n`**: at any step `e` in
`blandFullSwitches n hn` producing `πNext`, every non-active edge `(e.1.1, dst)` out of `e.1.1`
remains strictly negative in reduced cost under any weak unichain `τ` agreeing with `πNext` on
`{z | blandVertexOrder n e.1.1 ≤ blandVertexOrder n z}` and satisfying `Val_{πNext}(t) ≤ Val_τ(t)`.
-/
theorem blandPostSwitch_reducedCost_neg {n : ℕ} {hn : 1 ≤ n}
    {l₁ l₂ : List (blandMDP n hn).AgentEdge} {e : (blandMDP n hn).AgentEdge}
    (hsplit : blandFullSwitches n hn = l₁ ++ e :: l₂)
    {τ : Policy (blandMDP n hn)} (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hagree : ∀ z : BlandVertex n, blandVertexOrder n e.1.1 ≤ blandVertexOrder n z →
      τ z = applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (l₁ ++ [e]) z)
    (ht_ge : (blandMDP n hn).policyValue
        (applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) (l₁ ++ [e]))
        (Sum.inl .t) ≤ (blandMDP n hn).policyValue τ (Sum.inl .t)) :
    ∀ dst : BlandVertex n ⊕ Empty, (e.1.1, dst) ∈ (blandMDP n hn).agentEdges →
      dst ≠ applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (l₁ ++ [e]) e.1.1 →
      (blandMDP n hn).reducedCost τ e.1.1 dst < 0 := by
  have hspec := traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e l₂ hsplit
  set π := applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁
  set πNext := (blandMDP n hn).applySwitch π e.1.1 e.1.2 e.2
  have hpe : applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) (l₁ ++ [e]) =
      πNext := by
    rw [applySwitchList_append, applySwitchList_cons, applySwitchList_nil]
  rw [hpe] at hagree ht_ge ⊢
  rw [blandFullStepSpec_iff] at hspec
  rcases hspec.2.2.2 with ⟨hpi, he_eq, hpi'⟩ | ⟨x, hx0, hx1, heven, h_even⟩ |
      ⟨x, hx1, hodd, hodd_spec⟩ | ⟨hpi, he_eq, hpi'⟩
  · -- `x = 0`: `enter(0)`
    have hs : e.1.1 = .a ⟨0, hn⟩ := by rw [he_eq]; simp
    have hact : πNext (.a ⟨0, hn⟩) = Sum.inl (.b ⟨0, hn⟩) := by
      dsimp only [πNext]; rw [hpi, he_eq]; simp
    have hag_gt : ∀ z : BlandVertex n, blandVertexOrder n (.a ⟨0, hn⟩) < blandVertexOrder n z →
        τ z = canonicalPolicy n hn 0 (by positivity) z := fun z hz ↦ by
      rw [hagree z (hs ▸ hz.le)]
      dsimp only [πNext]; rw [hpi, he_eq, MDP.applySwitch_apply, enterEdge_val,
        ite_eq_right (fun h ↦ by rw [h] at hz; exact lt_irrefl _ hz)]
    have hnb_b : (BlandVertex.b ⟨0, hn⟩ : BlandVertex n) ≠ .t ∧
        ∀ i : Fin n, (BlandVertex.b ⟨0, hn⟩ : BlandVertex n) = .a i →
          canonicalPolicy n hn 0 (by positivity) (.a i) ≠ Sum.inl .t :=
      ⟨by simp, fun _ h ↦ by cases h⟩
    have hvb0 : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨0, hn⟩)) = 0 := by
      rw [policyValue_eq_canon_of_agree_gt_nonBoarding hn (by positivity) (.a ⟨0, hn⟩) hag_gt
        (by simp [blandVertexOrder_a, blandVertexOrder_b]) hnb_b hτ, policyValue_pi0]; rfl
    have hva0 : (blandMDP n hn).policyValue τ (Sum.inl (.a ⟨0, hn⟩)) = 2 := by
      have h := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.a ⟨0, hn⟩)
      rw [hagree _ (hs ▸ le_rfl), hact, reward_enter, pow_one, hvb0, add_zero] at h; exact h
    have hvt_le : (blandMDP n hn).policyValue τ (Sum.inl .t) ≤ 2 := by
      obtain ⟨j, hj⟩ := (mem_agentEdges_t_iff (τ .t)).mp (τ.mem_agentEdges .t)
      have h := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq .t
      rw [hj, reward_travel, zero_add] at h
      by_cases hj0 : j = ⟨0, hn⟩
      · subst hj0; linarith
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
        have hnb_j : (BlandVertex.a j : BlandVertex n) ≠ .t ∧
            ∀ i : Fin n, (BlandVertex.a j : BlandVertex n) = .a i →
              canonicalPolicy n hn 0 (by positivity) (.a i) ≠ Sum.inl .t :=
          ⟨by simp, fun i _ ↦ by simp [canonicalPolicy_zero_a rfl i, aNext_ne_t]⟩
        have hvj : (blandMDP n hn).policyValue τ (Sum.inl (.a j)) = 0 := by
          rw [policyValue_eq_canon_of_agree_gt_nonBoarding hn (by positivity) (.a ⟨0, hn⟩) hag_gt
            (by simp [blandVertexOrder_a]; omega) hnb_j hτ, policyValue_pi0]; rfl
        linarith
    intro dst hmem hne
    rw [hs] at hmem hne ⊢
    rcases (mem_agentEdges_a_iff ⟨0, hn⟩ dst).mp hmem with rfl | rfl | rfl
    · exact absurd hact.symm hne
    · have hnb_an : aNext (⟨0, hn⟩ : Fin n) ≠ .t ∧
          ∀ i : Fin n, aNext (⟨0, hn⟩ : Fin n) = .a i →
            canonicalPolicy n hn 0 (by positivity) (.a i) ≠ Sum.inl .t :=
        ⟨aNext_ne_t _, fun i _ ↦ by simp [canonicalPolicy_zero_a rfl i, aNext_ne_t]⟩
      have hvan : (blandMDP n hn).policyValue τ (Sum.inl (aNext (⟨0, hn⟩ : Fin n))) = 0 := by
        rw [policyValue_eq_canon_of_agree_gt_nonBoarding hn (by positivity) (.a ⟨0, hn⟩) hag_gt
          (blandVertexOrder_a_lt_aNext _) hnb_an hτ, policyValue_pi0]; rfl
      rw [MDP.reducedCost_def, reward_skip, zero_add, hvan, hva0]; norm_num
    · rw [MDP.reducedCost_def, reward_board, hva0]; norm_num; linarith
  · -- `x > 0` even
    rcases h_even with ⟨hpi, he_eq, hpi'⟩ | ⟨hpi, he_eq, hpi'⟩
    · have hs : e.1.1 = .a ⟨0, hn⟩ := by rw [he_eq]; simp
      have hπeq : πNext = evenMidPolicy n hn x (by omega) := hpi'
      rw [hs] at hagree ⊢; rw [hπeq] at hagree ⊢
      exact blandPostSwitch_even_enter0 hx0 hx1 heven hτ hagree
    · have hs : e.1.1 = .t := by rw [he_eq]; simp
      have hπeq : πNext = canonicalPolicy n hn (x + 1) hx1 := hpi'
      have hτeq : τ = canonicalPolicy n hn (x + 1) hx1 := by
        ext w; rw [hagree w (hs ▸ by simp [blandVertexOrder_bounds]), hπeq]
      have hact : canonicalPolicy n hn (x + 1) hx1 .t = Sum.inl (.a ⟨0, hn⟩) := by
        rw [canonicalPolicy_t]
        exact congrArg (Sum.inl ∘ BlandVertex.a)
          (Fin.ext (by dsimp only; rw [lsb_add_one_eq_luz, luz_eq_zero_of_even heven]))
      intro dst hmem hne
      rw [hs] at hmem hne ⊢; rw [hτeq]; rw [hπeq] at hne
      obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff dst).mp hmem
      have hi : i ≠ ⟨0, hn⟩ := fun h ↦ hne (hact ▸ congrArg (Sum.inl ∘ BlandVertex.a) h)
      rw [MDP.reducedCost_def, reward_travel, zero_add]
      linarith [blandPostSwitch_even_travel_canon hx0 hx1 heven hi]
  · -- `x` odd
    exact blandPostSwitch_odd_step hx1 hodd hodd_spec hτ hagree ht_ge
  · -- `stay(n - 1)` from `π_{2^n - 1}` to `optBlandPolicy n hn`
    have hs : e.1.1 = .b ⟨n - 1, by omega⟩ := by rw [he_eq]; simp
    have hπeq : πNext = optBlandPolicy n hn := hpi'
    have hb_act : τ (.b ⟨n - 1, by omega⟩) = Sum.inl (bNext ⟨n - 1, by omega⟩) := by
      rw [hagree _ (hs ▸ le_rfl), hπeq, optBlandPolicy_b]
      simp [show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) by dsimp; omega]
    have hd_act : τ .d = Sum.inl .s := by
      rw [hagree .d (by rw [hs]; simp [blandVertexOrder_b, blandVertexOrder_d]; omega),
        hπeq, optBlandPolicy_d]
    have hvd : (blandMDP n hn).policyValue τ (Sum.inl .d) = 0 := by
      have h := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq .d
      rw [hd_act, reward_dummy, zero_add,
        (blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn)] at h
      exact h
    have hvb : (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨n - 1, by omega⟩)) = 3 / 4 := by
      have h := ((blandMDP n hn).satisfiesBellman_policyValue hτ).agent_eq (.b ⟨n - 1, by omega⟩)
      rw [hb_act, reward_stay, bNext_of_eq (by dsimp; omega), hvd, add_zero] at h; exact h
    intro dst hmem hne
    rw [hs] at hmem hne ⊢; rw [hπeq] at hne
    rcases (mem_agentEdges_b_iff ⟨n - 1, by omega⟩ dst).mp hmem with rfl | rfl
    · have hopt_act : optBlandPolicy n hn (.b ⟨n - 1, by omega⟩) =
          Sum.inl (bNext ⟨n - 1, by omega⟩) := by
        rw [optBlandPolicy_b]
        simp [show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) by dsimp; omega]
      exact absurd hopt_act.symm hne
    · rw [MDP.reducedCost_def, reward_leave, zero_add, aNext_of_eq (by dsimp; omega),
        (blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn), hvb]
      norm_num

end PostSwitchStability

/-! ### Part 2: Vertex Revisit Property, Non-Sink Sources, and Trace Value Nonnegativity -/

section TraceProperties

private lemma split_first_src_of_mem {n : ℕ} {hn : 1 ≤ n} (v : BlandVertex n)
    (l : List (blandMDP n hn).AgentEdge) (hex : ∃ e ∈ l, e.1.1 = v) :
    ∃ m₁ e_mid m₂, l = m₁ ++ e_mid :: m₂ ∧ e_mid.1.1 = v ∧
      ∀ e' ∈ m₁, e'.1.1 ≠ v := by
  induction l with
  | nil => simp at hex
  | cons a l ih =>
    by_cases ha : a.1.1 = v
    · exact ⟨[], a, l, rfl, ha, fun _ h ↦ by simp at h⟩
    · have hex' : ∃ e ∈ l, e.1.1 = v := by
        obtain ⟨e, he, hev⟩ := hex
        rcases List.mem_cons.mp he with rfl | hel
        · exact absurd hev ha
        · exact ⟨e, hel, hev⟩
      obtain ⟨m₁, e_mid, m₂, rfl, hm_eq, hm_ne⟩ := ih hex'
      refine ⟨a :: m₁, e_mid, m₂, rfl, hm_eq, fun e' he' ↦ ?_⟩
      rcases List.mem_cons.mp he' with rfl | hem
      · exact ha
      · exact hm_ne e' hem

private lemma applySwitchList_at_eq_of_forall_ne {n : ℕ} {hn : 1 ≤ n}
    (π : Policy (blandMDP n hn)) (es : List (blandMDP n hn).AgentEdge)
    {z : BlandVertex n} (hz : ∀ e ∈ es, e.1.1 ≠ z) :
    applySwitchList (blandMDP n hn) π es z = π z := by
  induction es generalizing π with
  | nil => simp [applySwitchList_nil]
  | cons a es ih =>
    rw [applySwitchList_cons, ih _ fun e he ↦ hz e (List.mem_cons_of_mem a he),
      MDP.applySwitch_apply, ite_eq_right (fun h ↦ hz a (List.mem_cons_self) h.symm)]

private lemma policyValue_le_applySwitchList {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (es : List (blandMDP n hn).AgentEdge)
    (hstep : TraceStepAll (blandMDP n hn) π es (BlandFullStepSpec n hn))
    (hwu : (blandMDP n hn).IsWeakUnichain π) (x : BlandVertex n ⊕ Empty) :
    (blandMDP n hn).policyValue π x ≤
      (blandMDP n hn).policyValue (applySwitchList (blandMDP n hn) π es) x := by
  induction es generalizing π with
  | nil => simp [applySwitchList_nil]
  | cons a es ih =>
    have ha := (blandFullStepSpec_iff n hn _ _ _).mp (traceStepAll_elim hstep [] a es rfl)
    rw [applySwitchList_nil] at ha
    have hwu1 := ha.2.2.1
    have himp := (isImprovingSwitch_of_isBlandStep_applySwitch hwu ha.1).1
    have hle1 := (blandMDP n hn).policyValue_le_applySwitch hwu himp hwu1 x
    have htail : TraceStepAll (blandMDP n hn) ((blandMDP n hn).applySwitch π a.1.1 a.1.2 a.2)
        es (BlandFullStepSpec n hn) := (traceStepAll_def _ _ _ _).mpr fun l₁ e l₂ heq ↦ by
      simpa only [applySwitchList_cons] using traceStepAll_elim hstep (a :: l₁) e l₂ (by simp [heq])
    rw [applySwitchList_cons]
    exact hle1.trans (ih htail hwu1)

/-- Between any two switches `e₁` and `e₂` in `blandFullSwitches n hn` with the same source
vertex `e₁.1.1 = e₂.1.1`, some strictly intermediate switch `e' ∈ l₂` satisfies
`blandVertexOrder n e₁.1.1 < blandVertexOrder n e'.1.1`. -/
theorem blandFullSwitches_revisit_higher_vertex {n : ℕ} {hn : 1 ≤ n}
    {l₁ l₂ l₃ : List (blandMDP n hn).AgentEdge} {e₁ e₂ : (blandMDP n hn).AgentEdge}
    (hsplit : blandFullSwitches n hn = l₁ ++ e₁ :: l₂ ++ e₂ :: l₃)
    (hsrc : e₁.1.1 = e₂.1.1) :
    ∃ e' ∈ l₂, blandVertexOrder n e₁.1.1 < blandVertexOrder n e'.1.1 := by
  by_contra hno; push Not at hno
  obtain ⟨m₁, e_mid, m₂, hm_eq, hm_src, hm_ne⟩ := split_first_src_of_mem e₁.1.1 (l₂ ++ [e₂])
    ⟨e₂, List.mem_append_right l₂ (List.mem_singleton_self e₂), hsrc.symm⟩
  have hm₁_sub : ∀ e' ∈ m₁, e' ∈ l₂ := fun e' he' ↦ by
    have hin : e' ∈ l₂ ++ [e₂] := hm_eq ▸ List.mem_append_left _ he'
    rcases List.mem_append.mp hin with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; exact absurd hsrc.symm (hm_ne e' he')
  have hm₁_lt : ∀ e' ∈ m₁, blandVertexOrder n e'.1.1 < blandVertexOrder n e₁.1.1 :=
    fun e' he' ↦ lt_of_le_of_ne (hno e' (hm₁_sub e' he')) fun h ↦
      hm_ne e' he' (blandVertexOrder_injective n h)
  have hfull : blandFullSwitches n hn = (l₁ ++ [e₁] ++ m₁) ++ e_mid :: (m₂ ++ l₃) := by
    rw [hsplit]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hm' : l₂ ++ e₂ :: l₃ = m₁ ++ e_mid :: (m₂ ++ l₃) := by
      have : l₂ ++ e₂ :: l₃ = (l₂ ++ [e₂]) ++ l₃ := by simp
      rw [this, hm_eq]; simp [List.append_assoc]
    simpa [List.append_assoc] using hm'
  let π₀ := canonicalPolicy n hn 0 (by positivity)
  let π₁next := applySwitchList (blandMDP n hn) π₀ (l₁ ++ [e₁])
  let τ := applySwitchList (blandMDP n hn) π₀ (l₁ ++ [e₁] ++ m₁)
  have hτ_eq : τ = applySwitchList (blandMDP n hn) π₁next m₁ := by
    dsimp only [τ, π₁next]; rw [applySwitchList_append]
  have hspec_mid := (blandFullStepSpec_iff n hn _ _ _).mp
    (traceStepAll_elim (blandFullSwitches_traceStepAll n hn)
      (l₁ ++ [e₁] ++ m₁) e_mid (m₂ ++ l₃) hfull)
  have hwu_τ := hspec_mid.2.1
  have himp_mid := (isImprovingSwitch_of_isBlandStep_applySwitch hwu_τ hspec_mid.1).1
  have hne_dst : e_mid.1.2 ≠ π₁next e₁.1.1 := by
    intro heq
    have hact : τ e_mid.1.1 = e_mid.1.2 := by
      rw [hm_src, hτ_eq, applySwitchList_at_eq_of_forall_ne π₁next m₁ hm_ne, heq]
    have hrc := (blandMDP n hn).reducedCost_self hwu_τ e_mid.1.1
    rw [hact] at hrc; linarith [himp_mid.reducedCost_pos]
  have hag : ∀ z : BlandVertex n, blandVertexOrder n e₁.1.1 ≤ blandVertexOrder n z →
      τ z = π₁next z := fun z hz ↦ by
    rw [hτ_eq, applySwitchList_at_eq_of_forall_ne π₁next m₁]
    intro e' he' hsz; have := hm₁_lt e' he'; rw [hsz] at this; omega
  have hsplit1 : blandFullSwitches n hn = l₁ ++ e₁ :: (l₂ ++ e₂ :: l₃) := by
    simpa [List.append_assoc] using hsplit
  have ht_ge : (blandMDP n hn).policyValue π₁next (Sum.inl .t) ≤
      (blandMDP n hn).policyValue τ (Sum.inl .t) := by
    have htr := blandFullSwitches_traceStepAll n hn
    have heq_pre : blandFullSwitches n hn = (l₁ ++ [e₁]) ++ (m₁ ++ e_mid :: (m₂ ++ l₃)) := by
      rw [hfull, List.append_assoc]
    rw [heq_pre, traceStepAll_append] at htr
    have hspec1 := (blandFullStepSpec_iff n hn _ _ _).mp
      (traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e₁ (l₂ ++ e₂ :: l₃) hsplit1)
    have hwu₁ : (blandMDP n hn).IsWeakUnichain π₁next := by
      dsimp only [π₁next]; rw [applySwitchList_append, applySwitchList_cons, applySwitchList_nil]
      exact hspec1.2.2.1
    have htr_m := (traceStepAll_append (blandMDP n hn) π₁next m₁ (e_mid :: (m₂ ++ l₃))
      (BlandFullStepSpec n hn)).mp htr.2 |>.1
    rw [hτ_eq]
    exact policyValue_le_applySwitchList m₁ htr_m hwu₁ (Sum.inl .t)
  have hneg := blandPostSwitch_reducedCost_neg hsplit1 hwu_τ hag ht_ge e_mid.1.2
    (hm_src ▸ e_mid.2) hne_dst
  rw [← hm_src] at hneg
  linarith [himp_mid.reducedCost_pos]

/-- Every edge switched along `blandFullSwitches n hn` has source vertex `≠ .s`. -/
theorem blandFullSwitches_src_ne_s {n : ℕ} {hn : 1 ≤ n}
    {e : (blandMDP n hn).AgentEdge} (he : e ∈ blandFullSwitches n hn) : e.1.1 ≠ .s := by
  obtain ⟨l₁, l₂, hsp⟩ := List.mem_iff_append.mp he
  have hspec := (blandFullStepSpec_iff n hn _ _ _).mp
    (traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e l₂ hsp)
  have himp := (isImprovingSwitch_of_isBlandStep_applySwitch hspec.2.1 hspec.1).1
  intro hs; rw [hs] at himp
  exact (not_isImprovingSwitch_d_or_s hspec.2.1 e.1.2).2 himp

/-- Every policy visited along `blandFullTrace n hn` has nonnegative values at all vertices. -/
theorem policyValue_mem_blandFullTrace_nonneg {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hmem : π ∈ blandFullTrace n hn) (x : BlandVertex n ⊕ Empty) :
    0 ≤ (blandMDP n hn).policyValue π x := by
  rw [blandFullTrace_def, mem_switchTrace_iff] at hmem
  have htr := blandFullSwitches_traceStepAll n hn
  have hge : ∀ es : List (blandMDP n hn).AgentEdge,
      (∃ suf, blandFullSwitches n hn = es ++ suf) →
      0 ≤ (blandMDP n hn).policyValue
        (applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) es) x := by
    intro es ⟨suf, hsuf⟩
    rw [hsuf, traceStepAll_append] at htr
    have h0 : (blandMDP n hn).policyValue (canonicalPolicy n hn 0 (by positivity)) x = 0 := by
      rw [policyValue_pi0]; rfl
    rw [← h0]
    exact policyValue_le_applySwitchList es htr.1 (pi0_isWeakUnichain n hn) x
  rcases hmem with ⟨l₁, e, l₂, hsp, rfl⟩ | rfl
  · exact hge l₁ ⟨e :: l₂, hsp⟩
  · exact hge (blandFullSwitches n hn) ⟨[], by simp⟩

end TraceProperties

end Papers.arxiv_2309_14034
