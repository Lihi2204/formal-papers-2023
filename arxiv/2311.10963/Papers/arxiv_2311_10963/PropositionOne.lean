module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Wu, "Learning Deterministic Finite
   Automata from Confidence Oracles", arXiv:2311.10963, https://arxiv.org/abs/2311.10963.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10963.EpsClosure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Positivity

/-!
# Proof of Repaired Proposition 1 (Appendix A)

Completes the formalization of Proposition 1 (`main.tex:458-470`) and its proof in Appendix A
(`main.tex:956-1040`) of Wilson Wu, "Learning Deterministic Finite Automata from Confidence
Oracles" (`arXiv:2311.10963`), using the repaired threshold schedule
`repairedThreshold lam η u = 2 (λ |α|)^{|u|+1} η` and repaired Lemma 2 (`(λ - 1)⁻¹`).

## Main results

- `epsClosure_terminates_le_card`: termination in at most `|A*|` BFS steps with `|Â| ≤ |A*|` and
  adaptive `ε`-closure.
- `proposition_one_explicit`: explicit error bound
  `d_Q(L_Q, Â) ≤ (2 (1 + 2 (λ - 1)⁻¹ (λ |α|)^n)^{|α| n} - 1) η`.
- `proposition_one_asymptotic`: asymptotic `O_λ(|α| |A*|^2)` bound
  `d_Q(L_Q, Â) ≤ (λ |α|)^{K |α| |A*|^2} η` with `K` depending solely on `λ`.
- `proposition_one_optimal`: instantiation on the minimal-state feasible DFA `A*` solving
  Problem (1) (`eq:prob`).
-/

public section

namespace Papers.arxiv_2311_10963

section BFSInvariant

variable {α σ : Type*}

/-- Prefix-closed list property: every element of `S` has all its proper prefixes in `S`. -/
private def IsPrefixClosedList (S : List (List α)) : Prop :=
  ∀ u : List α, ∀ a : α, u ++ [a] ∈ S → u ∈ S

/-- Any prefix-closed duplicate-free list `S` has all elements of length `< S.length`. -/
private lemma length_lt_of_prefixClosed_nodup {S : List (List α)}
    (hpref : IsPrefixClosedList S) (hnodup : S.Nodup) :
    ∀ w ∈ S, w.length < S.length := by
  intro w hw
  have hsub : ∀ k ≤ w.length, w.take k ∈ S := by
    intro k hk
    have hdown : ∀ d : ℕ, w.take (w.length - d) ∈ S := by
      intro d
      induction d with
      | zero => simpa using hw
      | succ d ih =>
        by_cases h0 : w.length - d = 0
        · have : w.length - (d + 1) = 0 := by omega
          rw [this]; simpa [h0] using ih
        · have hlt : w.length - (d + 1) < w.length := by omega
          have heq : w.take (w.length - d) =
              w.take (w.length - (d + 1)) ++ [w[w.length - (d + 1)]] := by
            have hidx : w.length - d = w.length - (d + 1) + 1 := by omega
            rw [hidx, List.take_succ_eq_append_getElem hlt]
          rw [heq] at ih
          exact hpref _ _ ih
    have hrep : w.take k = w.take (w.length - (w.length - k)) := by
      congr 1; omega
    rw [hrep]
    exact hdown (w.length - k)
  let prefs : List (List α) := (List.range (w.length + 1)).map (fun k ↦ w.take k)
  have hprefs_nodup : prefs.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hlen := congrArg List.length hij
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ hi),
      Nat.min_eq_left (Nat.le_of_lt_succ hj)] at hlen
    exact hlen
  have hprefs_sub : prefs ⊆ S := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hsub k (Nat.le_of_lt_succ (List.mem_range.mp hk))
  have hle : prefs.length ≤ S.length := by
    classical
    calc
      prefs.length = prefs.toFinset.card := (List.toFinset_card_of_nodup hprefs_nodup).symm
      _ ≤ S.toFinset.card := Finset.card_le_card (fun x hx ↦
          List.mem_toFinset.mpr (hprefs_sub (List.mem_toFinset.mp hx)))
      _ = S.length := List.toFinset_card_of_nodup hnodup
  simp only [prefs, List.length_map, List.length_range] at hle
  omega

/-- Loop invariant for the inner symbol-processing loop and outer BFS loop of the repaired
`ε`-closure algorithm. -/
private structure BFSInv [Fintype α] (Q : ConfidenceOracle α) (lam η : ℝ) (Astar : DFA α σ)
    (st : EpsClosureState α) (doneSyms : List α) : Prop where
  explored_le : st.explored ≤ st.states.length
  head_nil : ∃ h : 0 < st.states.length, st.states[0] = []
  sorted_len : (st.states.map List.length).Pairwise (· ≤ ·)
  max_len_bound : ∀ h : st.explored < st.states.length,
    ∀ v ∈ st.states, v.length ≤ st.states[st.explored].length + 1
  prefix_closed : IsPrefixClosedList st.states
  eval_nodup : (st.states.map Astar.eval).Nodup
  tree_edges : ∀ u a, u ++ [a] ∈ st.states → st.trans u a = u ++ [a]
  explored_trans : ∀ (j : ℕ), j < st.explored → ∀ (hj' : j < st.states.length) (a : α),
    st.trans st.states[j] a ∈ st.states ∧
      (st.states[j] ++ [a] ∉ st.states →
        (st.trans st.states[j] a).length ≤ st.states[j].length + 1 ∧
        langDist Q ((oracleLanguage Q).leftQuotient (st.states[j] ++ [a]))
          ((oracleLanguage Q).leftQuotient (st.trans st.states[j] a)) ≤
          repairedThreshold lam η st.states[j])
  cur_trans : ∀ (h : st.explored < st.states.length) (a : α), a ∈ doneSyms →
    st.trans st.states[st.explored] a ∈ st.states ∧
      (st.states[st.explored] ++ [a] ∉ st.states →
        (st.trans st.states[st.explored] a).length ≤ st.states[st.explored].length + 1 ∧
        langDist Q ((oracleLanguage Q).leftQuotient (st.states[st.explored] ++ [a]))
          ((oracleLanguage Q).leftQuotient (st.trans st.states[st.explored] a)) ≤
          repairedThreshold lam η st.states[st.explored])
  no_future_added : ∀ (j : ℕ) (hj : j < st.states.length) (a : α),
    (st.explored < j ∨ (j = st.explored ∧ a ∉ doneSyms)) →
    st.states[j] ++ [a] ∉ st.states

private lemma bfsInv_nodup [Fintype α] {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ}
    {st : EpsClosureState α} {doneSyms : List α}
    (h : BFSInv Q lam η Astar st doneSyms) : st.states.Nodup :=
  List.Nodup.of_map Astar.eval h.eval_nodup

private lemma bfsInv_nil_mem [Fintype α] {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ}
    {st : EpsClosureState α} {doneSyms : List α}
    (h : BFSInv Q lam η Astar st doneSyms) : [] ∈ st.states := by
  rcases h.head_nil with ⟨h0, heq⟩
  exact heq ▸ List.getElem_mem h0

private lemma bfsInv_init [Fintype α] (Q : ConfidenceOracle α) (lam η : ℝ) (Astar : DFA α σ) :
    BFSInv Q lam η Astar EpsClosureState.init [] where
  explored_le := by simp
  head_nil := ⟨by simp, by simp⟩
  sorted_len := by simp
  max_len_bound := by
    intro _ v hv
    simp only [EpsClosureState.init_states, List.mem_singleton] at hv
    simp [hv]
  prefix_closed := by
    intro u a hmem
    simp at hmem
  eval_nodup := by simp
  tree_edges := by
    intro u a hmem
    simp at hmem
  explored_trans := by
    intro j hj
    simp at hj
  cur_trans := by
    intro _ _ ha
    cases ha
  no_future_added := by
    intro j hj a _ hmem
    simp at hmem

private lemma bfsInv_processSymbol [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ η)
    {st : EpsClosureState α} {doneSyms : List α}
    (hinv : BFSInv Q lam η Astar st doneSyms)
    (hlt : st.explored < st.states.length)
    {a : α} (ha_not : a ∉ doneSyms) :
    BFSInv Q lam η Astar
      (epsClosureProcessSymbol Q (repairedThreshold lam η) st.states[st.explored] st a)
      (a :: doneSyms) := by
  classical
  set u := st.states[st.explored]
  set w := u ++ [a]
  set dist : List α → ℝ := fun v ↦
    langDist Q ((oracleLanguage Q).leftQuotient w) ((oracleLanguage Q).leftQuotient v)
  set vStar := argminList dist st.states
  set st' := epsClosureProcessSymbol Q (repairedThreshold lam η) u st a
  have hne : st.states ≠ [] := by
    intro h0; rcases hinv.head_nil with ⟨hp, _⟩; simp [h0] at hp
  have hvStar_mem : vStar ∈ st.states := argminList_mem dist hne
  have hw_not_mem : w ∉ st.states := hinv.no_future_added st.explored hlt a (Or.inr ⟨rfl, ha_not⟩)
  have hnodup : st.states.Nodup := bfsInv_nodup hinv
  have hnot_eq_u : ∀ (j : ℕ) (hj : j < st.states.length), j ≠ st.explored → st.states[j] ≠ u := by
    intro j hj hne_j heq
    exact hne_j ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hexp_eq : st'.explored = st.explored :=
    epsClosureProcessSymbol_explored Q (repairedThreshold lam η) u st a
  by_cases hle : dist vStar ≤ repairedThreshold lam η u
  · -- Branch 1: `dist vStar ≤ repairedThreshold lam η u`
    have hstates_eq : st'.states = st.states :=
      epsClosureProcessSymbol_states_of_le Q (repairedThreshold lam η) u st a hle
    have htrans_self : st'.trans u a = vStar :=
      epsClosureProcessSymbol_trans_of_le_self Q (repairedThreshold lam η) u st a hle
    have htrans_ne : ∀ {u' : List α} {a' : α}, ¬ (u' = u ∧ a' = a) →
        st'.trans u' a' = st.trans u' a' :=
      fun hne' ↦ epsClosureProcessSymbol_trans_of_le_ne Q (repairedThreshold lam η) u st a hne' hle
    refine
      { explored_le := by rw [hexp_eq, hstates_eq]; exact hinv.explored_le
        head_nil := by rw [hstates_eq]; exact hinv.head_nil
        sorted_len := by rw [hstates_eq]; exact hinv.sorted_len
        max_len_bound := by simpa only [hexp_eq, hstates_eq] using hinv.max_len_bound
        prefix_closed := by rw [hstates_eq]; exact hinv.prefix_closed
        eval_nodup := by rw [hstates_eq]; exact hinv.eval_nodup
        tree_edges := ?_
        explored_trans := ?_
        cur_trans := ?_
        no_future_added := ?_ }
    · intro u' a' hmem
      rw [hstates_eq] at hmem
      by_cases hua : u' = u ∧ a' = a
      · rcases hua with ⟨rfl, rfl⟩
        exact False.elim (hw_not_mem hmem)
      · rw [htrans_ne hua]
        exact hinv.tree_edges u' a' hmem
    · intro j hj hj' c
      rw [hexp_eq] at hj
      have hj_old : j < st.states.length := hstates_eq ▸ hj'
      have hget : st'.states[j]'hj' = st.states[j]'hj_old := by simp [hstates_eq]
      rw [hget]
      have hne_u : st.states[j] ≠ u := hnot_eq_u j hj_old (ne_of_lt hj)
      have hne_pair : ¬ (st.states[j] = u ∧ c = a) := fun h ↦ hne_u h.1
      rw [htrans_ne hne_pair, hstates_eq]
      exact hinv.explored_trans j hj hj_old c
    · intro h' c hc
      have hget : st'.states[st'.explored]'h' = u := by simp [hexp_eq, hstates_eq, u]
      rw [hget, hstates_eq]
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [htrans_self]
        exact ⟨hvStar_mem, fun _ ↦ ⟨hinv.max_len_bound hlt vStar hvStar_mem, hle⟩⟩
      · have hca : c ≠ a := fun h ↦ ha_not (h ▸ hc')
        have hne_pair : ¬ (u = u ∧ c = a) := fun h ↦ hca h.2
        rw [htrans_ne hne_pair]
        exact hinv.cur_trans hlt c hc'
    · intro j hj c hcase
      have hj_old : j < st.states.length := hstates_eq ▸ hj
      have hget : st'.states[j]'hj = st.states[j]'hj_old := by simp [hstates_eq]
      rw [hget, hstates_eq]
      refine hinv.no_future_added j hj_old c ?_
      rw [hexp_eq] at hcase
      rcases hcase with hgt | ⟨rfl, hnot⟩
      · exact Or.inl hgt
      · exact Or.inr ⟨rfl, fun hmem ↦ hnot (List.mem_cons_of_mem a hmem)⟩
  · -- Branch 2: append `w` to `states`
    have hw_eval_not : Astar.eval w ∉ st.states.map Astar.eval := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨v, hv_mem, hv_eq⟩
      have hlen_le : v.length ≤ w.length := by
        have hv_b := hinv.max_len_bound hlt v hv_mem
        simpa [w] using hv_b
      have hlq_eq : Astar.accepts.leftQuotient w = Astar.accepts.leftQuotient v := by
        rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, hv_eq]
      have hlem1 := lemma_one_of_leftQuotient_eq hgeom hlam Astar.accepts (oracleLanguage Q)
        hlen_le hlq_eq
      have hbase_nn : 0 ≤ 2 * (lam * (Fintype.card α : ℝ)) ^ w.length := by
        have hcard : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
        positivity
      have hdist_v : dist v ≤ repairedThreshold lam η u := by
        calc
          dist v
            ≤ 2 * (lam * (Fintype.card α : ℝ)) ^ w.length *
                langDist Q Astar.accepts (oracleLanguage Q) := hlem1
          _ = 2 * (lam * (Fintype.card α : ℝ)) ^ w.length *
                langDist Q (oracleLanguage Q) Astar.accepts := by rw [langDist_comm]
          _ ≤ 2 * (lam * (Fintype.card α : ℝ)) ^ w.length * η :=
              mul_le_mul_of_nonneg_left hfeas hbase_nn
          _ = repairedThreshold lam η u := (repairedThreshold_eq_append lam η u a).symm
      exact hle ((argminList_le dist hv_mem).trans hdist_v)
    have hstates_eq : st'.states = st.states ++ [w] :=
      epsClosureProcessSymbol_states_of_gt Q (repairedThreshold lam η) u st a hle
    have htrans_self : st'.trans u a = w :=
      epsClosureProcessSymbol_trans_of_gt_self Q (repairedThreshold lam η) u st a hle
    have htrans_ne : ∀ {u' : List α} {a' : α}, ¬ (u' = u ∧ a' = a) →
        st'.trans u' a' = st.trans u' a' :=
      fun hne' ↦ epsClosureProcessSymbol_trans_of_gt_ne Q (repairedThreshold lam η) u st a hne' hle
    have hstates_len : st'.states.length = st.states.length + 1 := by simp [hstates_eq]
    have hget_lt : ∀ (j : ℕ) (hj : j < st.states.length),
        st'.states[j]'(by rw [hstates_len]; omega) = st.states[j] :=
      fun j hj ↦ epsClosureProcessSymbol_getElem_of_lt Q (repairedThreshold lam η) u st a hj
    refine
      { explored_le := by rw [hexp_eq, hstates_len]; exact hinv.explored_le.trans (Nat.le_succ _)
        head_nil := ?_
        sorted_len := ?_
        max_len_bound := ?_
        prefix_closed := ?_
        eval_nodup := ?_
        tree_edges := ?_
        explored_trans := ?_
        cur_trans := ?_
        no_future_added := ?_ }
    · rcases hinv.head_nil with ⟨h0, heq⟩
      exact ⟨by rw [hstates_len]; omega, by rw [hget_lt 0 h0, heq]⟩
    · rw [hstates_eq, List.map_append, List.pairwise_append]
      refine ⟨hinv.sorted_len, by simp, ?_⟩
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy
      simpa [w] using hinv.max_len_bound hlt v hv
    · intro hlt' v hv
      have hget_exp : st'.states[st'.explored]'hlt' = u := by
        calc
          st'.states[st'.explored]'hlt'
            = st'.states[st.explored]'(by rw [hstates_len]; omega) := by congr 1
          _ = st.states[st.explored] := hget_lt st.explored hlt
      rw [hget_exp]
      rw [hstates_eq] at hv
      rcases List.mem_append.mp hv with hv' | hv'
      · exact hinv.max_len_bound hlt v hv'
      · simp only [List.mem_singleton] at hv'
        subst hv'
        simp [w, u]
    · intro u' a' hmem
      rw [hstates_eq] at hmem ⊢
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left [w] (hinv.prefix_closed u' a' h1)
      · simp only [List.mem_singleton] at h2
        have hpair : u' = u ∧ a' = a := by
          have h1' := List.append_inj_left' h2 rfl
          have h2' := List.append_inj_right' h2 rfl
          exact ⟨h1', by simpa using h2'⟩
        rw [hpair.1]
        exact List.mem_append_left [w] (List.getElem_mem hlt)
    · rw [hstates_eq, List.map_append, List.nodup_append]
      refine ⟨hinv.eval_nodup, by simp, ?_⟩
      intro x hx y hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy
      intro hEq
      exact hw_eval_not (hEq ▸ hx)
    · intro u' a' hmem
      rw [hstates_eq] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · by_cases hua : u' = u ∧ a' = a
        · rcases hua with ⟨rfl, rfl⟩
          exact False.elim (hw_not_mem h1)
        · rw [htrans_ne hua]
          exact hinv.tree_edges u' a' h1
      · simp only [List.mem_singleton] at h2
        have hpair : u' = u ∧ a' = a := by
          have h1' := List.append_inj_left' h2 rfl
          have h2' := List.append_inj_right' h2 rfl
          exact ⟨h1', by simpa using h2'⟩
        rw [hpair.1, hpair.2, htrans_self]
    · intro j hj hj' c
      rw [hexp_eq] at hj
      have hj_old : j < st.states.length := lt_of_lt_of_le hj hinv.explored_le
      rw [hget_lt j hj_old]
      have hne_u : st.states[j] ≠ u := hnot_eq_u j hj_old (ne_of_lt hj)
      have hne_pair : ¬ (st.states[j] = u ∧ c = a) := fun h ↦ hne_u h.1
      rw [htrans_ne hne_pair, hstates_eq]
      have hprev := hinv.explored_trans j hj hj_old c
      refine ⟨List.mem_append_left [w] hprev.1, fun hnot ↦ hprev.2 fun hmem ↦
        hnot (List.mem_append_left [w] hmem)⟩
    · intro h' c hc
      have hget_exp : st'.states[st'.explored]'h' = u := by
        calc
          st'.states[st'.explored]'h'
            = st'.states[st.explored]'(by rw [hstates_len]; omega) := by congr 1
          _ = st.states[st.explored] := hget_lt st.explored hlt
      rw [hget_exp, hstates_eq]
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [htrans_self]
        exact ⟨List.mem_append_right _ (by simp), fun hnot ↦
          False.elim (hnot (List.mem_append_right _ (by simp [w])))⟩
      · have hca : c ≠ a := fun h ↦ ha_not (h ▸ hc')
        have hne_pair : ¬ (u = u ∧ c = a) := fun h ↦ hca h.2
        rw [htrans_ne hne_pair]
        have hprev := hinv.cur_trans hlt c hc'
        refine ⟨List.mem_append_left [w] hprev.1, fun hnot ↦ hprev.2 fun hmem ↦
          hnot (List.mem_append_left [w] hmem)⟩
    · intro j hj c hcase hmem
      rw [hexp_eq] at hcase
      have hlen_w : ∀ v ∈ st.states, v.length ≤ u.length + 1 := hinv.max_len_bound hlt
      by_cases hj_old : j < st.states.length
      · rw [hget_lt j hj_old, hstates_eq] at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · refine hinv.no_future_added j hj_old c ?_ h1
          rcases hcase with hgt | ⟨rfl, hnot⟩
          · exact Or.inl hgt
          · exact Or.inr ⟨rfl, fun hm ↦ hnot (List.mem_cons_of_mem a hm)⟩
        · simp only [List.mem_singleton] at h2
          have hpair : st.states[j] = u ∧ c = a := by
            have h1' := List.append_inj_left' h2 rfl
            have h2' := List.append_inj_right' h2 rfl
            exact ⟨h1', by simpa using h2'⟩
          have hj_eq : j = st.explored := (List.Nodup.getElem_inj_iff hnodup).mp hpair.1
          rcases hcase with hgt | ⟨_, hnot⟩
          · omega
          · exact hnot (hpair.2 ▸ List.mem_cons_self)
      · have hj_eq : j = st.states.length := by rw [hstates_len] at hj; omega
        have hget_last : st'.states[j]'hj = w := by simp [hstates_eq, hj_eq]
        rw [hget_last, hstates_eq] at hmem
        have hlen_wc : (w ++ [c]).length = u.length + 2 := by simp [w]
        rcases List.mem_append.mp hmem with h1 | h2
        · have hb := hlen_w (w ++ [c]) h1
          omega
        · simp only [List.mem_singleton] at h2
          have hlen_eq := congrArg List.length h2
          simp [w] at hlen_eq

private lemma bfsInv_processSymbols [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ η)
    {st : EpsClosureState α} {syms doneSyms : List α}
    (hinv : BFSInv Q lam η Astar st doneSyms)
    (hlt : st.explored < st.states.length)
    (hsyms_nodup : syms.Nodup)
    (hdisj : ∀ a ∈ syms, a ∉ doneSyms) :
    let st' := epsClosureProcessSymbols Q (repairedThreshold lam η) st.states[st.explored] st syms
    BFSInv Q lam η Astar st' (syms.reverse ++ doneSyms) ∧
      st'.explored = st.explored ∧
      ∃ hlt' : st.explored < st'.states.length,
        st'.states[st.explored] = st.states[st.explored] := by
  induction syms generalizing st doneSyms with
  | nil =>
    refine ⟨?_, rfl, hlt, rfl⟩
    simpa only [epsClosureProcessSymbols_nil, List.reverse_nil, List.nil_append] using hinv
  | cons a rest ih =>
    rcases List.nodup_cons.mp hsyms_nodup with ⟨ha_not_rest, hrest_nodup⟩
    have ha_not_done : a ∉ doneSyms := hdisj a List.mem_cons_self
    set st₁ := epsClosureProcessSymbol Q (repairedThreshold lam η) st.states[st.explored] st a
    have hinv₁ : BFSInv Q lam η Astar st₁ (a :: doneSyms) :=
      bfsInv_processSymbol hgeom hlam hfeas hinv hlt ha_not_done
    have hexp₁ : st₁.explored = st.explored :=
      epsClosureProcessSymbol_explored Q (repairedThreshold lam η) st.states[st.explored] st a
    have hlen₁ : st.states.length ≤ st₁.states.length :=
      epsClosureProcessSymbol_states_length_ge Q (repairedThreshold lam η)
        st.states[st.explored] st a
    have hlt₁ : st₁.explored < st₁.states.length := by omega
    have hget₁ : st₁.states[st₁.explored] = st.states[st.explored] := by
      calc
        st₁.states[st₁.explored]'hlt₁
          = st₁.states[st.explored]'(lt_of_lt_of_le hlt hlen₁) := by congr 1
        _ = st.states[st.explored] :=
            epsClosureProcessSymbol_getElem_of_lt Q (repairedThreshold lam η)
              st.states[st.explored] st a hlt
    have hdisj₁ : ∀ c ∈ rest, c ∉ a :: doneSyms := by
      intro c hc hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ha_not_rest hc
      · exact hdisj c (List.mem_cons_of_mem a hc) hmem'
    have hih := ih hinv₁ hlt₁ hrest_nodup hdisj₁
    have hfold : epsClosureProcessSymbols Q (repairedThreshold lam η)
          st.states[st.explored] st (a :: rest) =
        epsClosureProcessSymbols Q (repairedThreshold lam η)
          st₁.states[st₁.explored] st₁ rest := by
      rw [epsClosureProcessSymbols_cons, hget₁]
    dsimp only
    rw [hfold]
    refine ⟨?_, by rw [hih.2.1, hexp₁], ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using hih.1
    · rcases hih.2.2 with ⟨hlt₂, hget₂⟩
      refine ⟨by simpa [hexp₁] using hlt₂, ?_⟩
      calc
        (epsClosureProcessSymbols Q (repairedThreshold lam η)
            st₁.states[st₁.explored] st₁ rest).states[st.explored]'(by simpa [hexp₁] using hlt₂)
          = (epsClosureProcessSymbols Q (repairedThreshold lam η)
              st₁.states[st₁.explored] st₁ rest).states[st₁.explored]'hlt₂ := by
              congr 1
              exact hexp₁.symm
        _ = st₁.states[st₁.explored] := hget₂
        _ = st.states[st.explored] := hget₁

private lemma bfsInv_step [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ} {alphabet : List α}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ η)
    (halpha_nodup : alphabet.Nodup) (halpha_all : ∀ a : α, a ∈ alphabet)
    {st : EpsClosureState α}
    (hinv : BFSInv Q lam η Astar st []) :
    BFSInv Q lam η Astar (epsClosureStep Q (repairedThreshold lam η) alphabet st) [] := by
  by_cases hlt : st.explored < st.states.length
  · rw [epsClosureStep_of_lt _ _ _ hlt]
    set st' :=
      epsClosureProcessSymbols Q (repairedThreshold lam η) st.states[st.explored] st alphabet
    have hres := bfsInv_processSymbols hgeom hlam hfeas hinv hlt halpha_nodup (by simp)
    have hinv' : BFSInv Q lam η Astar st' (alphabet.reverse ++ []) := hres.1
    have hexp' : st'.explored = st.explored := hres.2.1
    rcases hres.2.2 with ⟨hlt', _⟩
    refine
      { explored_le := by
          change st.explored + 1 ≤ st'.states.length
          have hlt'' : st.explored < st'.states.length := hlt'
          omega
        head_nil := hinv'.head_nil
        sorted_len := hinv'.sorted_len
        max_len_bound := ?_
        prefix_closed := hinv'.prefix_closed
        eval_nodup := hinv'.eval_nodup
        tree_edges := hinv'.tree_edges
        explored_trans := ?_
        cur_trans := by intro _ _ ha; cases ha
        no_future_added := ?_ }
    · intro hlt_succ v hv
      dsimp only at hlt_succ hv ⊢
      have hlt_exp : st'.explored < st'.states.length := by
        have hlt'' : st.explored < st'.states.length := hlt'
        omega
      have hv_old : v.length ≤ st'.states[st'.explored].length + 1 :=
        hinv'.max_len_bound hlt_exp v hv
      have hlen_le : st'.states[st'.explored].length ≤ st'.states[st.explored + 1].length := by
        have hp := List.pairwise_iff_getElem.mp hinv'.sorted_len
        have hlt_map1 : st'.explored < (st'.states.map List.length).length := by simp; omega
        have hlt_map2 : st.explored + 1 < (st'.states.map List.length).length := by simp; omega
        simpa using hp st'.explored (st.explored + 1) hlt_map1 hlt_map2 (by omega)
      omega
    · intro j hj hj' a
      dsimp only at hj hj' ⊢
      have ha_mem : a ∈ alphabet.reverse ++ [] := by simp [halpha_all a]
      by_cases hjeq : j = st.explored
      · subst hjeq
        have hct := hinv'.cur_trans (by omega) a ha_mem
        simpa only [hexp'] using hct
      · have hjlt : j < st'.explored := by omega
        exact hinv'.explored_trans j hjlt hj' a
    · intro j hj a hcase
      have hgt : st'.explored < j := by
        rcases hcase with h1 | ⟨h1, _⟩
        · change st.explored + 1 < j at h1
          omega
        · change j = st.explored + 1 at h1
          omega
      exact hinv'.no_future_added j hj a (Or.inl hgt)
  · rw [epsClosureStep_of_isDone _ _ _ (not_lt.mp hlt)]
    exact hinv

private lemma bfsInv_run [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ} {alphabet : List α}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ η)
    (halpha_nodup : alphabet.Nodup) (halpha_all : ∀ a : α, a ∈ alphabet) (k : ℕ) :
    BFSInv Q lam η Astar (epsClosureRun Q (repairedThreshold lam η) alphabet k) [] := by
  induction k with
  | zero => exact bfsInv_init Q lam η Astar
  | succ k ih =>
    have hstep : epsClosureRun Q (repairedThreshold lam η) alphabet (k + 1) =
        epsClosureStep Q (repairedThreshold lam η) alphabet
          (epsClosureRun Q (repairedThreshold lam η) alphabet k) :=
      Function.iterate_succ_apply' _ k _
    rw [hstep]
    exact bfsInv_step hgeom hlam hfeas halpha_nodup halpha_all ih

private lemma explored_eq_min_of_run [Fintype α]
    (Q : ConfidenceOracle α) (lam η : ℝ) (alphabet : List α) (k : ℕ) :
    (epsClosureRun Q (repairedThreshold lam η) alphabet k).isDone ∨
      (epsClosureRun Q (repairedThreshold lam η) alphabet k).explored = k := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    have hstep : epsClosureRun Q (repairedThreshold lam η) alphabet (k + 1) =
        epsClosureStep Q (repairedThreshold lam η) alphabet
          (epsClosureRun Q (repairedThreshold lam η) alphabet k) :=
      Function.iterate_succ_apply' _ k _
    rw [hstep]
    rcases ih with hdone | heq
    · left
      rw [epsClosureStep_of_isDone _ _ _ hdone]
      exact hdone
    · set stk := epsClosureRun Q (repairedThreshold lam η) alphabet k
      by_cases hlt : stk.explored < stk.states.length
      · right
        rw [epsClosureStep_of_lt _ _ _ hlt]
        simp [heq]
      · left
        have hdone : stk.isDone := not_lt.mp hlt
        rw [epsClosureStep_of_isDone _ _ _ hdone]
        exact hdone

end BFSInvariant

section RepairedPropositionOne

variable {α σ : Type*} [Fintype α] [Nonempty α] [Fintype σ]

/-- **Termination and state bound for the repaired `ε`-closure algorithm**:
given any feasible DFA `A*` over `σ` with `d_Q(L_Q, A*) ≤ η`, the repaired `ε`-closure algorithm
terminates in at most `|σ|` BFS steps with `|S| ≤ |σ|`, is transition-closed, and is adaptively
`ε`-closed. -/
theorem epsClosure_terminates_le_card
    {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ} {alphabet : List α}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ η)
    (halpha_nodup : alphabet.Nodup) (halpha_all : ∀ a : α, a ∈ alphabet) :
    (epsClosureRun Q (repairedThreshold lam η) alphabet (Fintype.card σ)).isDone ∧
      (epsClosureFinalState Q (repairedThreshold lam η) alphabet).states.length ≤ Fintype.card σ ∧
      (epsClosureFinalState Q (repairedThreshold lam η) alphabet).IsTransitionClosed ∧
      IsAdaptiveEpsClosed Q (repairedThreshold lam η)
        {w : List α | w ∈ (epsClosureFinalState Q (repairedThreshold lam η) alphabet).states} := by
  classical
  set stn := epsClosureRun Q (repairedThreshold lam η) alphabet (Fintype.card σ)
  have hinv_n : BFSInv Q lam η Astar stn [] :=
    bfsInv_run hgeom hlam hfeas halpha_nodup halpha_all (Fintype.card σ)
  have hlen_le : stn.states.length ≤ Fintype.card σ := by
    calc
      stn.states.length = (stn.states.map Astar.eval).length := (List.length_map _).symm
      _ = (stn.states.map Astar.eval).toFinset.card :=
          (List.toFinset_card_of_nodup hinv_n.eval_nodup).symm
      _ ≤ Fintype.card σ := Finset.card_le_univ _
  have hdone : stn.isDone := by
    rcases explored_eq_min_of_run Q lam η alphabet (Fintype.card σ) with h1 | h2
    · exact h1
    · change stn.states.length ≤ stn.explored
      rw [h2]
      exact hlen_le
  have hfinal := epsClosureFinalState_eq_of_isDone Q (repairedThreshold lam η) alphabet hdone
  rw [hfinal]
  have hclosed : stn.IsTransitionClosed := by
    refine ⟨bfsInv_nil_mem hinv_n, fun u hu a ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    have hj_exp : j < stn.explored := lt_of_lt_of_le hj hdone
    exact (hinv_n.explored_trans j hj_exp hj a).1
  have hadapt : IsAdaptiveEpsClosed Q (repairedThreshold lam η) {w : List α | w ∈ stn.states} := by
    intro u hu a
    rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    have hj_exp : j < stn.explored := lt_of_lt_of_le hj hdone
    have ht := hinv_n.explored_trans j hj_exp hj a
    by_cases hmem : stn.states[j] ++ [a] ∈ stn.states
    · refine ⟨_, hmem, ?_⟩
      rw [langDist_self]
      have hη_nn : 0 ≤ η := (langDist_nonneg Q _ _).trans hfeas
      exact repairedThreshold_nonneg (by linarith) hη_nn _
    · exact ⟨_, ht.1, (ht.2 hmem).2⟩
  exact ⟨hdone, hlen_le, hclosed, hadapt⟩

/-- Apply the first `k` edge rewrites from `edges` to the transition function of `Astar`. -/
private noncomputable def hybridDFA (Astar Aext : DFA α σ) (edges : List (σ × α))
    (k : ℕ) : DFA α σ where
  step q a :=
    by classical
    exact if (q, a) ∈ edges.take k then Aext.step q a else Astar.step q a
  start := Astar.start
  accept := Astar.accept

/-- Linear recurrence induction: if `D 0 = 0` and `D (j + 1) ≤ C * D j + 2 * (C - 1) * η` with
`1 ≤ C`, then `D j ≤ 2 * (C ^ j - 1) * η`. -/
private lemma recurrence_bound {D : ℕ → ℝ} {C η : ℝ} {k : ℕ} (hC : 1 ≤ C) (hD0 : D 0 = 0)
    (hstep : ∀ j < k, D (j + 1) ≤ C * D j + 2 * (C - 1) * η) :
    ∀ j ≤ k, D j ≤ 2 * (C ^ j - 1) * η := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [hD0]
  | succ j ih =>
    intro hjk
    have hj : j < k := Nat.lt_of_succ_le hjk
    have h1 := hstep j hj
    have h2 := ih (le_of_lt hj)
    have hC0 : 0 ≤ C := by linarith
    have h3 : C * D j ≤ C * (2 * (C ^ j - 1) * η) := mul_le_mul_of_nonneg_left h2 hC0
    calc
      D (j + 1)
        ≤ C * D j + 2 * (C - 1) * η := h1
      _ ≤ C * (2 * (C ^ j - 1) * η) + 2 * (C - 1) * η := by linarith
      _ = 2 * (C ^ (j + 1) - 1) * η := by rw [pow_succ']; ring

/-- **Repaired Proposition 1 (explicit bound, `main.tex:458-470, 956-1040`)**:
for any geometric oracle `Q` with parameter `λ > 1`, any `η ≥ 0`, any complete duplicate-free
alphabet listing `alphabet`, and any feasible `n`-state DFA `A*` (`n = Fintype.card σ`) satisfying
`d_Q(L_Q, A*) ≤ η`, the repaired `ε`-closure algorithm (with `ε(u) = 2 (λ |α|)^{|u|+1} η` and
optimal per-state acceptance labeling) terminates and learns a DFA `Â` with `|Â| ≤ n` and
`d_Q(L_Q, Â) ≤ (2 (1 + 2 (λ - 1)⁻¹ (λ |α|)^n)^{|α| n} - 1) η`. -/
theorem proposition_one_explicit
    {Q : ConfidenceOracle α} {lam η : ℝ} {Astar : DFA α σ} {alphabet : List α}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ η)
    (halpha_nodup : alphabet.Nodup) (halpha_all : ∀ a : α, a ∈ alphabet) :
    ∃ (hClosed : (epsClosureFinalState Q (repairedThreshold lam η) alphabet).IsTransitionClosed),
      (epsClosureFinalState Q (repairedThreshold lam η) alphabet).states.length ≤ Fintype.card σ ∧
      langDist Q (oracleLanguage Q)
        ((epsClosureFinalState Q (repairedThreshold lam η) alphabet).toDFA Q hClosed).accepts ≤
        (2 * (1 + 2 * (lam - 1)⁻¹ * (lam * (Fintype.card α : ℝ)) ^ Fintype.card σ) ^
            (Fintype.card α * Fintype.card σ) - 1) * η := by
  classical
  have hQ : Q.IsSummable := hgeom.isSummable hlam
  have hη_nn : 0 ≤ η := (langDist_nonneg Q _ _).trans hfeas
  have hterm_all := epsClosure_terminates_le_card hgeom hlam hfeas halpha_nodup halpha_all
  have hdone := hterm_all.1
  have hlen_le := hterm_all.2.1
  have hClosed := hterm_all.2.2.1
  have hfinal := epsClosureFinalState_eq_of_isDone Q (repairedThreshold lam η) alphabet hdone
  set st := epsClosureFinalState Q (repairedThreshold lam η) alphabet
  have hinv : BFSInv Q lam η Astar st [] := by
    rw [show st = epsClosureRun Q (repairedThreshold lam η) alphabet (Fintype.card σ) from hfinal]
    exact bfsInv_run hgeom hlam hfeas halpha_nodup halpha_all (Fintype.card σ)
  have hst_done : st.isDone := by
    rw [show st = epsClosureRun Q (repairedThreshold lam η) alphabet (Fintype.card σ) from hfinal]
    exact hdone
  have hnodup : st.states.Nodup := bfsInv_nodup hinv
  -- Step 1: Define the extended DFA `Aext` on `σ` agreeing with `st` on `Astar.eval '' st.states`.
  have hinj_eval : ∀ u₁ ∈ st.states, ∀ u₂ ∈ st.states,
      Astar.eval u₁ = Astar.eval u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases List.mem_iff_getElem.mp hu₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp hu₂ with ⟨i₂, hi₂, rfl⟩
    have hmap : (st.states.map Astar.eval)[i₁]'(by simpa using hi₁) =
        (st.states.map Astar.eval)[i₂]'(by simpa using hi₂) := by
      simpa using heq
    have hi : i₁ = i₂ := (List.Nodup.getElem_inj_iff hinv.eval_nodup).mp hmap
    subst hi
    rfl
  let Aext : DFA α σ :=
    { step := fun q a ↦
        if h : ∃ u ∈ st.states, Astar.eval u = q then
          Astar.eval (st.trans (Classical.choose h) a)
        else
          Astar.step q a
      start := Astar.start
      accept := Astar.accept }
  have hAext_step_of_mem : ∀ u ∈ st.states, ∀ a : α,
      Aext.step (Astar.eval u) a = Astar.eval (st.trans u a) := by
    intro u hu a
    have hex : ∃ u' ∈ st.states, Astar.eval u' = Astar.eval u := ⟨u, hu, rfl⟩
    dsimp only [Aext]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    rw [hinj_eval (Classical.choose hex) hch.1 u hu hch.2]
  -- Step 2: `Aext` accepts the exact same language as `st.toDFAWithAccept` with `Astar`'s accepts.
  let Fstar : Set {w : List α // w ∈ st.states} := {s | Astar.eval s.1 ∈ Astar.accept}
  have hAext_accepts : Aext.accepts = (st.toDFAWithAccept hClosed Fstar).accepts := by
    have heval : ∀ x : List α,
        Aext.eval x = Astar.eval ((st.toDFAWithAccept hClosed Fstar).eval x).1 := by
      intro x
      induction x using List.reverseRecOn with
      | nil => simp [DFA.eval_nil, Aext]
      | append_singleton xs a ih =>
        rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih]
        exact hAext_step_of_mem _ ((st.toDFAWithAccept hClosed Fstar).eval xs).2 a
    ext x
    simp [DFA.mem_accepts, Aext, Fstar, heval]
  -- Step 3: Enumerate modified edges `edges : List (σ × α)` where `Aext.step ≠ Astar.step`.
  let allEdges : List (σ × α) := (Finset.univ : Finset (σ × α)).toList
  let edges : List (σ × α) :=
    allEdges.filter fun p ↦ decide (Aext.step p.1 p.2 ≠ Astar.step p.1 p.2)
  have hedges_nodup : edges.Nodup := (Finset.nodup_toList _).filter _
  have hedges_len : edges.length ≤ Fintype.card α * Fintype.card σ := by
    calc
      edges.length ≤ allEdges.length := List.length_filter_le _ _
      _ = Fintype.card (σ × α) := Finset.length_toList _
      _ = Fintype.card α * Fintype.card σ := by rw [Fintype.card_prod, mul_comm]
  have hmem_edges : ∀ q a, (q, a) ∈ edges ↔ Aext.step q a ≠ Astar.step q a := by
    intro q a
    simp [edges, allEdges]
  -- Step 4: Every tree edge `(Astar.eval u, a)` with `u ++ [a] ∈ st.states` is unchanged.
  have htree_unchanged : ∀ u ∈ st.states, ∀ a : α, u ++ [a] ∈ st.states →
      Aext.step (Astar.eval u) a = Astar.step (Astar.eval u) a := by
    intro u hu a hua
    rw [hAext_step_of_mem u hu a, hinv.tree_edges u a hua, DFA.eval_append_singleton]
  -- Step 5: In-tree preservation on `st.states`.
  have htree_eval : ∀ (j : ℕ) (w : List α), w ∈ st.states →
      (hybridDFA Astar Aext edges j).eval w = Astar.eval w := by
    intro j w hw
    induction w using List.reverseRecOn with
    | nil => simp [DFA.eval_nil, hybridDFA]
    | append_singleton u a ih =>
      have hu : u ∈ st.states := hinv.prefix_closed u a hw
      have hih := ih hu
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hih]
      dsimp only [hybridDFA]
      split_ifs with hmem
      · exact htree_unchanged u hu a hw
      · rfl
  -- Step 6: Bound each single-edge step `j → j + 1` via Lemmas 1 and 2.
  set n := Fintype.card σ
  set C : ℝ := 1 + 2 * (lam - 1)⁻¹ * (lam * (Fintype.card α : ℝ)) ^ n
  have hC_ge : 1 ≤ C := by
    have hsub : 0 < lam - 1 := by linarith
    have hcard : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
    have hterm : 0 ≤ 2 * (lam - 1)⁻¹ * (lam * (Fintype.card α : ℝ)) ^ n := by positivity
    linarith
  let D : ℕ → ℝ := fun j ↦ langDist Q Astar.accepts (hybridDFA Astar Aext edges j).accepts
  have hD0 : D 0 = 0 := by
    have h0 : hybridDFA Astar Aext edges 0 = Astar := by
      cases Astar
      simp [hybridDFA]
    simp [D, h0]
  have hD_step : ∀ j < edges.length, D (j + 1) ≤ C * D j + 2 * (C - 1) * η := by
    intro j hj
    set t := edges[j].1
    set a := edges[j].2
    have hne_step : Aext.step t a ≠ Astar.step t a := (hmem_edges t a).mp (List.getElem_mem hj)
    have hex_u : ∃ u ∈ st.states, Astar.eval u = t := by
      by_contra hno
      have heq : Aext.step t a = Astar.step t a := by dsimp [Aext]; simp [hno]
      exact hne_step heq
    rcases hex_u with ⟨u, hu_mem, hu_eval⟩
    have hua_not : u ++ [a] ∉ st.states := by
      intro hmem
      exact hne_step (hu_eval ▸ htree_unchanged u hu_mem a hmem)
    rcases List.mem_iff_getElem.mp hu_mem with ⟨iu, hiu, hiu_eq⟩
    have hiu_exp : iu < st.explored := lt_of_lt_of_le hiu hst_done
    have htr := hinv.explored_trans iu hiu_exp hiu a
    rw [hiu_eq] at htr
    set v := st.trans u a
    have hv_mem : v ∈ st.states := htr.1
    have hv_len : v.length ≤ u.length + 1 := (htr.2 hua_not).1
    have hdist_LQ : langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a]))
        ((oracleLanguage Q).leftQuotient v) ≤ repairedThreshold lam η u := (htr.2 hua_not).2
    have hu_len_lt : u.length < st.states.length :=
      length_lt_of_prefixClosed_nodup hinv.prefix_closed hnodup u hu_mem
    have hua_len_le : (u ++ [a]).length ≤ n := by simp; omega
    have hv_len_le : v.length ≤ n := by omega
    have hnot_take : (t, a) ∉ edges.take j := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
      have hi_lt : i < j := by rw [List.length_take] at hi; omega
      have hget : edges[i]'(lt_trans hi_lt hj) = edges[j] := by
        simpa [List.getElem_take] using heq
      have hidx := (List.Nodup.getElem_inj_iff hedges_nodup).mp hget
      omega
    have hdiff : DiffersOnSingleTransition (hybridDFA Astar Aext edges j)
        (hybridDFA Astar Aext edges (j + 1)) t (Astar.step t a) (Aext.step t a) a := by
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · simp [hybridDFA, hnot_take]
      · have hmem_succ : (t, a) ∈ edges.take (j + 1) := by
          rw [List.take_succ_eq_append_getElem hj]
          exact List.mem_append_right _ (by simp [t, a])
        simp [hybridDFA, hmem_succ]
      · intro q c hqc
        have hne_pair : (q, c) ≠ (t, a) := by
          intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact hqc.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
        have hiff : (q, c) ∈ edges.take (j + 1) ↔ (q, c) ∈ edges.take j := by
          rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton]
          exact ⟨fun h ↦ h.resolve_right hne_pair, Or.inl⟩
        dsimp only [hybridDFA]
        by_cases hmem : (q, c) ∈ edges.take j
        · simp [hmem, hiff.mpr hmem]
        · simp [hmem, mt hiff.mp hmem]
    have heval_u : (hybridDFA Astar Aext edges j).eval u = t :=
      (htree_eval j u hu_mem).trans hu_eval
    have heval_ua : (hybridDFA Astar Aext edges j).eval (u ++ [a]) = Astar.step t a := by
      rw [DFA.eval_append_singleton, heval_u]
      simp [hybridDFA, hnot_take]
    have heval_v : (hybridDFA Astar Aext edges j).eval v = Aext.step t a := by
      rw [htree_eval j v hv_mem, ← hu_eval, hAext_step_of_mem u hu_mem a]
    have hstep_lem2 := lemma_two_repaired_unit hgeom hlam hdiff heval_ua heval_v heval_u
    have hstep_lem1a := lemma_one_of_le hgeom hlam Astar.accepts
      (hybridDFA Astar Aext edges j).accepts hua_len_le hv_len_le
    have hstep_lem1b := lemma_one_of_le hgeom hlam (oracleLanguage Q) Astar.accepts
      hua_len_le hv_len_le
    have hthr_le : repairedThreshold lam η u ≤
        2 * (lam * (Fintype.card α : ℝ)) ^ n * η :=
      repairedThreshold_le_of_len_le (le_of_lt hlam) hη_nn (by simp at hua_len_le; omega)
    have hAstar_uv : langDist Q (Astar.accepts.leftQuotient (u ++ [a]))
        (Astar.accepts.leftQuotient v) ≤ 4 * (lam * (Fintype.card α : ℝ)) ^ n * η := by
      have hpow_nn : 0 ≤ 2 * (lam * (Fintype.card α : ℝ)) ^ n := by positivity
      have h1 : 2 * (lam * (Fintype.card α : ℝ)) ^ n *
          langDist Q (oracleLanguage Q) Astar.accepts ≤
          2 * (lam * (Fintype.card α : ℝ)) ^ n * η :=
        mul_le_mul_of_nonneg_left hfeas hpow_nn
      linarith
    have hsub_nn : 0 ≤ (lam - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have hstep_dist : langDist Q (hybridDFA Astar Aext edges j).accepts
        (hybridDFA Astar Aext edges (j + 1)).accepts ≤
        (lam - 1)⁻¹ * (2 * (lam * (Fintype.card α : ℝ)) ^ n * D j +
          4 * (lam * (Fintype.card α : ℝ)) ^ n * η) :=
      hstep_lem2.trans (mul_le_mul_of_nonneg_left (by linarith) hsub_nn)
    have htri := langDist_triangle hQ Astar.accepts (hybridDFA Astar Aext edges j).accepts
      (hybridDFA Astar Aext edges (j + 1)).accepts
    have halg : D j + (lam - 1)⁻¹ * (2 * (lam * (Fintype.card α : ℝ)) ^ n * D j +
        4 * (lam * (Fintype.card α : ℝ)) ^ n * η) = C * D j + 2 * (C - 1) * η := by
      dsimp only [C]
      ring
    linarith
  -- Step 7: Unravel recurrence to `j = edges.length ≤ |α| * n` and transfer to `st.toDFA`.
  have hD_end : D edges.length ≤ 2 * (C ^ edges.length - 1) * η :=
    recurrence_bound hC_ge hD0 hD_step edges.length le_rfl
  have hhyb_end : hybridDFA Astar Aext edges edges.length = Aext := by
    have hall_take : edges.take edges.length = edges := List.take_length
    have hstep_eq : (hybridDFA Astar Aext edges edges.length).step = Aext.step := by
      funext q a
      dsimp only [hybridDFA]
      rw [hall_take]
      by_cases hmem : (q, a) ∈ edges
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        exact (Classical.not_not.mp ((not_iff_not.mpr (hmem_edges q a)).mp hmem)).symm
    exact (DFA.mk.injEq _ _ _ _ _ _).mpr ⟨hstep_eq, rfl, rfl⟩
  have hD_Aext : langDist Q Astar.accepts Aext.accepts ≤
      2 * (C ^ (Fintype.card α * Fintype.card σ) - 1) * η := by
    have hpow_le : C ^ edges.length ≤ C ^ (Fintype.card α * Fintype.card σ) :=
      pow_le_pow_right₀ hC_ge hedges_len
    have h1 : langDist Q Astar.accepts Aext.accepts = D edges.length := by
      simp [D, hhyb_end]
    rw [h1]
    nlinarith
  have htri_final := langDist_triangle hQ (oracleLanguage Q) Astar.accepts Aext.accepts
  have hopt_le := langDist_toDFA_le_toDFAWithAccept hQ st hClosed Fstar
  rw [← hAext_accepts] at hopt_le
  refine ⟨hClosed, hlen_le, ?_⟩
  linarith

end RepairedPropositionOne

section AsymptoticPropositionOne

/-- **Repaired Proposition 1 (asymptotic `O_λ(|α| |A*|^2)` form, `main.tex:458-470`)**:
for any fixed geometric decay parameter `λ > 1`, there exists an explicit integer exponent `K`
(depending solely on `λ`) such that for every finite nonempty alphabet `α`, every complete
duplicate-free listing `alphabet`, every geometric oracle `Q` with parameter `λ`, every `η ≥ 0`,
and every feasible DFA `A*` over a finite state space `σ` with `d_Q(L_Q, A*) ≤ η`, the repaired
`ε`-closure algorithm learns a DFA `Â` with `|Â| ≤ |σ|` and
`d_Q(L_Q, Â) ≤ (λ |α|)^{K |α| |σ|^2} η`. -/
theorem proposition_one_asymptotic {lam : ℝ} (hlam : 1 < lam) :
    ∃ K : ℕ, ∀ {α σ : Type*} [Fintype α] [Nonempty α] [Fintype σ]
      {Q : ConfidenceOracle α} {η : ℝ} {Astar : DFA α σ} {alphabet : List α},
      IsGeometricOracle Q lam →
      langDist Q (oracleLanguage Q) Astar.accepts ≤ η →
      alphabet.Nodup →
      (∀ a : α, a ∈ alphabet) →
      ∃ (hClosed : (epsClosureFinalState Q (repairedThreshold lam η) alphabet).IsTransitionClosed),
        (epsClosureFinalState Q (repairedThreshold lam η) alphabet).states.length ≤ Fintype.card σ ∧
        langDist Q (oracleLanguage Q)
          ((epsClosureFinalState Q (repairedThreshold lam η) alphabet).toDFA Q hClosed).accepts ≤
          (lam * (Fintype.card α : ℝ)) ^ (K * Fintype.card α * (Fintype.card σ) ^ 2) * η := by
  have hex_m : ∃ m : ℕ, 2 * (1 + 2 * (lam - 1)⁻¹) ≤ lam ^ m := by
    have htend := tendsto_pow_atTop_atTop_of_one_lt hlam
    rcases (Filter.tendsto_atTop.mp htend (2 * (1 + 2 * (lam - 1)⁻¹))).exists with ⟨m, hm⟩
    exact ⟨m, hm⟩
  rcases hex_m with ⟨m, hm⟩
  refine ⟨m + 1, ?_⟩
  intro α σ _ _ _ Q η Astar alphabet hgeom hfeas hnodup hall
  rcases proposition_one_explicit hgeom hlam hfeas hnodup hall with ⟨hClosed, hlen, hbound⟩
  refine ⟨hClosed, hlen, ?_⟩
  have hη_nn : 0 ≤ η := (langDist_nonneg Q _ _).trans hfeas
  have hcard_a : 1 ≤ Fintype.card α := Fintype.card_pos (α := α)
  have : Nonempty σ := ⟨Astar.start⟩
  have hcard_s : 1 ≤ Fintype.card σ := Fintype.card_pos (α := σ)
  set n := Fintype.card σ
  set a := Fintype.card α
  set B : ℝ := lam * (a : ℝ)
  have hcard_a_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hcard_a
  have hB_ge_lam : lam ≤ B := by dsimp only [B]; nlinarith
  have hB_ge_one : 1 ≤ B := by linarith
  have hBn_ge_one : 1 ≤ B ^ n := one_le_pow₀ hB_ge_one
  have hsub_pos : 0 < lam - 1 := by linarith
  have hC_le : 1 + 2 * (lam - 1)⁻¹ * B ^ n ≤ (1 + 2 * (lam - 1)⁻¹) * B ^ n := by
    nlinarith
  have hC_nn : 0 ≤ 1 + 2 * (lam - 1)⁻¹ * B ^ n := by positivity
  have h1_nn : 0 ≤ 1 + 2 * (lam - 1)⁻¹ := by positivity
  have h2_le : (2 : ℝ) ≤ 2 ^ (a * n) := by
    have han : 1 ≤ a * n := Nat.mul_pos hcard_a hcard_s
    calc
      (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (a * n) := pow_le_pow_right₀ (by norm_num) han
  have hBm : 2 * (1 + 2 * (lam - 1)⁻¹) ≤ B ^ m :=
    hm.trans (pow_le_pow_left₀ (by linarith) hB_ge_lam m)
  have hfactor :
      2 * (1 + 2 * (lam - 1)⁻¹ * B ^ n) ^ (a * n) - 1 ≤ B ^ ((m + 1) * a * n ^ 2) := by
    calc
      2 * (1 + 2 * (lam - 1)⁻¹ * B ^ n) ^ (a * n) - 1
        ≤ 2 * (1 + 2 * (lam - 1)⁻¹ * B ^ n) ^ (a * n) := by linarith
      _ ≤ 2 ^ (a * n) * ((1 + 2 * (lam - 1)⁻¹) * B ^ n) ^ (a * n) := by
          gcongr
      _ = (2 * (1 + 2 * (lam - 1)⁻¹)) ^ (a * n) * (B ^ n) ^ (a * n) := by
          rw [mul_pow, ← mul_assoc, ← mul_pow]
      _ ≤ (B ^ m) ^ (a * n) * (B ^ n) ^ (a * n) := by
          gcongr
      _ = B ^ (m * (a * n) + n * (a * n)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ B ^ ((m + 1) * a * n ^ 2) := by
          refine pow_le_pow_right₀ hB_ge_one ?_
          have hn_le : n ≤ n ^ 2 := by nlinarith
          have h1 : m * (a * n) ≤ m * (a * n ^ 2) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_left a hn_le)
          have h2 : n * (a * n) = a * n ^ 2 := by ring
          have h3 : (m + 1) * a * n ^ 2 = m * (a * n ^ 2) + a * n ^ 2 := by ring
          omega
  exact hbound.trans (mul_le_mul_of_nonneg_right hfactor hη_nn)

/-- Instantiation of repaired Proposition 1 directly on the minimal-state feasible DFA `A*`
solving Problem (1) (`eq:prob`) for any geometric oracle `Q` (`λ > 1`) and `η > 0`. -/
theorem proposition_one_optimal {α : Type*} [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam η : ℝ} {alphabet : List α}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam) (hη : 0 < η)
    (halpha_nodup : alphabet.Nodup) (halpha_all : ∀ a : α, a ∈ alphabet) :
    ∃ (n : ℕ) (Astar : DFA α (Fin n)),
      IsOptimalFeasibleDFA Q η n Astar ∧
      ∃ (hClosed : (epsClosureFinalState Q (repairedThreshold lam η) alphabet).IsTransitionClosed),
        (epsClosureFinalState Q (repairedThreshold lam η) alphabet).states.length ≤ n ∧
        langDist Q (oracleLanguage Q)
          ((epsClosureFinalState Q (repairedThreshold lam η) alphabet).toDFA Q hClosed).accepts ≤
          (2 * (1 + 2 * (lam - 1)⁻¹ * (lam * (Fintype.card α : ℝ)) ^ n) ^
              (Fintype.card α * n) - 1) * η := by
  rcases exists_optimal_feasible_dfa (hgeom.isSummable hlam) hη with ⟨n, Astar, hopt⟩
  rcases proposition_one_explicit hgeom hlam hopt.1 halpha_nodup halpha_all with
    ⟨hClosed, hlen, hbound⟩
  refine ⟨n, Astar, hopt, hClosed, ?_, ?_⟩
  · simpa using hlen
  · simpa using hbound

end AsymptoticPropositionOne

end Papers.arxiv_2311_10963
