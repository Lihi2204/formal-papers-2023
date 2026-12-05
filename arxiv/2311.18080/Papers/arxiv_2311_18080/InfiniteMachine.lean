module

/-
Source paper attribution (CC BY 4.0):
  Title: Variations on Keeler's Theorem
  Authors: Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Copyright (c) 2023 Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Source: https://arxiv.org/abs/2311.18080
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
    provided without warranties.
  Modifications: Adapted and formalized in Lean 4 for Formal Papers;
    no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2311_18080.InfiniteMachineShifts
public import Papers.arxiv_2311_18080.LargerMachinesOdd
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Data.List.Rotate

/-!
# Section 5.2: Finitary Permutations on an Infinite Machine

This module formalizes Section 5.2 (`\label{finitary permutations}`, `keeler.tex` lines 1295–1419)
and Theorem 1.4 (`keeler.tex` line 478) of *Variations on Keeler's Theorem* (`arXiv:2311.18080`).

## Main declarations

* `complNatEmbedding`: extracts an infinite sequence avoiding any finite subset of an infinite type.
* `cycle_eq_retentive_comp_forgetful`: Lemma 5.10 (`keeler.tex` lines 1297–1304, repaired with sink
  $a_1$ and cycle length $\ge 2$).
* `cycleStarWithTail`, `cycle_inv_with_outsider`: Lemma 5.11 and $\sigma^*$
  (`keeler.tex` lines 1339–1349).
* `example_infinite_swap_inv`: Example (`keeler.tex` lines 1306–1337).
* `finitary_exists_disjoint_cycles`: disjoint cycle decomposition for `Equiv.Perm.finitary X`.
* `finitary_and_inv_comp_unique_domains`: Proposition 5.2 and Proposition 5.12 (`keeler.tex` lines
  1191–1193 and 1351–1357).
* `finitary_inv_two_step`: Theorem 1.4, Theorem 5.3, and Theorem 5.13 (`keeler.tex` lines 478–481,
  1195–1197, and 1409–1418, repaired for nontrivial finitary permutations $\sigma \neq 1$).
* `example_two_and_three_cycle_two_step`: Example (`keeler.tex` lines 1361–1395).
* `witness_finitary_inv_two_step`: concrete non-vacuity witness on `ℕ`.
-/

public section

open scoped List

namespace Papers.arxiv_2311_18080

section FinitaryPermutations

/-- Extracts an injective sequence `ℕ ↪ X` avoiding any finite set `F : Finset X` inside an
infinite type `X`. -/
@[expose]
noncomputable def complNatEmbedding {X : Type*} [Infinite X] (F : Finset X) : ℕ ↪ X :=
  (Set.Infinite.natEmbedding (F : Set X)ᶜ F.finite_toSet.infinite_compl).trans
    (Function.Embedding.subtype _)

@[simp]
theorem complNatEmbedding_notMem {X : Type*} [Infinite X] (F : Finset X) (k : ℕ) :
    complNatEmbedding F k ∉ F := by
  have h := (Set.Infinite.natEmbedding (F : Set X)ᶜ F.finite_toSet.infinite_compl k).2
  exact Finset.mem_coe.not.mp h

private theorem getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h
  rfl

/-- Lemma 5.10 (`keeler.tex` lines 1297–1304, repaired with sink $a_1$ and cycle length $\ge 2$):
for any countably infinite type `X` and duplicate-free cycle list `l : List X` of length $\ge 2$,
there exist a forgetful swap `s₁` and a retentive swap `s₂` on `X` with `Set.range s₁ ≠
Set.range s₂` and `ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁))` such that
`retentiveSwap s₂ ∘ forgetfulSwap s₁ = ⇑l.formPerm`. -/
theorem cycle_eq_retentive_comp_forgetful {X : Type*} [Countable X] [Infinite X] [DecidableEq X]
    {l : List X} (hl_nodup : l.Nodup) (hlen : 2 ≤ l.length) :
    ∃ s₁ s₂ : ℕ ↪ X,
      Set.range s₁ ≠ Set.range s₂ ∧
        ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
        retentiveSwap s₂ ∘ forgetfulSwap s₁ = ⇑l.formPerm := by
  have _ := ‹Countable X›
  rcases l with _ | ⟨a₀, _ | ⟨a₁, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · set cyc := a₀ :: a₁ :: rest
    let tail := complNatEmbedding cyc.toFinset
    have hdisj₁ : ∀ k, tail k ∉ cyc := fun k hk =>
      complNatEmbedding_notMem cyc.toFinset k (List.mem_toFinset.mpr hk)
    have hnd₂ : ([a₀] : List X).Nodup := List.nodup_singleton a₀
    have hdisj₂ : ∀ k, tail k ∉ ([a₀] : List X) := fun k hk =>
      hdisj₁ k (by simp [cyc, List.mem_singleton.mp hk])
    let s₁ := prependSeats cyc tail hl_nodup hdisj₁
    let s₂ := prependSeats [a₀] tail hnd₂ hdisj₂
    have ha₀_not_tail : a₀ ∉ a₁ :: rest := (List.nodup_cons.mp hl_nodup).1
    have hs₁_0 : s₁ 0 = a₀ := prependSeats_lt _ _ _ _ (by simp [cyc])
    have hs₂_0 : s₂ 0 = a₀ := prependSeats_lt _ _ _ _ (by simp)
    refine ⟨s₁, s₂, ?_, ?_, ?_⟩
    · intro hdom_eq
      have ha₁_in_s₁ : a₁ ∈ Set.range s₁ := ⟨1, prependSeats_lt _ _ _ _ (by simp [cyc])⟩
      have ha₁_in_s₂ : a₁ ∈ Set.range s₂ := hdom_eq ▸ ha₁_in_s₁
      rw [mem_range_prependSeats_iff] at ha₁_in_s₂
      rcases ha₁_in_s₂ with h1 | ⟨k, hk⟩
      · have heq : a₁ = a₀ := List.mem_singleton.mp h1
        exact ha₀_not_tail (heq ▸ List.mem_cons_self ..)
      · exact hdisj₁ k (hk.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [validRetentiveAt_iff, hs₂_0, ← hs₁_0]
      exact sink_notMem_range_forgetfulSwap s₁
    · funext x
      simp only [Function.comp_apply]
      by_cases hx_cyc : x ∈ cyc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_cyc
        have hs₁_i : s₁ i = cyc[i] := prependSeats_lt cyc tail hl_nodup hdisj₁ hi
        have hf₁ : forgetfulSwap s₁ cyc[i] = s₁ (i + 1) := by
          rw [← hs₁_i, forgetfulSwap_seats]
        rw [hf₁]
        by_cases hlast : i + 1 < cyc.length
        · rw [prependSeats_lt cyc tail hl_nodup hdisj₁ hlast]
          have hnot_s₂ : cyc[i + 1] ∉ Set.range s₂ := by
            rw [mem_range_prependSeats_iff]
            simp only [List.mem_singleton, Set.mem_range, not_or, not_exists]
            refine ⟨?_, fun k hk => hdisj₁ k (hk ▸ List.getElem_mem hlast)⟩
            intro heq
            have h0 : cyc[0] = a₀ := rfl
            rw [← h0] at heq
            have hij := (List.Nodup.getElem_inj_iff hl_nodup).mp heq
            omega
          rw [retentiveSwap_of_notMem s₂ hnot_s₂,
            List.formPerm_apply_lt_getElem cyc hl_nodup i hlast]
        · have hi_eq : i + 1 = cyc.length := by omega
          have hlen_sub : i = cyc.length - 1 := by omega
          have h_add0 : i + 1 = cyc.length + 0 := by omega
          rw [h_add0, prependSeats_add]
          have hs₂_1 : tail 0 = s₂ (0 + 1) := (prependSeats_add [a₀] tail hnd₂ hdisj₂ 0).symm
          rw [hs₂_1, retentiveSwap_seats_succ, hs₂_0]
          subst hlen_sub
          have hform := List.formPerm_apply_getElem cyc hl_nodup (cyc.length - 1) hi
          have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by rw [hi_eq, Nat.mod_self]
          simp only [hmod] at hform
          exact hform.symm
      · rw [List.formPerm_apply_of_notMem hx_cyc]
        by_cases hx_tail : x ∈ Set.range tail
        · obtain ⟨k, rfl⟩ := hx_tail
          have hf₁ : forgetfulSwap s₁ (tail k) = tail (k + 1) := by
            rw [← prependSeats_add cyc tail hl_nodup hdisj₁ k, forgetfulSwap_seats,
              show cyc.length + k + 1 = cyc.length + (k + 1) by omega,
              prependSeats_add]
          have hf₂ : retentiveSwap s₂ (tail (k + 1)) = tail k := by
            have hs₂_k1 : tail (k + 1) = s₂ ((1 + k) + 1) := by
              have h := (prependSeats_add [a₀] tail hnd₂ hdisj₂ (k + 1)).symm
              simpa [Nat.add_assoc] using h
            rw [hs₂_k1, retentiveSwap_seats_succ]
            exact prependSeats_add [a₀] tail hnd₂ hdisj₂ k
          rw [hf₁, hf₂]
        · have hx_s₁ : x ∉ Set.range s₁ := by
            rw [mem_range_prependSeats_iff]
            exact not_or.mpr ⟨hx_cyc, hx_tail⟩
          have hx_s₂ : x ∉ Set.range s₂ := by
            rw [mem_range_prependSeats_iff]
            refine not_or.mpr ⟨fun h => hx_cyc (by simp [cyc, List.mem_singleton.mp h]), hx_tail⟩
          rw [forgetfulSwap_of_notMem s₁ hx_s₁, retentiveSwap_of_notMem s₂ hx_s₂]

/-- Two-step outsider construction $\sigma^* = [f_2, f_1]$ inverting a cycle `l` on `Option X`
using a supplied disjoint tail `tail : ℕ ↪ X` (`keeler.tex` lines 1344–1349). -/
@[expose]
def cycleStarWithTail {X : Type*} (l : List X) (tail : ℕ ↪ X)
    (hl_nodup : l.Nodup) (hdisj : ∀ k, tail k ∉ l) :
    List (InfiniteMachineSwap (Option X)) :=
  match l with
  | a₀ :: rest =>
      let tail_opt : ℕ ↪ Option X := tail.trans ⟨some, Option.some_injective X⟩
      let pref₁ : List (Option X) := (some a₀ :: rest.reverse.map some) ++ [none]
      have hnd₁ : pref₁.Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, List.nodup_singleton _, ?_⟩
        · have hp : (a₀ :: rest.reverse) ~ (a₀ :: rest) :=
            List.Perm.cons a₀ (List.reverse_perm rest)
          exact (hp.nodup_iff.mpr hl_nodup).map (Option.some_injective X)
        · intro u hu v hv heq
          rw [List.mem_singleton] at hv
          subst hv
          subst heq
          simp at hu
      have hdisj₁ : ∀ k, tail_opt k ∉ pref₁ := by
        intro k hm
        simp only [pref₁, tail_opt, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
          List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse,
          Option.some.injEq, reduceCtorEq] at hm
        rcases hm with (h0 | ⟨x, hx, hxk⟩) | hf
        · exact hdisj k (h0 ▸ List.mem_cons_self ..)
        · exact hdisj k (hxk ▸ List.mem_cons_of_mem _ hx)
        · simp at hf
      let pref₂ : List (Option X) := [some a₀, none]
      have hnd₂ : pref₂.Nodup := by simp [pref₂]
      have hdisj₂ : ∀ k, tail_opt k ∉ pref₂ := by
        intro k hm
        simp only [pref₂, tail_opt, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
          List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq] at hm
        exact hdisj k (hm ▸ List.mem_cons_self ..)
      [ { isRetentive := true, seats := prependSeats pref₂ tail_opt hnd₂ hdisj₂ },
        { isRetentive := false, seats := prependSeats pref₁ tail_opt hnd₁ hdisj₁ } ]
  | [] => []

private theorem cycleStarWithTail_props {X : Type*} [DecidableEq X]
    {l : List X} {tail : ℕ ↪ X} (hl_nodup : l.Nodup) (hlen : 2 ≤ l.length)
    (hdisj : ∀ k, tail k ∉ l) :
    let sws := cycleStarWithTail l tail hl_nodup hdisj
    ∃ s₁ s₂ : ℕ ↪ Option X,
      sws = [{ isRetentive := true, seats := s₂ }, { isRetentive := false, seats := s₁ }] ∧
        none ∈ Set.range s₁ ∧
        none ∈ Set.range s₂ ∧
        Set.range s₁ ≠ Set.range s₂ ∧
        ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
        evalSwapList sws = Option.map ⇑l.formPerm⁻¹ ∧
        (∀ y : X, (some y ∈ Set.range s₁ ↔ y ∈ l ∨ y ∈ Set.range tail)) ∧
        (∃ a₀ ∈ l, ∀ y : X, (some y ∈ Set.range s₂ ↔ y = a₀ ∨ y ∈ Set.range tail)) := by
  rcases l with _ | ⟨a₀, rest⟩
  · simp at hlen
  · have hrest_ne : rest ≠ [] := by
      intro hr
      subst hr
      simp at hlen
    dsimp only [cycleStarWithTail]
    set tail_opt : ℕ ↪ Option X := tail.trans ⟨some, Option.some_injective X⟩
    set cyc_inv : List X := a₀ :: rest.reverse
    have hcyc_perm : cyc_inv ~ (a₀ :: rest) :=
      List.Perm.cons a₀ (List.reverse_perm rest)
    have hcyc_nd : cyc_inv.Nodup := hcyc_perm.nodup_iff.mpr hl_nodup
    have hcyc_rot : cyc_inv.formPerm = (a₀ :: rest).reverse.formPerm := by
      have hr : (a₀ :: rest).reverse = rest.reverse ++ [a₀] := by simp
      rw [hr]
      exact formPerm_append_comm (l₁ := [a₀]) (l₂ := rest.reverse) hcyc_nd
    set pref₁ : List (Option X) := (some a₀ :: rest.reverse.map some) ++ [none]
    set pref₂ : List (Option X) := [some a₀, none]
    set s₁ := prependSeats pref₁ tail_opt _ _
    set s₂ := prependSeats pref₂ tail_opt _ _
    have hs₁_0 : s₁ 0 = some a₀ := prependSeats_lt _ _ _ _ (by simp [pref₁])
    have hs₂_0 : s₂ 0 = some a₀ := prependSeats_lt _ _ _ _ (by simp [pref₂])
    have hs₂_1 : s₂ 1 = none := prependSeats_lt _ _ _ _ (by simp [pref₂])
    have hs₁_none : s₁ cyc_inv.length = none := by
      have hlt : cyc_inv.length < pref₁.length := by simp [pref₁, cyc_inv]
      rw [prependSeats_lt _ _ _ _ hlt]
      have hpeq : pref₁ = cyc_inv.map some ++ [none] := by simp [pref₁, cyc_inv]
      simp [hpeq]
    obtain ⟨b₁, hb₁_mem⟩ := List.exists_mem_of_ne_nil rest hrest_ne
    have ha₀_not_rest : a₀ ∉ rest := (List.nodup_cons.mp hl_nodup).1
    have hchar₁ : ∀ y : X, some y ∈ Set.range s₁ ↔ y ∈ a₀ :: rest ∨ y ∈ Set.range tail := by
      intro y
      rw [mem_range_prependSeats_iff]
      simp [pref₁, tail_opt]
    have hchar₂ : ∀ y : X, some y ∈ Set.range s₂ ↔ y = a₀ ∨ y ∈ Set.range tail := by
      intro y
      rw [mem_range_prependSeats_iff]
      simp [pref₂, tail_opt]
    refine ⟨s₁, s₂, rfl, ⟨cyc_inv.length, hs₁_none⟩, ⟨1, hs₂_1⟩, ?_, ?_, ?_, hchar₁,
      ⟨a₀, List.mem_cons_self .., hchar₂⟩⟩
    · intro hdom_eq
      have hb₁_s₁ : some b₁ ∈ Set.range s₁ :=
        (hchar₁ b₁).mpr (Or.inl (List.mem_cons_of_mem _ hb₁_mem))
      have hb₁_s₂ : some b₁ ∈ Set.range s₂ := hdom_eq ▸ hb₁_s₁
      rcases (hchar₂ b₁).mp hb₁_s₂ with rfl | ⟨k, hk⟩
      · exact ha₀_not_rest hb₁_mem
      · exact hdisj k (hk.symm ▸ List.mem_cons_of_mem _ hb₁_mem)
    · rw [validRetentiveAt_iff, hs₂_0, ← hs₁_0]
      exact sink_notMem_range_forgetfulSwap s₁
    · funext u
      simp only [evalSwapList_cons, evalSwapList_nil, Function.comp_id, Function.comp_apply,
        evalSwap_retentive, evalSwap_forgetful, ← formPerm_reverse_eq_inv, ← hcyc_rot]
      rcases u with _ | y
      · have hlen_p₁ : pref₁.length = cyc_inv.length + 1 := by simp [pref₁, cyc_inv]
        have hf₁ : forgetfulSwap s₁ none = tail_opt 0 := by
          rw [← hs₁_none, forgetfulSwap_seats, ← hlen_p₁,
            show pref₁.length = pref₁.length + 0 by omega, prependSeats_add]
        have hf₂ : retentiveSwap s₂ (tail_opt 0) = none := by
          have ht0 : tail_opt 0 = s₂ (1 + 1) := (prependSeats_add pref₂ tail_opt _ _ 0).symm
          rw [ht0, retentiveSwap_seats_succ, hs₂_1]
        rw [hf₁, hf₂]
        rfl
      · simp only [Option.map_some]
        by_cases hy_cyc : y ∈ cyc_inv
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy_cyc
          have hpeq : pref₁ = cyc_inv.map some ++ [none] := by simp [pref₁, cyc_inv]
          have hi_p₁ : i < pref₁.length := by
            rw [hpeq, List.length_append, List.length_map, List.length_singleton]
            omega
          have hs₁_i : s₁ i = some cyc_inv[i] := by
            rw [prependSeats_lt _ _ _ _ hi_p₁, getElem_congr_list hpeq hi_p₁,
              List.getElem_append_left (by simpa using hi)]
            simp
          have hf₁_i : forgetfulSwap s₁ (some cyc_inv[i]) = s₁ (i + 1) := by
            rw [← hs₁_i, forgetfulSwap_seats]
          rw [hf₁_i]
          by_cases hlast : i + 1 < cyc_inv.length
          · have hi1_p₁ : i + 1 < pref₁.length := by
              rw [hpeq, List.length_append, List.length_map, List.length_singleton]
              omega
            have hs₁_next : s₁ (i + 1) = some cyc_inv[i + 1] := by
              rw [prependSeats_lt _ _ _ _ hi1_p₁, getElem_congr_list hpeq hi1_p₁,
                List.getElem_append_left (by simpa using hlast)]
              simp
            rw [hs₁_next]
            have hnot_s₂ : some cyc_inv[i + 1] ∉ Set.range s₂ := by
              rw [hchar₂]
              refine not_or.mpr ⟨?_, fun ⟨k, hk⟩ =>
                hdisj k (hk.symm ▸ hcyc_perm.subset (List.getElem_mem hlast))⟩
              intro heq
              have h0 : cyc_inv[0] = a₀ := rfl
              rw [← h0] at heq
              have hij := (List.Nodup.getElem_inj_iff hcyc_nd).mp heq
              omega
            rw [retentiveSwap_of_notMem s₂ hnot_s₂,
              List.formPerm_apply_lt_getElem cyc_inv hcyc_nd i hlast]
          · have hi_eq : i + 1 = cyc_inv.length := by omega
            have hsub : i = cyc_inv.length - 1 := by omega
            have hf₂_end : retentiveSwap s₂ (s₁ (i + 1)) = some a₀ := by
              rw [hi_eq, hs₁_none, ← hs₂_1, retentiveSwap_seats_succ, hs₂_0]
            rw [hf₂_end]
            subst hsub
            have hform := List.formPerm_apply_getElem cyc_inv hcyc_nd (cyc_inv.length - 1) hi
            have hmod : (cyc_inv.length - 1 + 1) % cyc_inv.length = 0 := by
              rw [hi_eq, Nat.mod_self]
            simp only [hmod] at hform
            exact congrArg some hform.symm
        · rw [List.formPerm_apply_of_notMem hy_cyc]
          by_cases hy_tail : y ∈ Set.range tail
          · obtain ⟨k, rfl⟩ := hy_tail
            have hf₁_k : forgetfulSwap s₁ (some (tail k)) = tail_opt (k + 1) := by
              have hs₁_k : some (tail k) = s₁ (pref₁.length + k) :=
                (prependSeats_add pref₁ tail_opt _ _ k).symm
              rw [hs₁_k, forgetfulSwap_seats,
                show pref₁.length + k + 1 = pref₁.length + (k + 1) by omega,
                prependSeats_add]
            have hf₂_k : retentiveSwap s₂ (tail_opt (k + 1)) = some (tail k) := by
              have hs₂_k : tail_opt (k + 1) = s₂ (pref₂.length + (k + 1)) :=
                (prependSeats_add pref₂ tail_opt _ _ (k + 1)).symm
              have hidx : pref₂.length + (k + 1) = (2 + k) + 1 := by
                simp only [pref₂, List.length_cons, List.length_nil]
                omega
              rw [hidx] at hs₂_k
              rw [hs₂_k, retentiveSwap_seats_succ]
              have hs₂_k0 : s₂ (pref₂.length + k) = tail_opt k :=
                prependSeats_add pref₂ tail_opt _ _ k
              simpa [pref₂, tail_opt] using hs₂_k0
            rw [hf₁_k, hf₂_k]
          · have hy_l : y ∉ a₀ :: rest := fun hm => hy_cyc (hcyc_perm.symm.subset hm)
            have hy_s₁ : some y ∉ Set.range s₁ := by
              rw [hchar₁]
              exact not_or.mpr ⟨hy_l, hy_tail⟩
            have hy_s₂ : some y ∉ Set.range s₂ := by
              rw [hchar₂]
              exact not_or.mpr ⟨fun h => hy_l (h ▸ List.mem_cons_self ..), hy_tail⟩
            rw [forgetfulSwap_of_notMem s₁ hy_s₁, retentiveSwap_of_notMem s₂ hy_s₂]

/-- Lemma 5.11 (`keeler.tex` lines 1339–1349): for any countably infinite type `X` and
duplicate-free cycle `l : List X` of length $\ge 2$, using outsider `none : Option X`
($z \notin X$), there exist a forgetful swap `s₁` and a retentive swap `s₂` on `Option X` such that
`none ∈ Set.range s₁`, `none ∈ Set.range s₂`, `Set.range s₁ ≠ Set.range s₂`,
`ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁))`, and
`retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑l.formPerm⁻¹`. -/
theorem cycle_inv_with_outsider {X : Type*} [Countable X] [Infinite X] [DecidableEq X]
    {l : List X} (hl_nodup : l.Nodup) (hlen : 2 ≤ l.length) :
    ∃ s₁ s₂ : ℕ ↪ Option X,
      none ∈ Set.range s₁ ∧
        none ∈ Set.range s₂ ∧
        Set.range s₁ ≠ Set.range s₂ ∧
        ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
        retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑l.formPerm⁻¹ := by
  have _ := ‹Countable X›
  let tail := complNatEmbedding l.toFinset
  have hdisj : ∀ k, tail k ∉ l := fun k hk =>
    complNatEmbedding_notMem l.toFinset k (List.mem_toFinset.mpr hk)
  obtain ⟨s₁, s₂, hsws, hn₁, hn₂, hne, hval, heval, _, _⟩ :=
    cycleStarWithTail_props hl_nodup hlen hdisj
  refine ⟨s₁, s₂, hn₁, hn₂, hne, hval, ?_⟩
  rw [hsws] at heval
  simpa [evalSwapList_cons, evalSwapList_nil, evalSwap_retentive, evalSwap_forgetful] using heval

/-- Example (`keeler.tex` lines 1306–1337): concrete transposition $(0\; 1)$ on `ℕ` inverted in two
steps on `Option ℕ` using outsider `none`. -/
theorem example_infinite_swap_inv :
    ∃ s₁ s₂ : ℕ ↪ Option ℕ,
      none ∈ Set.range s₁ ∧
        none ∈ Set.range s₂ ∧
        Set.range s₁ ≠ Set.range s₂ ∧
        ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
        retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑(Equiv.swap (0 : ℕ) 1)⁻¹ := by
  have hnd : ([0, 1] : List ℕ).Nodup := by decide
  obtain ⟨s₁, s₂, hn₁, hn₂, hne, hval, heval⟩ :=
    cycle_inv_with_outsider (X := ℕ) hnd (by decide)
  refine ⟨s₁, s₂, hn₁, hn₂, hne, hval, ?_⟩
  simpa [List.formPerm_cons_cons] using heval

/-- Decomposes any finitary permutation `σ ∈ Equiv.Perm.finitary X` into a finite list `p` of
pairwise disjoint nontrivial cycles (`p.flatten.Nodup`, `∀ l ∈ p, 2 ≤ l.length`,
`(p.map List.formPerm).prod = σ`, and `σ = 1 ↔ p = []`). -/
theorem finitary_exists_disjoint_cycles {X : Type*} [DecidableEq X]
    {σ : Equiv.Perm X} (hσ : σ ∈ Equiv.Perm.finitary X) :
    ∃ p : List (List X),
      p.flatten.Nodup ∧
        (∀ l ∈ p, 2 ≤ l.length) ∧
        (p.map List.formPerm).prod = σ ∧
        (σ = 1 ↔ p = []) := by
  have hfin : (MulAction.fixedBy X σ)ᶜ.Finite := Equiv.Perm.mem_finitary.mp hσ
  let S : Finset X := hfin.toFinset
  have hmem_S : ∀ x : X, x ∈ S ↔ σ x ≠ x := by
    intro x
    simp [S, MulAction.mem_fixedBy, Equiv.Perm.smul_def]
  have hmap_S : ∀ x : X, σ x ∈ S ↔ x ∈ S := by
    intro x
    rw [hmem_S, hmem_S]
    exact ⟨fun h hfx => h (congrArg σ hfx), fun h hfx => h (σ.injective hfx)⟩
  let σS : Equiv.Perm ↥S := σ.subtypePerm hmap_S
  obtain ⟨pS, hpS⟩ := Equiv.Perm.exists_isCycleNotation σS
  let p : List (List X) := pS.map (List.map Subtype.val)
  have hflat_eq : p.flatten = pS.flatten.map Subtype.val := by
    dsimp only [p]
    clear hpS
    induction pS with
    | nil => rfl
    | cons l qs ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons, List.map_append]
  have hp_nodup : p.flatten.Nodup := by
    rw [hflat_eq]
    exact hpS.nodup_flatten.map Subtype.val_injective
  have hp_len : ∀ l ∈ p, 2 ≤ l.length := by
    intro l hl
    obtain ⟨lS, hlS, rfl⟩ := List.mem_map.mp hl
    simpa using hpS.two_le_length lS hlS
  have hofSub : ∀ q : List (List ↥S),
      ((q.map (List.map Subtype.val)).map List.formPerm).prod =
        Equiv.Perm.ofSubtype ((q.map List.formPerm).prod) := by
    intro q
    induction q with
    | nil => simp
    | cons l qs ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        map_mul, ← ih]
      congr 1
      ext x
      by_cases hx : x ∈ S
      · simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hx] using
          List.formPerm_map_apply Subtype.val_injective l ⟨x, hx⟩
      · have hx_not : x ∉ l.map Subtype.val := by
          intro hmem
          obtain ⟨⟨y, hy⟩, _, heq⟩ := List.mem_map.mp hmem
          exact hx (heq ▸ hy)
        rw [List.formPerm_apply_of_notMem hx_not, Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
  have hp_prod : (p.map List.formPerm).prod = σ := by
    dsimp only [p]
    rw [hofSub pS, hpS.prod_map_formPerm]
    ext x
    by_cases hx : x ∈ S
    · exact Equiv.Perm.ofSubtype_apply_of_mem σS hx
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σS hx]
      by_contra hne
      exact hx ((hmem_S x).mpr (Ne.symm hne))
  refine ⟨p, hp_nodup, hp_len, hp_prod, ?_⟩
  constructor
  · intro h1
    have hσS1 : σS = 1 := by
      ext ⟨x, hx⟩
      simp [σS, h1]
    have hpS_nil : pS = [] := by
      rcases pS with _ | ⟨lS, qsS⟩
      · rfl
      · have h2 := hpS.two_le_length lS (by simp)
        have h0 := (hσS1 ▸ hpS).card_support
        simp at h0
        omega
    simp [p, hpS_nil]
  · intro hp_nil
    rw [← hp_prod, hp_nil]
    rfl

private theorem finitary_inv_comp_unique_domains_aux {X : Type*} [Countable X] [Infinite X]
    {σ : Equiv.Perm X} (hσ : σ ∈ Equiv.Perm.finitary X) :
    ∃ sws : List (InfiniteMachineSwap (Option X)),
      sws ≠ [] ∧
        (sws.map swapDomain).Nodup ∧
        ValidSwapList Set.univ sws ∧
        evalSwapList sws = Option.map ⇑σ⁻¹ := by
  classical
  have _ := ‹Countable X›
  by_cases hσ1 : σ = 1
  · subst hσ1
    let F0 : Finset X := ∅
    let b := complNatEmbedding F0
    let l0 : List X := [b 0, b 1]
    have hl0_nd : l0.Nodup := by
      simp [l0, b.injective.eq_iff]
    obtain ⟨s₁_no, s₂_no, hne_no, hval_no, hcomp_no⟩ :=
      cycle_eq_retentive_comp_forgetful hl0_nd (by simp [l0])
    let tail2 := complNatEmbedding l0.toFinset
    have hdisj2 : ∀ k, tail2 k ∉ l0 := fun k hk =>
      complNatEmbedding_notMem l0.toFinset k (List.mem_toFinset.mpr hk)
    obtain ⟨s₁_out, s₂_out, hsw_out, hn₁_out, hn₂_out, hne_out, hval_out, hcomp_out, _, _⟩ :=
      cycleStarWithTail_props hl0_nd (by simp [l0]) hdisj2
    let liftOpt : (ℕ ↪ X) → (ℕ ↪ Option X) := fun s => s.trans ⟨some, Option.some_injective X⟩
    let sws_no : List (InfiniteMachineSwap (Option X)) :=
      [ { isRetentive := true, seats := liftOpt s₂_no },
        { isRetentive := false, seats := liftOpt s₁_no } ]
    let sws_out : List (InfiniteMachineSwap (Option X)) :=
      [ { isRetentive := true, seats := s₂_out },
        { isRetentive := false, seats := s₁_out } ]
    have hno_none₁ : none ∉ Set.range (liftOpt s₁_no) := by simp [liftOpt]
    have hno_none₂ : none ∉ Set.range (liftOpt s₂_no) := by simp [liftOpt]
    have hlift_for : ∀ (s : ℕ ↪ X) (u : Option X),
        forgetfulSwap (liftOpt s) u = Option.map (forgetfulSwap s) u := by
      intro s u
      rcases u with _ | x
      · simp [liftOpt]
      · simp only [Option.map_some]
        by_cases hx : x ∈ Set.range s
        · obtain ⟨k, rfl⟩ := hx
          change forgetfulSwap (liftOpt s) (liftOpt s k) = some (forgetfulSwap s (s k))
          rw [forgetfulSwap_seats, forgetfulSwap_seats]
          rfl
        · have hx_opt : some x ∉ Set.range (liftOpt s) := by simpa [liftOpt] using hx
          rw [forgetfulSwap_of_notMem _ hx_opt, forgetfulSwap_of_notMem _ hx]
    have hlift_ret : ∀ (s : ℕ ↪ X) (u : Option X),
        retentiveSwap (liftOpt s) u = Option.map (retentiveSwap s) u := by
      intro s u
      rcases u with _ | x
      · simp [liftOpt]
      · simp only [Option.map_some]
        by_cases hx : x ∈ Set.range s
        · obtain ⟨k, rfl⟩ := hx
          rcases k with _ | k
          · change retentiveSwap (liftOpt s) (liftOpt s 0) = some (retentiveSwap s (s 0))
            rw [retentiveSwap_seats_zero, retentiveSwap_seats_zero]
            rfl
          · change retentiveSwap (liftOpt s) (liftOpt s (k + 1)) =
              some (retentiveSwap s (s (k + 1)))
            rw [retentiveSwap_seats_succ, retentiveSwap_seats_succ]
            rfl
        · have hx_opt : some x ∉ Set.range (liftOpt s) := by simpa [liftOpt] using hx
          rw [retentiveSwap_of_notMem _ hx_opt, retentiveSwap_of_notMem _ hx]
    refine ⟨sws_out ++ sws_no, by simp [sws_out], ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [sws_out, List.map, swapDomain_mk]
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨Ne.symm hne_out, List.nodup_singleton _⟩
      · simp only [sws_no, List.map, swapDomain_mk]
        rw [List.nodup_cons, List.mem_singleton]
        refine ⟨?_, List.nodup_singleton _⟩
        intro heq
        apply hne_no
        ext x
        have h := Set.ext_iff.mp heq (some x)
        have h' : x ∈ Set.range s₂_no ↔ x ∈ Set.range s₁_no := by simpa [liftOpt] using h
        exact h'.symm
      · intro D₁ hD₁ D₂ hD₂ heq
        subst heq
        have hn_in : none ∈ D₁ := by
          simp only [sws_out, List.map, List.mem_cons, List.not_mem_nil, or_false] at hD₁
          rcases hD₁ with rfl | rfl
          · exact hn₂_out
          · exact hn₁_out
        simp only [sws_no, List.map, List.mem_cons, List.not_mem_nil, or_false] at hD₂
        rcases hD₂ with rfl | rfl
        · exact hno_none₂ hn_in
        · exact hno_none₁ hn_in
    · simp only [sws_out, sws_no, validSwapList_iff, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, validChronological_cons_iff,
        validChronological_nil_iff, evalSwap_retentive, evalSwap_forgetful, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and, and_true, forall_const, Set.image_univ]
      have hs₂_not : liftOpt s₂_no 0 ∉ Set.range (forgetfulSwap (liftOpt s₁_no)) := by
        rintro ⟨u, hu⟩
        rw [hlift_for] at hu
        rcases u with _ | x
        · simp [liftOpt] at hu
        · simp only [Option.map_some, liftOpt, Function.Embedding.trans_apply,
            Function.Embedding.coeFn_mk, Option.some.injEq] at hu
          exact hval_no ⟨x, hu⟩
      have himg_no : retentiveSwap (liftOpt s₂_no) '' Set.range (forgetfulSwap (liftOpt s₁_no)) =
          Set.univ := by
        ext u
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
        refine ⟨Option.map ⇑l0.formPerm⁻¹ u, ?_⟩
        rw [hlift_for, hlift_ret]
        rcases u with _ | x
        · rfl
        · have hc := congrFun hcomp_no (l0.formPerm⁻¹ x)
          simp only [Option.map_some, Function.comp_apply] at hc ⊢
          rw [hc]
          simp
      rw [himg_no, Set.image_univ]
      exact ⟨hs₂_not, hval_out⟩
    · rw [evalSwapList_append]
      have heval_no : evalSwapList sws_no = Option.map ⇑l0.formPerm := by
        funext u
        simp only [sws_no, evalSwapList_cons, evalSwapList_nil, Function.comp_id,
          Function.comp_apply, evalSwap_retentive, evalSwap_forgetful]
        rw [hlift_for, hlift_ret]
        rcases u with _ | x
        · rfl
        · have hc := congrFun hcomp_no x
          simp only [Option.map_some, Function.comp_apply] at hc ⊢
          rw [hc]
      have heval_out : evalSwapList sws_out = Option.map ⇑l0.formPerm⁻¹ := by
        simpa [sws_out, hsw_out] using hcomp_out
      rw [heval_out, heval_no]
      funext u
      rcases u with _ | x
      · rfl
      · simp
  · obtain ⟨p, hp_nd, hp_len, hp_prod, hp_one_iff⟩ := finitary_exists_disjoint_cycles hσ
    have hp_ne : p ≠ [] := fun hnil => hσ1 (hp_one_iff.mpr hnil)
    let tail := complNatEmbedding p.flatten.toFinset
    have htail_out : ∀ k, tail k ∉ p.flatten := fun k hk =>
      complNatEmbedding_notMem p.flatten.toFinset k (List.mem_toFinset.mpr hk)
    suffices ∀ (q : List (List X)),
        q.flatten.Nodup →
        (∀ l ∈ q, 2 ≤ l.length) →
        (∀ l ∈ q, ∀ k, tail k ∉ l) →
        ∃ sws : List (InfiniteMachineSwap (Option X)),
          (q ≠ [] → sws ≠ []) ∧
          (sws.map swapDomain).Nodup ∧
          ValidSwapList Set.univ sws ∧
          evalSwapList sws '' Set.univ = Set.univ ∧
          evalSwapList sws = Option.map ⇑(q.map List.formPerm).prod⁻¹ ∧
          (∀ sw ∈ sws, ∃ l ∈ q,
            (∃ u ∈ l, some u ∈ swapDomain sw) ∧
            (∀ y : X, some y ∈ swapDomain sw → y ∈ l ∨ y ∈ Set.range tail)) by
      obtain ⟨sws, hne_fn, hnd_s, hval_s, _, heval_s, _⟩ :=
        this p hp_nd hp_len fun l hl k hkl => htail_out k (List.mem_flatten_of_mem hl hkl)
      rw [hp_prod] at heval_s
      exact ⟨sws, hne_fn hp_ne, hnd_s, hval_s, heval_s⟩
    intro q
    induction q with
    | nil =>
      intro _ _ _
      refine ⟨[], fun h => (h rfl).elim, by simp, trivial, by simp, ?_, by simp⟩
      funext u
      rcases u with _ | x
      · rfl
      · rfl
    | cons l qs ih =>
      intro hfl hq_len hq_tail
      rw [List.flatten_cons, List.nodup_append] at hfl
      have hl_len := hq_len l (by simp)
      have hl_tail := hq_tail l (by simp)
      obtain ⟨ih_sws, _, ih_nd, ih_val, ih_img, ih_eval, ih_char⟩ :=
        ih hfl.2.1 (fun l' hl' => hq_len l' (List.mem_cons_of_mem _ hl'))
          (fun l' hl' => hq_tail l' (List.mem_cons_of_mem _ hl'))
      obtain ⟨s₁, s₂, hsw_eq, _, _, hne_12, hval_12, heval_12, hchar₁, ⟨a₀, ha₀_l, hchar₂⟩⟩ :=
        cycleStarWithTail_props hfl.1 hl_len hl_tail
      let sw_l := cycleStarWithTail l tail hfl.1 hl_tail
      have hsw_l_char : ∀ sw ∈ sw_l,
          (∃ u ∈ l, some u ∈ swapDomain sw) ∧
            (∀ y : X, some y ∈ swapDomain sw → y ∈ l ∨ y ∈ Set.range tail) := by
        intro sw hsw
        dsimp only [sw_l] at hsw
        rw [hsw_eq] at hsw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with rfl | rfl
        · refine ⟨⟨a₀, ha₀_l, (hchar₂ a₀).mpr (Or.inl rfl)⟩, fun y hy => ?_⟩
          rcases (hchar₂ y).mp hy with rfl | ht
          · exact Or.inl ha₀_l
          · exact Or.inr ht
        · exact ⟨⟨a₀, ha₀_l, (hchar₁ a₀).mpr (Or.inl ha₀_l)⟩, fun y hy => (hchar₁ y).mp hy⟩
      refine ⟨ih_sws ++ sw_l, fun _ => by simp [sw_l, hsw_eq], ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        have hnd_l : (sw_l.map swapDomain).Nodup := by
          dsimp only [sw_l]
          rw [hsw_eq]
          simp only [List.map, swapDomain_mk]
          rw [List.nodup_cons, List.mem_singleton]
          exact ⟨Ne.symm hne_12, List.nodup_singleton _⟩
        refine ⟨ih_nd, hnd_l, ?_⟩
        intro D₁ hD₁ D₂ hD₂ heq
        subst heq
        obtain ⟨sw₁, hsw₁, rfl⟩ := List.mem_map.mp hD₁
        obtain ⟨sw₂, hsw₂, hEq⟩ := List.mem_map.mp hD₂
        obtain ⟨l', hl'_mem, ⟨u, hu_l', hu_in₁⟩, _⟩ := ih_char sw₁ hsw₁
        have hu_qs : u ∈ qs.flatten := List.mem_flatten_of_mem hl'_mem hu_l'
        have hu_in₂ : some u ∈ swapDomain sw₂ := hEq.symm ▸ hu_in₁
        rcases (hsw_l_char sw₂ hsw₂).2 u hu_in₂ with hu_l | ⟨k, hk⟩
        · exact hfl.2.2 u hu_l u hu_qs rfl
        · exact hq_tail l' (List.mem_cons_of_mem _ hl'_mem) k (hk.symm ▸ hu_l')
      · have hchron_append :
            ∀ (A B : List (InfiniteMachineSwap (Option X))) (occ : Set (Option X)),
              ValidChronological occ A →
              ValidChronological (evalSwapList A.reverse '' occ) B →
              ValidChronological occ (A ++ B) := by
          intro A B
          induction A with
          | nil =>
            intro occ _ hB
            simpa using hB
          | cons sw As ihA =>
            intro occ hA hB
            simp only [validChronological_cons_iff, List.cons_append] at hA ⊢
            refine ⟨hA.1, ihA _ hA.2 ?_⟩
            rw [List.reverse_cons, evalSwapList_append, Set.image_comp] at hB
            simpa using hB
        rw [validSwapList_iff, List.reverse_append]
        refine hchron_append sw_l.reverse ih_sws.reverse Set.univ ?_ ?_
        · simp only [sw_l, hsw_eq, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, validChronological_cons_iff, validChronological_nil_iff,
            evalSwap_retentive, evalSwap_forgetful, Bool.false_eq_true, IsEmpty.forall_iff,
            true_and, and_true, forall_const, Set.image_univ]
          exact hval_12
        · rw [List.reverse_reverse]
          have himg_l : evalSwapList sw_l '' Set.univ = Set.univ := by
            rw [heval_12]
            ext u
            simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
            refine ⟨Option.map ⇑l.formPerm u, ?_⟩
            rcases u with _ | x
            · rfl
            · simp
          rw [himg_l]
          exact ih_val
      · rw [evalSwapList_append, Set.image_comp, heval_12]
        have himg_l : Option.map ⇑l.formPerm⁻¹ '' (Set.univ : Set (Option X)) = Set.univ := by
          ext u
          simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
          refine ⟨Option.map ⇑l.formPerm u, ?_⟩
          rcases u with _ | x
          · rfl
          · simp
        rw [himg_l]
        exact ih_img
      · rw [evalSwapList_append, ih_eval, heval_12, List.map_cons, List.prod_cons, mul_inv_rev]
        funext u
        rcases u with _ | x
        · rfl
        · simp
      · intro sw hsw
        rcases List.mem_append.mp hsw with h1 | h2
        · obtain ⟨l', hl', hex, hdom⟩ := ih_char sw h1
          exact ⟨l', List.mem_cons_of_mem _ hl', hex, hdom⟩
        · exact ⟨l, List.mem_cons_self .., hsw_l_char sw h2⟩

/-- Proposition 5.2 and Proposition 5.12 (`keeler.tex` lines 1191–1193 and 1351–1357): given a
countably infinite set `X`, any finitary permutation $\sigma \in S_{\mathrm{fin}}(X)$ and its
inverse $\sigma^{-1}$ (acting on `Option X` with outsider `none`) can each be written as a
nonempty composition of valid forgetful and retentive swaps with pairwise distinct domains. -/
theorem finitary_and_inv_comp_unique_domains {X : Type*} [Countable X] [Infinite X]
    {σ : Equiv.Perm X} (hσ : σ ∈ Equiv.Perm.finitary X) :
    (∃ sws : List (InfiniteMachineSwap (Option X)),
      sws ≠ [] ∧
        (sws.map swapDomain).Nodup ∧
        ValidSwapList Set.univ sws ∧
        evalSwapList sws = Option.map ⇑σ) ∧
    (∃ sws : List (InfiniteMachineSwap (Option X)),
      sws ≠ [] ∧
        (sws.map swapDomain).Nodup ∧
        ValidSwapList Set.univ sws ∧
        evalSwapList sws = Option.map ⇑σ⁻¹) := by
  have hσ_inv : σ⁻¹ ∈ Equiv.Perm.finitary X := Subgroup.inv_mem _ hσ
  obtain ⟨sws_fwd, hne_f, hnd_f, hval_f, heval_f⟩ :=
    finitary_inv_comp_unique_domains_aux hσ_inv
  rw [inv_inv] at heval_f
  exact ⟨⟨sws_fwd, hne_f, hnd_f, hval_f, heval_f⟩,
    finitary_inv_comp_unique_domains_aux hσ⟩

private theorem prod_formPerm_apply_of_mem_nodup_flatten {X : Type*} [DecidableEq X] :
    ∀ {rs : List (List X)}, rs.flatten.Nodup →
      ∀ {r : List X}, r ∈ rs → ∀ {x : X}, x ∈ r →
        (rs.map List.formPerm).prod x = r.formPerm x
  | [], _, _, hr, _, _ => (List.not_mem_nil hr).elim
  | l :: qs, hflat, r, hr, x, hx => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    rcases List.mem_cons.mp hr with rfl | hr_qs
    · have hfix_qs : (qs.map List.formPerm).prod x = x := by
        clear hr
        have hdisj := hflat.2.2 x hx
        have hnd_qs := hflat.2.1
        clear hflat hx r
        induction qs with
        | nil => simp
        | cons q qs' ih =>
          rw [List.flatten_cons, List.nodup_append] at hnd_qs
          have hfix_tail : (qs'.map List.formPerm).prod x = x :=
            ih (fun b hb => hdisj b (List.mem_append_right _ hb)) hnd_qs.2.1
          rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hfix_tail]
          exact List.formPerm_apply_of_notMem fun hxq =>
            hdisj x (List.mem_append_left _ hxq) rfl
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hfix_qs]
    · have hx_qs : x ∈ qs.flatten := List.mem_flatten_of_mem hr_qs hx
      have hval_qs := prod_formPerm_apply_of_mem_nodup_flatten hflat.2.1 hr_qs hx
      have hfx_in_r : r.formPerm x ∈ r := List.formPerm_apply_mem_of_mem hx
      have hfx_qs : r.formPerm x ∈ qs.flatten := List.mem_flatten_of_mem hr_qs hfx_in_r
      have hfx_not_l : r.formPerm x ∉ l := fun hfl_mem => hflat.2.2 _ hfl_mem _ hfx_qs rfl
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hval_qs]
      exact List.formPerm_apply_of_notMem hfx_not_l

private theorem prod_formPerm_apply_of_notMem_flatten {X : Type*} [DecidableEq X] :
    ∀ {rs : List (List X)} {x : X}, x ∉ rs.flatten → (rs.map List.formPerm).prod x = x
  | [], _, _ => rfl
  | l :: qs, x, hx => by
    rw [List.flatten_cons, List.mem_append, not_or] at hx
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      prod_formPerm_apply_of_notMem_flatten hx.2]
    exact List.formPerm_apply_of_notMem hx.1

/-- Theorem 1.4, Theorem 5.3, and Theorem 5.13 (`keeler.tex` lines 478–481, 1195–1197, and
1409–1418, repaired for nontrivial finitary permutations $\sigma \neq 1$): let $X$ be a countably
infinite set and $\sigma \in S_{\mathrm{fin}}(X)$ with $\sigma \neq 1$. Using outsider `none` in
`Option X` ($z \notin X$, matching line 1416), there exist a forgetful swap `s₁` and a retentive
swap `s₂` on `Option X` such that `Set.range s₁ ≠ Set.range s₂`,
`ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁))`, and
`retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑σ⁻¹`. -/
theorem finitary_inv_two_step {X : Type*} [Countable X] [Infinite X]
    {σ : Equiv.Perm X} (hσ : σ ∈ Equiv.Perm.finitary X) (hσ_ne : σ ≠ 1) :
    ∃ s₁ s₂ : ℕ ↪ Option X,
      Set.range s₁ ≠ Set.range s₂ ∧
        ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
        retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑σ⁻¹ := by
  classical
  have _ := ‹Countable X›
  have hσ_inv : σ⁻¹ ∈ Equiv.Perm.finitary X := Subgroup.inv_mem _ hσ
  have hσ_inv_ne : σ⁻¹ ≠ 1 := inv_ne_one.mpr hσ_ne
  obtain ⟨revs, hrev_nd, hrev_len, hrev_prod, hrev_one_iff⟩ :=
    finitary_exists_disjoint_cycles hσ_inv
  have hrev_ne : revs ≠ [] := fun hnil => hσ_inv_ne (hrev_one_iff.mpr hnil)
  rcases revs with _ | ⟨r₁, rtail⟩
  · exact (hrev_ne rfl).elim
  · have hr₁_len : 2 ≤ r₁.length := hrev_len r₁ (by simp)
    rcases r₁ with _ | ⟨a₁₀, _ | ⟨a₁₁, r₁_rest⟩⟩
    · simp at hr₁_len
    · simp at hr₁_len
    · set cyc₁ : List X := a₁₀ :: a₁₁ :: r₁_rest
      let tail := complNatEmbedding (cyc₁ :: rtail).flatten.toFinset
      have htail_out : ∀ k, tail k ∉ (cyc₁ :: rtail).flatten := fun k hk =>
        complNatEmbedding_notMem (cyc₁ :: rtail).flatten.toFinset k (List.mem_toFinset.mpr hk)
      let tail_opt : ℕ ↪ Option X := tail.trans ⟨some, Option.some_injective X⟩
      let pref₁ : List (Option X) := (cyc₁.map some) ++ [none] ++ (rtail.flatten.map some)
      have hnd₁ : pref₁.Nodup := by
        rw [List.flatten_cons, List.nodup_append] at hrev_nd
        have h1 : (cyc₁.map some).Nodup := hrev_nd.1.map (Option.some_injective X)
        have h2 : (rtail.flatten.map some).Nodup := hrev_nd.2.1.map (Option.some_injective X)
        dsimp only [pref₁]
        rw [List.append_assoc, List.nodup_append]
        refine ⟨h1, List.nodup_cons.mpr ⟨by simp, h2⟩, ?_⟩
        · intro u hu v hv heq
          subst heq
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
          simp only [List.singleton_append, List.mem_cons, List.mem_map, reduceCtorEq,
            Option.some.injEq, false_or] at hv
          obtain ⟨y, hy, hyx⟩ := hv
          exact hrev_nd.2.2 x hx y hy hyx.symm
      have hdisj₁ : ∀ k, tail_opt k ∉ pref₁ := by
        intro k hm
        simp only [pref₁, tail_opt, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
          List.mem_append, List.mem_map, List.mem_singleton, Option.some.injEq, reduceCtorEq,
          or_false] at hm
        rcases hm with ⟨x, hx, hxk⟩ | ⟨x, hx, hxk⟩
        · exact htail_out k (hxk ▸ List.mem_flatten_of_mem (List.mem_cons_self ..) hx)
        · exact htail_out k (by
            rw [List.flatten_cons]
            exact hxk ▸ List.mem_append_right _ hx)
      let heads_rtail : List X := rtail.map (fun r => r.headD a₁₀)
      have hheads_sub : heads_rtail.Sublist rtail.flatten := by
        have hrtail_len : ∀ r ∈ rtail, 2 ≤ r.length :=
          fun r hr => hrev_len r (List.mem_cons_of_mem _ hr)
        dsimp only [heads_rtail]
        clear hdisj₁ hnd₁ pref₁ htail_out tail_opt tail hrev_prod hrev_one_iff hrev_ne hrev_len
          hrev_nd
        induction rtail with
        | nil => simp
        | cons r rs ih =>
          have hr2 := hrtail_len r (by simp)
          rcases r with _ | ⟨c₀, crest⟩
          · simp at hr2
          · simp only [List.map_cons, List.headD_cons, List.flatten_cons, List.cons_append]
            exact List.Sublist.cons_cons c₀
              ((List.nil_sublist crest).append (ih fun r' hr' =>
                hrtail_len r' (List.mem_cons_of_mem _ hr')))
      let pref₂ : List (Option X) := [some a₁₀, none] ++ heads_rtail.map some
      have hnd₂ : pref₂.Nodup := by
        rw [List.flatten_cons, List.nodup_append] at hrev_nd
        have hh_nd : heads_rtail.Nodup := hrev_nd.2.1.sublist hheads_sub
        rw [List.nodup_append]
        refine ⟨by simp, hh_nd.map (Option.some_injective X), ?_⟩
        intro u hu v hv heq
        subst heq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
        simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
          reduceCtorEq] at hu
        subst hu
        exact hrev_nd.2.2 y (by simp [cyc₁]) y (hheads_sub.subset hy) rfl
      have hdisj₂ : ∀ k, tail_opt k ∉ pref₂ := by
        intro k hm
        simp only [pref₂, tail_opt, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          Option.some.injEq, reduceCtorEq] at hm
        rcases hm with h0 | ⟨y, hy, hyk⟩
        · exact htail_out k (h0 ▸ by simp [cyc₁])
        · exact htail_out k (by
            rw [List.flatten_cons]
            exact hyk ▸ List.mem_append_right _ (hheads_sub.subset hy))
      let s₁ := prependSeats pref₁ tail_opt hnd₁ hdisj₁
      let s₂ := prependSeats pref₂ tail_opt hnd₂ hdisj₂
      have hs₁_0 : s₁ 0 = some a₁₀ := prependSeats_lt _ _ _ _ (by simp [pref₁, cyc₁])
      have hs₂_0 : s₂ 0 = some a₁₀ := prependSeats_lt _ _ _ _ (by simp [pref₂])
      have hs₂_1 : s₂ 1 = none := prependSeats_lt _ _ _ _ (by simp [pref₂])
      have hrev_nd_split := List.nodup_append.mp (by rwa [List.flatten_cons] at hrev_nd)
      have hnot_s₂_of : ∀ z : X,
          z ≠ a₁₀ → z ∉ heads_rtail → z ∉ Set.range tail → some z ∉ Set.range s₂ := by
        intro z hz₀ hz_h hz_t hm
        rw [mem_range_prependSeats_iff] at hm
        rcases hm with hp | ⟨k, hk⟩
        · simp only [pref₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, Option.some.injEq, reduceCtorEq] at hp
          rcases hp with rfl | ⟨y, hy, rfl⟩
          · exact hz₀ rfl
          · exact hz_h hy
        · simp only [tail_opt, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
            Option.some.injEq] at hk
          exact hz_t ⟨k, hk⟩
      have ha₁₁_not_s₂ : some a₁₁ ∉ Set.range s₂ := by
        refine hnot_s₂_of a₁₁ ?_ ?_ ?_
        · exact fun h => (List.nodup_cons.mp hrev_nd_split.1).1 (h ▸ List.mem_cons_self ..)
        · exact fun hy => hrev_nd_split.2.2 a₁₁ (by simp [cyc₁]) a₁₁ (hheads_sub.subset hy) rfl
        · rintro ⟨k, hk⟩
          exact htail_out k (hk.symm ▸ by simp [cyc₁])
      refine ⟨s₁, s₂, ?_, ?_, ?_⟩
      · intro hdom_eq
        have ha₁₁_s₁ : some a₁₁ ∈ Set.range s₁ :=
          ⟨1, prependSeats_lt _ _ _ _ (by simp [pref₁, cyc₁])⟩
        exact ha₁₁_not_s₂ (hdom_eq ▸ ha₁₁_s₁)
      · rw [validRetentiveAt_iff, hs₂_0, ← hs₁_0]
        exact sink_notMem_range_forgetfulSwap s₁
      · rw [← hrev_prod]
        funext u
        simp only [Function.comp_apply]
        have hs₁_none : s₁ cyc₁.length = none := by
          have hlt : cyc₁.length < pref₁.length := by simp [pref₁]
          rw [prependSeats_lt _ _ _ _ hlt]
          simp [pref₁, List.append_assoc]
        rcases u with _ | x
        · simp only [Option.map_none]
          have hf₁_none : forgetfulSwap s₁ none = s₁ (cyc₁.length + 1) := by
            rw [← hs₁_none, forgetfulSwap_seats]
          rw [hf₁_none]
          rcases rtail with _ | ⟨r₂, rs_more⟩
          · have hlen_p₁ : cyc₁.length + 1 = pref₁.length + 0 := by simp [pref₁]
            rw [hlen_p₁, prependSeats_add]
            have ht0 : s₂ (pref₂.length + 0) = tail_opt 0 :=
              prependSeats_add pref₂ tail_opt hnd₂ hdisj₂ 0
            have hlen₂ : pref₂.length + 0 = 1 + 1 := by simp [pref₂, heads_rtail]
            rw [hlen₂] at ht0
            rw [← ht0, retentiveSwap_seats_succ, hs₂_1]
          · have hr₂_len : 2 ≤ r₂.length := hrev_len r₂ (by simp)
            rcases r₂ with _ | ⟨c₂₀, c₂_rest⟩
            · simp at hr₂_len
            · have hlt₁ : cyc₁.length + 1 < pref₁.length := by simp [pref₁]
              have hs₁_next : s₁ (cyc₁.length + 1) = some c₂₀ := by
                rw [prependSeats_lt _ _ _ _ hlt₁]
                have hp₁_eq : pref₁ = (cyc₁.map some ++ [none]) ++
                    (some c₂₀ :: (c₂_rest.map some ++ rs_more.flatten.map some)) := by
                  simp [pref₁, List.flatten_cons]
                have hlen_l : (cyc₁.map some ++ [none]).length = cyc₁.length + 1 := by simp
                rw [getElem_congr_list hp₁_eq hlt₁, List.getElem_append_right (by omega)]
                simp [hlen_l]
              have hs₂_2 : s₂ (1 + 1) = some c₂₀ := by
                have hlt₂ : 2 < pref₂.length := by simp [pref₂, heads_rtail]
                rw [show 1 + 1 = 2 from rfl, prependSeats_lt _ _ _ _ hlt₂]
                simp [pref₂, heads_rtail]
              rw [hs₁_next, ← hs₂_2, retentiveSwap_seats_succ, hs₂_1]
        · simp only [Option.map_some]
          by_cases hx_cyc₁ : x ∈ cyc₁
          · rw [prod_formPerm_apply_of_mem_nodup_flatten hrev_nd (List.mem_cons_self ..) hx_cyc₁]
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_cyc₁
            have hp₁_assoc : pref₁ = cyc₁.map some ++ ([none] ++ rtail.flatten.map some) := by
              simp [pref₁, List.append_assoc]
            have hi_p₁ : i < pref₁.length := by
              simp only [pref₁, List.length_append, List.length_map, List.length_singleton]
              omega
            have hs₁_i : s₁ i = some cyc₁[i] := by
              rw [prependSeats_lt _ _ _ _ hi_p₁, getElem_congr_list hp₁_assoc hi_p₁,
                List.getElem_append_left (by simpa using hi)]
              simp
            have hf₁_i : forgetfulSwap s₁ (some cyc₁[i]) = s₁ (i + 1) := by
              rw [← hs₁_i, forgetfulSwap_seats]
            rw [hf₁_i]
            by_cases hlast : i + 1 < cyc₁.length
            · have hi1_p₁ : i + 1 < pref₁.length := by
                simp only [pref₁, List.length_append, List.length_map, List.length_singleton]
                omega
              have hs₁_next : s₁ (i + 1) = some cyc₁[i + 1] := by
                rw [prependSeats_lt _ _ _ _ hi1_p₁, getElem_congr_list hp₁_assoc hi1_p₁,
                  List.getElem_append_left (by simpa using hlast)]
                simp
              rw [hs₁_next]
              have hnot_s₂ : some cyc₁[i + 1] ∉ Set.range s₂ := by
                refine hnot_s₂_of cyc₁[i + 1] ?_ ?_ ?_
                · intro heq
                  have h0 : cyc₁[0] = a₁₀ := rfl
                  rw [← h0] at heq
                  have hij := (List.Nodup.getElem_inj_iff hrev_nd_split.1).mp heq
                  omega
                · intro hy
                  exact hrev_nd_split.2.2 _ (List.getElem_mem hlast) _ (hheads_sub.subset hy) rfl
                · rintro ⟨k, hk⟩
                  exact htail_out k (hk.symm ▸ List.mem_flatten_of_mem (List.mem_cons_self ..)
                    (List.getElem_mem hlast))
              rw [retentiveSwap_of_notMem s₂ hnot_s₂,
                List.formPerm_apply_lt_getElem cyc₁ hrev_nd_split.1 i hlast]
            · have hi_eq : i + 1 = cyc₁.length := by omega
              have hsub : i = cyc₁.length - 1 := by omega
              have hf₂_end : retentiveSwap s₂ (s₁ (i + 1)) = some a₁₀ := by
                rw [hi_eq, hs₁_none, ← hs₂_1, retentiveSwap_seats_succ, hs₂_0]
              rw [hf₂_end]
              subst hsub
              have hform := List.formPerm_apply_getElem cyc₁ hrev_nd_split.1 (cyc₁.length - 1) hi
              have hmod : (cyc₁.length - 1 + 1) % cyc₁.length = 0 := by rw [hi_eq, Nat.mod_self]
              simp only [hmod] at hform
              exact congrArg some hform.symm
          · by_cases hx_rtail : x ∈ rtail.flatten
            · obtain ⟨r, hr_mem, hx_r⟩ := List.mem_flatten.mp hx_rtail
              rw [prod_formPerm_apply_of_mem_nodup_flatten hrev_nd
                (List.mem_cons_of_mem _ hr_mem) hx_r]
              have hr_len : 2 ≤ r.length := hrev_len r (List.mem_cons_of_mem _ hr_mem)
              have hr_nd : r.Nodup := (List.nodup_flatten.mp hrev_nd_split.2.1).1 r hr_mem
              obtain ⟨pre_rs, post_rs, hrtail_eq⟩ := List.append_of_mem hr_mem
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_r
              let off := cyc₁.length + 1 + pre_rs.flatten.length
              have hflat_rtail : rtail.flatten =
                  pre_rs.flatten ++ r ++ post_rs.flatten := by
                simp [hrtail_eq, List.append_assoc]
              have hp₁_split : pref₁ =
                  ((cyc₁.map some ++ [none] ++ pre_rs.flatten.map some) ++ r.map some) ++
                    post_rs.flatten.map some := by
                simp [pref₁, hflat_rtail, List.append_assoc]
              have hlen_pre :
                  (cyc₁.map some ++ [none] ++ pre_rs.flatten.map some).length = off := by
                simp only [off, List.length_append, List.length_map, List.length_singleton]
              have hoff_i_lt : off + i < pref₁.length := by
                simp only [pref₁, hflat_rtail, off, List.length_append, List.length_map,
                  List.length_singleton]
                omega
              have hoff_i_mid :
                  off + i <
                    ((cyc₁.map some ++ [none] ++ pre_rs.flatten.map some) ++
                      r.map some).length := by
                simp only [List.length_append, List.length_map, hlen_pre]
                omega
              have hs₁_off_i : s₁ (off + i) = some r[i] := by
                rw [prependSeats_lt _ _ _ _ hoff_i_lt, getElem_congr_list hp₁_split hoff_i_lt,
                  List.getElem_append_left hoff_i_mid,
                  List.getElem_append_right (by omega)]
                simp only [hlen_pre, Nat.add_sub_cancel_left, List.getElem_map]
              have hf₁_off : forgetfulSwap s₁ (some r[i]) = s₁ (off + i + 1) := by
                rw [← hs₁_off_i, forgetfulSwap_seats]
              rw [hf₁_off]
              by_cases hlast : i + 1 < r.length
              · have hoff_i1_lt : off + (i + 1) < pref₁.length := by
                  simp only [pref₁, hflat_rtail, off, List.length_append, List.length_map,
                    List.length_singleton]
                  omega
                have hoff_i1_mid :
                    off + (i + 1) <
                      ((cyc₁.map some ++ [none] ++ pre_rs.flatten.map some) ++
                        r.map some).length := by
                  simp only [List.length_append, List.length_map, hlen_pre]
                  omega
                have hs₁_next : s₁ (off + i + 1) = some r[i + 1] := by
                  rw [show off + i + 1 = off + (i + 1) by omega,
                    prependSeats_lt _ _ _ _ hoff_i1_lt, getElem_congr_list hp₁_split hoff_i1_lt,
                    List.getElem_append_left hoff_i1_mid,
                    List.getElem_append_right (by omega)]
                  simp only [hlen_pre, Nat.add_sub_cancel_left, List.getElem_map]
                rw [hs₁_next]
                have hnot_s₂ : some r[i + 1] ∉ Set.range s₂ := by
                  refine hnot_s₂_of r[i + 1] ?_ ?_ ?_
                  · intro heq
                    exact hrev_nd_split.2.2 a₁₀ (by simp [cyc₁]) r[i + 1]
                      (List.mem_flatten_of_mem hr_mem (List.getElem_mem hlast)) heq.symm
                  · intro hy
                    have hnd_rt := hrev_nd_split.2.1
                    rw [hflat_rtail, List.nodup_append, List.nodup_append] at hnd_rt
                    have hheads_eq : heads_rtail =
                        pre_rs.map (fun q => q.headD a₁₀) ++ [r.headD a₁₀] ++
                          post_rs.map (fun q => q.headD a₁₀) := by
                      simp [heads_rtail, hrtail_eq, List.append_assoc]
                    rw [hheads_eq, List.mem_append, List.mem_append, List.mem_singleton] at hy
                    rcases hy with (hy_pre | hyeq) | hy_post
                    · obtain ⟨q, hq_pre, hqeq⟩ := List.mem_map.mp hy_pre
                      have hq2 : 2 ≤ q.length :=
                        hrev_len q (List.mem_cons_of_mem _ (by simp [hrtail_eq, hq_pre]))
                      rcases q with _ | ⟨qc, qrest⟩
                      · simp at hq2
                      · have hqc_in : qc ∈ pre_rs.flatten :=
                          List.mem_flatten_of_mem hq_pre (List.mem_cons_self ..)
                        exact hnd_rt.1.2.2 qc hqc_in r[i + 1] (List.getElem_mem hlast) hqeq
                    · rcases r with _ | ⟨rc₀, rcrest⟩
                      · simp at hr_len
                      · simp only [List.headD_cons] at hyeq
                        have h0 : (rc₀ :: rcrest)[0] = rc₀ := rfl
                        rw [← h0] at hyeq
                        have hij := (List.Nodup.getElem_inj_iff hr_nd).mp hyeq
                        omega
                    · obtain ⟨q, hq_post, hqeq⟩ := List.mem_map.mp hy_post
                      have hq2 : 2 ≤ q.length :=
                        hrev_len q (List.mem_cons_of_mem _ (by simp [hrtail_eq, hq_post]))
                      rcases q with _ | ⟨qc, qrest⟩
                      · simp at hq2
                      · have hqc_in : qc ∈ post_rs.flatten :=
                          List.mem_flatten_of_mem hq_post (List.mem_cons_self ..)
                        exact hnd_rt.2.2 r[i + 1] (List.mem_append_right _ (List.getElem_mem hlast))
                          qc hqc_in hqeq.symm
                  · rintro ⟨k, hk⟩
                    exact htail_out k (hk.symm ▸ List.mem_flatten_of_mem
                      (List.mem_cons_of_mem _ hr_mem) (List.getElem_mem hlast))
                rw [retentiveSwap_of_notMem s₂ hnot_s₂,
                  List.formPerm_apply_lt_getElem r hr_nd i hlast]
              · have hi_eq : i + 1 = r.length := by omega
                have hsub : i = r.length - 1 := by omega
                have hs₂_target : s₂ (2 + pre_rs.length) = some (r.headD a₁₀) := by
                  have hlt₂ : 2 + pre_rs.length < pref₂.length := by
                    simp [pref₂, heads_rtail, hrtail_eq]
                    omega
                  rw [prependSeats_lt _ _ _ _ hlt₂]
                  have hp₂_eq : pref₂ =
                      ([some a₁₀, none] ++ (pre_rs.map (fun q => q.headD a₁₀)).map some) ++
                        (some (r.headD a₁₀) :: (post_rs.map (fun q => q.headD a₁₀)).map some) := by
                    simp [pref₂, heads_rtail, hrtail_eq]
                  have hlen_l :
                      ([some a₁₀, none] ++ (pre_rs.map (fun q => q.headD a₁₀)).map some).length =
                        2 + pre_rs.length := by
                    simp
                    omega
                  rw [getElem_congr_list hp₂_eq hlt₂, List.getElem_append_right (by omega)]
                  simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero]
                have hstep : retentiveSwap s₂ (s₁ (off + i + 1)) = some (r.headD a₁₀) := by
                  rw [show off + i + 1 = off + r.length by omega]
                  rcases post_rs with _ | ⟨r_next, prs_more⟩
                  · have hend : off + r.length = pref₁.length + 0 := by
                      simp only [pref₁, hflat_rtail, off, List.length_append, List.length_map,
                        List.length_singleton, List.flatten_nil, List.length_nil]
                      omega
                    rw [hend, prependSeats_add]
                    have ht0 : s₂ (pref₂.length + 0) = tail_opt 0 :=
                      prependSeats_add pref₂ tail_opt hnd₂ hdisj₂ 0
                    have hlen₂ : pref₂.length + 0 = (2 + pre_rs.length) + 1 := by
                      simp [pref₂, heads_rtail, hrtail_eq]
                      omega
                    rw [hlen₂] at ht0
                    rw [← ht0, retentiveSwap_seats_succ, hs₂_target]
                  · have hrn_len : 2 ≤ r_next.length :=
                      hrev_len r_next (List.mem_cons_of_mem _ (by simp [hrtail_eq]))
                    rcases r_next with _ | ⟨cn₀, cn_rest⟩
                    · simp at hrn_len
                    · have hlt_n : off + r.length < pref₁.length := by
                        simp only [pref₁, hflat_rtail, off, List.flatten_cons, List.length_append,
                          List.length_map, List.length_cons]
                        omega
                      have hs₁_n : s₁ (off + r.length) = some cn₀ := by
                        rw [prependSeats_lt _ _ _ _ hlt_n]
                        have hp₁_eq : pref₁ =
                            (cyc₁.map some ++ [none] ++ pre_rs.flatten.map some ++ r.map some) ++
                              (some cn₀ :: (cn_rest.map some ++ prs_more.flatten.map some)) := by
                          simp [pref₁, hflat_rtail, List.flatten_cons, List.append_assoc]
                        have hlen_l :
                            (cyc₁.map some ++ [none] ++ pre_rs.flatten.map some ++
                              r.map some).length = off + r.length := by
                          simp only [off, List.length_append, List.length_map,
                            List.length_singleton, Nat.add_assoc]
                        rw [getElem_congr_list hp₁_eq hlt_n, List.getElem_append_right (by omega)]
                        simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero]
                      have hs₂_n : s₂ ((2 + pre_rs.length) + 1) = some cn₀ := by
                        have hlt₂ : (2 + pre_rs.length) + 1 < pref₂.length := by
                          simp [pref₂, heads_rtail, hrtail_eq]
                          omega
                        rw [prependSeats_lt _ _ _ _ hlt₂]
                        have hp₂_eq : pref₂ =
                            ([some a₁₀, none] ++ (pre_rs.map (fun q => q.headD a₁₀)).map some ++
                              [some (r.headD a₁₀)]) ++
                              (some cn₀ :: (prs_more.map (fun q => q.headD a₁₀)).map some) := by
                          simp [pref₂, heads_rtail, hrtail_eq, List.append_assoc]
                        have hlen_l :
                            ([some a₁₀, none] ++ (pre_rs.map (fun q => q.headD a₁₀)).map some ++
                              [some (r.headD a₁₀)]).length = (2 + pre_rs.length) + 1 := by
                          simp
                          omega
                        rw [getElem_congr_list hp₂_eq hlt₂, List.getElem_append_right (by omega)]
                        simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero]
                      rw [hs₁_n, ← hs₂_n, retentiveSwap_seats_succ, hs₂_target]
                rw [hstep]
                subst hsub
                have hform := List.formPerm_apply_getElem r hr_nd (r.length - 1) hi
                have hmod : (r.length - 1 + 1) % r.length = 0 := by rw [hi_eq, Nat.mod_self]
                simp only [hmod] at hform
                rcases r with _ | ⟨rc₀, rcrest⟩
                · simp at hr_len
                · exact congrArg some hform.symm
            · have hx_not_all : x ∉ (cyc₁ :: rtail).flatten := by
                rw [List.flatten_cons, List.mem_append]
                exact not_or.mpr ⟨hx_cyc₁, hx_rtail⟩
              rw [prod_formPerm_apply_of_notMem_flatten hx_not_all]
              by_cases hx_tail : x ∈ Set.range tail
              · obtain ⟨k, rfl⟩ := hx_tail
                have hf₁_k : forgetfulSwap s₁ (some (tail k)) = tail_opt (k + 1) := by
                  have hs₁_k : some (tail k) = s₁ (pref₁.length + k) :=
                    (prependSeats_add pref₁ tail_opt hnd₁ hdisj₁ k).symm
                  rw [hs₁_k, forgetfulSwap_seats,
                    show pref₁.length + k + 1 = pref₁.length + (k + 1) by omega,
                    prependSeats_add]
                have hf₂_k : retentiveSwap s₂ (tail_opt (k + 1)) = some (tail k) := by
                  have hs₂_k : s₂ (pref₂.length + (k + 1)) = tail_opt (k + 1) :=
                    prependSeats_add pref₂ tail_opt hnd₂ hdisj₂ (k + 1)
                  have hidx : pref₂.length + (k + 1) = (pref₂.length + k) + 1 := by omega
                  rw [hidx] at hs₂_k
                  rw [← hs₂_k, retentiveSwap_seats_succ]
                  exact prependSeats_add pref₂ tail_opt hnd₂ hdisj₂ k
                rw [hf₁_k, hf₂_k]
              · have hx_s₁ : some x ∉ Set.range s₁ := by
                  intro hm
                  rw [mem_range_prependSeats_iff] at hm
                  rcases hm with hp | ⟨k, hk⟩
                  · simp only [pref₁, List.mem_append, List.mem_map, List.mem_singleton,
                      Option.some.injEq, reduceCtorEq, or_false] at hp
                    rcases hp with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
                    · exact hx_cyc₁ hy
                    · exact hx_rtail hy
                  · simp only [tail_opt, Function.Embedding.trans_apply,
                      Function.Embedding.coeFn_mk, Option.some.injEq] at hk
                    exact hx_tail ⟨k, hk⟩
                have hx_s₂ : some x ∉ Set.range s₂ :=
                  hnot_s₂_of x (fun h => hx_cyc₁ (h ▸ by simp [cyc₁]))
                    (fun hy => hx_rtail (hheads_sub.subset hy)) hx_tail
                rw [forgetfulSwap_of_notMem s₁ hx_s₁, retentiveSwap_of_notMem s₂ hx_s₂]

/-- Example (`keeler.tex` lines 1361–1395): on `ℕ`, the product $\sigma = (0\; 1)(2\; 3\; 4)$
belongs to `Equiv.Perm.finitary ℕ` and its inverse is realized in two steps (one forgetful swap
followed by one sink-valid retentive swap with distinct domains) on `Option ℕ`. -/
theorem example_two_and_three_cycle_two_step :
    let σ : Equiv.Perm ℕ := ([0, 1] : List ℕ).formPerm * ([2, 3, 4] : List ℕ).formPerm
    σ ∈ Equiv.Perm.finitary ℕ ∧
      σ ≠ 1 ∧
      ∃ s₁ s₂ : ℕ ↪ Option ℕ,
        Set.range s₁ ≠ Set.range s₂ ∧
          ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
          retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑σ⁻¹ := by
  dsimp only
  let σ : Equiv.Perm ℕ := ([0, 1] : List ℕ).formPerm * ([2, 3, 4] : List ℕ).formPerm
  have hσ_fin : σ ∈ Equiv.Perm.finitary ℕ := by
    rw [Equiv.Perm.mem_finitary]
    refine TauCeti.finite_compl_fixedBy_of_eventually_eq_self ⟨5, fun n hn => ?_⟩
    have hn1 : n ∉ ([0, 1] : List ℕ) := by simp; omega
    have hn2 : n ∉ ([2, 3, 4] : List ℕ) := by simp; omega
    simp only [σ, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hn2,
      List.formPerm_apply_of_notMem hn1]
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have h0 : σ 0 = 1 := by decide
    rw [h1] at h0
    simp at h0
  exact ⟨hσ_fin, hσ_ne, finitary_inv_two_step hσ_fin hσ_ne⟩

/-- Concrete non-vacuity witness for `finitary_inv_two_step` and
`finitary_and_inv_comp_unique_domains` on `ℕ`: `Nat.blockSwap 3` ($3$ disjoint transpositions
swapping $\{0, 1, 2\}$ with $\{3, 4, 5\}$) is inverted in `2` valid swaps with distinct domains. -/
theorem witness_finitary_inv_two_step :
    let σ : Equiv.Perm ℕ := Nat.blockSwap 3
    σ ∈ Equiv.Perm.finitary ℕ ∧
      σ ≠ 1 ∧
      ∃ s₁ s₂ : ℕ ↪ Option ℕ,
        Set.range s₁ ≠ Set.range s₂ ∧
          ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
          retentiveSwap s₂ ∘ forgetfulSwap s₁ = Option.map ⇑σ⁻¹ := by
  dsimp only
  let σ : Equiv.Perm ℕ := Nat.blockSwap 3
  have hσ_fin : σ ∈ Equiv.Perm.finitary ℕ :=
    Equiv.Perm.mem_finitary.mpr (Nat.finite_compl_fixedBy_blockSwap 3)
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have h0 : σ 0 = 3 := Nat.blockSwap_apply_of_lt (by omega)
    rw [h1] at h0
    simp at h0
  exact ⟨hσ_fin, hσ_ne, finitary_inv_two_step hσ_fin hσ_ne⟩

end FinitaryPermutations

end Papers.arxiv_2311_18080

end
