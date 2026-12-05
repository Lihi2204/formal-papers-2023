module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.CongestProtocol
public import Papers.arxiv_2304_02360.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint Well-Colored Path Bounds, Bipartite Degeneracy, and Cycle Gluing

This module proves the core combinatorial tools shared across Section 4 and Appendices C–F of
Fraigniaud, Luce, and Todinca (`arXiv:2304.02360`):
* **Lemma 4** (`lem-paths-from-single-s`, `card_receivedIdsLayer_le_maxDisjointPaths_mul`):
  for every `i ≥ 1` and source `s` launching `color-BFS` from a subset `W ⊆ N_G(s)`, every
  target vertex `u` at layer `i` receives at most `ρ · T(i - 1)` identifiers, where `ρ` is the
  maximum number of internally node-disjoint well-colored paths from `s` to `u`.
* **Lemma 6** (`lem_paths_from_B`, `exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths`):
  pigeonhole avoidance of a forbidden vertex set `U` and a collection of existing well-colored
  paths.
* **Bipartite degeneracy lemma** (`bipartite_edges_le_of_no_apex_cycle`): if a finite bipartite
  graph between `A` and `B` has a common apex `uA` for `A` and no vertex of `A` belongs to a
  `(2m + 2)`-cycle, then the bipartite graph is `(2m - 1)`-degenerate, so its edge count is at
  most `(2m - 1)(|A| + |B|)`.
* **Cycle-gluing constructors**: turning 1 or 2 well-colored paths (with or without cycle arcs)
  into explicit `InCycle G m s` witnesses.

## Main results

* `Papers.arxiv_2304_02360.card_receivedIdsLayer_le_maxDisjointPaths_mul` (Lemma 4)
* `Papers.arxiv_2304_02360.exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths` (Lemma 6)
* `Papers.arxiv_2304_02360.bipartite_edges_le_of_no_apex_cycle`
* `Papers.arxiv_2304_02360.inCycle_two_disjoint_paths`
* `Papers.arxiv_2304_02360.inCycle_two_sources_disjoint_paths`
* `Papers.arxiv_2304_02360.inCycle_single_path_and_cycle_arc`
* `Papers.arxiv_2304_02360.inCycle_detour_and_cycle`
-/

public section

namespace Papers.arxiv_2304_02360

open SimpleGraph Finset

/-! ### Lemma 4 (`lem-paths-from-single-s`): Congestion bound via disjoint well-colored paths -/

section LemmaFour

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma forwardedIdsLayer_subset_along_active {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {layer : V → Option ℕ} {T : ℕ → ℕ} {i : ℕ} {s u : V}
    (p : WellColoredPath G layer i s u)
    (hno : ∀ j : Fin i, (receivedIdsLayer G W layer T j.val (p.vert j)).card ≤ T j.val)
    {a b : ℕ} (hab : a ≤ b) (hb : b < i) :
    forwardedIdsLayer G W layer T a (p.vert ⟨a, by omega⟩) ⊆
      forwardedIdsLayer G W layer T b (p.vert ⟨b, hb⟩) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Subset.rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      exact Subset.rfl
    · have hle : a ≤ b := by omega
      have h1 := ih hle (by omega)
      have h2 := forwardedIdsLayer_subset_of_adj_not_abort
        (G := G) (W := W) (layer := layer) (T := T)
        (p.adj_step b hb) (p.color_vert ⟨b, by omega⟩) (p.color_vert ⟨b + 1, hb⟩)
        (hno ⟨b + 1, hb⟩)
      exact h1.trans h2

/-- **Lemma 4** (`lem-paths-from-single-s`, Section 4 of `arXiv:2304.02360`):
For `i ≥ 1` and any subset `W ⊆ N_G(s)` of neighbors of `s` (for example, the heavy neighbors of
`s`), the number of identifiers received by `u` at layer `i` during `color-BFS` with thresholds
`T` is at most `maxDisjointPaths G layer i s u * T (i - 1)`. -/
theorem card_receivedIdsLayer_le_maxDisjointPaths_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {s u : V} {W : Finset V} (hWs : W ⊆ G.neighborFinset s)
    (layer : V → Option ℕ) (T : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (receivedIdsLayer G W layer T i u).card ≤
      maxDisjointPaths G layer i s u * T (i - 1) := by
  classical
  let IsActive (p : WellColoredPath G layer i s u) : Prop :=
    p.vert ⟨0, by omega⟩ ∈ W ∧
    ∀ j : Fin i, (receivedIdsLayer G W layer T j.val (p.vert j)).card ≤ T j.val
  let HasActive (m : ℕ) : Prop :=
    ∃ P : Fin m → WellColoredPath G layer i s u,
      (∀ a : Fin m, IsActive (P a)) ∧
      (∀ a b : Fin m, a ≠ b → (P a).InternallyDisjoint (P b))
  have hzero : HasActive 0 := ⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  have hle_card : ∀ m, HasActive m → m ≤ Fintype.card V := by
    rintro m ⟨P, _, hdisj⟩
    exact hasDisjointWellColoredPaths_le_card (by omega)
      ((hasDisjointWellColoredPaths_iff G layer i s u m).mpr ⟨P, hdisj⟩)
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter HasActive
  have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), hzero⟩⟩
  let m₀ : ℕ := S.max' hSne
  have hm₀_mem : HasActive m₀ := (mem_filter.mp (Finset.max'_mem S hSne)).2
  have hm₀_max : ∀ m, HasActive m → m ≤ m₀ := fun m hm ↦
    Finset.le_max' S m (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle_card m hm)), hm⟩)
  obtain ⟨P, hPact, hPdisj⟩ := hm₀_mem
  have hm₀_le_rho : m₀ ≤ maxDisjointPaths G layer i s u :=
    le_maxDisjointPaths_of_hasDisjoint (by omega)
      ((hasDisjointWellColoredPaths_iff G layer i s u m₀).mpr ⟨P, hPdisj⟩)
  have hsub : receivedIdsLayer G W layer T i u ⊆
      Finset.univ.biUnion fun a : Fin m₀ ↦
        forwardedIdsLayer G W layer T (i - 1) ((P a).vert ⟨i - 1, by omega⟩) := by
    intro w hw
    obtain ⟨c, hc0, hci, hwW, hcol, hstep, hno⟩ :=
      exists_nonAborted_chain_of_mem_receivedIdsLayer hw
    have hadj_sw : G.Adj s w := (G.mem_neighborFinset s w).mp (hWs hwW)
    let q : WellColoredPath G layer i s u :=
      { vert := fun j ↦ c ⟨j.val, by omega⟩
        color_vert := fun j ↦ hcol ⟨j.val, by omega⟩
        adj_start := fun _ ↦ by simpa [hc0] using hadj_sw
        adj_step := fun j hj ↦ hstep j (by omega)
        adj_end := fun _ ↦ by
          have h := hstep (i - 1) (by omega)
          have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (i + 1)) = ⟨i, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx, hci] at h
          exact h }
    have hq_act : IsActive q := by
      refine ⟨by simpa [q, hc0] using hwW, fun j ↦ (hno j.val j.isLt).1⟩
    have hhit : ∃ a : Fin m₀, ¬ q.InternallyDisjoint (P a) := by
      by_contra hall
      push Not at hall
      let P' : Fin (m₀ + 1) → WellColoredPath G layer i s u := fun idx ↦
        if h : idx.val < m₀ then P ⟨idx.val, h⟩ else q
      have hact' : HasActive (m₀ + 1) := by
        refine ⟨P', ?_, ?_⟩
        · intro idx
          dsimp only [P']
          split_ifs with h
          · exact hPact ⟨idx.val, h⟩
          · exact hq_act
        · intro a b hab
          dsimp only [P']
          by_cases ha : a.val < m₀ <;> by_cases hb : b.val < m₀
          · simp only [ha, hb, ↓reduceDIte]
            refine hPdisj ⟨a.val, ha⟩ ⟨b.val, hb⟩ fun heq ↦ hab ?_
            exact Fin.ext (congrArg (fun x : Fin m₀ ↦ x.val) heq)
          · simp only [ha, hb, ↓reduceDIte]
            exact WellColoredPath.internallyDisjoint_symm (hall ⟨a.val, ha⟩)
          · simp only [ha, hb, ↓reduceDIte]
            exact hall ⟨b.val, hb⟩
          · exfalso
            apply hab
            ext
            omega
      have := hm₀_max (m₀ + 1) hact'
      omega
    obtain ⟨a, ha⟩ := hhit
    rw [WellColoredPath.internallyDisjoint_iff] at ha
    push Not at ha
    obtain ⟨j, hj⟩ := ha
    have hw_j : w ∈ forwardedIdsLayer G W layer T j.val ((P a).vert j) := by
      rw [← hj]
      exact (hno j.val j.isLt).2
    have htrans := forwardedIdsLayer_subset_along_active (P a) (hPact a).2
      (a := j.val) (b := i - 1) (by omega) (by omega)
    rw [Finset.mem_biUnion]
    exact ⟨a, Finset.mem_univ a, htrans hw_j⟩
  calc (receivedIdsLayer G W layer T i u).card
      ≤ (Finset.univ.biUnion fun a : Fin m₀ ↦
          forwardedIdsLayer G W layer T (i - 1) ((P a).vert ⟨i - 1, by omega⟩)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a : Fin m₀, (forwardedIdsLayer G W layer T (i - 1)
          ((P a).vert ⟨i - 1, by omega⟩)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin m₀, T (i - 1) :=
        Finset.sum_le_sum fun a _ ↦ card_forwardedIdsLayer_le G W layer T (i - 1) _
    _ = m₀ * T (i - 1) := by simp
    _ ≤ maxDisjointPaths G layer i s u * T (i - 1) := Nat.mul_le_mul_right _ hm₀_le_rho

end LemmaFour

/-! ### Lemma 6 (`lem_paths_from_B`): Pigeonhole path avoidance -/

section LemmaSix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pigeonhole path avoidance: if `|F| < maxDisjointPaths G layer i s t` (`i ≥ 1`), then there
exists a well-colored path `p` from `s` to `t` whose internal vertices are disjoint from `F`. -/
theorem exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths {G : SimpleGraph V}
    {layer : V → Option ℕ} {i : ℕ} (hi : 0 < i) {s t : V} {F : Finset V}
    (hF : F.card < maxDisjointPaths G layer i s t) :
    ∃ p : WellColoredPath G layer i s t, Disjoint p.internalFinset F := by
  obtain ⟨P, hP⟩ := (hasDisjointWellColoredPaths_iff G layer i s t (F.card + 1)).mp
    ((lt_maxDisjointPaths_iff hi).mp hF)
  by_contra hnone
  push Not at hnone
  have hpick : ∀ a : Fin (F.card + 1), ∃ v : V, v ∈ (P a).internalFinset ∧ v ∈ F := by
    intro a
    exact Finset.not_disjoint_iff.mp (hnone (P a))
  choose f hfP hfF using hpick
  let g : Fin (F.card + 1) → F := fun a ↦ ⟨f a, hfF a⟩
  have hginj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hdisj := (WellColoredPath.disjoint_internalFinset_iff (P a) (P b)).mpr (hP a b hne)
    have hfeq : f a = f b := congrArg Subtype.val hab
    exact Finset.disjoint_left.mp hdisj (hfP a) (hfeq ▸ hfP b)
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- **Lemma 6** (`lem_paths_from_B`, Section 4.2 of `arXiv:2304.02360`):
Given a forbidden set `U : Finset V` and a collection of `c` well-colored paths `C` to `t` at
depth `i ≥ 1`, if `c * i + U.card < maxDisjointPaths G layer i s t`, then there exists a
well-colored path `p` from `s` to `t` internally disjoint from `U` and from every path in `C`. -/
theorem exists_wellColoredPath_avoiding_collection {G : SimpleGraph V} {layer : V → Option ℕ}
    {i c : ℕ} (hi : 0 < i) {s t : V} (U : Finset V)
    (src : Fin c → V) (C : ∀ a : Fin c, WellColoredPath G layer i (src a) t)
    (hgt : c * i + U.card < maxDisjointPaths G layer i s t) :
    ∃ p : WellColoredPath G layer i s t,
      Disjoint p.internalFinset U ∧ ∀ a : Fin c, p.InternallyDisjoint (C a) := by
  let F : Finset V := U ∪ Finset.univ.biUnion fun a : Fin c ↦ (C a).internalFinset
  have hFcard : F.card ≤ c * i + U.card := by
    calc F.card
        ≤ U.card + (Finset.univ.biUnion fun a : Fin c ↦ (C a).internalFinset).card :=
          Finset.card_union_le _ _
      _ ≤ U.card + ∑ a : Fin c, (C a).internalFinset.card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = U.card + ∑ _a : Fin c, i := by
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ (C a).card_internalFinset
      _ = c * i + U.card := by simp [add_comm]
  obtain ⟨p, hp⟩ :=
    exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths hi (lt_of_le_of_lt hFcard hgt)
  refine ⟨p, ?_, ?_⟩
  · exact Disjoint.mono_right Finset.subset_union_left hp
  · intro a
    rw [← WellColoredPath.disjoint_internalFinset_iff]
    refine Disjoint.mono_right ?_ hp
    exact (Finset.subset_biUnion_of_mem (fun x : Fin c ↦ (C x).internalFinset)
      (Finset.mem_univ a)).trans Finset.subset_union_right

end LemmaSix

/-! ### Bipartite degeneracy and long alternating path lemma -/

section BipartiteDegeneracy

variable {V : Type*}

private lemma exists_bipartite_alternating_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) {d : ℕ}
    (hdegA : ∀ a ∈ A, d ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, d ≤ (A.filter (G.Adj b)).card)
    (hAne : A.Nonempty) :
    ∀ L : ℕ, L ≤ d →
      ∃ (p : List V) (hlen : p.length = L + 1),
        p.Nodup ∧
        (∀ (j : ℕ) (hj : j < L + 1),
          if j % 2 = 0 then p[j]'(by omega) ∈ A else p[j]'(by omega) ∈ B) ∧
        (∀ (j : ℕ) (hj : j < L),
          G.Adj (p[j]'(by omega)) (p[j + 1]'(by omega))) := by
  classical
  intro L
  induction L with
  | zero =>
    intro _
    obtain ⟨a, ha⟩ := hAne
    refine ⟨[a], rfl, List.nodup_singleton a, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using ha
    · intro j hj; omega
  | succ L ih =>
    intro hL
    obtain ⟨p, hlen, hnodup, hpart, hadj⟩ := ih (by omega)
    let last : V := p[L]'(by omega)
    have hlast_mem : if L % 2 = 0 then last ∈ A else last ∈ B := hpart L (by omega)
    by_cases heven : L % 2 = 0
    · have hlastA : last ∈ A := by simpa [heven] using hlast_mem
      have hdeg : d ≤ (B.filter (G.Adj last)).card := hdegA last hlastA
      have hused : (p.toFinset ∩ B).card ≤ L := by
        have hsub : p.toFinset ∩ B ⊆ p.toFinset.erase last := by
          intro x hx
          obtain ⟨hxp, hxB⟩ := Finset.mem_inter.mp hx
          refine Finset.mem_erase.mpr ⟨?_, hxp⟩
          intro hxl
          subst hxl
          exact Finset.disjoint_left.mp hAB hlastA hxB
        have hlast_in : last ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hcard_p : p.toFinset.card = L + 1 := by
          rw [List.toFinset_card_of_nodup hnodup, hlen]
        calc (p.toFinset ∩ B).card ≤ (p.toFinset.erase last).card := Finset.card_le_card hsub
          _ = p.toFinset.card - 1 := Finset.card_erase_of_mem hlast_in
          _ = L := by omega
      have hdiff_ne : ((B.filter (G.Adj last)) \ (p.toFinset ∩ B)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : B.filter (G.Adj last) ⊆ p.toFinset ∩ B :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := Finset.card_le_card hsub
        omega
      obtain ⟨nxt, hnxt⟩ := hdiff_ne
      obtain ⟨hnxt_flt, hnxt_not⟩ := Finset.mem_sdiff.mp hnxt
      obtain ⟨hnxtB, hadj_last⟩ := Finset.mem_filter.mp hnxt_flt
      have hnxt_not_p : nxt ∉ p := by
        intro hmem
        exact hnxt_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hmem, hnxtB⟩)
      refine ⟨p ++ [nxt], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton nxt, fun x hx y hy hxy ↦ ?_⟩
        exact hnxt_not_p (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)
      · intro j hj
        by_cases hjl : j < L + 1
        · rw [List.getElem_append_left (by omega)]
          exact hpart j hjl
        · have hjeq : j = L + 1 := by omega
          subst hjeq
          have hodd : ¬ ((L + 1) % 2 = 0) := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hodd, ↓reduceIte, hlen, Nat.sub_self, List.getElem_singleton]
          exact hnxtB
      · intro j hj
        by_cases hjl : j < L
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hadj j hjl
        · have hjeq : j = L := by omega
          subst hjeq
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_singleton]
          exact hadj_last
    · have hlastB : last ∈ B := by simpa [heven] using hlast_mem
      have hdeg : d ≤ (A.filter (G.Adj last)).card := hdegB last hlastB
      have hused : (p.toFinset ∩ A).card ≤ L := by
        have hsub : p.toFinset ∩ A ⊆ p.toFinset.erase last := by
          intro x hx
          obtain ⟨hxp, hxA⟩ := Finset.mem_inter.mp hx
          refine Finset.mem_erase.mpr ⟨?_, hxp⟩
          intro hxl
          subst hxl
          exact Finset.disjoint_right.mp hAB hlastB hxA
        have hlast_in : last ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hcard_p : p.toFinset.card = L + 1 := by
          rw [List.toFinset_card_of_nodup hnodup, hlen]
        calc (p.toFinset ∩ A).card ≤ (p.toFinset.erase last).card := Finset.card_le_card hsub
          _ = p.toFinset.card - 1 := Finset.card_erase_of_mem hlast_in
          _ = L := by omega
      have hdiff_ne : ((A.filter (G.Adj last)) \ (p.toFinset ∩ A)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : A.filter (G.Adj last) ⊆ p.toFinset ∩ A :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := Finset.card_le_card hsub
        omega
      obtain ⟨nxt, hnxt⟩ := hdiff_ne
      obtain ⟨hnxt_flt, hnxt_not⟩ := Finset.mem_sdiff.mp hnxt
      obtain ⟨hnxtA, hadj_last⟩ := Finset.mem_filter.mp hnxt_flt
      have hnxt_not_p : nxt ∉ p := by
        intro hmem
        exact hnxt_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hmem, hnxtA⟩)
      refine ⟨p ++ [nxt], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton nxt, fun x hx y hy hxy ↦ ?_⟩
        exact hnxt_not_p (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)
      · intro j hj
        by_cases hjl : j < L + 1
        · rw [List.getElem_append_left (by omega)]
          exact hpart j hjl
        · have hjeq : j = L + 1 := by omega
          subst hjeq
          have hev : (L + 1) % 2 = 0 := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hev, ↓reduceIte, hlen, Nat.sub_self, List.getElem_singleton]
          exact hnxtA
      · intro j hj
        by_cases hjl : j < L
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hadj j hjl
        · have hjeq : j = L := by omega
          subst hjeq
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_singleton]
          exact hadj_last

/-- Bipartite degeneracy edge bound (used for Lemma 5 `lem_i1` at `m = 5`, and for `C_8`/`C_{10}`
in `SmallCycles.lean` at `m = 3, 4`): if `A` and `B` are disjoint vertex sets, `uA ∉ A ∪ B` is
adjacent to all of `A`, and no vertex of `A` lies in a `(2 * m + 2)`-cycle (`m ≥ 1`), then the
number of edges between `A` and `B` is at most `(2 * m - 1) * (|A| + |B|)`. -/
theorem bipartite_edges_le_of_no_apex_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) {uA : V}
    (huAA : uA ∉ A) (huAB : uA ∉ B) (hadjA : ∀ a ∈ A, G.Adj uA a)
    {m : ℕ} (hm : 1 ≤ m) (hnoC : ∀ a ∈ A, ¬ InCycle G (2 * m + 2) a) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card ≤ (2 * m - 1) * (A.card + B.card) := by
  classical
  suffices h : ∀ N : ℕ, ∀ A' B' : Finset V,
      A' ⊆ A → B' ⊆ B → A'.card + B'.card ≤ N →
      ∑ a ∈ A', (B'.filter (G.Adj a)).card ≤ (2 * m - 1) * (A'.card + B'.card) by
    exact h (A.card + B.card) A B Subset.rfl Subset.rfl le_rfl
  intro N
  induction N with
  | zero =>
    intro A' B' _ _ hN
    have hA0 : A' = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    simp
  | succ N ih =>
    intro A' B' hA' hB' hN
    by_cases hAemp : A' = ∅
    · subst hAemp; simp
    · have hA'ne : A'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
      have hAB' : Disjoint A' B' := Disjoint.mono hA' hB' hAB
      have hex_low : (∃ a ∈ A', (B'.filter (G.Adj a)).card ≤ 2 * m - 1) ∨
          (∃ b ∈ B', (A'.filter (G.Adj b)).card ≤ 2 * m - 1) := by
        by_contra hhigh
        push Not at hhigh
        obtain ⟨hhighA, hhighB⟩ := hhigh
        have hdegA : ∀ a ∈ A', 2 * m ≤ (B'.filter (G.Adj a)).card := fun a ha ↦ by
          have := hhighA a ha; omega
        have hdegB : ∀ b ∈ B', 2 * m ≤ (A'.filter (G.Adj b)).card := fun b hb ↦ by
          have := hhighB b hb; omega
        obtain ⟨p, hlen, hnodup, hpart, hadj⟩ :=
          exists_bipartite_alternating_path hAB' hdegA hdegB hA'ne (2 * m) le_rfl
        have hp0A : p[0]'(by omega) ∈ A := hA' (by simpa using hpart 0 (by omega))
        have hplastA : p[2 * m]'(by omega) ∈ A := by
          have h := hpart (2 * m) (by omega)
          have hev : (2 * m) % 2 = 0 := by omega
          exact hA' (by simpa [hev] using h)
        have huA_not_p : uA ∉ p := by
          intro hmem
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hpj := hpart j (by omega)
          split_ifs at hpj
          · exact huAA (hA' hpj)
          · exact huAB (hB' hpj)
        let L : List V := uA :: p
        have hLlen : L.length = 2 * m + 2 := by simp [L, hlen]
        have hLnodup : L.Nodup := List.nodup_cons.mpr ⟨huA_not_p, hnodup⟩
        have hLadj : ∀ i : Fin L.length,
            G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩) := by
          intro i
          have hilt := i.isLt
          rw [List.get_eq_getElem, List.get_eq_getElem]
          by_cases hi0 : i.val = 0
          · have hmod : (i.val + 1) % L.length = 1 := by
              rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod]
            simp only [hi0, L, List.getElem_cons_zero, List.getElem_cons_succ]
            exact hadjA _ hp0A
          · by_cases hilast : i.val + 1 = L.length
            · have hmod : (i.val + 1) % L.length = 0 := by rw [hilast, Nat.mod_self]
              have hival : i.val = 2 * m + 1 := by omega
              simp only [hmod]
              simp only [hival, L, List.getElem_cons_zero, List.getElem_cons_succ]
              exact (hadjA _ hplastA).symm
            · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              simp only [hmod]
              simp only [hk, L, List.getElem_cons_succ]
              exact hadj k (by omega)
        have hin : InCycle G (2 * m + 2) (p[0]'(by omega)) :=
          inCycle_of_list L (by omega) hLlen hLnodup hLadj (by simp [L])
        exact hnoC _ hp0A hin
      rcases hex_low with ⟨a₀, ha₀, hdeg₀⟩ | ⟨b₀, hb₀, hdeg₀⟩
      · have hcard_er : (A'.erase a₀).card + B'.card ≤ N := by
          have := Finset.card_erase_of_mem ha₀
          have : 1 ≤ A'.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
          omega
        have hih := ih (A'.erase a₀) B' ((Finset.erase_subset a₀ A').trans hA') hB' hcard_er
        have hsum_eq : ∑ a ∈ A', (B'.filter (G.Adj a)).card =
            (B'.filter (G.Adj a₀)).card + ∑ a ∈ A'.erase a₀, (B'.filter (G.Adj a)).card :=
          (Finset.add_sum_erase A' (fun a ↦ (B'.filter (G.Adj a)).card) ha₀).symm
        have hcard_eq : A'.card = (A'.erase a₀).card + 1 :=
          (Finset.card_erase_add_one ha₀).symm
        rw [hsum_eq, hcard_eq]
        calc (B'.filter (G.Adj a₀)).card + ∑ a ∈ A'.erase a₀, (B'.filter (G.Adj a)).card
            ≤ (2 * m - 1) + (2 * m - 1) * ((A'.erase a₀).card + B'.card) :=
              Nat.add_le_add hdeg₀ hih
          _ = (2 * m - 1) * ((A'.erase a₀).card + 1 + B'.card) := by ring
      · have hcard_er : A'.card + (B'.erase b₀).card ≤ N := by
          have := Finset.card_erase_of_mem hb₀
          have : 1 ≤ B'.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
          omega
        have hih := ih A' (B'.erase b₀) hA' ((Finset.erase_subset b₀ B').trans hB') hcard_er
        have hdouble : ∑ a ∈ A', (B'.filter (G.Adj a)).card =
            (A'.filter (G.Adj b₀)).card +
              ∑ a ∈ A', ((B'.erase b₀).filter (G.Adj a)).card := by
          have hstep : ∀ a ∈ A', (B'.filter (G.Adj a)).card =
              (if G.Adj b₀ a then 1 else 0) + ((B'.erase b₀).filter (G.Adj a)).card := by
            intro a _
            by_cases hadj : G.Adj a b₀
            · have hba : G.Adj b₀ a := hadj.symm
              have hmem : b₀ ∈ B'.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hb₀, hadj⟩
              have her : (B'.filter (G.Adj a)).erase b₀ = (B'.erase b₀).filter (G.Adj a) := by
                ext x; simp [and_assoc]
              simp only [hba, ↓reduceIte, ← her]
              rw [add_comm, Finset.card_erase_add_one hmem]
            · have hnba : ¬ G.Adj b₀ a := fun h ↦ hadj h.symm
              have her : B'.filter (G.Adj a) = (B'.erase b₀).filter (G.Adj a) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hxB, hxadj⟩
                  exact ⟨⟨fun h ↦ hadj (h ▸ hxadj), hxB⟩, hxadj⟩
                · rintro ⟨⟨_, hxB⟩, hxadj⟩
                  exact ⟨hxB, hxadj⟩
              simp [hnba, her]
          calc ∑ a ∈ A', (B'.filter (G.Adj a)).card
              = ∑ a ∈ A', ((if G.Adj b₀ a then 1 else 0) +
                  ((B'.erase b₀).filter (G.Adj a)).card) := Finset.sum_congr rfl hstep
            _ = (∑ a ∈ A', if G.Adj b₀ a then 1 else 0) +
                  ∑ a ∈ A', ((B'.erase b₀).filter (G.Adj a)).card := Finset.sum_add_distrib
            _ = (A'.filter (G.Adj b₀)).card +
                  ∑ a ∈ A', ((B'.erase b₀).filter (G.Adj a)).card := by
                rw [Finset.card_filter]
        have hcard_eq : B'.card = (B'.erase b₀).card + 1 :=
          (Finset.card_erase_add_one hb₀).symm
        rw [hdouble, hcard_eq]
        calc (A'.filter (G.Adj b₀)).card + ∑ a ∈ A', ((B'.erase b₀).filter (G.Adj a)).card
            ≤ (2 * m - 1) + (2 * m - 1) * (A'.card + (B'.erase b₀).card) :=
              Nat.add_le_add hdeg₀ hih
          _ = (2 * m - 1) * (A'.card + ((B'.erase b₀).card + 1)) := by ring

end BipartiteDegeneracy

/-! ### Reusable cycle-gluing constructors -/

section CycleGluing

variable {V : Type*}

/-- **Cycle Shape 1**: Two internally disjoint well-colored paths `p, q` from `s` to `t` of
depth `i ≥ 1` (with `layer s = none` and `layer t = some i`) form a `(2 * i + 2)`-cycle
containing `s`. -/
theorem inCycle_two_disjoint_paths {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    (hi : 1 ≤ i) {s t : V} (hs : layer s = none) (ht : layer t = some i)
    (p q : WellColoredPath G layer i s t) (hdisj : p.InternallyDisjoint q) :
    InCycle G (2 * i + 2) s := by
  let f : Fin (2 * i + 2) → V := fun r ↦
    if h0 : r.val = 0 then s
    else if h1 : r.val ≤ i then p.vert ⟨r.val - 1, by omega⟩
    else if h2 : r.val = i + 1 then t
    else q.vert ⟨2 * i + 1 - r.val, by omega⟩
  have hf0 : ∀ r : Fin (2 * i + 2), r.val = 0 → f r = s := fun r hr ↦ by
    dsimp only [f]; simp only [hr, ↓reduceDIte]
  have hf1 : ∀ (r : Fin (2 * i + 2)) (_ : 1 ≤ r.val) (_ : r.val ≤ i),
      f r = p.vert ⟨r.val - 1, by omega⟩ := fun r _ _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf2 : ∀ r : Fin (2 * i + 2), r.val = i + 1 → f r = t := fun r _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf3 : ∀ (r : Fin (2 * i + 2)) (_ : i + 2 ≤ r.val),
      f r = q.vert ⟨2 * i + 1 - r.val, by omega⟩ := fun r _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hinj : Function.Injective f := by
    intro a b hab
    have halt := a.isLt
    have hblt := b.isLt
    have hc := congrArg layer hab
    ext
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · omega
    · rw [hf0 a ha0, hs] at hc
      by_cases hb1 : b.val ≤ i
      · rw [hf1 b (by omega) hb1, p.color_vert] at hc; cases hc
      · by_cases hb2 : b.val = i + 1
        · rw [hf2 b hb2, ht] at hc; cases hc
        · rw [hf3 b (by omega), q.color_vert] at hc; cases hc
    · rw [hf0 b hb0, hs] at hc
      by_cases ha1 : a.val ≤ i
      · rw [hf1 a (by omega) ha1, p.color_vert] at hc; cases hc
      · by_cases ha2 : a.val = i + 1
        · rw [hf2 a ha2, ht] at hc; cases hc
        · rw [hf3 a (by omega), q.color_vert] at hc; cases hc
    · by_cases ha1 : a.val ≤ i <;> by_cases hb1 : b.val ≤ i
      · rw [hf1 a (by omega) ha1, hf1 b (by omega) hb1, p.color_vert, p.color_vert] at hc
        have := Option.some.inj hc; dsimp only at this; omega
      · by_cases hb2 : b.val = i + 1
        · rw [hf1 a (by omega) ha1, hf2 b hb2, p.color_vert, ht] at hc
          have := Option.some.inj hc; dsimp only at this; omega
        · exfalso
          rw [hf1 a (by omega) ha1, hf3 b (by omega)] at hab
          exact (p.internallyDisjoint_iff_forall_ne q).mp hdisj _ _ hab
      · by_cases ha2 : a.val = i + 1
        · rw [hf2 a ha2, hf1 b (by omega) hb1, ht, p.color_vert] at hc
          have := Option.some.inj hc; dsimp only at this; omega
        · exfalso
          rw [hf3 a (by omega), hf1 b (by omega) hb1] at hab
          exact (p.internallyDisjoint_iff_forall_ne q).mp hdisj _ _ hab.symm
      · by_cases ha2 : a.val = i + 1 <;> by_cases hb2 : b.val = i + 1
        · omega
        · rw [hf2 a ha2, hf3 b (by omega), ht, q.color_vert] at hc
          have := Option.some.inj hc; dsimp only at this; omega
        · rw [hf3 a (by omega), hf2 b hb2, q.color_vert, ht] at hc
          have := Option.some.inj hc; dsimp only at this; omega
        · rw [hf3 a (by omega), hf3 b (by omega), q.color_vert, q.color_vert] at hc
          have := Option.some.inj hc; dsimp only at this; omega
  have hadj : ∀ r : Fin (2 * i + 2),
      G.Adj (f r) (f ⟨(r.val + 1) % (2 * i + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have hrlt := r.isLt
    by_cases hr0 : r.val = 0
    · have hmod : (r.val + 1) % (2 * i + 2) = 1 := by
        rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hf0 r hr0,
        hf1 ⟨(r.val + 1) % (2 * i + 2), _⟩ (by dsimp only; omega) (by dsimp only; omega)]
      have hidx : (⟨(r.val + 1) % (2 * i + 2) - 1, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]; exact p.adj_start (by omega)
    · by_cases hr1 : r.val < i
      · have hmod : (r.val + 1) % (2 * i + 2) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hf1 r (by omega) (by omega),
          hf1 ⟨(r.val + 1) % (2 * i + 2), _⟩ (by dsimp only; omega) (by dsimp only; omega)]
        have hstep := p.adj_step (r.val - 1) (by omega)
        have hidx : (⟨(r.val + 1) % (2 * i + 2) - 1, by omega⟩ : Fin i) =
            ⟨r.val - 1 + 1, by omega⟩ := by ext; dsimp only; omega
        rwa [hidx]
      · by_cases hri : r.val = i
        · have hmod : (r.val + 1) % (2 * i + 2) = i + 1 := by
            rw [hri]; exact Nat.mod_eq_of_lt (by omega)
          rw [hf1 r (by omega) (by omega), hf2 ⟨(r.val + 1) % (2 * i + 2), _⟩ hmod]
          have hidx : (⟨r.val - 1, by omega⟩ : Fin i) = ⟨i - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx]; exact p.adj_end (by omega)
        · by_cases hri1 : r.val = i + 1
          · have hmod : (r.val + 1) % (2 * i + 2) = i + 2 := by
              rw [hri1]; exact Nat.mod_eq_of_lt (by omega)
            rw [hf2 r hri1, hf3 ⟨(r.val + 1) % (2 * i + 2), _⟩ (by dsimp only; omega)]
            have hidx : (⟨2 * i + 1 - (r.val + 1) % (2 * i + 2), by omega⟩ : Fin i) =
                ⟨i - 1, by omega⟩ := by ext; dsimp only; omega
            rw [hidx]; exact (q.adj_end (by omega)).symm
          · by_cases hlast : r.val = 2 * i + 1
            · have hmod : (r.val + 1) % (2 * i + 2) = 0 := by
                rw [hlast]; exact Nat.mod_self _
              rw [hf3 r (by omega), hf0 ⟨(r.val + 1) % (2 * i + 2), _⟩ hmod]
              have hidx : (⟨2 * i + 1 - r.val, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
                ext; dsimp only; omega
              rw [hidx]; exact (q.adj_start (by omega)).symm
            · have hmod : (r.val + 1) % (2 * i + 2) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hf3 r (by omega), hf3 ⟨(r.val + 1) % (2 * i + 2), _⟩ (by dsimp only; omega)]
              have hstep := q.adj_step (2 * i - r.val) (by omega)
              have hidx1 : (⟨2 * i + 1 - r.val, by omega⟩ : Fin i) =
                  ⟨2 * i - r.val + 1, by omega⟩ := by ext; dsimp only; omega
              have hidx2 : (⟨2 * i + 1 - (r.val + 1) % (2 * i + 2), by omega⟩ : Fin i) =
                  ⟨2 * i - r.val, by omega⟩ := by ext; dsimp only; omega
              rw [hidx1, hidx2]
              exact hstep.symm
  exact inCycle_of_copy (cycleCopyOfFn (by omega) f hinj hadj)
    ⟨⟨0, by omega⟩, by rw [cycleCopyOfFn_apply, hf0 ⟨0, by omega⟩ rfl]⟩

/-- **Cycle Shape 2**: Two distinct sources `s₁ ≠ s₂` adjacent to `u0` (`layer u0 = some 0`,
`layer s₁ = layer s₂ = none`) with internally disjoint well-colored paths `p, q` of depth
`i ≥ 1` to `t` (`layer t = some i`) that both avoid `u0` form a `(2 * i + 4)`-cycle containing
`s₁`. -/
theorem inCycle_two_sources_disjoint_paths {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    (hi : 1 ≤ i) {u0 s₁ s₂ t : V} (hne : s₁ ≠ s₂)
    (hu0 : layer u0 = some 0) (hs₁ : layer s₁ = none) (hs₂ : layer s₂ = none)
    (ht : layer t = some i) (hadj₁ : G.Adj u0 s₁) (hadj₂ : G.Adj u0 s₂)
    (p : WellColoredPath G layer i s₁ t) (q : WellColoredPath G layer i s₂ t)
    (hdisj : p.InternallyDisjoint q)
    (hpu0 : p.vert ⟨0, by omega⟩ ≠ u0) (hqu0 : q.vert ⟨0, by omega⟩ ≠ u0) :
    InCycle G (2 * i + 4) s₁ := by
  let f : Fin (2 * i + 4) → V := fun r ↦
    if h0 : r.val = 0 then u0
    else if h1 : r.val = 1 then s₁
    else if h2 : r.val ≤ i + 1 then p.vert ⟨r.val - 2, by omega⟩
    else if h3 : r.val = i + 2 then t
    else if h4 : r.val ≤ 2 * i + 2 then q.vert ⟨2 * i + 2 - r.val, by omega⟩
    else s₂
  have hf0 : ∀ r : Fin (2 * i + 4), r.val = 0 → f r = u0 := fun r hr ↦ by
    dsimp only [f]; simp only [hr, ↓reduceDIte]
  have hf1 : ∀ r : Fin (2 * i + 4), r.val = 1 → f r = s₁ := fun r _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf2 : ∀ (r : Fin (2 * i + 4)) (_ : 2 ≤ r.val) (_ : r.val ≤ i + 1),
      f r = p.vert ⟨r.val - 2, by omega⟩ := fun r _ _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf3 : ∀ r : Fin (2 * i + 4), r.val = i + 2 → f r = t := fun r _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf4 : ∀ (r : Fin (2 * i + 4)) (_ : i + 3 ≤ r.val) (_ : r.val ≤ 2 * i + 2),
      f r = q.vert ⟨2 * i + 2 - r.val, by omega⟩ := fun r _ _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf5 : ∀ r : Fin (2 * i + 4), r.val = 2 * i + 3 → f r = s₂ := fun r _ ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | omega
  have hnone_iff : ∀ r : Fin (2 * i + 4), layer (f r) = none ↔ r.val = 1 ∨ r.val = 2 * i + 3 := by
    intro r
    have hr := r.isLt
    constructor
    · intro h
      by_cases h0 : r.val = 0
      · rw [hf0 r h0, hu0] at h; cases h
      · by_cases h1 : r.val = 1
        · exact Or.inl h1
        · by_cases h2 : r.val ≤ i + 1
          · rw [hf2 r (by omega) h2, p.color_vert] at h; cases h
          · by_cases h3 : r.val = i + 2
            · rw [hf3 r h3, ht] at h; cases h
            · by_cases h4 : r.val ≤ 2 * i + 2
              · rw [hf4 r (by omega) h4, q.color_vert] at h; cases h
              · exact Or.inr (by omega)
    · rintro (h | h)
      · rw [hf1 r h, hs₁]
      · rw [hf5 r h, hs₂]
  have hinj : Function.Injective f := by
    intro a b hab
    have halt := a.isLt
    have hblt := b.isLt
    have hc := congrArg layer hab
    by_cases ha_none : layer (f a) = none
    · have hb_none : layer (f b) = none := hc.symm.trans ha_none
      rcases (hnone_iff a).mp ha_none with ha1 | ha2 <;>
        rcases (hnone_iff b).mp hb_none with hb1 | hb2
      · ext; omega
      · exfalso; rw [hf1 a ha1, hf5 b hb2] at hab; exact hne hab
      · exfalso; rw [hf5 a ha2, hf1 b hb1] at hab; exact hne hab.symm
      · ext; omega
    · have hb_none : layer (f b) ≠ none := fun h ↦ ha_none (hc.trans h)
      have ha1 : a.val ≠ 1 := fun h ↦ ha_none (by rw [hf1 a h, hs₁])
      have ha5 : a.val ≠ 2 * i + 3 := fun h ↦ ha_none (by rw [hf5 a h, hs₂])
      have hb1 : b.val ≠ 1 := fun h ↦ hb_none (by rw [hf1 b h, hs₁])
      have hb5 : b.val ≠ 2 * i + 3 := fun h ↦ hb_none (by rw [hf5 b h, hs₂])
      ext
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · omega
      · by_cases hb2 : b.val ≤ i + 1
        · rw [hf0 a ha0, hu0, hf2 b (by omega) hb2, p.color_vert] at hc
          have hb_eq : b.val = 2 := by have := Option.some.inj hc; dsimp only at this; omega
          exfalso
          rw [hf0 a ha0, hf2 b (by omega) hb2] at hab
          have hidx : (⟨b.val - 2, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hab
          exact hpu0 hab.symm
        · by_cases hb3 : b.val = i + 2
          · rw [hf0 a ha0, hu0, hf3 b hb3, ht] at hc
            have := Option.some.inj hc; omega
          · rw [hf0 a ha0, hu0, hf4 b (by omega) (by omega), q.color_vert] at hc
            have hb_eq : b.val = 2 * i + 2 := by
              have := Option.some.inj hc; dsimp only at this; omega
            exfalso
            rw [hf0 a ha0, hf4 b (by omega) (by omega)] at hab
            have hidx : (⟨2 * i + 2 - b.val, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at hab
            exact hqu0 hab.symm
      · by_cases ha2 : a.val ≤ i + 1
        · rw [hf2 a (by omega) ha2, p.color_vert, hf0 b hb0, hu0] at hc
          have ha_eq : a.val = 2 := by have := Option.some.inj hc; dsimp only at this; omega
          exfalso
          rw [hf2 a (by omega) ha2, hf0 b hb0] at hab
          have hidx : (⟨a.val - 2, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hab
          exact hpu0 hab
        · by_cases ha3 : a.val = i + 2
          · rw [hf3 a ha3, ht, hf0 b hb0, hu0] at hc
            have := Option.some.inj hc; omega
          · rw [hf4 a (by omega) (by omega), q.color_vert, hf0 b hb0, hu0] at hc
            have ha_eq : a.val = 2 * i + 2 := by
              have := Option.some.inj hc; dsimp only at this; omega
            exfalso
            rw [hf4 a (by omega) (by omega), hf0 b hb0] at hab
            have hidx : (⟨2 * i + 2 - a.val, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at hab
            exact hqu0 hab
      · by_cases ha2 : a.val ≤ i + 1 <;> by_cases hb2 : b.val ≤ i + 1
        · rw [hf2 a (by omega) ha2, p.color_vert, hf2 b (by omega) hb2, p.color_vert] at hc
          have := Option.some.inj hc; dsimp only at this; omega
        · by_cases hb3 : b.val = i + 2
          · rw [hf2 a (by omega) ha2, p.color_vert, hf3 b hb3, ht] at hc
            have := Option.some.inj hc; dsimp only at this; omega
          · exfalso
            rw [hf2 a (by omega) ha2, hf4 b (by omega) (by omega)] at hab
            exact (p.internallyDisjoint_iff_forall_ne q).mp hdisj _ _ hab
        · by_cases ha3 : a.val = i + 2
          · rw [hf3 a ha3, ht, hf2 b (by omega) hb2, p.color_vert] at hc
            have := Option.some.inj hc; dsimp only at this; omega
          · exfalso
            rw [hf4 a (by omega) (by omega), hf2 b (by omega) hb2] at hab
            exact (p.internallyDisjoint_iff_forall_ne q).mp hdisj _ _ hab.symm
        · by_cases ha3 : a.val = i + 2 <;> by_cases hb3 : b.val = i + 2
          · omega
          · rw [hf3 a ha3, ht, hf4 b (by omega) (by omega), q.color_vert] at hc
            have := Option.some.inj hc; dsimp only at this; omega
          · rw [hf4 a (by omega) (by omega), q.color_vert, hf3 b hb3, ht] at hc
            have := Option.some.inj hc; dsimp only at this; omega
          · rw [hf4 a (by omega) (by omega), q.color_vert,
              hf4 b (by omega) (by omega), q.color_vert] at hc
            have := Option.some.inj hc; dsimp only at this; omega
  have hadj : ∀ r : Fin (2 * i + 4),
      G.Adj (f r) (f ⟨(r.val + 1) % (2 * i + 4), Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have hrlt := r.isLt
    by_cases hr0 : r.val = 0
    · have hmod : (r.val + 1) % (2 * i + 4) = 1 := by
        rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hf0 r hr0, hf1 ⟨(r.val + 1) % (2 * i + 4), _⟩ hmod]
      exact hadj₁
    · by_cases hr1 : r.val = 1
      · have hmod : (r.val + 1) % (2 * i + 4) = 2 := by
          rw [hr1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hf1 r hr1, hf2 ⟨(r.val + 1) % (2 * i + 4), _⟩
          (by dsimp only; omega) (by dsimp only; omega)]
        have hidx : (⟨(r.val + 1) % (2 * i + 4) - 2, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx]; exact p.adj_start (by omega)
      · by_cases hr2 : r.val < i + 1
        · have hmod : (r.val + 1) % (2 * i + 4) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hf2 r (by omega) (by omega),
            hf2 ⟨(r.val + 1) % (2 * i + 4), _⟩ (by dsimp only; omega) (by dsimp only; omega)]
          have hstep := p.adj_step (r.val - 2) (by omega)
          have hidx : (⟨(r.val + 1) % (2 * i + 4) - 2, by omega⟩ : Fin i) =
              ⟨r.val - 2 + 1, by omega⟩ := by ext; dsimp only; omega
          rwa [hidx]
        · by_cases hr3 : r.val = i + 1
          · have hmod : (r.val + 1) % (2 * i + 4) = i + 2 := by
              rw [hr3]; exact Nat.mod_eq_of_lt (by omega)
            rw [hf2 r (by omega) (by omega), hf3 ⟨(r.val + 1) % (2 * i + 4), _⟩ hmod]
            have hidx : (⟨r.val - 2, by omega⟩ : Fin i) = ⟨i - 1, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx]; exact p.adj_end (by omega)
          · by_cases hr4 : r.val = i + 2
            · have hmod : (r.val + 1) % (2 * i + 4) = i + 3 := by
                rw [hr4]; exact Nat.mod_eq_of_lt (by omega)
              rw [hf3 r hr4, hf4 ⟨(r.val + 1) % (2 * i + 4), _⟩
                (by dsimp only; omega) (by dsimp only; omega)]
              have hidx : (⟨2 * i + 2 - (r.val + 1) % (2 * i + 4), by omega⟩ : Fin i) =
                  ⟨i - 1, by omega⟩ := by ext; dsimp only; omega
              rw [hidx]; exact (q.adj_end (by omega)).symm
            · by_cases hr5 : r.val < 2 * i + 2
              · have hmod : (r.val + 1) % (2 * i + 4) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hf4 r (by omega) (by omega),
                  hf4 ⟨(r.val + 1) % (2 * i + 4), _⟩
                    (by dsimp only; omega) (by dsimp only; omega)]
                have hstep := q.adj_step (2 * i + 1 - r.val) (by omega)
                have hidx1 : (⟨2 * i + 2 - r.val, by omega⟩ : Fin i) =
                    ⟨2 * i + 1 - r.val + 1, by omega⟩ := by ext; dsimp only; omega
                have hidx2 : (⟨2 * i + 2 - (r.val + 1) % (2 * i + 4), by omega⟩ : Fin i) =
                    ⟨2 * i + 1 - r.val, by omega⟩ := by ext; dsimp only; omega
                rw [hidx1, hidx2]; exact hstep.symm
              · by_cases hr6 : r.val = 2 * i + 2
                · have hmod : (r.val + 1) % (2 * i + 4) = 2 * i + 3 := by
                    rw [hr6]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hf4 r (by omega) (by omega), hf5 ⟨(r.val + 1) % (2 * i + 4), _⟩ hmod]
                  have hidx : (⟨2 * i + 2 - r.val, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
                    ext; dsimp only; omega
                  rw [hidx]; exact (q.adj_start (by omega)).symm
                · have hlast : r.val = 2 * i + 3 := by omega
                  have hmod : (r.val + 1) % (2 * i + 4) = 0 := by
                    rw [hlast]; exact Nat.mod_self _
                  rw [hf5 r hlast, hf0 ⟨(r.val + 1) % (2 * i + 4), _⟩ hmod]
                  exact hadj₂.symm
  exact inCycle_of_copy (cycleCopyOfFn (by omega) f hinj hadj)
    ⟨⟨1, by omega⟩, by rw [cycleCopyOfFn_apply, hf1 ⟨1, by omega⟩ rfl]⟩

/-- **Cycle Shape 3**: A well-colored path `p` from `s` (`layer s = none`, adjacent to `u 0`) to
`u i` avoiding the well-colored arc `u 0, u 1, ..., u (i - 1)` forms a `(2 * i + 2)`-cycle
containing `s`. -/
theorem inCycle_single_path_and_cycle_arc {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    (hi : 1 ≤ i) {s : V} (hs : layer s = none) (u : Fin (i + 1) → V)
    (hu_col : ∀ j : Fin (i + 1), layer (u j) = some j.val)
    (hu_adj : ∀ (j : ℕ) (h : j < i), G.Adj (u ⟨j, by omega⟩) (u ⟨j + 1, by omega⟩))
    (hadj_s : G.Adj s (u 0))
    (p : WellColoredPath G layer i s (u ⟨i, by omega⟩))
    (havoid : ∀ j : Fin i, p.vert j ≠ u ⟨j.val, by omega⟩) :
    InCycle G (2 * i + 2) s := by
  let q : WellColoredPath G layer i s (u ⟨i, by omega⟩) :=
    { vert := fun j ↦ u ⟨j.val, by omega⟩
      color_vert := fun j ↦ hu_col ⟨j.val, by omega⟩
      adj_start := fun _ ↦ hadj_s
      adj_step := fun j hj ↦ hu_adj j (by omega)
      adj_end := fun _ ↦ by
        have h := hu_adj (i - 1) (by omega)
        have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (i + 1)) = ⟨i, by omega⟩ := by
          ext; dsimp only; omega
        rwa [hidx] at h }
  exact inCycle_two_disjoint_paths hi hs (hu_col ⟨i, by omega⟩) p q
    ((WellColoredPath.internallyDisjoint_iff p q).mpr havoid)

/-- **Cycle Shape 4** (Section 4.5, looking for `C_{12}` under `C_{14}`-freeness):
Given a well-colored `2k`-cycle `f` (`k ≥ 2`), a source `s` (`col s = none`) adjacent to `f 0`,
an index `1 ≤ i < k`, and a well-colored path `p` from `s` to `f i` with `p.vert 0 ≠ f 0`,
the closed walk `(s, p.vert 0, ..., p.vert (i - 1), f i, f (i + 1), ..., f (2k - 1), f 0)` is a
`(2 * k + 2)`-cycle containing `s`. -/
theorem inCycle_detour_and_cycle {G : SimpleGraph V} {k i : ℕ} (hk : 2 ≤ k)
    (hi0 : 1 ≤ i) (hik : i < k)
    {col : V → Option (Fin (2 * k))}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (hcol : ∀ j : Fin (2 * k), col (f j) = some j)
    {s : V} (hs : col s = none) (hadj_s : G.Adj s (f ⟨0, by omega⟩))
    (p : WellColoredPath G (leftLayer k col) i s (f ⟨i, by omega⟩))
    (hp0 : p.vert ⟨0, by omega⟩ ≠ f ⟨0, by omega⟩) :
    InCycle G (2 * k + 2) s := by
  let g : Fin (2 * k + 2) → V := fun r ↦
    if h0 : r.val = 0 then s
    else if h1 : r.val ≤ i then p.vert ⟨r.val - 1, by omega⟩
    else if h2 : r.val ≤ 2 * k then f ⟨r.val - 1, by omega⟩
    else f ⟨0, by omega⟩
  have hg0 : ∀ r : Fin (2 * k + 2), r.val = 0 → g r = s := fun r hr ↦ by
    dsimp only [g]; simp only [hr, ↓reduceDIte]
  have hg1 : ∀ (r : Fin (2 * k + 2)) (_ : 1 ≤ r.val) (_ : r.val ≤ i),
      g r = p.vert ⟨r.val - 1, by omega⟩ := fun r _ _ ↦ by
    dsimp only [g]; split_ifs <;> first | rfl | omega
  have hg2 : ∀ (r : Fin (2 * k + 2)) (_ : i + 1 ≤ r.val) (_ : r.val ≤ 2 * k),
      g r = f ⟨r.val - 1, by omega⟩ := fun r _ _ ↦ by
    dsimp only [g]; split_ifs <;> first | rfl | omega
  have hg3 : ∀ r : Fin (2 * k + 2), r.val = 2 * k + 1 → g r = f ⟨0, by omega⟩ := fun r _ ↦ by
    dsimp only [g]; split_ifs <;> first | rfl | omega
  have hp_col : ∀ j : Fin i, col (p.vert j) = some ⟨j.val, by omega⟩ := by
    intro j
    have hl := (leftLayer_eq_some_iff (by omega)).mp (p.color_vert j)
    obtain ⟨j', hj', hval⟩ := hl
    have : j' = ⟨j.val, by omega⟩ := Fin.ext hval
    rwa [this] at hj'
  have hinj : Function.Injective g := by
    intro a b hab
    have halt := a.isLt
    have hblt := b.isLt
    have hc := congrArg col hab
    ext
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · omega
    · rw [hg0 a ha0, hs] at hc
      by_cases hb1 : b.val ≤ i
      · rw [hg1 b (by omega) hb1, hp_col] at hc; cases hc
      · by_cases hb2 : b.val ≤ 2 * k
        · rw [hg2 b (by omega) hb2, hcol] at hc; cases hc
        · rw [hg3 b (by omega), hcol] at hc; cases hc
    · rw [hg0 b hb0, hs] at hc
      by_cases ha1 : a.val ≤ i
      · rw [hg1 a (by omega) ha1, hp_col] at hc; cases hc
      · by_cases ha2 : a.val ≤ 2 * k
        · rw [hg2 a (by omega) ha2, hcol] at hc; cases hc
        · rw [hg3 a (by omega), hcol] at hc; cases hc
    · by_cases ha_last : a.val = 2 * k + 1 <;> by_cases hb_last : b.val = 2 * k + 1
      · omega
      · rw [hg3 a ha_last, hcol] at hc
        by_cases hb1 : b.val ≤ i
        · rw [hg1 b (by omega) hb1, hp_col] at hc
          have hb_eq : b.val = 1 := by
            have := congrArg Fin.val (Option.some.inj hc); dsimp only at this; omega
          exfalso
          rw [hg3 a ha_last, hg1 b (by omega) hb1] at hab
          have hidx : (⟨b.val - 1, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hab
          exact hp0 hab.symm
        · rw [hg2 b (by omega) (by omega), hcol] at hc
          have := congrArg Fin.val (Option.some.inj hc); dsimp only at this; omega
      · rw [hg3 b hb_last, hcol] at hc
        by_cases ha1 : a.val ≤ i
        · rw [hg1 a (by omega) ha1, hp_col] at hc
          have ha_eq : a.val = 1 := by
            have := congrArg Fin.val (Option.some.inj hc); dsimp only at this; omega
          exfalso
          rw [hg1 a (by omega) ha1, hg3 b hb_last] at hab
          have hidx : (⟨a.val - 1, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hab
          exact hp0 hab
        · rw [hg2 a (by omega) (by omega), hcol] at hc
          have := congrArg Fin.val (Option.some.inj hc); dsimp only at this; omega
      · have ha_col : col (g a) = some ⟨a.val - 1, by omega⟩ := by
          by_cases ha1 : a.val ≤ i
          · rw [hg1 a (by omega) ha1, hp_col]
          · rw [hg2 a (by omega) (by omega), hcol]
        have hb_col : col (g b) = some ⟨b.val - 1, by omega⟩ := by
          by_cases hb1 : b.val ≤ i
          · rw [hg1 b (by omega) hb1, hp_col]
          · rw [hg2 b (by omega) (by omega), hcol]
        rw [ha_col, hb_col] at hc
        have := congrArg Fin.val (Option.some.inj hc); dsimp only at this; omega
  have hadj : ∀ r : Fin (2 * k + 2),
      G.Adj (g r) (g ⟨(r.val + 1) % (2 * k + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have hrlt := r.isLt
    by_cases hr0 : r.val = 0
    · have hmod : (r.val + 1) % (2 * k + 2) = 1 := by
        rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hg0 r hr0, hg1 ⟨(r.val + 1) % (2 * k + 2), _⟩
        (by dsimp only; omega) (by dsimp only; omega)]
      have hidx : (⟨(r.val + 1) % (2 * k + 2) - 1, by omega⟩ : Fin i) = ⟨0, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]; exact p.adj_start (by omega)
    · by_cases hr1 : r.val < i
      · have hmod : (r.val + 1) % (2 * k + 2) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hg1 r (by omega) (by omega),
          hg1 ⟨(r.val + 1) % (2 * k + 2), _⟩ (by dsimp only; omega) (by dsimp only; omega)]
        have hstep := p.adj_step (r.val - 1) (by omega)
        have hidx : (⟨(r.val + 1) % (2 * k + 2) - 1, by omega⟩ : Fin i) =
            ⟨r.val - 1 + 1, by omega⟩ := by ext; dsimp only; omega
        rwa [hidx]
      · by_cases hri : r.val = i
        · have hmod : (r.val + 1) % (2 * k + 2) = i + 1 := by
            rw [hri]; exact Nat.mod_eq_of_lt (by omega)
          rw [hg1 r (by omega) (by omega),
            hg2 ⟨(r.val + 1) % (2 * k + 2), _⟩ (by dsimp only; omega) (by dsimp only; omega)]
          have hidx1 : (⟨r.val - 1, by omega⟩ : Fin i) = ⟨i - 1, by omega⟩ := by
            ext; dsimp only; omega
          have hidx2 : (⟨(r.val + 1) % (2 * k + 2) - 1, by omega⟩ : Fin (2 * k)) =
              ⟨i, by omega⟩ := by ext; dsimp only; omega
          rw [hidx1, hidx2]; exact p.adj_end (by omega)
        · by_cases hr2k : r.val < 2 * k
          · have hmod : (r.val + 1) % (2 * k + 2) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hg2 r (by omega) (by omega),
              hg2 ⟨(r.val + 1) % (2 * k + 2), _⟩ (by dsimp only; omega) (by dsimp only; omega)]
            have hadj_c := cycleGraph_adj_succ (m := 2 * k) (j := r.val - 1) (by omega) (by omega)
            have hidx : (⟨(r.val + 1) % (2 * k + 2) - 1, by omega⟩ : Fin (2 * k)) =
                ⟨r.val - 1 + 1, by omega⟩ := by ext; dsimp only; omega
            rw [hidx]
            exact f.toHom.map_rel hadj_c
          · by_cases hr2keq : r.val = 2 * k
            · have hmod : (r.val + 1) % (2 * k + 2) = 2 * k + 1 := by
                rw [hr2keq]; exact Nat.mod_eq_of_lt (by omega)
              rw [hg2 r (by omega) (by omega), hg3 ⟨(r.val + 1) % (2 * k + 2), _⟩ hmod]
              have hidx : (⟨r.val - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
                ext; dsimp only; omega
              rw [hidx]
              exact (f.toHom.map_rel (cycleGraph_adj_zero_last (by omega))).symm
            · have hlast : r.val = 2 * k + 1 := by omega
              have hmod : (r.val + 1) % (2 * k + 2) = 0 := by
                rw [hlast]; exact Nat.mod_self _
              rw [hg3 r hlast, hg0 ⟨(r.val + 1) % (2 * k + 2), _⟩ hmod]
              exact hadj_s.symm
  exact inCycle_of_copy (cycleCopyOfFn (by omega) g hinj hadj)
    ⟨⟨0, by omega⟩, by rw [cycleCopyOfFn_apply, hg0 ⟨0, by omega⟩ rfl]⟩

end CycleGluing

end Papers.arxiv_2304_02360
