module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.ChainDecompositionAux
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Chain Decomposition of `5`-Obstruction-Free Graphs

Constructively proves `Theorem~\ref{thm:ChainDecomposition}` (`main.tex:180,203,231,254`): every
simple graph `G` with no `5`-obstruction (maximum degree at most `3` and `K_{2,3}`-free) decomposes
into pairwise vertex-disjoint ladders and hexagons plus a set of lonely vertices belonging to no
`4`-cycle, such that every `4`-cycle of `G` is contained inside a single component.

## Main definitions

* `Papers.arxiv_2311_17010.findHexagonIn`: executable hexagon search inside a square component.
* `Papers.arxiv_2311_17010.extendLadderStep`: one greedy ladder-extension step at either end.
* `Papers.arxiv_2311_17010.buildComponent`: classifies one square component as a ladder or
  hexagon.
* `Papers.arxiv_2311_17010.findChainDecompositionData`: executable computation of
  `(components, lonely)`.
* `Papers.arxiv_2311_17010.findChainDecomposition`: returns a verified
  `ChainDecomposition (Fin n) G` for any `5`-obstruction-free graph `G`.

## Main results

* `Papers.arxiv_2311_17010.findChainDecompositionData_spec`: full validity specification of
  `findChainDecompositionData`.
* `Papers.arxiv_2311_17010.theorem_ChainDecomposition`: existence of a `ChainDecomposition` for
  every `5`-obstruction-free graph `G : SimpleGraph (Fin n)`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Executable Hexagon Search and Greedy Ladder Extension -/

/-- Searches inside `C` for a hexagon 7-tuple `(z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁)`. -/
@[expose] def findHexagonIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) :
    Option (Fin n × Fin n × Fin n × Fin n × Fin n × Fin n × Fin n) :=
  (List.finRange n).findSome? fun z =>
    if z ∈ C then
      match (List.finRange n).filter fun w => decide (G.Adj z w) with
      | [a₁, a₂, a₃] =>
        let f12 := (List.finRange n).find? fun b =>
          decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ G.Adj a₁ b ∧ G.Adj a₂ b)
        let f23 := (List.finRange n).find? fun b =>
          decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ G.Adj a₂ b ∧ G.Adj a₃ b)
        let f31 := (List.finRange n).find? fun b =>
          decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ G.Adj a₃ b ∧ G.Adj a₁ b)
        match f12, f23, f31 with
        | some b₁₂, some b₂₃, some b₃₁ =>
          if b₁₂ ≠ b₂₃ ∧ b₁₂ ≠ b₃₁ ∧ b₂₃ ≠ b₃₁ then some (z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁)
          else none
        | _, _, _ => none
      | _ => none
    else none

private lemma findHexagonIn_some {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} {z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : Fin n}
    (h : findHexagonIn G C = some (z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁)) :
    z ∈ C ∧ IsHexagon G {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ := by
  unfold findHexagonIn at h
  obtain ⟨z', -, hz'⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hz' with hzC
  generalize hfl : ((List.finRange n).filter fun w => decide (G.Adj z' w)) = nz at hz'
  cases nz with
  | nil => cases hz'
  | cons x₁ r₁ =>
    cases r₁ with
    | nil => cases hz'
    | cons x₂ r₂ =>
      cases r₂ with
      | nil => cases hz'
      | cons x₃ r₃ =>
        cases r₃ with
        | cons _ _ => cases hz'
        | nil =>
          dsimp only at hz'
          generalize hf12 : (List.finRange n).find? _ = o12 at hz'
          generalize hf23 : (List.finRange n).find? _ = o23 at hz'
          generalize hf31 : (List.finRange n).find? _ = o31 at hz'
          cases o12 with
          | none => cases hz'
          | some y12 =>
            cases o23 with
            | none => cases hz'
            | some y23 =>
              cases o31 with
              | none => cases hz'
              | some y31 =>
                dsimp only at hz'
                split_ifs at hz' with hne_b
                have heq := Option.some.inj hz'
                simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
                have hnd_nz : [x₁, x₂, x₃].Nodup :=
                  hfl ▸ (List.nodup_finRange n).filter _
                have hmem_nz : ∀ w ∈ [x₁, x₂, x₃], G.Adj z' w := fun w hw => by
                  rw [← hfl, List.mem_filter, decide_eq_true_eq] at hw
                  exact hw.2
                have hz1 := hmem_nz x₁ (by simp)
                have hz2 := hmem_nz x₂ (by simp)
                have hz3 := hmem_nz x₃ (by simp)
                have hp12 := List.find?_some hf12; simp only [decide_eq_true_eq] at hp12
                have hp23 := List.find?_some hf23; simp only [decide_eq_true_eq] at hp23
                have hp31 := List.find?_some hf31; simp only [decide_eq_true_eq] at hp31
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true] at hnd_nz
                refine ⟨hzC, ?_, fun w => by simp, hz1, hz2, hz3,
                  hp12.2.2.2.2.1, hp12.2.2.2.2.2, hp23.2.2.2.2.1, hp23.2.2.2.2.2,
                  hp31.2.2.2.2.1, hp31.2.2.2.2.2⟩
                simp [G.ne_of_adj hz1, G.ne_of_adj hz2, G.ne_of_adj hz3,
                  hp12.1.symm, hp23.1.symm, hp31.1.symm,
                  hnd_nz.1.1, hnd_nz.1.2, hp12.2.1.symm, hp23.2.1.symm, hp31.2.1.symm,
                  hnd_nz.2, hp12.2.2.1.symm, hp23.2.2.1.symm, hp31.2.2.1.symm,
                  hp12.2.2.2.1.symm, hp23.2.2.2.1.symm, hp31.2.2.2.1.symm,
                  hne_b.1, hne_b.2.1, hne_b.2.2]

private lemma findHexagonIn_none_no_hexagon {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hk23 : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {C : Finset (Fin n)} (hnone : findHexagonIn G C = none) :
    ∀ z ∈ C, ∀ a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : Fin n,
      ¬ IsHexagon G {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ := by
  intro z hzC a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ hH
  obtain ⟨hn, -, hza1, hza2, hza3, ha1b12, ha2b12, ha2b23, ha3b23, ha3b31, ha1b31⟩ := hH
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨_, _, _, hzb12_ne, hzb23_ne, hzb31_ne⟩,
    ⟨ha1a2, ha1a3, ha1b12_ne, ha1b23_ne, ha1b31_ne⟩,
    ⟨ha2a3, ha2b12_ne, ha2b23_ne, ha2b31_ne⟩,
    ⟨ha3b12_ne, ha3b23_ne, ha3b31_ne⟩, -, -⟩ := hn
  have hnz_none := List.findSome?_eq_none_iff.mp hnone z (List.mem_finRange z)
  simp only [hzC, ↓reduceIte] at hnz_none
  set nz := (List.finRange n).filter fun w => decide (G.Adj z w)
  have hnz_nd : nz.Nodup := (List.nodup_finRange n).filter _
  have hnz_set : nz.toFinset = {a₁, a₂, a₃} := by
    have hsub : ({a₁, a₂, a₃} : Finset (Fin n)) ⊆ G.neighborFinset z := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
    have hc : ({a₁, a₂, a₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha1a2, ha1a3]), Finset.card_pair ha2a3]
    have hle : (G.neighborFinset z).card ≤ 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg z
    have hNeq : G.neighborFinset z = {a₁, a₂, a₃} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [← hNeq]; ext w; simp [nz, SimpleGraph.mem_neighborFinset]
  have hnz_len : nz.length = 3 := by
    rw [← List.toFinset_card_of_nodup hnz_nd, hnz_set,
      Finset.card_insert_of_notMem (by simp [ha1a2, ha1a3]), Finset.card_pair ha2a3]
  obtain ⟨x₁, x₂, x₃, hnz_eq⟩ : ∃ x₁ x₂ x₃, nz = [x₁, x₂, x₃] := by
    rcases nz with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩ <;> simp at hnz_len
    exact ⟨x₁, x₂, x₃, rfl⟩
  rw [hnz_eq] at hnz_none hnz_set hnz_nd
  dsimp only at hnz_none
  have hpair_uniq : ∀ (u v : Fin n), u ∈ ({a₁, a₂, a₃} : Finset (Fin n)) →
      v ∈ ({a₁, a₂, a₃} : Finset (Fin n)) → u ≠ v →
      ∃ b, b ≠ z ∧ b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ ∧ G.Adj u b ∧ G.Adj v b ∧
        ∀ b', b' ≠ z → G.Adj u b' → G.Adj v b' → b' = b := by
    intro u v hu hv huv
    have hmem_x : ∀ y, y ∉ ({a₁, a₂, a₃} : Finset (Fin n)) → y ≠ x₁ ∧ y ≠ x₂ ∧ y ≠ x₃ := by
      intro y hy
      rw [← hnz_set] at hy
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, not_or] at hy
      exact ⟨hy.1, hy.2.1, hy.2.2⟩
    have huniq_common : ∀ b, b ≠ z → G.Adj z u → G.Adj z v → G.Adj u b → G.Adj v b →
        ∀ b', b' ≠ z → G.Adj u b' → G.Adj v b' → b' = b := by
      intro b hbz hzu hzv hub hvb b' hb'z hub' hvb'
      by_contra hne
      have hsub : ({z, b, b'} : Finset (Fin n)) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl | rfl
        · exact ⟨hzu.symm, hzv.symm⟩
        · exact ⟨hub, hvb⟩
        · exact ⟨hub', hvb'⟩
      have hc : ({z, b, b'} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbz.symm, hb'z.symm]),
          Finset.card_pair (Ne.symm hne)]
      have hle := (Finset.card_le_card hsub).trans (hk23 u v huv); omega
    have hpair_sym : ∀ b, b ≠ z → b ∉ ({a₁, a₂, a₃} : Finset (Fin n)) →
        G.Adj z u → G.Adj z v → G.Adj u b → G.Adj v b →
        ∃ b', b' ≠ z ∧ b' ≠ x₁ ∧ b' ≠ x₂ ∧ b' ≠ x₃ ∧ G.Adj u b' ∧ G.Adj v b' ∧
          ∀ b'', b'' ≠ z → G.Adj u b'' → G.Adj v b'' → b'' = b' := fun b hbz hb3 hzu hzv hub hvb =>
      let hx := hmem_x b hb3
      ⟨b, hbz, hx.1, hx.2.1, hx.2.2, hub, hvb, huniq_common b hbz hzu hzv hub hvb⟩
    have hb12o : b₁₂ ∉ ({a₁, a₂, a₃} : Finset (Fin n)) := by
      simp [Ne.symm ha1b12_ne, Ne.symm ha2b12_ne, Ne.symm ha3b12_ne]
    have hb23o : b₂₃ ∉ ({a₁, a₂, a₃} : Finset (Fin n)) := by
      simp [Ne.symm ha1b23_ne, Ne.symm ha2b23_ne, Ne.symm ha3b23_ne]
    have hb31o : b₃₁ ∉ ({a₁, a₂, a₃} : Finset (Fin n)) := by
      simp [Ne.symm ha1b31_ne, Ne.symm ha2b31_ne, Ne.symm ha3b31_ne]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hpair_sym b₁₂ (Ne.symm hzb12_ne) hb12o hza1 hza2 ha1b12 ha2b12
    · exact hpair_sym b₃₁ (Ne.symm hzb31_ne) hb31o hza1 hza3 ha1b31 ha3b31
    · exact hpair_sym b₁₂ (Ne.symm hzb12_ne) hb12o hza2 hza1 ha2b12 ha1b12
    · exact absurd rfl huv
    · exact hpair_sym b₂₃ (Ne.symm hzb23_ne) hb23o hza2 hza3 ha2b23 ha3b23
    · exact hpair_sym b₃₁ (Ne.symm hzb31_ne) hb31o hza3 hza1 ha3b31 ha1b31
    · exact hpair_sym b₂₃ (Ne.symm hzb23_ne) hb23o hza3 hza2 ha3b23 ha2b23
    · exact absurd rfl huv
  have hx1_in : x₁ ∈ ({a₁, a₂, a₃} : Finset (Fin n)) := hnz_set ▸ by simp
  have hx2_in : x₂ ∈ ({a₁, a₂, a₃} : Finset (Fin n)) := hnz_set ▸ by simp
  have hx3_in : x₃ ∈ ({a₁, a₂, a₃} : Finset (Fin n)) := hnz_set ▸ by simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnz_nd
  obtain ⟨y12, hy12_z, hy12_1, hy12_2, hy12_3, h12a, h12b, hu12⟩ :=
    hpair_uniq x₁ x₂ hx1_in hx2_in hnz_nd.1.1
  obtain ⟨y23, hy23_z, hy23_1, hy23_2, hy23_3, h23a, h23b, hu23⟩ :=
    hpair_uniq x₂ x₃ hx2_in hx3_in hnz_nd.2
  obtain ⟨y31, hy31_z, hy31_1, hy31_2, hy31_3, h31a, h31b, hu31⟩ :=
    hpair_uniq x₃ x₁ hx3_in hx1_in (Ne.symm hnz_nd.1.2)
  have hf_eq : ∀ (u v y : Fin n), y ≠ z → y ≠ x₁ → y ≠ x₂ → y ≠ x₃ →
      G.Adj u y → G.Adj v y → (∀ b', b' ≠ z → G.Adj u b' → G.Adj v b' → b' = y) →
      ((List.finRange n).find? fun b =>
        decide (b ≠ z ∧ b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ ∧ G.Adj u b ∧ G.Adj v b)) = some y := by
    intro u v y hyz h1 h2 h3 huy hvy hu
    cases h : ((List.finRange n).find? fun b =>
        decide (b ≠ z ∧ b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ ∧ G.Adj u b ∧ G.Adj v b)) with
    | none =>
      have := List.find?_eq_none.mp h y (List.mem_finRange y)
      exact absurd (decide_eq_true_eq.mpr ⟨hyz, h1, h2, h3, huy, hvy⟩) this
    | some b' =>
      have hp := List.find?_some h; simp only [decide_eq_true_eq] at hp
      rw [hu b' hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2]
  have hf12_eq := hf_eq x₁ x₂ y12 hy12_z hy12_1 hy12_2 hy12_3 h12a h12b hu12
  have hf23_eq := hf_eq x₂ x₃ y23 hy23_z hy23_1 hy23_2 hy23_3 h23a h23b hu23
  have hf31_eq := hf_eq x₃ x₁ y31 hy31_z hy31_1 hy31_2 hy31_3 h31a h31b hu31
  have hno_all3 : ∀ y, y ≠ z → ¬(G.Adj x₁ y ∧ G.Adj x₂ y ∧ G.Adj x₃ y) := by
    intro y hyz ⟨h1, h2, h3⟩
    have hsub : ({x₁, x₂, x₃} : Finset (Fin n)) ⊆ G.neighborFinset z ∩ G.neighborFinset y := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      have hwN : G.Adj z w := by
        have : w ∈ nz := by
          rw [hnz_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw
        exact decide_eq_true_eq.mp (List.mem_filter.mp this).2
      refine ⟨hwN, ?_⟩
      rcases hw with rfl | rfl | rfl
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
    have hc : ({x₁, x₂, x₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnz_nd.1.1, hnz_nd.1.2]),
        Finset.card_pair hnz_nd.2]
    have hle := (Finset.card_le_card hsub).trans (hk23 z y hyz.symm); omega
  have hy_ne12 : y12 ≠ y23 := fun heq => hno_all3 y12 hy12_z ⟨h12a, h12b, heq ▸ h23b⟩
  have hy_ne13 : y12 ≠ y31 := fun heq => hno_all3 y12 hy12_z ⟨h12a, h12b, heq ▸ h31a⟩
  have hy_ne23 : y23 ≠ y31 := fun heq => hno_all3 y23 hy23_z ⟨heq ▸ h31b, h23a, h23b⟩
  rw [hf12_eq, hf23_eq, hf31_eq] at hnz_none
  dsimp only at hnz_none
  split_ifs at hnz_none with h
  · exact h ⟨hy_ne12, hy_ne13, hy_ne23⟩

/-- One greedy extension step of a ladder `(u, v)` at either its right end or left end. -/
@[expose] def extendLadderStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (uv : List (Fin n) × List (Fin n)) : List (Fin n) × List (Fin n) :=
  let (u, v) := uv
  let used := u ++ v
  let tryRight :=
    match u.getLast?, v.getLast? with
    | some ur, some vr =>
      (List.finRange n).findSome? fun u' =>
        if !(used.contains u') && decide (G.Adj ur u') then
          (List.finRange n).findSome? fun v' =>
            if !(used.contains v') && decide (u' ≠ v' ∧ G.Adj vr v' ∧ G.Adj u' v') then
              some (u ++ [u'], v ++ [v'])
            else none
        else none
    | _, _ => none
  match tryRight with
  | some res => res
  | none =>
    let tryLeft :=
      match u.head?, v.head? with
      | some u0, some v0 =>
        (List.finRange n).findSome? fun u' =>
          if !(used.contains u') && decide (G.Adj u' u0) then
            (List.finRange n).findSome? fun v' =>
              if !(used.contains v') && decide (u' ≠ v' ∧ G.Adj v' v0 ∧ G.Adj u' v') then
                some (u' :: u, v' :: v)
              else none
          else none
      | _, _ => none
    match tryLeft with
    | some res => res
    | none => (u, v)

private lemma extendLadderStep_preserves {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : List (Fin n)} (hL : IsLadder G (u ++ v).toFinset u v) :
    IsLadder G ((extendLadderStep G (u, v)).1 ++ (extendLadderStep G (u, v)).2).toFinset
        (extendLadderStep G (u, v)).1 (extendLadderStep G (u, v)).2 ∧
      ((extendLadderStep G (u, v)).1.length = u.length + 1 ∨
        ((extendLadderStep G (u, v)).1 = u ∧ (extendLadderStep G (u, v)).2 = v)) ∧
      (∀ x ∈ u ++ v, x ∈ (extendLadderStep G (u, v)).1 ++ (extendLadderStep G (u, v)).2) := by
  obtain ⟨hr, hvlen, hnodup, -, hsq⟩ := hL
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  unfold extendLadderStep
  dsimp only
  rw [List.getLast?_eq_some_getLast hu_ne, List.getLast?_eq_some_getLast hv_ne]
  dsimp only
  cases hR : ((List.finRange n).findSome? fun u' =>
      if !((u ++ v).contains u') && decide (G.Adj (u.getLast hu_ne) u') then
        (List.finRange n).findSome? fun v' =>
          if !((u ++ v).contains v') &&
              decide (u' ≠ v' ∧ G.Adj (v.getLast hv_ne) v' ∧ G.Adj u' v') then
            some (u ++ [u'], v ++ [v'])
          else none
      else none) with
  | some res =>
    obtain ⟨u', -, hu'⟩ := List.exists_of_findSome?_eq_some hR
    split_ifs at hu' with hcu'
    obtain ⟨v', -, hv'⟩ := List.exists_of_findSome?_eq_some hu'
    split_ifs at hv' with hcv'
    have hres : res = (u ++ [u'], v ++ [v']) := (Option.some.inj hv').symm
    subst hres
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcu' hcv'
    obtain ⟨hu'_not_c, hur_u'⟩ := hcu'
    obtain ⟨hv'_not_c, hu'v', hvr_v', hu'v'_adj⟩ := hcv'
    have hu'_not : u' ∉ u ++ v := fun hm => by
      have := List.contains_iff_mem.mpr hm; rw [hu'_not_c] at this; cases this
    have hv'_not : v' ∉ u ++ v := fun hm => by
      have := List.contains_iff_mem.mpr hm; rw [hv'_not_c] at this; cases this
    refine ⟨⟨by simp; omega, by simp [hvlen], ?_, fun _ => List.mem_toFinset, ?_⟩, Or.inl (by simp),
      fun x hx => by
        simp only [List.mem_append] at hx ⊢
        rcases hx with h | h <;> [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)]⟩
    · have hperm : ((u ++ [u']) ++ (v ++ [v'])).Perm ((u ++ v) ++ [u', v']) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := [u']) (l₂ := v)).append_left u |>.append_right [v']
      rw [hperm.nodup_iff, List.nodup_append]
      refine ⟨hnodup, by simp [hu'v'], fun x hx y hy heq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hu'_not (heq ▸ hx)
      · exact hv'_not (heq ▸ hx)
    · intro i hi hvi
      have hi_orig := hi; have hvi_orig := hvi
      rw [List.length_append, List.length_singleton] at hi hvi
      by_cases hlt : i + 1 < u.length
      · simpa [List.getElem_append_left (by omega : i < u.length),
          List.getElem_append_left hlt,
          List.getElem_append_left (by omega : i < v.length),
          List.getElem_append_left (by omega : i + 1 < v.length)] using hsq i hlt (by omega)
      · have hi_eq : i = u.length - 1 := by omega
        have h1 : (u ++ [u'])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
            u.getLast hu_ne := by
          rw [List.getElem_append_left (by omega : i < u.length), List.getLast_eq_getElem]
          congr 1
        have h2 : (v ++ [v'])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
            v.getLast hv_ne := by
          rw [List.getElem_append_left (by omega : i < v.length), List.getLast_eq_getElem]
          congr 1; omega
        have h3 : (v ++ [v'])[i + 1]'hvi_orig = v' := by
          rw [List.getElem_append_right (by omega : v.length ≤ i + 1)]
          simp [show i + 1 - v.length = 0 by omega]
        have h4 : (u ++ [u'])[i + 1]'hi_orig = u' := by
          rw [List.getElem_append_right (by omega : u.length ≤ i + 1)]
          simp [show i + 1 - u.length = 0 by omega]
        rw [h1, h2, h3, h4]
        have hlast_sq := hsq (u.length - 2) (by omega) (by omega)
        have hur_vr : G.Adj (u.getLast hu_ne) (v.getLast hv_ne) := by
          have := hlast_sq.2.2.2.1.symm
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          convert this using 1 <;> congr 1 <;> omega
        have hur_in : u.getLast hu_ne ∈ u ++ v :=
          List.mem_append_left v (List.getLast_mem hu_ne)
        have hvr_in : v.getLast hv_ne ∈ u ++ v :=
          List.mem_append_right u (List.getLast_mem hv_ne)
        have hn1 : u.getLast hu_ne ≠ v' := fun h => hv'_not (h ▸ hur_in)
        have hn2 : u.getLast hu_ne ≠ u' := fun h => hu'_not (h ▸ hur_in)
        have hn3 : v.getLast hv_ne ≠ v' := fun h => hv'_not (h ▸ hvr_in)
        have hn4 : v.getLast hv_ne ≠ u' := fun h => hu'_not (h ▸ hvr_in)
        refine ⟨?_, hur_vr, hvr_v', hu'v'_adj.symm, hur_u'.symm⟩
        simp [G.ne_of_adj hur_vr, hn1, hn2, hn3, hn4, Ne.symm hu'v']
  | none =>
    dsimp only
    rw [List.head?_eq_some_head hu_ne, List.head?_eq_some_head hv_ne]
    dsimp only
    cases hL' : ((List.finRange n).findSome? fun u' =>
        if !((u ++ v).contains u') && decide (G.Adj u' (u.head hu_ne)) then
          (List.finRange n).findSome? fun v' =>
            if !((u ++ v).contains v') &&
                decide (u' ≠ v' ∧ G.Adj v' (v.head hv_ne) ∧ G.Adj u' v') then
              some (u' :: u, v' :: v)
            else none
        else none) with
    | some res =>
      obtain ⟨u', -, hu'⟩ := List.exists_of_findSome?_eq_some hL'
      split_ifs at hu' with hcu'
      obtain ⟨v', -, hv'⟩ := List.exists_of_findSome?_eq_some hu'
      split_ifs at hv' with hcv'
      have hres : res = (u' :: u, v' :: v) := (Option.some.inj hv').symm
      subst hres
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcu' hcv'
      obtain ⟨hu'_not_c, hu'_u0⟩ := hcu'
      obtain ⟨hv'_not_c, hu'v', hv'_v0, hu'v'_adj⟩ := hcv'
      have hu'_not : u' ∉ u ++ v := fun hm => by
        have := List.contains_iff_mem.mpr hm; rw [hu'_not_c] at this; cases this
      have hv'_not : v' ∉ u ++ v := fun hm => by
        have := List.contains_iff_mem.mpr hm; rw [hv'_not_c] at this; cases this
      refine ⟨⟨by simp; omega, by simp [hvlen], ?_, fun _ => List.mem_toFinset, ?_⟩,
        Or.inl (by simp), fun x hx => by
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]⟩
      · have hperm : ((u' :: u) ++ (v' :: v)).Perm ([u', v'] ++ (u ++ v)) := by
          change (u' :: (u ++ (v' :: v))).Perm (u' :: v' :: (u ++ v))
          exact List.Perm.cons u' List.perm_middle
        rw [hperm.nodup_iff, List.nodup_append]
        refine ⟨by simp [hu'v'], hnodup, fun x hx y hy heq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hu'_not (heq ▸ hy)
        · exact hv'_not (heq ▸ hy)
      · intro i hi hvi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
          have h0 := hsq 0 (by omega) (by omega)
          have hu0_eq : u.head hu_ne = u[0]'(by omega) := List.head_eq_getElem_zero hu_ne
          have hv0_eq : v.head hv_ne = v[0]'(by omega) := List.head_eq_getElem_zero hv_ne
          rw [← hu0_eq, ← hv0_eq]
          have hu0_in : u.head hu_ne ∈ u ++ v := List.mem_append_left v (List.head_mem hu_ne)
          have hv0_in : v.head hv_ne ∈ u ++ v := List.mem_append_right u (List.head_mem hv_ne)
          have hu0v0 : G.Adj (u.head hu_ne) (v.head hv_ne) := by rw [hu0_eq, hv0_eq]; exact h0.2.1
          have hn1 : u' ≠ v.head hv_ne := fun h => hu'_not (h.symm ▸ hv0_in)
          have hn2 : u' ≠ u.head hu_ne := fun h => hu'_not (h.symm ▸ hu0_in)
          have hn3 : v' ≠ v.head hv_ne := fun h => hv'_not (h.symm ▸ hv0_in)
          have hn4 : v' ≠ u.head hu_ne := fun h => hv'_not (h.symm ▸ hu0_in)
          refine ⟨?_, hu'v'_adj, hv'_v0, hu0v0.symm, hu'_u0.symm⟩
          simp [hu'v', hn1, hn2, hn3, hn4, Ne.symm (G.ne_of_adj hu0v0)]
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact hsq i (by simp at hi; omega) (by simp at hvi; omega)
    | none =>
      exact ⟨⟨hr, hvlen, hnodup, fun _ => List.mem_toFinset, hsq⟩,
        Or.inr ⟨rfl, rfl⟩, fun _ hx => hx⟩

private lemma extendLadder_iter_fixpoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u0 v0 : List (Fin n)} (hL0 : IsLadder G (u0 ++ v0).toFinset u0 v0) :
    let res := (extendLadderStep G)^[n] (u0, v0)
    IsLadder G (res.1 ++ res.2).toFinset res.1 res.2 ∧
      extendLadderStep G res = res ∧
      u0.length ≤ res.1.length ∧
      (∀ x ∈ u0 ++ v0, x ∈ res.1 ++ res.2) := by
  have haux : ∀ k,
      let res := (extendLadderStep G)^[k] (u0, v0)
      IsLadder G (res.1 ++ res.2).toFinset res.1 res.2 ∧
        (extendLadderStep G res = res ∨ res.1.length = u0.length + k) ∧
        u0.length ≤ res.1.length ∧
        (∀ x ∈ u0 ++ v0, x ∈ res.1 ++ res.2) := by
    intro k
    induction k with
    | zero => exact ⟨hL0, Or.inr rfl, le_rfl, fun _ hx => hx⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      set st := (extendLadderStep G)^[k] (u0, v0)
      obtain ⟨hLst, hcase, hlen_ge, hmem_sub⟩ := ih
      rcases hcase with hfix | hlen
      · rw [hfix]; exact ⟨hLst, Or.inl hfix, hlen_ge, hmem_sub⟩
      · have hstep := extendLadderStep_preserves G hLst
        rw [Prod.mk.eta] at hstep
        refine ⟨hstep.1, ?_, ?_, fun x hx => hstep.2.2 x (hmem_sub x hx)⟩
        · rcases hstep.2.1 with hinc | ⟨heq1, heq2⟩
          · exact Or.inr (by omega)
          · have heq : extendLadderStep G st = st := Prod.ext heq1 heq2
            rw [heq]; exact Or.inl heq
        · rcases hstep.2.1 with hinc | ⟨heq1, _⟩
          · omega
          · rw [heq1]; exact hlen_ge
  have hn := haux n
  dsimp only at hn
  refine ⟨hn.1, ?_, hn.2.2.1, hn.2.2.2⟩
  rcases hn.2.1 with hfix | hlen
  · exact hfix
  · exfalso
    have hle := hn.1.2.2.1.length_le_card
    simp only [List.length_append, Fintype.card_fin] at hle
    have := hn.1.1; have := hn.1.2.1; have := hL0.1
    omega

private lemma extendLadderStep_fixpoint_no_ext {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    {u v : List (Fin n)} (hL : IsLadder G (u ++ v).toFinset u v)
    (hfix : extendLadderStep G (u, v) = (u, v)) :
    (∀ u' v' : Fin n, u' ∉ u ++ v → v' ∉ u ++ v → u' ≠ v' →
      ¬(G.Adj (u[u.length - 1]'(by have := hL.1; omega)) u' ∧
        G.Adj (v[v.length - 1]'(by have := hL.1; have := hL.2.1; omega)) v' ∧
        G.Adj u' v')) ∧
    (∀ u' v' : Fin n, u' ∉ u ++ v → v' ∉ u ++ v → u' ≠ v' →
      ¬(G.Adj u' (u[0]'(by have := hL.1; omega)) ∧
        G.Adj v' (v[0]'(by have := hL.1; have := hL.2.1; omega)) ∧
        G.Adj u' v')) := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by have := hL.1; omega)
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by have := hL.1; have := hL.2.1; omega)
  unfold extendLadderStep at hfix
  dsimp only at hfix
  rw [List.getLast?_eq_some_getLast hu_ne, List.getLast?_eq_some_getLast hv_ne,
    List.head?_eq_some_head hu_ne, List.head?_eq_some_head hv_ne] at hfix
  dsimp only at hfix
  have hR_none : ((List.finRange n).findSome? fun u' =>
      if !((u ++ v).contains u') && decide (G.Adj (u.getLast hu_ne) u') then
        (List.finRange n).findSome? fun v' =>
          if !((u ++ v).contains v') &&
              decide (u' ≠ v' ∧ G.Adj (v.getLast hv_ne) v' ∧ G.Adj u' v') then
            some (u ++ [u'], v ++ [v'])
          else none
      else none) = none := by
    cases hR : ((List.finRange n).findSome? fun u' =>
        if !((u ++ v).contains u') && decide (G.Adj (u.getLast hu_ne) u') then
          (List.finRange n).findSome? fun v' =>
            if !((u ++ v).contains v') &&
                decide (u' ≠ v' ∧ G.Adj (v.getLast hv_ne) v' ∧ G.Adj u' v') then
              some (u ++ [u'], v ++ [v'])
            else none
        else none) with
    | none => rfl
    | some res =>
      obtain ⟨u', -, hu'⟩ := List.exists_of_findSome?_eq_some hR
      split_ifs at hu'
      obtain ⟨v', -, hv'⟩ := List.exists_of_findSome?_eq_some hu'
      split_ifs at hv'
      rw [hR] at hfix
      have hlen := congrArg (fun p => p.1.length) ((Option.some.inj hv').trans hfix)
      simp at hlen
  rw [hR_none] at hfix
  dsimp only at hfix
  have hL_none : ((List.finRange n).findSome? fun u' =>
      if !((u ++ v).contains u') && decide (G.Adj u' (u.head hu_ne)) then
        (List.finRange n).findSome? fun v' =>
          if !((u ++ v).contains v') &&
              decide (u' ≠ v' ∧ G.Adj v' (v.head hv_ne) ∧ G.Adj u' v') then
            some (u' :: u, v' :: v)
          else none
      else none) = none := by
    cases hL' : ((List.finRange n).findSome? fun u' =>
        if !((u ++ v).contains u') && decide (G.Adj u' (u.head hu_ne)) then
          (List.finRange n).findSome? fun v' =>
            if !((u ++ v).contains v') &&
                decide (u' ≠ v' ∧ G.Adj v' (v.head hv_ne) ∧ G.Adj u' v') then
              some (u' :: u, v' :: v)
            else none
        else none) with
    | none => rfl
    | some res =>
      obtain ⟨u', -, hu'⟩ := List.exists_of_findSome?_eq_some hL'
      split_ifs at hu'
      obtain ⟨v', -, hv'⟩ := List.exists_of_findSome?_eq_some hu'
      split_ifs at hv'
      rw [hL'] at hfix
      have hlen := congrArg (fun p => p.1.length) ((Option.some.inj hv').trans hfix)
      simp at hlen
  constructor
  · intro u' v' hu' hv' hne ⟨ha1, ha2, ha3⟩
    have h1 := List.findSome?_eq_none_iff.mp hR_none u' (List.mem_finRange u')
    have hc1 : (!((u ++ v).contains u') && decide (G.Adj (u.getLast hu_ne) u')) = true := by
      rw [List.getLast_eq_getElem]; simp [hu', ha1]
    rw [hc1] at h1
    have h2 := List.findSome?_eq_none_iff.mp h1 v' (List.mem_finRange v')
    have hc2 : (!((u ++ v).contains v') &&
        decide (u' ≠ v' ∧ G.Adj (v.getLast hv_ne) v' ∧ G.Adj u' v')) = true := by
      rw [List.getLast_eq_getElem]; simp [hv', hne, ha2, ha3]
    rw [hc2] at h2; cases h2
  · intro u' v' hu' hv' hne ⟨ha1, ha2, ha3⟩
    have h1 := List.findSome?_eq_none_iff.mp hL_none u' (List.mem_finRange u')
    have hc1 : (!((u ++ v).contains u') && decide (G.Adj u' (u.head hu_ne))) = true := by
      rw [List.head_eq_getElem_zero]; simp [hu', ha1]
    rw [hc1] at h1
    have h2 := List.findSome?_eq_none_iff.mp h1 v' (List.mem_finRange v')
    have hc2 : (!((u ++ v).contains v') &&
        decide (u' ≠ v' ∧ G.Adj v' (v.head hv_ne) ∧ G.Adj u' v')) = true := by
      rw [List.head_eq_getElem_zero]; simp [hv', hne, ha2, ha3]
    rw [hc2] at h2; cases h2

/-- Any valid ladder meeting `sqComponent G v0` lies wholly in `sqComponent G v0`. -/
theorem ladder_subset_sqComponent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v0 : Fin n} {u v : List (Fin n)} (hL : IsLadder G (u ++ v).toFinset u v)
    (hx : ∃ x ∈ u ++ v, x ∈ sqComponent G v0) :
    (u ++ v).toFinset ⊆ sqComponent G v0 := by
  obtain ⟨hr, hvlen, -, -, hsq⟩ := hL
  have hstep_r : ∀ (i : ℕ) (hi : i < u.length), (u[i]'hi ∈ sqComponent G v0 ↔
      v[i]'(by omega) ∈ sqComponent G v0) ∧
      (∀ hi1 : i + 1 < u.length, u[i]'hi ∈ sqComponent G v0 ↔
        u[i + 1]'hi1 ∈ sqComponent G v0) := by
    intro i hi
    constructor
    · by_cases hi1 : i + 1 < u.length
      · have hs := hsq i hi1 (by omega)
        exact ⟨fun hu => (square_subset_sqComponent G hs hu).2.1,
          fun hv => (square_subset_sqComponent G (isSquare_rot hs) hv).2.2.2⟩
      · have hs := hsq (i - 1) (by omega) (by omega)
        have heq1 : u[i - 1 + 1]'(by omega) = u[i]'hi := by congr 1; omega
        have heq2 : v[i - 1 + 1]'(by omega) = v[i]'(by omega) := by congr 1; omega
        rw [← heq1, ← heq2]
        exact ⟨fun hu =>
            (square_subset_sqComponent G (isSquare_rot (isSquare_rot (isSquare_rot hs))) hu).2.2.2,
          fun hv => (square_subset_sqComponent G (isSquare_rot (isSquare_rot hs)) hv).2.1⟩
    · intro hi1
      have hs := hsq i hi1 (by omega)
      exact ⟨fun hu => (square_subset_sqComponent G hs hu).2.2.2,
        fun hu1 => (square_subset_sqComponent G (isSquare_rot (isSquare_rot (isSquare_rot hs)))
          hu1).2.1⟩
  have hu_all_iff : ∀ (i : ℕ) (hi : i < u.length),
      u[0]'(by omega) ∈ sqComponent G v0 ↔ u[i]'hi ∈ sqComponent G v0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans ((hstep_r i (by omega)).2 hi)
  have hu0 : u[0]'(by omega) ∈ sqComponent G v0 := by
    obtain ⟨x, hxuv, hxC⟩ := hx
    rcases List.mem_append.mp hxuv with hxu | hxv
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
      exact (hu_all_iff i hi).mpr hxC
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxv
      exact (hu_all_iff i (by omega)).mpr ((hstep_r i (by omega)).1.mpr hxC)
  intro y hy
  rw [List.mem_toFinset] at hy
  rcases List.mem_append.mp hy with hyu | hyv
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyu
    exact (hu_all_iff i hi).mp hu0
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyv
    exact (hstep_r i (by omega)).1.mp ((hu_all_iff i (by omega)).mp hu0)

/-- In a chordless square `Q = (p, q, r, s)` containing an adjacent pair `x, y`, the remaining two
vertices `x', y'` form an edge `x' - y'` with `G.Adj x x'` and `G.Adj y y'`. -/
private lemma chordless_square_edge_ext {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q r s x y : V} (hsq : IsSquare G p q r s) (hch : ¬ G.Adj p r ∧ ¬ G.Adj q s)
    (hx : x ∈ ({p, q, r, s} : Finset V)) (hy : y ∈ ({p, q, r, s} : Finset V))
    (hxy : G.Adj x y) :
    ∃ x' y' : V, ({p, q, r, s} : Finset V) = {x, y, x', y'} ∧
      x' ≠ y' ∧ x' ≠ x ∧ x' ≠ y ∧ y' ≠ x ∧ y' ≠ y ∧
      G.Adj x x' ∧ G.Adj y y' ∧ G.Adj x' y' := by
  have hxL : x ∈ [p, q, r, s] := by simpa using hx
  obtain ⟨b, c, d, hsq', hset⟩ := isSquare_mem_rot hsq hxL
  have hch' : ¬ G.Adj x c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
    -- `x, c` are opposite vertices of `{p, q, r, s}`, hence either `{p, r}` or `{q, s}`!
    have hxc_not : ¬ G.Adj x c := by
      intro hxc
      have hcard4 : ({p, q, r, s} : Finset V).card = 4 := by
        simpa using List.toFinset_card_of_nodup hsq.1
      -- `x` has 3 neighbors `b, c, d` inside `{x, b, c, d} = {p, q, r, s}`, so `{p, q, r, s}`
      -- contains a vertex adjacent to all 3 others, contradicting `¬ Adj p r ∧ ¬ Adj q s`!
      have hmem_all : ∀ z ∈ ({p, q, r, s} : Finset V), z ≠ x → G.Adj x z := by
        intro z hz hzx
        rw [← hset] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl hzx
        · exact hsq'.2.1
        · exact hxc
        · exact hsq'.2.2.2.2.symm
      obtain ⟨hn, -⟩ := hsq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hn
      rcases hxL with rfl | rfl | rfl | rfl
      · exact hch.1 (hmem_all r (by simp) (Ne.symm hn.1.2.1))
      · exact hch.2 (hmem_all s (by simp) (Ne.symm hn.2.1.2))
      · exact hch.1 (hmem_all p (by simp) hn.1.2.1).symm
      · exact hch.2 (hmem_all q (by simp) hn.2.1.2).symm
    exact hxc_not
  have hy' : y ∈ ({x, b, c, d} : Finset V) := hset.symm ▸ hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  obtain ⟨hn', hxb, hbc, hcd, hdx⟩ := hsq'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn'
  rcases hy' with rfl | rfl | rfl | rfl
  · exact absurd hxy (G.loopless.irrefl _)
  · refine ⟨d, c, hset.symm.trans (by ext z; simp [or_comm]),
      Ne.symm hn'.2.2, Ne.symm hn'.1.2.2, Ne.symm hn'.2.1.2, Ne.symm hn'.1.2.1,
      Ne.symm hn'.2.1.1, hdx.symm, hbc, hcd.symm⟩
  · exact absurd hxy hch'
  · refine ⟨b, c, hset.symm.trans (by ext z; simp [or_comm, or_left_comm]),
      hn'.2.1.1, Ne.symm hn'.1.1, hn'.2.1.2, Ne.symm hn'.1.2.1, hn'.2.2, hxb, hcd.symm, hbc⟩

/-- Case B2 completeness lemma: in a chordless, hexagon-free component `C`, any valid ladder
`(u, v)` inside `C` with `u.length ≥ 3` that is a fixed point of `extendLadderStep` covers ALL
of `C`. -/
private lemma ladder_covers_component_of_ge_three {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hk23 : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {v0 : Fin n}
    (hchordless : ∀ a b c d : Fin n, a ∈ sqComponent G v0 → IsSquare G a b c d →
      ¬ G.Adj a c ∧ ¬ G.Adj b d)
    (hno_hex : ∀ z ∈ sqComponent G v0, ∀ a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : Fin n,
      ¬ IsHexagon G {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁)
    {u v : List (Fin n)} (hL : IsLadder G (u ++ v).toFinset u v)
    (h3 : 3 ≤ u.length) (hsub : (u ++ v).toFinset ⊆ sqComponent G v0)
    (hfix : extendLadderStep G (u, v) = (u, v)) :
    (u ++ v).toFinset = sqComponent G v0 := by
  by_contra hneC
  set S := (u ++ v).toFinset
  have hSne : S.Nonempty := ⟨u[0]'(by omega), by simp [S]⟩
  obtain ⟨p, q, r, s, hsqQ, hQ_in, hQ_out⟩ := exists_crossing_square G hsub hSne hneC
  set Q : Finset (Fin n) := {p, q, r, s}
  have hQ_C : p ∈ sqComponent G v0 ∧ q ∈ sqComponent G v0 ∧
      r ∈ sqComponent G v0 ∧ s ∈ sqComponent G v0 := by
    rcases hQ_in with h | h | h | h
    · exact square_subset_sqComponent G hsqQ (hsub h)
    · have := square_subset_sqComponent G (isSquare_rot hsqQ) (hsub h); tauto
    · have := square_subset_sqComponent G (isSquare_rot (isSquare_rot hsqQ)) (hsub h); tauto
    · have := square_subset_sqComponent G (isSquare_rot (isSquare_rot (isSquare_rot hsqQ))) (hsub h)
      tauto
  have hchQ := hchordless p q r s hQ_C.1 hsqQ
  have hQ_not_sub : ¬ Q ⊆ S := by
    intro hsubQ
    rcases hQ_out with h | h | h | h <;> exact h (hsubQ (by simp [Q]))
  have hL_save := hL
  obtain ⟨hr, hvlen, hnodup, -, hsq⟩ := hL
  have hnodup_u : u.Nodup := (List.nodup_append.mp hnodup).1
  have hnodup_v : v.Nodup := (List.nodup_append.mp hnodup).2.1
  have hdisj_uv : ∀ x ∈ u, x ∉ v := fun x hx hxv => (List.nodup_append.mp hnodup).2.2 x hx x hxv rfl
  -- Step 1: no internal vertex `u[j]` or `v[j]` (`0 < j ∧ j + 1 < u.length`) belongs to `Q`!
  have hno_internal : ∀ (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < u.length),
      u[j]'(by omega) ∉ Q ∧ v[j]'(by omega) ∉ Q := by
    intro j hj0 hj1
    have hR1 := hsq (j - 1) (by omega) (by omega)
    have hR2 := hsq j hj1 (by omega)
    have hu_eq : u[j - 1 + 1]'(by omega) = u[j]'(by omega) := by congr 1; omega
    have hv_eq : v[j - 1 + 1]'(by omega) = v[j]'(by omega) := by congr 1; omega
    rw [hu_eq, hv_eq] at hR1
    set R1 : Finset (Fin n) := {u[j - 1]'(by omega), v[j - 1]'(by omega),
      v[j]'(by omega), u[j]'(by omega)}
    set R2 : Finset (Fin n) := {u[j]'(by omega), v[j]'(by omega),
      v[j + 1]'(by omega), u[j + 1]'hj1}
    have hR1_sub : R1 ⊆ S := by
      intro x hx; simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [S, List.mem_toFinset, List.mem_append]
      rcases hx with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl (List.getElem_mem _) | exact Or.inr (List.getElem_mem _)
    have hR2_sub : R2 ⊆ S := by
      intro x hx; simp only [R2, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [S, List.mem_toFinset, List.mem_append]
      rcases hx with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl (List.getElem_mem _) | exact Or.inr (List.getElem_mem _)
    have hR1_ne_R2 : R1 ≠ R2 := fun heq => by
      have hmem : u[j - 1]'(by omega) ∈ R2 := heq ▸ by simp [R1]
      simp only [R2, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1 | h1
      · have := (List.Nodup.getElem_inj_iff hnodup_u).mp h1; omega
      · exact hdisj_uv _ (List.getElem_mem _) (h1.symm ▸ List.getElem_mem _)
      · exact hdisj_uv _ (List.getElem_mem _) (h1.symm ▸ List.getElem_mem _)
      · have := (List.Nodup.getElem_inj_iff hnodup_u).mp h1; omega
    have hR1_ne_Q : R1 ≠ Q := fun heq => hQ_not_sub (heq ▸ hR1_sub)
    have hR2_ne_Q : R2 ≠ Q := fun heq => hQ_not_sub (heq ▸ hR2_sub)
    constructor
    · intro huQ
      have huC : u[j]'(by omega) ∈ sqComponent G v0 := hsub (by simp [S])
      obtain ⟨b₃, c₃, d₃, hsq3, hset3⟩ := isSquare_mem_rot hsqQ (by simpa [Q] using huQ)
      have hR1' := isSquare_rot (isSquare_rot (isSquare_rot hR1))
      have hset1 : ({u[j]'(by omega), u[j - 1]'(by omega), v[j - 1]'(by omega),
          v[j]'(by omega)} : Finset (Fin n)) = R1 := by
        ext y; simp only [R1, Finset.mem_insert, Finset.mem_singleton]; grind
      have hset2 : ({u[j]'(by omega), v[j]'(by omega), v[j + 1]'(by omega),
          u[j + 1]'hj1} : Finset (Fin n)) = R2 := rfl
      obtain ⟨a₁, a₂, a₃, x₁₂, x₂₃, x₃₁, hH⟩ := exists_hexagon_of_three_squares hdeg hk23
        (fun b c d hs => hchordless _ b c d huC hs) hR1' hR2 hsq3
        (by rw [hset1, hset2]; exact hR1_ne_R2) (by rw [hset1, hset3]; exact hR1_ne_Q)
        (by rw [hset2, hset3]; exact hR2_ne_Q)
      exact hno_hex _ huC a₁ a₂ a₃ x₁₂ x₂₃ x₃₁ hH
    · intro hvQ
      have hvC : v[j]'(by omega) ∈ sqComponent G v0 := hsub (by simp [S])
      obtain ⟨b₃, c₃, d₃, hsq3, hset3⟩ := isSquare_mem_rot hsqQ (by simpa [Q] using hvQ)
      have hR1' := isSquare_rot (isSquare_rot hR1)
      have hR2' := isSquare_rot hR2
      have hset1 : ({v[j]'(by omega), u[j]'(by omega), u[j - 1]'(by omega),
          v[j - 1]'(by omega)} : Finset (Fin n)) = R1 := by
        ext y; simp only [R1, Finset.mem_insert, Finset.mem_singleton]; grind
      have hset2 : ({v[j]'(by omega), v[j + 1]'(by omega), u[j + 1]'hj1,
          u[j]'(by omega)} : Finset (Fin n)) = R2 := by
        ext y; simp only [R2, Finset.mem_insert, Finset.mem_singleton]; grind
      obtain ⟨a₁, a₂, a₃, x₁₂, x₂₃, x₃₁, hH⟩ := exists_hexagon_of_three_squares hdeg hk23
        (fun b c d hs => hchordless _ b c d hvC hs) hR1' hR2' hsq3
        (by rw [hset1, hset2]; exact hR1_ne_R2) (by rw [hset1, hset3]; exact hR1_ne_Q)
        (by rw [hset2, hset3]; exact hR2_ne_Q)
      exact hno_hex _ hvC a₁ a₂ a₃ x₁₂ x₂₃ x₃₁ hH
  -- Step 2: `Q ∩ S ⊆ {u[0], v[0], u[r-1], v[r-1]}`!
  have hQ_inter_ends : ∀ x ∈ Q, x ∈ S →
      x = u[0]'(by omega) ∨ x = v[0]'(by omega) ∨
      x = u[u.length - 1]'(by omega) ∨ x = v[v.length - 1]'(by omega) := by
    intro x hxQ hxS
    rw [List.mem_toFinset] at hxS
    rcases List.mem_append.mp hxS with hxu | hxv
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxu
      by_cases h0 : j = 0
      · subst h0; exact Or.inl rfl
      · by_cases h1 : j = u.length - 1
        · subst h1; exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hxQ (hno_internal j (by omega) (by omega)).1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxv
      by_cases h0 : j = 0
      · subst h0; exact Or.inr (Or.inl rfl)
      · by_cases h1 : j = v.length - 1
        · subst h1; exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hxQ (hno_internal j (by omega) (by omega)).2
  -- Step 3: pick a vertex `x ∈ Q ∩ S`! It lies in `{u[0], v[0]}` or `{u[r-1], v[r-1]}`:
  obtain ⟨x0, hx0Q, hx0S⟩ : ∃ x0, x0 ∈ Q ∧ x0 ∈ S := by
    rcases hQ_in with h | h | h | h
    · exact ⟨p, by simp [Q], h⟩
    · exact ⟨q, by simp [Q], h⟩
    · exact ⟨r, by simp [Q], h⟩
    · exact ⟨s, by simp [Q], h⟩
  set R0_sq := hsq 0 (by omega) (by omega)
  set Rlast_sq := hsq (u.length - 2) (by omega) (by omega)
  set R0 : Finset (Fin n) := {u[0]'(by omega), v[0]'(by omega),
    v[1]'(by omega), u[1]'(by omega)}
  set Rlast : Finset (Fin n) := {u[u.length - 2]'(by omega), v[u.length - 2]'(by omega),
    v[u.length - 2 + 1]'(by omega), u[u.length - 2 + 1]'(by omega)}
  have hR0_sub : R0 ⊆ S := by
    intro x hx; simp only [R0, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, List.mem_toFinset, List.mem_append]
    rcases hx with rfl | rfl | rfl | rfl <;> [exact Or.inl (List.getElem_mem _);
      exact Or.inr (List.getElem_mem _); exact Or.inr (List.getElem_mem _);
      exact Or.inl (List.getElem_mem _)]
  have hRlast_sub : Rlast ⊆ S := by
    intro x hx; simp only [Rlast, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, List.mem_toFinset, List.mem_append]
    rcases hx with rfl | rfl | rfl | rfl <;> [exact Or.inl (List.getElem_mem _);
      exact Or.inr (List.getElem_mem _); exact Or.inr (List.getElem_mem _);
      exact Or.inl (List.getElem_mem _)]
  have hR0_ne_Q : R0 ≠ Q := fun heq => hQ_not_sub (heq ▸ hR0_sub)
  have hRlast_ne_Q : Rlast ≠ Q := fun heq => hQ_not_sub (heq ▸ hRlast_sub)
  have hchR0 := hchordless _ _ _ _ (hsub (by simp [S])) R0_sq
  have hchRlast := hchordless _ _ _ _ (hsub (by simp [S])) Rlast_sq
  have hu_last : u[u.length - 2 + 1]'(by omega) = u[u.length - 1]'(by omega) := by congr 1; omega
  have hv_last : v[u.length - 2 + 1]'(by omega) = v[v.length - 1]'(by omega) := by congr 1; omega
  -- Helper: if `Q ∩ R0` is nonempty then `{u[0], v[0]} ⊆ Q`; if `Q ∩ Rlast` is nonempty then
  -- `{u[r-1], v[r-1]} ⊆ Q`:
  have hQ_R0_both : (Q ∩ R0).Nonempty → u[0]'(by omega) ∈ Q ∧ v[0]'(by omega) ∈ Q := by
    intro hneI
    obtain ⟨y₁, y₂, hy12, -, hIeq⟩ := chordless_squares_inter hdeg hk23 hsqQ R0_sq hchR0
      hR0_ne_Q.symm hneI
    have hsub_end : Q ∩ R0 ⊆ {u[0]'(by omega), v[0]'(by omega)} := by
      intro z hz
      obtain ⟨hzQ, hzR0⟩ := Finset.mem_inter.mp hz
      simp only [R0, Finset.mem_insert, Finset.mem_singleton] at hzR0
      rcases hzR0 with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hzQ (hno_internal 1 (by omega) (by omega)).2
      · exact absurd hzQ (hno_internal 1 (by omega) (by omega)).1
    have hcard_le : ({u[0]'(by omega), v[0]'(by omega)} : Finset (Fin n)).card ≤ 2 :=
      Finset.card_le_two
    have heq_end : Q ∩ R0 = {u[0]'(by omega), v[0]'(by omega)} :=
      Finset.eq_of_subset_of_card_le hsub_end (by rw [hIeq, Finset.card_pair hy12]; exact hcard_le)
    exact ⟨(Finset.mem_inter.mp (heq_end.symm ▸
        (by simp : u[0]'(by omega) ∈ ({u[0]'(by omega), v[0]'(by omega)} : Finset (Fin n))))).1,
      (Finset.mem_inter.mp (heq_end.symm ▸
        (by simp : v[0]'(by omega) ∈ ({u[0]'(by omega), v[0]'(by omega)} : Finset (Fin n))))).1⟩
  have hQ_Rlast_both : (Q ∩ Rlast).Nonempty →
      u[u.length - 1]'(by omega) ∈ Q ∧ v[v.length - 1]'(by omega) ∈ Q := by
    intro hneI
    obtain ⟨y₁, y₂, hy12, -, hIeq⟩ := chordless_squares_inter hdeg hk23 hsqQ Rlast_sq hchRlast
      hRlast_ne_Q.symm hneI
    have hsub_end : Q ∩ Rlast ⊆ {u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)} := by
      intro z hz
      obtain ⟨hzQ, hzR⟩ := Finset.mem_inter.mp hz
      simp only [Rlast, hu_last, hv_last, Finset.mem_insert, Finset.mem_singleton] at hzR
      rcases hzR with rfl | rfl | rfl | rfl
      · exact absurd hzQ (hno_internal (u.length - 2) (by omega) (by omega)).1
      · exact absurd hzQ (hno_internal (u.length - 2) (by omega) (by omega)).2
      · simp
      · simp
    have hcard_le : ({u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)} :
        Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have heq_end : Q ∩ Rlast = {u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)} :=
      Finset.eq_of_subset_of_card_le hsub_end (by rw [hIeq, Finset.card_pair hy12]; exact hcard_le)
    exact ⟨(Finset.mem_inter.mp (heq_end.symm ▸
        (by simp : u[u.length - 1]'(by omega) ∈
          ({u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)} : Finset (Fin n))))).1,
      (Finset.mem_inter.mp (heq_end.symm ▸
        (by simp : v[v.length - 1]'(by omega) ∈
          ({u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)} : Finset (Fin n))))).1⟩
  have hnot_both_ends : ¬((Q ∩ R0).Nonempty ∧ (Q ∩ Rlast).Nonempty) := by
    rintro ⟨h1, h2⟩
    obtain ⟨hu0Q, hv0Q⟩ := hQ_R0_both h1
    obtain ⟨hurQ, hvrQ⟩ := hQ_Rlast_both h2
    set E4 : Finset (Fin n) := {u[0]'(by omega), v[0]'(by omega),
      u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)}
    have hE4_sub_Q : E4 ⊆ Q := by
      intro z hz; simp only [E4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hE4_sub_S : E4 ⊆ S := by
      intro z hz; simp only [E4, Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [S, List.mem_toFinset, List.mem_append]
      rcases hz with rfl | rfl | rfl | rfl <;>
        [exact Or.inl (List.getElem_mem _); exact Or.inr (List.getElem_mem _);
         exact Or.inl (List.getElem_mem _); exact Or.inr (List.getElem_mem _)]
    have hu0ur : u[0]'(by omega) ≠ u[u.length - 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup_u).mp h; omega
    have hv0vr : v[0]'(by omega) ≠ v[v.length - 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup_v).mp h; omega
    have hne1 : u[0]'(by omega) ≠ v[0]'(by omega) :=
      fun h => hdisj_uv _ (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
    have hne2 : u[0]'(by omega) ≠ v[v.length - 1]'(by omega) :=
      fun h => hdisj_uv _ (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
    have hne3 : v[0]'(by omega) ≠ u[u.length - 1]'(by omega) :=
      fun h => hdisj_uv _ (List.getElem_mem _) (h ▸ List.getElem_mem _)
    have hne4 : u[u.length - 1]'(by omega) ≠ v[v.length - 1]'(by omega) :=
      fun h => hdisj_uv _ (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
    have hE4_card : E4.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1, hu0ur, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3, hv0vr]), Finset.card_pair hne4]
    have hQ_card : Q.card = 4 := by simpa [Q] using List.toFinset_card_of_nodup hsqQ.1
    have hEQ : E4 = Q := Finset.eq_of_subset_of_card_le hE4_sub_Q (by omega)
    exact hQ_not_sub (hEQ ▸ hE4_sub_S)
  have hno_ext := extendLadderStep_fixpoint_no_ext G hL_save hfix
  have hleft_contra : (Q ∩ R0).Nonempty → False := fun hI0 => by
    obtain ⟨hu0Q, hv0Q⟩ := hQ_R0_both hI0
    obtain ⟨u', v', hQeq, hne, hu'0, hu'v0, hv'0, hv'v0, ha1, ha2, ha3⟩ :=
      chordless_square_edge_ext hsqQ hchQ hu0Q hv0Q R0_sq.2.1
    have hnot : ∀ w, w ∈ Q → w ≠ u[0]'(by omega) → w ≠ v[0]'(by omega) → w ∉ u ++ v :=
      fun w hwQ hw0 hwv0 hin => by
        rcases hQ_inter_ends w hwQ (List.mem_toFinset.mpr hin) with h | h | h | h
        · exact hw0 h
        · exact hwv0 h
        · exact hnot_both_ends ⟨hI0, ⟨w, Finset.mem_inter.mpr ⟨hwQ, by simp [Rlast, hu_last, h]⟩⟩⟩
        · exact hnot_both_ends ⟨hI0, ⟨w, Finset.mem_inter.mpr ⟨hwQ, by simp [Rlast, hv_last, h]⟩⟩⟩
    exact hno_ext.2 u' v' (hnot u' (by rw [show Q = {p, q, r, s} from rfl, hQeq]; simp) hu'0 hu'v0)
      (hnot v' (by rw [show Q = {p, q, r, s} from rfl, hQeq]; simp) hv'0 hv'v0)
      hne ⟨ha1.symm, ha2.symm, ha3⟩
  have hright_contra : (Q ∩ Rlast).Nonempty → False := fun hIl => by
    obtain ⟨hurQ, hvrQ⟩ := hQ_Rlast_both hIl
    have hadj_end : G.Adj (u[u.length - 1]'(by omega)) (v[v.length - 1]'(by omega)) := by
      rw [← hu_last, ← hv_last]; exact Rlast_sq.2.2.2.1.symm
    obtain ⟨u', v', hQeq, hne, hu'r, hu'vr, hv'r, hv'vr, ha1, ha2, ha3⟩ :=
      chordless_square_edge_ext hsqQ hchQ hurQ hvrQ hadj_end
    have hnot : ∀ w, w ∈ Q → w ≠ u[u.length - 1]'(by omega) → w ≠ v[v.length - 1]'(by omega) →
        w ∉ u ++ v := fun w hwQ hwr hwvr hin => by
      rcases hQ_inter_ends w hwQ (List.mem_toFinset.mpr hin) with h | h | h | h
      · exact hnot_both_ends ⟨⟨w, Finset.mem_inter.mpr ⟨hwQ, by simp [R0, h]⟩⟩, hIl⟩
      · exact hnot_both_ends ⟨⟨w, Finset.mem_inter.mpr ⟨hwQ, by simp [R0, h]⟩⟩, hIl⟩
      · exact hwr h
      · exact hwvr h
    exact hno_ext.1 u' v' (hnot u' (by rw [show Q = {p, q, r, s} from rfl, hQeq]; simp) hu'r hu'vr)
      (hnot v' (by rw [show Q = {p, q, r, s} from rfl, hQeq]; simp) hv'r hv'vr) hne ⟨ha1, ha2, ha3⟩
  rcases hQ_inter_ends x0 hx0Q hx0S with rfl | rfl | rfl | rfl
  · exact hleft_contra ⟨u[0]'(by omega), Finset.mem_inter.mpr ⟨hx0Q, by simp [R0]⟩⟩
  · exact hleft_contra ⟨v[0]'(by omega), Finset.mem_inter.mpr ⟨hx0Q, by simp [R0]⟩⟩
  · exact hright_contra
      ⟨u[u.length - 1]'(by omega), Finset.mem_inter.mpr ⟨hx0Q, by simp [Rlast, hu_last]⟩⟩
  · exact hright_contra
      ⟨v[v.length - 1]'(by omega), Finset.mem_inter.mpr ⟨hx0Q, by simp [Rlast, hv_last]⟩⟩

/-! ### Component Classification and Full Chain Decomposition -/

/-- Classifies the non-lonely square component `sqComponent G v` as a valid ladder or hexagon. -/
@[expose] def buildComponent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : ChainComponent (Fin n) :=
  match findSquareContaining G v with
  | none => .ladder ∅ [] []
  | some (a, b, c, d) =>
    if G.Adj a c ∨ G.Adj b d then
      .ladder {a, b, c, d} [a, d] [b, c]
    else
      let C := sqComponent G v
      match findHexagonIn G C with
      | some (z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁) =>
        let H : Finset (Fin n) := {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁}
        match (List.finRange n).find? fun w => decide (w ∉ H ∧ G.Adj w b₁₂ ∧ G.Adj w b₂₃) with
        | some w => .ladder (insert w H) [b₃₁, a₁, b₁₂, w] [a₃, z, a₂, b₂₃]
        | none =>
          match (List.finRange n).find? fun w => decide (w ∉ H ∧ G.Adj w b₂₃ ∧ G.Adj w b₃₁) with
          | some w => .ladder (insert w H) [b₁₂, a₂, b₂₃, w] [a₁, z, a₃, b₃₁]
          | none =>
            match (List.finRange n).find? fun w => decide (w ∉ H ∧ G.Adj w b₃₁ ∧ G.Adj w b₁₂) with
            | some w => .ladder (insert w H) [b₂₃, a₃, b₃₁, w] [a₂, z, a₁, b₁₂]
            | none => .hexagon H z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁
      | none =>
        let res1 := (extendLadderStep G)^[n] ([a, d], [b, c])
        if 3 ≤ res1.1.length then
          .ladder (res1.1 ++ res1.2).toFinset res1.1 res1.2
        else
          let res2 := (extendLadderStep G)^[n] ([a, b], [d, c])
          .ladder (res2.1 ++ res2.2).toFinset res2.1 res2.2

private lemma isLadder_of_square {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c d : V} (hsq : IsSquare G a b c d) :
    IsLadder G {a, b, c, d} [a, d] [b, c] := by
  obtain ⟨hn, hab, hbc, hcd, hda⟩ := hsq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hn
  refine ⟨by simp, by simp, ?_, fun x => by simp [or_comm, or_left_comm], ?_⟩
  · simp [h1, h2, h3, h4, Ne.symm h5, Ne.symm h6]
  · intro i hi hvi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨?_, hab, hbc, hcd, hda⟩
    simp [h1, h2, h3, h4, h5, h6]

private lemma isHexagon_rot {V : Type*} {G : SimpleGraph V}
    {H : Finset V} {z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V}
    (hH : IsHexagon G H z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁) :
    IsHexagon G H z a₂ a₃ a₁ b₂₃ b₃₁ b₁₂ := by
  obtain ⟨hn, hmem, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hH
  have hperm : [z, a₂, a₃, a₁, b₂₃, b₃₁, b₁₂].Perm [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] := by
    refine List.Perm.cons z ?_
    have p1 : [a₂, a₃, a₁].Perm [a₁, a₂, a₃] := by
      have : ([a₂, a₃] ++ [a₁]).Perm ([a₁] ++ [a₂, a₃]) := List.perm_append_comm
      simpa using this
    have p2 : [b₂₃, b₃₁, b₁₂].Perm [b₁₂, b₂₃, b₃₁] := by
      have : ([b₂₃, b₃₁] ++ [b₁₂]).Perm ([b₁₂] ++ [b₂₃, b₃₁]) := List.perm_append_comm
      simpa using this
    exact p1.append p2
  exact ⟨hperm.nodup_iff.mpr hn, fun x => (hmem x).trans hperm.symm.mem_iff,
    h2, h3, h1, h6, h7, h8, h9, h4, h5⟩

private lemma eq_sqComponent_of_closed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} {S : Finset (Fin n)} (hS_sub : S ⊆ sqComponent G v) (hS_ne : S.Nonempty)
    (hclosed : ∀ p q r s : Fin n, IsSquare G p q r s →
      (p ∈ S ∨ q ∈ S ∨ r ∈ S ∨ s ∈ S) → p ∈ S ∧ q ∈ S ∧ r ∈ S ∧ s ∈ S) :
    S = sqComponent G v := by
  by_contra hne
  obtain ⟨p, q, r, s, hsq, hin, hout⟩ := exists_crossing_square G hS_sub hS_ne hne
  have hall := hclosed p q r s hsq hin
  rcases hout with h | h | h | h <;> exact h (by tauto)

lemma buildComponent_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hk23 : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {v a b c d : Fin n} (hsq_find : findSquareContaining G v = some (a, b, c, d)) :
    (buildComponent G v).IsValid G ∧ (buildComponent G v).verts = sqComponent G v := by
  obtain ⟨rfl, hsq0⟩ := findSquareContaining_some G hsq_find
  unfold buildComponent
  rw [hsq_find]
  dsimp only
  have hQ0_sub : ({a, b, c, d} : Finset (Fin n)) ⊆ sqComponent G a := by
    have h4 := square_subset_sqComponent G hsq0 (self_mem_sqComponent G a)
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> tauto
  by_cases hchord : G.Adj a c ∨ G.Adj b d
  · simp only [show (G.Adj a c ∨ G.Adj b d) ↔ True from iff_true_intro hchord, ↓reduceIte]
    exact ⟨isLadder_of_square hsq0, eq_sqComponent_of_closed G hQ0_sub
      ⟨a, by simp⟩
      (chorded_square_closed hdeg hk23 hsq0 hchord)⟩
  · simp only [show (G.Adj a c ∨ G.Adj b d) ↔ False from iff_false_intro hchord, ↓reduceIte]
    push Not at hchord
    cases hhex : findHexagonIn G (sqComponent G a) with
    | some tup =>
      rcases tup with ⟨z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁⟩
      obtain ⟨hzC, hH⟩ := findHexagonIn_some G hhex
      set H : Finset (Fin n) := {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁}
      have hH_sub : H ⊆ sqComponent G a := by
        obtain ⟨hn, -, hza1, hza2, hza3, ha1b12, ha2b12, ha2b23, ha3b23, ha3b31, ha1b31⟩ := hH
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hn
        have hs1 : IsSquare G z a₁ b₁₂ a₂ := by
          refine ⟨?_, hza1, ha1b12, ha2b12.symm, hza2.symm⟩
          simp [hn.1.1, hn.1.2.2.2.1, hn.1.2.1, hn.2.1.1, Ne.symm hn.2.2.1.2.1, hn.2.1.2.2.1]
        have hs2 : IsSquare G z a₂ b₂₃ a₃ := by
          refine ⟨?_, hza2, ha2b23, ha3b23.symm, hza3.symm⟩
          simp [hn.1.2.1, hn.1.2.2.2.2.1, hn.1.2.2.1, hn.2.2.1.2.2.1, hn.2.2.1.1,
            Ne.symm hn.2.2.2.1.2.1]
        have hs3 : IsSquare G z a₃ b₃₁ a₁ := by
          refine ⟨?_, hza3, ha3b31, ha1b31.symm, hza1.symm⟩
          simp [hn.1.2.2.1, hn.1.2.2.2.2.2, hn.1.1, hn.2.2.2.1.2.2, Ne.symm hn.2.1.2.1,
            Ne.symm hn.2.1.2.2.2.2]
        have h1 := square_subset_sqComponent G hs1 hzC
        have h2 := square_subset_sqComponent G hs2 hzC
        have h3 := square_subset_sqComponent G hs3 hzC
        intro x hx; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      dsimp only
      cases hw1 : ((List.finRange n).find? fun w =>
          decide (w ∉ H ∧ G.Adj w b₁₂ ∧ G.Adj w b₂₃)) with
      | some w =>
        have hwp := List.find?_some hw1; simp only [decide_eq_true_eq] at hwp
        obtain ⟨hL, hcl⟩ := cube_minus_edge_closed_and_ladder hdeg hH hwp.1 hwp.2.1 hwp.2.2
        have hwC : w ∈ sqComponent G a :=
          (square_subset_sqComponent G (hL.2.2.2.2 2 (by simp) (by simp))
            (hH_sub (by simp [H]))).2.2.2
        exact ⟨hL, eq_sqComponent_of_closed G (Finset.insert_subset hwC hH_sub)
          ⟨w, by simp⟩ hcl⟩
      | none =>
        dsimp only
        cases hw2 : ((List.finRange n).find? fun w =>
            decide (w ∉ H ∧ G.Adj w b₂₃ ∧ G.Adj w b₃₁)) with
        | some w =>
          have hwp := List.find?_some hw2; simp only [decide_eq_true_eq] at hwp
          obtain ⟨hL, hcl⟩ :=
            cube_minus_edge_closed_and_ladder hdeg (isHexagon_rot hH) hwp.1 hwp.2.1 hwp.2.2
          have hwC : w ∈ sqComponent G a :=
            (square_subset_sqComponent G (hL.2.2.2.2 2 (by simp) (by simp))
              (hH_sub (by simp [H]))).2.2.2
          exact ⟨hL, eq_sqComponent_of_closed G (Finset.insert_subset hwC hH_sub)
            ⟨w, by simp⟩ hcl⟩
        | none =>
          dsimp only
          cases hw3 : ((List.finRange n).find? fun w =>
              decide (w ∉ H ∧ G.Adj w b₃₁ ∧ G.Adj w b₁₂)) with
          | some w =>
            have hwp := List.find?_some hw3; simp only [decide_eq_true_eq] at hwp
            obtain ⟨hL, hcl⟩ := cube_minus_edge_closed_and_ladder hdeg
              (isHexagon_rot (isHexagon_rot hH)) hwp.1 hwp.2.1 hwp.2.2
            have hwC : w ∈ sqComponent G a :=
              (square_subset_sqComponent G (hL.2.2.2.2 2 (by simp) (by simp))
                (hH_sub (by simp [H]))).2.2.2
            exact ⟨hL, eq_sqComponent_of_closed G (Finset.insert_subset hwC hH_sub)
              ⟨w, by simp⟩ hcl⟩
          | none =>
            have hnow : ∀ w ∉ H, ¬(G.Adj w b₁₂ ∧ G.Adj w b₂₃) ∧
                ¬(G.Adj w b₂₃ ∧ G.Adj w b₃₁) ∧ ¬(G.Adj w b₃₁ ∧ G.Adj w b₁₂) := by
              intro w hw
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
              · exact absurd (decide_eq_true_eq.mpr ⟨hw, h.1, h.2⟩)
                  (List.find?_eq_none.mp hw1 w (List.mem_finRange w))
              · exact absurd (decide_eq_true_eq.mpr ⟨hw, h.1, h.2⟩)
                  (List.find?_eq_none.mp hw2 w (List.mem_finRange w))
              · exact absurd (decide_eq_true_eq.mpr ⟨hw, h.1, h.2⟩)
                  (List.find?_eq_none.mp hw3 w (List.mem_finRange w))
            exact ⟨hH, eq_sqComponent_of_closed G hH_sub ⟨z, by simp⟩
              (hexagon_closed_of_no_ext hdeg hH hnow)⟩
    | none =>
      dsimp only
      -- Every square in `sqComponent G a` is chordless (else `sqComponent G a` equals that
      -- chorded square, hence equals `{a, b, c, d}`, forcing a chord on `{a, b, c, d}`!):
      have hchordless_C : ∀ p q r s : Fin n, p ∈ sqComponent G a → IsSquare G p q r s →
          ¬ G.Adj p r ∧ ¬ G.Adj q s := by
        intro p q r s hpC hsqP
        by_contra hchP
        have hchP' : G.Adj p r ∨ G.Adj q s := by tauto
        have hP_sub : ({p, q, r, s} : Finset (Fin n)) ⊆ sqComponent G a := by
          have h4 := square_subset_sqComponent G hsqP hpC
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> tauto
        have hP_eq := eq_sqComponent_of_closed G hP_sub ⟨p, by simp⟩
          (chorded_square_closed hdeg hk23 hsqP hchP')
        have hQ0_eq : ({a, b, c, d} : Finset (Fin n)) = {p, q, r, s} := by
          have h1 : ({a, b, c, d} : Finset (Fin n)) ⊆ {p, q, r, s} := hP_eq ▸ hQ0_sub
          have hc1 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
            simpa using List.toFinset_card_of_nodup hsq0.1
          have hc2 : ({p, q, r, s} : Finset (Fin n)).card = 4 := by
            simpa using List.toFinset_card_of_nodup hsqP.1
          exact Finset.eq_of_subset_of_card_le h1 (by omega)
        -- Some vertex in `{p, q, r, s}` has degree 3 inside `{p, q, r, s} = {a, b, c, d}`!
        have hex3 : ∃ x ∈ ({a, b, c, d} : Finset (Fin n)),
            ∀ y ∈ ({a, b, c, d} : Finset (Fin n)), y ≠ x → G.Adj x y := by
          obtain ⟨hnP, hpq, hqr, hrs, hsp⟩ := hsqP
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hnP
          rcases hchP' with hpr | hqs
          · refine ⟨p, hQ0_eq.symm ▸ by simp, fun y hy hne => ?_⟩
            rw [hQ0_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact absurd rfl hne
            · exact hpq
            · exact hpr
            · exact hsp.symm
          · refine ⟨q, hQ0_eq.symm ▸ by simp, fun y hy hne => ?_⟩
            rw [hQ0_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact hpq.symm
            · exact absurd rfl hne
            · exact hqr
            · exact hqs
        obtain ⟨x, hxQ0, hallx⟩ := hex3
        obtain ⟨hn0, -⟩ := hsq0
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hn0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ0
        rcases hxQ0 with rfl | rfl | rfl | rfl
        · exact hchord.1 (hallx c (by simp) (Ne.symm hn0.1.2.1))
        · exact hchord.2 (hallx d (by simp) (Ne.symm hn0.2.1.2))
        · exact hchord.1 (hallx a (by simp) hn0.1.2.1).symm
        · exact hchord.2 (hallx b (by simp) hn0.2.1.2).symm
      have hno_hex := findHexagonIn_none_no_hexagon G hdeg hk23 hhex
      have hL1_init : IsLadder G (([a, d] ++ [b, c]) : List (Fin n)).toFinset [a, d] [b, c] := by
        convert isLadder_of_square hsq0 using 1
        ext x; simp [or_comm, or_left_comm]
      have hL2_init : IsLadder G (([a, b] ++ [d, c]) : List (Fin n)).toFinset [a, b] [d, c] := by
        convert isLadder_of_square (isSquare_rev hsq0) using 1
        ext x; simp [or_comm, or_left_comm]
      obtain ⟨hL1, hfix1, hlen1, hmem1⟩ := extendLadder_iter_fixpoint G hL1_init
      set res1 := (extendLadderStep G)^[n] ([a, d], [b, c])
      have hsub1 : (res1.1 ++ res1.2).toFinset ⊆ sqComponent G a :=
        ladder_subset_sqComponent G hL1 ⟨a, hmem1 a (by simp), self_mem_sqComponent G a⟩
      by_cases hge3 : 3 ≤ res1.1.length
      · simp only [hge3, ↓reduceIte]
        exact ⟨hL1, ladder_covers_component_of_ge_three G hdeg hk23 hchordless_C hno_hex
          hL1 hge3 hsub1 hfix1⟩
      · simp only [hge3, ↓reduceIte]
        obtain ⟨hL2, hfix2, hlen2, hmem2⟩ := extendLadder_iter_fixpoint G hL2_init
        set res2 := (extendLadderStep G)^[n] ([a, b], [d, c])
        have hsub2 : (res2.1 ++ res2.2).toFinset ⊆ sqComponent G a :=
          ladder_subset_sqComponent G hL2 ⟨a, hmem2 a (by simp), self_mem_sqComponent G a⟩
        refine ⟨hL2, ?_⟩
        by_cases hge3' : 3 ≤ res2.1.length
        · exact ladder_covers_component_of_ge_three G hdeg hk23 hchordless_C hno_hex
            hL2 hge3' hsub2 hfix2
        · -- Both `res1` and `res2` stayed at length 2, so neither `([a, d], [b, c])` nor
          -- `([a, b], [d, c])` can be extended on any of the 4 edges of `{a, b, c, d}`!
          have hfix_of_stay : ∀ (u0 v0 : List (Fin n)),
              IsLadder G (u0 ++ v0).toFinset u0 v0 →
              ((extendLadderStep G)^[n] (u0, v0)).1.length = u0.length →
              extendLadderStep G (u0, v0) = (u0, v0) := by
            intro u0 v0 hL0 heq_n
            have hn_pos : 1 ≤ n := by
              have := hL0.2.2.1.length_le_card
              simp only [List.length_append, Fintype.card_fin] at this
              have := hL0.1; have := hL0.2.1; omega
            have hstep1 := extendLadderStep_preserves G hL0
            rcases hstep1.2.1 with hinc | ⟨h1, h2⟩
            · have hmono : ∀ k (st : List (Fin n) × List (Fin n)),
                  IsLadder G (st.1 ++ st.2).toFinset st.1 st.2 →
                  st.1.length ≤ ((extendLadderStep G)^[k] st).1.length := by
                intro k
                induction k with
                | zero => intro _ _; exact le_rfl
                | succ k ih =>
                  rintro ⟨u', v'⟩ hst
                  rw [Function.iterate_succ_apply]
                  have hs := extendLadderStep_preserves G hst
                  dsimp only at hs
                  have hge : u'.length ≤ (extendLadderStep G (u', v')).1.length := by
                    rcases hs.2.1 with h | ⟨h, _⟩ <;> [omega; rw [h]]
                  exact hge.trans (ih _ hs.1)
              have hrew : (extendLadderStep G)^[n] (u0, v0) =
                  (extendLadderStep G)^[n - 1] (extendLadderStep G (u0, v0)) := by
                rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
              have hle := hmono (n - 1) (extendLadderStep G (u0, v0)) hstep1.1
              rw [← hrew, heq_n, hinc] at hle
              omega
            · exact Prod.ext h1 h2
          have hfix1_0 : extendLadderStep G ([a, d], [b, c]) = ([a, d], [b, c]) :=
            hfix_of_stay [a, d] [b, c] hL1_init
              (by dsimp only [res1] at hlen1 hge3; simp at hlen1 hge3 ⊢; omega)
          have hfix2_0 : extendLadderStep G ([a, b], [d, c]) = ([a, b], [d, c]) :=
            hfix_of_stay [a, b] [d, c] hL2_init
              (by dsimp only [res2] at hlen2 hge3'; simp at hlen2 hge3' ⊢; omega)
          have hno1 := extendLadderStep_fixpoint_no_ext G hL1_init hfix1_0
          have hno2 := extendLadderStep_fixpoint_no_ext G hL2_init hfix2_0
          have hS2_eq : (res2.1 ++ res2.2).toFinset = ({a, b, c, d} : Finset (Fin n)) := by
            have hsub' : ({a, b, c, d} : Finset (Fin n)) ⊆ (res2.1 ++ res2.2).toFinset := by
              intro x hx; rw [List.mem_toFinset]
              exact hmem2 x (by simpa [or_comm, or_left_comm] using hx)
            have hc1 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
              simpa using List.toFinset_card_of_nodup hsq0.1
            have hc2 : (res2.1 ++ res2.2).toFinset.card = 4 := by
              rw [List.toFinset_card_of_nodup hL2.2.2.1, List.length_append, hL2.2.1]
              simp at hlen2; omega
            exact (Finset.eq_of_subset_of_card_le hsub' (by omega)).symm
          simp only [ChainComponent.verts_ladder]
          rw [hS2_eq]
          refine eq_sqComponent_of_closed G hQ0_sub ⟨a, by simp⟩ fun p q r s hsqP hin => ?_
          by_contra hout
          have hpC : p ∈ sqComponent G a := by
            rcases hin with h | h | h | h
            · exact hQ0_sub h
            · exact (square_subset_sqComponent G (isSquare_rot hsqP) (hQ0_sub h)).2.2.2
            · exact (square_subset_sqComponent G (isSquare_rot (isSquare_rot hsqP))
                (hQ0_sub h)).2.2.1
            · exact (square_subset_sqComponent G
                (isSquare_rot (isSquare_rot (isSquare_rot hsqP))) (hQ0_sub h)).2.1
          have hchP := hchordless_C p q r s hpC hsqP
          have hneP : ({a, b, c, d} : Finset (Fin n)) ≠ {p, q, r, s} := fun heq =>
            hout ⟨by rw [heq]; simp, by rw [heq]; simp, by rw [heq]; simp, by rw [heq]; simp⟩
          have hinterP : (({a, b, c, d} : Finset (Fin n)) ∩ {p, q, r, s}).Nonempty := by
            rcases hin with h | h | h | h <;> exact ⟨_, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
          obtain ⟨x, y, hxy_ne, hxy_adj, hIeq⟩ :=
            chordless_squares_inter hdeg hk23 hsq0 hsqP hchP hneP hinterP
          have hx0 : x ∈ ({a, b, c, d} : Finset (Fin n)) :=
            (Finset.mem_inter.mp (hIeq.symm ▸ (by simp : x ∈ ({x, y} : Finset (Fin n))))).1
          have hy0 : y ∈ ({a, b, c, d} : Finset (Fin n)) :=
            (Finset.mem_inter.mp (hIeq.symm ▸ (by simp : y ∈ ({x, y} : Finset (Fin n))))).1
          have hxP : x ∈ ({p, q, r, s} : Finset (Fin n)) :=
            (Finset.mem_inter.mp (hIeq.symm ▸ (by simp : x ∈ ({x, y} : Finset (Fin n))))).2
          have hyP : y ∈ ({p, q, r, s} : Finset (Fin n)) :=
            (Finset.mem_inter.mp (hIeq.symm ▸ (by simp : y ∈ ({x, y} : Finset (Fin n))))).2
          obtain ⟨x', y', hPeq, hne', hx'x, hx'y, hy'x, hy'y, hxx', hyy', hx'y'⟩ :=
            chordless_square_edge_ext hsqP hchP hxP hyP hxy_adj
          have hnot_Q0 : ∀ w, w ∈ ({x, y, x', y'} : Finset (Fin n)) → w ≠ x → w ≠ y →
              w ∉ ({a, b, c, d} : Finset (Fin n)) := fun w hw hwx hwy h => by
            have : w ∈ ({x, y} : Finset (Fin n)) :=
              hIeq ▸ Finset.mem_inter.mpr ⟨h, hPeq.symm ▸ hw⟩
            simp [hwx, hwy] at this
          have hx'_not := hnot_Q0 x' (by simp) hx'x hx'y
          have hy'_not := hnot_Q0 y' (by simp) hy'x hy'y
          have hnotL : ∀ w, w ∉ ({a, b, c, d} : Finset (Fin n)) →
              w ∉ ([a, d] ++ [b, c] : List (Fin n)) ∧ w ∉ ([a, b] ++ [d, c] : List (Fin n)) :=
            fun w hw => ⟨fun h => hw (by simpa [or_comm, or_left_comm] using h),
              fun h => hw (by simpa [or_comm, or_left_comm] using h)⟩
          have hx'L1 := (hnotL x' hx'_not).1; have hx'L2 := (hnotL x' hx'_not).2
          have hy'L1 := (hnotL y' hy'_not).1; have hy'L2 := (hnotL y' hy'_not).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
          rcases hx0 with rfl | rfl | rfl | rfl <;> rcases hy0 with rfl | rfl | rfl | rfl
          · exact hxy_ne rfl
          · exact hno1.2 x' y' hx'L1 hy'L1 hne' ⟨hxx'.symm, hyy'.symm, hx'y'⟩
          · exact hchord.1 hxy_adj
          · exact hno2.2 x' y' hx'L2 hy'L2 hne' ⟨hxx'.symm, hyy'.symm, hx'y'⟩
          · exact hno1.2 y' x' hy'L1 hx'L1 (Ne.symm hne') ⟨hyy'.symm, hxx'.symm, hx'y'.symm⟩
          · exact hxy_ne rfl
          · exact hno2.1 x' y' hx'L2 hy'L2 hne' ⟨hxx', hyy', hx'y'⟩
          · exact hchord.2 hxy_adj
          · exact hchord.1 hxy_adj.symm
          · exact hno2.1 y' x' hy'L2 hx'L2 (Ne.symm hne') ⟨hyy', hxx', hx'y'.symm⟩
          · exact hxy_ne rfl
          · exact hno1.1 y' x' hy'L1 hx'L1 (Ne.symm hne') ⟨hyy', hxx', hx'y'.symm⟩
          · exact hno2.2 y' x' hy'L2 hx'L2 (Ne.symm hne') ⟨hyy'.symm, hxx'.symm, hx'y'.symm⟩
          · exact hchord.2 hxy_adj.symm
          · exact hno1.1 x' y' hx'L1 hy'L1 hne' ⟨hxx', hyy', hx'y'⟩
          · exact hxy_ne rfl

/-- Executable computation of `(components, lonely)` for a graph `G : SimpleGraph (Fin n)`. -/
@[expose] def findChainDecompositionData {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (ChainComponent (Fin n)) × Finset (Fin n) :=
  let res := (List.finRange n).foldl
    (fun (acc : Finset (Fin n) × List (ChainComponent (Fin n)) × Finset (Fin n)) v =>
      let (vis, comps, lon) := acc
      if v ∈ vis then (vis, comps, lon)
      else
        match findSquareContaining G v with
        | none => (insert v vis, comps, insert v lon)
        | some _ =>
          let comp := buildComponent G v
          (vis ∪ comp.verts, comps ++ [comp], lon))
    (∅, [], ∅)
  (res.2.1, res.2.2)


/-! ### Semantic Characterization Lemmas -/

theorem findHexagonIn_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) :
    findHexagonIn G C =
      (List.finRange n).findSome? fun z =>
        if z ∈ C then
          match (List.finRange n).filter fun w => decide (G.Adj z w) with
          | [a₁, a₂, a₃] =>
            let f12 := (List.finRange n).find? fun b =>
              decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ G.Adj a₁ b ∧ G.Adj a₂ b)
            let f23 := (List.finRange n).find? fun b =>
              decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ G.Adj a₂ b ∧ G.Adj a₃ b)
            let f31 := (List.finRange n).find? fun b =>
              decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ G.Adj a₃ b ∧ G.Adj a₁ b)
            match f12, f23, f31 with
            | some b₁₂, some b₂₃, some b₃₁ =>
              if b₁₂ ≠ b₂₃ ∧ b₁₂ ≠ b₃₁ ∧ b₂₃ ≠ b₃₁ then some (z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁)
              else none
            | _, _, _ => none
          | _ => none
        else none :=
  rfl

theorem extendLadderStep_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (uv : List (Fin n) × List (Fin n)) :
    extendLadderStep G uv =
      let (u, v) := uv
      let used := u ++ v
      let tryRight :=
        match u.getLast?, v.getLast? with
        | some ur, some vr =>
          (List.finRange n).findSome? fun u' =>
            if !(used.contains u') && decide (G.Adj ur u') then
              (List.finRange n).findSome? fun v' =>
                if !(used.contains v') && decide (u' ≠ v' ∧ G.Adj vr v' ∧ G.Adj u' v') then
                  some (u ++ [u'], v ++ [v'])
                else none
            else none
        | _, _ => none
      match tryRight with
      | some res => res
      | none =>
        let tryLeft :=
          match u.head?, v.head? with
          | some u0, some v0 =>
            (List.finRange n).findSome? fun u' =>
              if !(used.contains u') && decide (G.Adj u' u0) then
                (List.finRange n).findSome? fun v' =>
                  if !(used.contains v') && decide (u' ≠ v' ∧ G.Adj v' v0 ∧ G.Adj u' v') then
                    some (u' :: u, v' :: v)
                  else none
              else none
          | _, _ => none
        match tryLeft with
        | some res => res
        | none => (u, v) :=
  rfl

theorem buildComponent_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    buildComponent G v =
      match findSquareContaining G v with
      | none => .ladder ∅ [] []
      | some (a, b, c, d) =>
        if G.Adj a c ∨ G.Adj b d then
          .ladder {a, b, c, d} [a, d] [b, c]
        else
          let C := sqComponent G v
          match findHexagonIn G C with
          | some (z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁) =>
            let H : Finset (Fin n) := {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁}
            match (List.finRange n).find? fun w =>
                decide (w ∉ H ∧ G.Adj w b₁₂ ∧ G.Adj w b₂₃) with
            | some w => .ladder (insert w H) [b₃₁, a₁, b₁₂, w] [a₃, z, a₂, b₂₃]
            | none =>
              match (List.finRange n).find? fun w =>
                  decide (w ∉ H ∧ G.Adj w b₂₃ ∧ G.Adj w b₃₁) with
              | some w => .ladder (insert w H) [b₁₂, a₂, b₂₃, w] [a₁, z, a₃, b₃₁]
              | none =>
                match (List.finRange n).find? fun w =>
                    decide (w ∉ H ∧ G.Adj w b₃₁ ∧ G.Adj w b₁₂) with
                | some w => .ladder (insert w H) [b₂₃, a₃, b₃₁, w] [a₂, z, a₁, b₁₂]
                | none => .hexagon H z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁
          | none =>
            let res1 := (extendLadderStep G)^[n] ([a, d], [b, c])
            if 3 ≤ res1.1.length then
              .ladder (res1.1 ++ res1.2).toFinset res1.1 res1.2
            else
              let res2 := (extendLadderStep G)^[n] ([a, b], [d, c])
              .ladder (res2.1 ++ res2.2).toFinset res2.1 res2.2 :=
  rfl

theorem findChainDecompositionData_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    findChainDecompositionData G =
      let res := (List.finRange n).foldl
        (fun (acc : Finset (Fin n) × List (ChainComponent (Fin n)) × Finset (Fin n)) v =>
          let (vis, comps, lon) := acc
          if v ∈ vis then (vis, comps, lon)
          else
            match findSquareContaining G v with
            | none => (insert v vis, comps, insert v lon)
            | some _ =>
              let comp := buildComponent G v
              (vis ∪ comp.verts, comps ++ [comp], lon))
        (∅, [], ∅)
      (res.2.1, res.2.2) :=
  rfl

end Papers.arxiv_2311_17010
