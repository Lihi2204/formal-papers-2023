module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2308_15936.ThreeDM2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of 2-Bounded 3-Set Packing (`3DM-2`)

This module completes the proof of `threeDM2_npHard : Cslib.Complexity.NPHard encThreeDM2Instance
ThreeDM2` unconditionally under standard Lean axioms by proving correctness and polynomial-time
computability of `ThreeDM2Reduction.independentSetToThreeDM2` (reducing from
`Cslib.Complexity.IndependentSet_npHard`).
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace ThreeDM2Reduction

/-! ### Independence-number correspondence `G → G₁ → G₂` -/

/-- Maximum independent set size in an odd path of `2N - 1` vertices is `N`, and equality holds
iff every even-indexed vertex is chosen. -/
private theorem path_indep_le {W N : ℕ} (hW : W = 2 * N - 1) (hN : 0 < N)
    {P : Finset ℕ} (hP : ∀ t ∈ P, t < W)
    (hind : ∀ t, t + 1 < W → ¬(t ∈ P ∧ t + 1 ∈ P)) :
    P.card ≤ N ∧ (P.card = N → ∀ j < N, 2 * j ∈ P) := by
  induction N generalizing W P with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hW1 : W = 1 := by omega
      have hsub : P ⊆ {0} := fun t ht => by have := hP t ht; simp; omega
      refine ⟨(Finset.card_le_card hsub).trans (by simp), fun hcard j hj => ?_⟩
      have h0 : j = 0 := by omega
      subst h0
      have hpeq : P = {0} := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      simp [hpeq]
    | succ k' =>
      set W' := 2 * (k' + 1) - 1
      set P' := P.filter (· < W')
      have hP' : ∀ t ∈ P', t < W' := fun t ht => (Finset.mem_filter.mp ht).2
      have hind' : ∀ t, t + 1 < W' → ¬(t ∈ P' ∧ t + 1 ∈ P') := fun t ht ⟨h1, h2⟩ =>
        hind t (by omega) ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
      have ⟨hle', heq'⟩ := ih (W := W') rfl (by omega) hP' hind'
      set Q := P.filter (fun x => ¬x < W')
      have hQ_sub : Q ⊆ {W', W' + 1} := fun t ht => by
        have h1 := hP t (Finset.mem_filter.mp ht).1
        have h2 := (Finset.mem_filter.mp ht).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hQ_le : Q.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := Finset.mem_insert.mp (hQ_sub ha)
        have hb' := Finset.mem_insert.mp (hQ_sub hb)
        simp only [Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · rfl
        · exact False.elim (hind W' (by omega)
            ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩)
        · exact False.elim (hind W' (by omega)
            ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp ha).1⟩)
        · rfl
      have hcard_split : P'.card + Q.card = P.card :=
        Finset.card_filter_add_card_filter_not (s := P) (p := (· < W'))
      refine ⟨by omega, fun hcard j hj => ?_⟩
      have hP'_eq : P'.card = k' + 1 := by omega
      have hQ_eq1 : Q.card = 1 := by omega
      have hall' := heq' hP'_eq
      by_cases hjk : j < k' + 1
      · exact (Finset.mem_filter.mp (hall' j hjk)).1
      · have hj_last : j = k' + 1 := by omega
        subst hj_last
        have hprev : W' - 1 ∈ P := by
          have := hall' k' (by omega)
          have heq_idx : 2 * k' = W' - 1 := by omega
          rw [heq_idx] at this
          exact (Finset.mem_filter.mp this).1
        have hnotW' : W' ∉ P := fun hW'mem =>
          hind (W' - 1) (by omega) ⟨hprev, by simpa [show W' - 1 + 1 = W' by omega] using hW'mem⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        have hx' := hQ_sub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact False.elim (hnotW' (Finset.mem_filter.mp hx).1)
        · have heq_last : 2 * (k' + 1) = W' + 1 := by omega
          rw [heq_last]
          exact (Finset.mem_filter.mp hx).1

/-- Any independent set in a 5-vertex lollipop gadget `{b, b+1, b+2, b+3, b+4}` has at most `2`
vertices. -/
private theorem lollipop_indep_le {G : Graph} {S : Finset (Fin (numVerts2 G))}
    (hind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬(graph2 G).Adj u v)
    {idx : ℕ} (hidx : idx < (lollipopSlots G).length) :
    (S.filter fun v =>
      numVerts1 G.distinctVertices.length + 5 * idx ≤ v.val ∧
        v.val < numVerts1 G.distinctVertices.length + 5 * idx + 5).card ≤ 2 := by
  have hV₂ : numVerts1 G.distinctVertices.length + 5 * idx + 4 < numVerts2 G := by
    rw [numVerts2_eq_add]; omega
  let b := numVerts1 G.distinctVertices.length + 5 * idx
  let v0 : Fin (numVerts2 G) := ⟨b, by omega⟩
  let v1 : Fin (numVerts2 G) := ⟨b + 1, by omega⟩
  let v2 : Fin (numVerts2 G) := ⟨b + 2, by omega⟩
  let v3 : Fin (numVerts2 G) := ⟨b + 3, by omega⟩
  let v4 : Fin (numVerts2 G) := ⟨b + 4, by omega⟩
  have hmem_lop : ∀ e ∈ lollipopGadgetEdges (numVerts1 G.distinctVertices.length)
      (lollipopSlots G)[idx] idx, e ∈ edges2 G := by
    intro e he
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((lollipopSlots G)[idx], idx), ?_, he⟩)
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨hidx, rfl⟩
  have hadj : ∀ {x y : Fin (numVerts2 G)}, x ≠ y →
      (x.val, y.val) ∈ lollipopGadgetEdges (numVerts1 G.distinctVertices.length)
        (lollipopSlots G)[idx] idx → (graph2 G).Adj x y :=
    fun hne he => graph2_adj_iff.mpr ⟨hne, Or.inl (hmem_lop _ he)⟩
  have h01 : (graph2 G).Adj v0 v1 := hadj (by simp [v0, v1, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v0, v1, b]))
  have h02 : (graph2 G).Adj v0 v2 := hadj (by simp [v0, v2, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v0, v2, b]))
  have h13 : (graph2 G).Adj v1 v3 := hadj (by simp [v1, v3, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v1, v3, b]))
  have h14 : (graph2 G).Adj v1 v4 := hadj (by simp [v1, v4, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v1, v4, b]))
  have h23 : (graph2 G).Adj v2 v3 := hadj (by simp [v2, v3, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v2, v3, b]))
  have h24 : (graph2 G).Adj v2 v4 := hadj (by simp [v2, v4, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v2, v4, b]))
  have h34 : (graph2 G).Adj v3 v4 := hadj (by simp [v3, v4, Fin.ext_iff])
    (mem_lollipopGadgetEdges_iff.mpr (by simp [v3, v4, b]))
  set F := S.filter fun v => b ≤ v.val ∧ v.val < b + 5
  have hF_sub : ∀ x ∈ F, x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 := by
    intro v hv
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hv).2
    simp only [Fin.ext_iff, v0, v1, v2, v3, v4]
    omega
  by_cases h0 : v0 ∈ F
  · have h0S := (Finset.mem_filter.mp h0).1
    have h1n : v1 ∉ F := fun h =>
      hind v0 h0S v1 (Finset.mem_filter.mp h).1 (by simp [v0, v1, Fin.ext_iff]) h01
    have h2n : v2 ∉ F := fun h =>
      hind v0 h0S v2 (Finset.mem_filter.mp h).1 (by simp [v0, v2, Fin.ext_iff]) h02
    by_cases h3 : v3 ∈ F
    · have h4n : v4 ∉ F := fun h =>
        hind v3 (Finset.mem_filter.mp h3).1 v4 (Finset.mem_filter.mp h).1
          (by simp [v3, v4, Fin.ext_iff]) h34
      have hsub2 : F ⊆ {v0, v3} := fun x hx => by
        rcases hF_sub x hx with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact False.elim (h1n hx)
        · exact False.elim (h2n hx)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact False.elim (h4n hx)
      exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
    · have hsub2 : F ⊆ {v0, v4} := fun x hx => by
        rcases hF_sub x hx with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact False.elim (h1n hx)
        · exact False.elim (h2n hx)
        · exact False.elim (h3 hx)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
  · by_cases h3 : v3 ∈ F
    · have h3S := (Finset.mem_filter.mp h3).1
      have h1n : v1 ∉ F := fun h =>
        hind v1 (Finset.mem_filter.mp h).1 v3 h3S (by simp [v1, v3, Fin.ext_iff]) h13
      have h2n : v2 ∉ F := fun h =>
        hind v2 (Finset.mem_filter.mp h).1 v3 h3S (by simp [v2, v3, Fin.ext_iff]) h23
      have h4n : v4 ∉ F := fun h =>
        hind v3 h3S v4 (Finset.mem_filter.mp h).1 (by simp [v3, v4, Fin.ext_iff]) h34
      have hsub1 : F ⊆ {v3} := fun x hx => by
        rcases hF_sub x hx with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (h0 hx)
        · exact False.elim (h1n hx)
        · exact False.elim (h2n hx)
        · exact Finset.mem_singleton_self _
        · exact False.elim (h4n hx)
      exact (Finset.card_le_card hsub1).trans (by simp)
    · by_cases h4 : v4 ∈ F
      · have h4S := (Finset.mem_filter.mp h4).1
        have h1n : v1 ∉ F := fun h =>
          hind v1 (Finset.mem_filter.mp h).1 v4 h4S (by simp [v1, v4, Fin.ext_iff]) h14
        have h2n : v2 ∉ F := fun h =>
          hind v2 (Finset.mem_filter.mp h).1 v4 h4S (by simp [v2, v4, Fin.ext_iff]) h24
        have hsub1 : F ⊆ {v4} := fun x hx => by
          rcases hF_sub x hx with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (h0 hx)
          · exact False.elim (h1n hx)
          · exact False.elim (h2n hx)
          · exact False.elim (h3 hx)
          · exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub2 : F ⊆ {v1, v2} := fun x hx => by
          rcases hF_sub x hx with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (h0 hx)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact False.elim (h3 hx)
          · exact False.elim (h4 hx)
        exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))

private theorem getD_eq_getElem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Correctness of `toThreeDM2Nonempty` on graphs with at least one declared vertex. -/
private theorem toThreeDM2Nonempty_mem_iff (x : IndependentSetInstance)
    (hN : 0 < x.graph.distinctVertices.length) :
    x ∈ IndependentSet ↔ toThreeDM2Nonempty x ∈ ThreeDM2 := by
  rw [mem_toThreeDM2Nonempty_iff_indep x hN, mem_IndependentSet_iff]
  rcases x with ⟨G, m⟩
  dsimp only at hN ⊢
  have hW_pos : 0 < pathWidth G.distinctVertices.length := by rw [pathWidth_eq_two_mul_sub]; omega
  have hM₁_le : numVerts1 G.distinctVertices.length ≤ numVerts2 G := Nat.le_add_right _ _
  constructor
  · rintro ⟨I, hIV, hI⟩
    have hI_mem : ∀ v ∈ I, v ∈ G.distinctVertices := fun v hv =>
      Graph.mem_distinctVertices.mpr (hIV v hv)
    let I_idx : Finset (Fin G.distinctVertices.length) :=
      Finset.univ.filter fun i => G.distinctVertices.getD i.val 0 ∈ I
    have hI_card : I_idx.card = m := by
      rw [← hI.card_eq]
      refine Finset.card_bij (fun i _ => G.distinctVertices.getD i.val 0) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq
        rw [getD_eq_getElem_of_lt i₁.isLt, getD_eq_getElem_of_lt i₂.isLt] at heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq)
      · intro v hv
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hI_mem v hv)
        refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [getD_eq_getElem_of_lt hi, heq]; exact hv
        · rw [getD_eq_getElem_of_lt hi, heq]
    let S_main : Finset (Fin (numVerts2 G)) := Finset.univ.filter fun u =>
      u.val < numVerts1 G.distinctVertices.length ∧
        let i := u.val / pathWidth G.distinctVertices.length
        let t := u.val % pathWidth G.distinctVertices.length
        if hi : i < G.distinctVertices.length then
          if (⟨i, hi⟩ : Fin G.distinctVertices.length) ∈ I_idx then t % 2 = 0 else t % 2 = 1
        else False
    let S_lop : Finset (Fin (numVerts2 G)) := Finset.univ.filter fun u =>
      numVerts1 G.distinctVertices.length ≤ u.val ∧
        ((u.val - numVerts1 G.distinctVertices.length) % 5 = 1 ∨
          (u.val - numVerts1 G.distinctVertices.length) % 5 = 2)
    refine ⟨S_main ∪ S_lop, ?_, ?_⟩
    · have hdisj : Disjoint S_main S_lop := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have ha := (Finset.mem_filter.mp h1).2.1
        have hb := (Finset.mem_filter.mp h2).2.1
        omega
      rw [Finset.card_union_of_disjoint hdisj]
      have hcard_main : S_main.card =
          m + G.distinctVertices.length * (G.distinctVertices.length - 1) := by
        have hpart : S_main = Finset.univ.biUnion fun i : Fin G.distinctVertices.length =>
            S_main.filter fun u => u.val / pathWidth G.distinctVertices.length = i.val := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro hu
            have hu1 : u.val < G.distinctVertices.length * pathWidth G.distinctVertices.length :=
              (Finset.mem_filter.mp hu).2.1
            have hdiv : u.val / pathWidth G.distinctVertices.length < G.distinctVertices.length :=
              Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            exact ⟨⟨u.val / pathWidth G.distinctVertices.length, hdiv⟩, hu, rfl⟩
          · rintro ⟨_, hu, _⟩; exact hu
        have hsum : S_main.card = ∑ i : Fin G.distinctVertices.length,
            (if i ∈ I_idx then G.distinctVertices.length else G.distinctVertices.length - 1) := by
          rw [hpart, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · refine (Finset.card_bij
                (fun (u : Fin (numVerts2 G)) _ =>
                  (u.val % pathWidth G.distinctVertices.length) / 2) ?_ ?_ ?_).trans
                (Finset.card_range G.distinctVertices.length)
              · intro u _
                have hmod : u.val % pathWidth G.distinctVertices.length <
                    pathWidth G.distinctVertices.length := Nat.mod_lt _ hW_pos
                have hpw :
                    pathWidth G.distinctVertices.length = 2 * G.distinctVertices.length - 1 := rfl
                exact Finset.mem_range.mpr (by omega)
              · intro u₁ hu₁ u₂ hu₂ heq
                have h1 := Finset.mem_filter.mp hu₁
                have h2 := Finset.mem_filter.mp hu₂
                have hm1 := (Finset.mem_filter.mp h1.1).2.2
                have hm2 := (Finset.mem_filter.mp h2.1).2.2
                simp only [h1.2, i.isLt, ↓reduceDIte, hi, ↓reduceIte] at hm1
                simp only [h2.2, i.isLt, ↓reduceDIte, hi, ↓reduceIte] at hm2
                have hd1 := Nat.div_add_mod u₁.val (pathWidth G.distinctVertices.length)
                have hd2 := Nat.div_add_mod u₂.val (pathWidth G.distinctVertices.length)
                rw [h1.2] at hd1; rw [h2.2] at hd2
                exact Fin.ext (by omega)
              · intro j hj
                rw [Finset.mem_range] at hj
                have h2j : 2 * j < pathWidth G.distinctVertices.length := by
                  rw [pathWidth_eq_two_mul_sub]; omega
                have hltM₁ : i.val * pathWidth G.distinctVertices.length + 2 * j <
                    numVerts1 G.distinctVertices.length := by
                  have h1 : i.val * pathWidth G.distinctVertices.length + 2 * j <
                      (i.val + 1) * pathWidth G.distinctVertices.length := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
                have hdiv_eq : (i.val * pathWidth G.distinctVertices.length + 2 * j) /
                    pathWidth G.distinctVertices.length = i.val := by
                  rw [Nat.mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt h2j, Nat.add_zero]
                have hmod_eq : (i.val * pathWidth G.distinctVertices.length + 2 * j) %
                    pathWidth G.distinctVertices.length = 2 * j := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2j]
                refine ⟨⟨i.val * pathWidth G.distinctVertices.length + 2 * j,
                  lt_of_lt_of_le hltM₁ hM₁_le⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_main, hdiv_eq,
                    hmod_eq, i.isLt, ↓reduceDIte, hi, ↓reduceIte]
                  exact ⟨⟨hltM₁, by omega⟩, trivial⟩
                · simp [hmod_eq]
            · refine (Finset.card_bij
                (fun (u : Fin (numVerts2 G)) _ =>
                  (u.val % pathWidth G.distinctVertices.length) / 2) ?_ ?_ ?_).trans
                (Finset.card_range (G.distinctVertices.length - 1))
              · intro u hu
                have h1 := Finset.mem_filter.mp hu
                have hm1 := (Finset.mem_filter.mp h1.1).2.2
                simp only [h1.2, i.isLt, ↓reduceDIte, hi, ↓reduceIte] at hm1
                have hmod : u.val % pathWidth G.distinctVertices.length <
                    pathWidth G.distinctVertices.length := Nat.mod_lt _ hW_pos
                have hpw :
                    pathWidth G.distinctVertices.length = 2 * G.distinctVertices.length - 1 := rfl
                exact Finset.mem_range.mpr (by omega)
              · intro u₁ hu₁ u₂ hu₂ heq
                have h1 := Finset.mem_filter.mp hu₁
                have h2 := Finset.mem_filter.mp hu₂
                have hm1 := (Finset.mem_filter.mp h1.1).2.2
                have hm2 := (Finset.mem_filter.mp h2.1).2.2
                simp only [h1.2, i.isLt, ↓reduceDIte, hi, ↓reduceIte] at hm1
                simp only [h2.2, i.isLt, ↓reduceDIte, hi, ↓reduceIte] at hm2
                have hd1 := Nat.div_add_mod u₁.val (pathWidth G.distinctVertices.length)
                have hd2 := Nat.div_add_mod u₂.val (pathWidth G.distinctVertices.length)
                rw [h1.2] at hd1; rw [h2.2] at hd2
                exact Fin.ext (by omega)
              · intro j hj
                rw [Finset.mem_range] at hj
                have h2j : 2 * j + 1 < pathWidth G.distinctVertices.length := by
                  rw [pathWidth_eq_two_mul_sub]; omega
                have hltM₁ : i.val * pathWidth G.distinctVertices.length + (2 * j + 1) <
                    numVerts1 G.distinctVertices.length := by
                  have h1 : i.val * pathWidth G.distinctVertices.length + (2 * j + 1) <
                      (i.val + 1) * pathWidth G.distinctVertices.length := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
                have hdiv_eq : (i.val * pathWidth G.distinctVertices.length + (2 * j + 1)) /
                    pathWidth G.distinctVertices.length = i.val := by
                  rw [Nat.mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt h2j, Nat.add_zero]
                have hmod_eq : (i.val * pathWidth G.distinctVertices.length + (2 * j + 1)) %
                    pathWidth G.distinctVertices.length = 2 * j + 1 := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2j]
                refine ⟨⟨i.val * pathWidth G.distinctVertices.length + (2 * j + 1),
                  lt_of_lt_of_le hltM₁ hM₁_le⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_main, hdiv_eq,
                    hmod_eq, i.isLt, ↓reduceDIte, hi, ↓reduceIte]
                  exact ⟨⟨hltM₁, by omega⟩, trivial⟩
                · simp only [hmod_eq]; omega
          · intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro u h1 h2
            exact hij (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hsum]
        have hstep : ∀ i : Fin G.distinctVertices.length,
            (if i ∈ I_idx then G.distinctVertices.length else G.distinctVertices.length - 1) =
              (G.distinctVertices.length - 1) + if i ∈ I_idx then 1 else 0 :=
          fun i => by split_ifs <;> omega
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hI_card]
        omega
      have hcard_lop : S_lop.card = 2 * (lollipopSlots G).length := by
        have hbij :
            S_lop.card = (Finset.range (lollipopSlots G).length ×ˢ Finset.range 2).card := by
          refine Finset.card_bij
            (fun (u : Fin (numVerts2 G)) _ =>
              ((u.val - numVerts1 G.distinctVertices.length) / 5,
                (u.val - numVerts1 G.distinctVertices.length) % 5 - 1)) ?_ ?_ ?_
          · intro u hu
            have ⟨hge, hmod⟩ := (Finset.mem_filter.mp hu).2
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            have hu_lt : u.val <
                numVerts1 G.distinctVertices.length + 5 * (lollipopSlots G).length := u.isLt
            exact ⟨by omega, by omega⟩
          · intro u₁ hu₁ u₂ hu₂ heq
            have ⟨hge1, hm1⟩ := (Finset.mem_filter.mp hu₁).2
            have ⟨hge2, hm2⟩ := (Finset.mem_filter.mp hu₂).2
            have h1 := (Prod.mk.inj heq).1
            have h2 := (Prod.mk.inj heq).2
            exact Fin.ext (by omega)
          · intro p hp
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            have hlt : numVerts1 G.distinctVertices.length + 5 * p.1 + (p.2 + 1) < numVerts2 G := by
              rw [numVerts2_eq_add]; omega
            refine ⟨⟨numVerts1 G.distinctVertices.length + 5 * p.1 + (p.2 + 1), hlt⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lop]
              exact ⟨by omega, by omega⟩
            · exact Prod.ext (by simp only; omega) (by simp only; omega)
        rw [hbij, Finset.card_product, Finset.card_range, Finset.card_range]
        omega
      rw [toThreeDM2Nonempty_target]
      simp only [hcard_main, hcard_lop]
    · intro u hu v hv _ hadj
      rw [graph2_adj_iff] at hadj
      suffices hdir : ∀ a ∈ S_main ∪ S_lop, ∀ b ∈ S_main ∪ S_lop, (a.val, b.val) ∉ edges2 G by
        rcases hadj.2 with h1 | h2
        · exact hdir u hu v hv h1
        · exact hdir v hv u hu h2
      intro a ha b hb he
      rcases List.mem_append.mp he with he1 | helop
      · have ⟨hab, hbM₁⟩ := edges1_lt he1
        have haM₁ : a.val < numVerts1 G.distinctVertices.length := lt_trans hab hbM₁
        have ha' : a ∈ S_main := by
          rcases Finset.mem_union.mp ha with h | h
          · exact h
          · exact False.elim (by have := (Finset.mem_filter.mp h).2.1; omega)
        have hb' : b ∈ S_main := by
          rcases Finset.mem_union.mp hb with h | h
          · exact h
          · exact False.elim (by have := (Finset.mem_filter.mp h).2.1; omega)
        rcases List.mem_append.mp he1 with hpath | hcross
        · obtain ⟨i, hi, t, ht, heq⟩ := mem_pathEdges1_iff.mp hpath
          have ha_val : a.val = i * pathWidth G.distinctVertices.length + t := (Prod.mk.inj heq).1
          have hb_val : b.val = i * pathWidth G.distinctVertices.length + t + 1 :=
            (Prod.mk.inj heq).2
          have hda : a.val / pathWidth G.distinctVertices.length = i := by
            rw [ha_val, Nat.mul_comm, Nat.mul_add_div hW_pos,
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hma : a.val % pathWidth G.distinctVertices.length = t := by
            rw [ha_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdb : b.val / pathWidth G.distinctVertices.length = i := by
            rw [hb_val, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hW_pos,
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmb : b.val % pathWidth G.distinctVertices.length = t + 1 := by
            rw [hb_val, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hpa := (Finset.mem_filter.mp ha').2.2
          have hpb := (Finset.mem_filter.mp hb').2.2
          simp only [hda, hma, hi, ↓reduceDIte] at hpa
          simp only [hdb, hmb, hi, ↓reduceDIte] at hpb
          split_ifs at hpa hpb <;> omega
        · obtain ⟨i, hi, j, hj, _, hadjG, heq⟩ := mem_crossEdges1_iff.mp hcross
          have ha_val : a.val = i * pathWidth G.distinctVertices.length + 2 * j :=
            (Prod.mk.inj heq).1
          have hb_val : b.val = j * pathWidth G.distinctVertices.length + 2 * i :=
            (Prod.mk.inj heq).2
          have h2j : 2 * j < pathWidth G.distinctVertices.length := by
            rw [pathWidth_eq_two_mul_sub]; omega
          have h2i : 2 * i < pathWidth G.distinctVertices.length := by
            rw [pathWidth_eq_two_mul_sub]; omega
          have hda : a.val / pathWidth G.distinctVertices.length = i := by
            rw [ha_val, Nat.mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt h2j, Nat.add_zero]
          have hma : a.val % pathWidth G.distinctVertices.length = 2 * j := by
            rw [ha_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2j]
          have hdb : b.val / pathWidth G.distinctVertices.length = j := by
            rw [hb_val, Nat.mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt h2i, Nat.add_zero]
          have hmb : b.val % pathWidth G.distinctVertices.length = 2 * i := by
            rw [hb_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2i]
          have hpa := (Finset.mem_filter.mp ha').2.2
          have hpb := (Finset.mem_filter.mp hb').2.2
          simp only [hda, hma, hi, ↓reduceDIte] at hpa
          simp only [hdb, hmb, hj, ↓reduceDIte] at hpb
          have hiI : (⟨i, hi⟩ : Fin G.distinctVertices.length) ∈ I_idx := by
            by_contra hnot; simp [hnot] at hpa
          have hjI : (⟨j, hj⟩ : Fin G.distinctVertices.length) ∈ I_idx := by
            by_contra hnot; simp [hnot] at hpb
          have hv_i : G.distinctVertices.getD i 0 ∈ I := (Finset.mem_filter.mp hiI).2
          have hv_j : G.distinctVertices.getD j 0 ∈ I := (Finset.mem_filter.mp hjI).2
          exact hI.isIndepSet hv_i hv_j (G.toSimpleGraph.ne_of_adj hadjG) hadjG
      · obtain ⟨⟨w, idx⟩, _, hge⟩ := List.mem_flatMap.mp helop
        rw [mem_lollipopGadgetEdges_iff] at hge
        have hcheck : ∀ z ∈ S_main ∪ S_lop,
            numVerts1 G.distinctVertices.length ≤ z.val →
              (z.val - numVerts1 G.distinctVertices.length) % 5 = 1 ∨
                (z.val - numVerts1 G.distinctVertices.length) % 5 = 2 := by
          intro z hz hgeZ
          rcases Finset.mem_union.mp hz with h | h
          · exact False.elim (by have := (Finset.mem_filter.mp h).2.1; omega)
          · exact (Finset.mem_filter.mp h).2.2
        rcases hge with h | h | h | h | h | h | h | h
        · have hb_val := (Prod.mk.inj h).2; have := hcheck b hb (by omega); omega
        · have ha_val := (Prod.mk.inj h).1; have := hcheck a ha (by omega); omega
        · have ha_val := (Prod.mk.inj h).1; have := hcheck a ha (by omega); omega
        · have hb_val := (Prod.mk.inj h).2; have := hcheck b hb (by omega); omega
        · have hb_val := (Prod.mk.inj h).2; have := hcheck b hb (by omega); omega
        · have hb_val := (Prod.mk.inj h).2; have := hcheck b hb (by omega); omega
        · have hb_val := (Prod.mk.inj h).2; have := hcheck b hb (by omega); omega
        · have hb_val := (Prod.mk.inj h).2; have := hcheck b hb (by omega); omega
  · rintro ⟨S, hcard, hind⟩
    set S_main := S.filter fun u => u.val < numVerts1 G.distinctVertices.length
    set S_lop := S.filter fun u => ¬u.val < numVerts1 G.distinctVertices.length
    have hsplit : S_main.card + S_lop.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S)
        (p := fun u => u.val < numVerts1 G.distinctVertices.length)
    have hSlop_le : S_lop.card ≤ 2 * (lollipopSlots G).length := by
      have hpart : S_lop = (Finset.range (lollipopSlots G).length).biUnion fun idx =>
          S.filter fun v =>
            numVerts1 G.distinctVertices.length + 5 * idx ≤ v.val ∧
              v.val < numVerts1 G.distinctVertices.length + 5 * idx + 5 := by
        ext v
        simp only [S_lop, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hvS, hvge⟩
          have hvlt : v.val <
              numVerts1 G.distinctVertices.length + 5 * (lollipopSlots G).length := v.isLt
          exact ⟨(v.val - numVerts1 G.distinctVertices.length) / 5, by omega, hvS, by omega,
            by omega⟩
        · rintro ⟨idx, _, hvS, hlo, _⟩
          exact ⟨hvS, by omega⟩
      rw [hpart]
      calc ((Finset.range (lollipopSlots G).length).biUnion fun idx =>
              S.filter fun v =>
                numVerts1 G.distinctVertices.length + 5 * idx ≤ v.val ∧
                  v.val < numVerts1 G.distinctVertices.length + 5 * idx + 5).card
          ≤ ∑ idx ∈ Finset.range (lollipopSlots G).length,
              (S.filter fun v =>
                numVerts1 G.distinctVertices.length + 5 * idx ≤ v.val ∧
                  v.val < numVerts1 G.distinctVertices.length + 5 * idx + 5).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _idx ∈ Finset.range (lollipopSlots G).length, 2 := Finset.sum_le_sum fun idx hidx =>
            lollipop_indep_le hind (Finset.mem_range.mp hidx)
        _ = 2 * (lollipopSlots G).length := by simp [Nat.mul_comm]
    let P (i : Fin G.distinctVertices.length) : Finset ℕ :=
      (Finset.range (pathWidth G.distinctVertices.length)).filter fun t =>
        ∃ h : i.val * pathWidth G.distinctVertices.length + t < numVerts2 G,
          (⟨i.val * pathWidth G.distinctVertices.length + t, h⟩ : Fin (numVerts2 G)) ∈ S
    have hP_prop : ∀ i : Fin G.distinctVertices.length,
        (P i).card ≤ G.distinctVertices.length ∧
          ((P i).card = G.distinctVertices.length →
            ∀ j < G.distinctVertices.length, 2 * j ∈ P i) := by
      intro i
      refine path_indep_le rfl hN (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1) ?_
      rintro t ht ⟨h1, h2⟩
      obtain ⟨h1_lt, h1S⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨h2_lt, h2S⟩ := (Finset.mem_filter.mp h2).2
      have hne : (⟨i.val * pathWidth G.distinctVertices.length + t, h1_lt⟩ : Fin (numVerts2 G)) ≠
          ⟨i.val * pathWidth G.distinctVertices.length + (t + 1), h2_lt⟩ := by
        simp [Fin.ext_iff]
      have hedge : (i.val * pathWidth G.distinctVertices.length + t,
          i.val * pathWidth G.distinctVertices.length + t + 1) ∈ edges2 G :=
        List.mem_append_left _ (List.mem_append_left _
          (mem_pathEdges1_iff.mpr ⟨i.val, i.isLt, t, by rw [pathWidth_eq_two_mul_sub]; omega, rfl⟩))
      exact hind _ h1S _ h2S hne (graph2_adj_iff.mpr ⟨hne, Or.inl hedge⟩)
    have hSmain_eq : S_main.card = ∑ i : Fin G.distinctVertices.length, (P i).card := by
      have hpart : S_main = Finset.univ.biUnion fun i : Fin G.distinctVertices.length =>
          S_main.filter fun u => u.val / pathWidth G.distinctVertices.length = i.val := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hu
          have hu1 : u.val < G.distinctVertices.length * pathWidth G.distinctVertices.length :=
            (Finset.mem_filter.mp hu).2
          have hdiv : u.val / pathWidth G.distinctVertices.length < G.distinctVertices.length :=
            Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          exact ⟨⟨u.val / pathWidth G.distinctVertices.length, hdiv⟩, hu, rfl⟩
        · rintro ⟨_, hu, _⟩; exact hu
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.card_bij
          (fun (u : Fin (numVerts2 G)) _ => u.val % pathWidth G.distinctVertices.length) ?_ ?_ ?_
        · intro u hu
          have hu1 := Finset.mem_filter.mp hu
          have huS := (Finset.mem_filter.mp hu1.1).1
          have hmod : u.val % pathWidth G.distinctVertices.length <
              pathWidth G.distinctVertices.length := Nat.mod_lt _ hW_pos
          have hval : i.val * pathWidth G.distinctVertices.length +
              u.val % pathWidth G.distinctVertices.length = u.val := by
            have := Nat.div_add_mod u.val (pathWidth G.distinctVertices.length)
            rw [hu1.2] at this; linarith
          have hlt' : i.val * pathWidth G.distinctVertices.length +
              u.val % pathWidth G.distinctVertices.length < numVerts2 G := by
            rw [hval]; exact u.isLt
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod, hlt', ?_⟩
          convert huS using 1
          exact Fin.ext hval
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hd1 := Nat.div_add_mod u₁.val (pathWidth G.distinctVertices.length)
          have hd2 := Nat.div_add_mod u₂.val (pathWidth G.distinctVertices.length)
          rw [h1] at hd1; rw [h2] at hd2
          exact Fin.ext (by omega)
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have htW : t < pathWidth G.distinctVertices.length := Finset.mem_range.mp ht'.1
          obtain ⟨hlt, hmemS⟩ := ht'.2
          have hltM₁ : i.val * pathWidth G.distinctVertices.length + t <
              numVerts1 G.distinctVertices.length := by
            have h1 : i.val * pathWidth G.distinctVertices.length + t <
                (i.val + 1) * pathWidth G.distinctVertices.length := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
          refine ⟨⟨i.val * pathWidth G.distinctVertices.length + t, hlt⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemS, hltM₁⟩, ?_⟩
            dsimp only
            rw [Nat.mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt htW, Nat.add_zero]
          · dsimp only
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htW]
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact hij (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    let I_idx : Finset (Fin G.distinctVertices.length) :=
      Finset.univ.filter fun i => (P i).card = G.distinctVertices.length
    have hSmain_le : S_main.card ≤
        I_idx.card + G.distinctVertices.length * (G.distinctVertices.length - 1) := by
      rw [hSmain_eq]
      have hpoint : ∀ i : Fin G.distinctVertices.length,
          (P i).card ≤ (G.distinctVertices.length - 1) + if i ∈ I_idx then 1 else 0 := by
        intro i
        have hle := (hP_prop i).1
        by_cases hi : (P i).card = G.distinctVertices.length
        · have : i ∈ I_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          simp [this]; omega
        · have : i ∉ I_idx := by simp [I_idx, hi]
          simp [this]; omega
      calc ∑ i : Fin G.distinctVertices.length, (P i).card
          ≤ ∑ i : Fin G.distinctVertices.length,
              ((G.distinctVertices.length - 1) + if i ∈ I_idx then 1 else 0) :=
            Finset.sum_le_sum fun i _ => hpoint i
        _ = G.distinctVertices.length * (G.distinctVertices.length - 1) + I_idx.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
        _ = I_idx.card + G.distinctVertices.length * (G.distinctVertices.length - 1) :=
            Nat.add_comm _ _
    have hm_le : m ≤ I_idx.card := by
      rw [toThreeDM2Nonempty_target] at hcard
      dsimp only at hcard
      omega
    obtain ⟨I_sub, hI_sub, hI_sub_card⟩ := Finset.exists_subset_card_eq hm_le
    let S_out : Finset ℕ := I_sub.image fun i => G.distinctVertices.getD i.val 0
    have hinj : Set.InjOn (fun i : Fin G.distinctVertices.length => G.distinctVertices.getD i.val 0)
        (I_sub : Set (Fin G.distinctVertices.length)) := by
      intro i₁ _ i₂ _ heq
      dsimp only at heq
      rw [getD_eq_getElem_of_lt i₁.isLt, getD_eq_getElem_of_lt i₂.isLt] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq)
    refine ⟨S_out, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      rw [getD_eq_getElem_of_lt i.isLt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem i.isLt)
    · rw [SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hI_sub_card]⟩
      intro u hu v hv huv hadj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij_ne : i ≠ j := fun h => huv (by rw [h])
      have hiN : (P i).card = G.distinctVertices.length := (Finset.mem_filter.mp (hI_sub hi)).2
      have hjN : (P j).card = G.distinctVertices.length := (Finset.mem_filter.mp (hI_sub hj)).2
      obtain ⟨hlt1, hS1⟩ := (Finset.mem_filter.mp ((hP_prop i).2 hiN j.val j.isLt)).2
      obtain ⟨hlt2, hS2⟩ := (Finset.mem_filter.mp ((hP_prop j).2 hjN i.val i.isLt)).2
      have h2j : 2 * j.val < pathWidth G.distinctVertices.length := by
        rw [pathWidth_eq_two_mul_sub]; omega
      have h2i : 2 * i.val < pathWidth G.distinctVertices.length := by
        rw [pathWidth_eq_two_mul_sub]; omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hij | hji
      · have hne : (⟨i.val * pathWidth G.distinctVertices.length + 2 * j.val, hlt1⟩ :
            Fin (numVerts2 G)) ≠
            ⟨j.val * pathWidth G.distinctVertices.length + 2 * i.val, hlt2⟩ := by
          intro heq
          have hval : i.val * pathWidth G.distinctVertices.length + 2 * j.val =
              j.val * pathWidth G.distinctVertices.length + 2 * i.val := congrArg Fin.val heq
          have hlt_a : i.val * pathWidth G.distinctVertices.length + 2 * j.val <
              (i.val + 1) * pathWidth G.distinctVertices.length := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle_b : (i.val + 1) * pathWidth G.distinctVertices.length ≤
              j.val * pathWidth G.distinctVertices.length := Nat.mul_le_mul_right _ hij
          omega
        have hedge : (i.val * pathWidth G.distinctVertices.length + 2 * j.val,
            j.val * pathWidth G.distinctVertices.length + 2 * i.val) ∈ edges2 G :=
          List.mem_append_left _ (List.mem_append_right _
            (mem_crossEdges1_iff.mpr ⟨i.val, i.isLt, j.val, j.isLt, hij, hadj, rfl⟩))
        exact hind _ hS1 _ hS2 hne (graph2_adj_iff.mpr ⟨hne, Or.inl hedge⟩)
      · have hne : (⟨j.val * pathWidth G.distinctVertices.length + 2 * i.val, hlt2⟩ :
            Fin (numVerts2 G)) ≠
            ⟨i.val * pathWidth G.distinctVertices.length + 2 * j.val, hlt1⟩ := by
          intro heq
          have hval : j.val * pathWidth G.distinctVertices.length + 2 * i.val =
              i.val * pathWidth G.distinctVertices.length + 2 * j.val := congrArg Fin.val heq
          have hlt_a : j.val * pathWidth G.distinctVertices.length + 2 * i.val <
              (j.val + 1) * pathWidth G.distinctVertices.length := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle_b : (j.val + 1) * pathWidth G.distinctVertices.length ≤
              i.val * pathWidth G.distinctVertices.length := Nat.mul_le_mul_right _ hji
          omega
        have hedge : (j.val * pathWidth G.distinctVertices.length + 2 * i.val,
            i.val * pathWidth G.distinctVertices.length + 2 * j.val) ∈ edges2 G :=
          List.mem_append_left _ (List.mem_append_right _
            (mem_crossEdges1_iff.mpr ⟨j.val, j.isLt, i.val, i.isLt, hji, hadj.symm, rfl⟩))
        exact hind _ hS2 _ hS1 hne (graph2_adj_iff.mpr ⟨hne, Or.inl hedge⟩)

/-- Full membership equivalence for `independentSetToThreeDM2`. -/
theorem independentSetToThreeDM2_mem_iff (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔ independentSetToThreeDM2 x ∈ ThreeDM2 := by
  by_cases hN : x.graph.distinctVertices.length = 0
  · rw [independentSetToThreeDM2_of_empty hN]
    have hV_empty : x.graph.vertices = [] := by
      have hcard := Graph.length_distinctVertices x.graph
      rw [hN, eq_comm, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at hcard
      exact hcard
    rw [mem_IndependentSet_iff]
    by_cases hm : x.m = 0
    · simp only [hm, ↓reduceIte, k4Dual_zero_mem, iff_true]
      refine ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
      simp [SimpleGraph.isNIndepSet_iff]
    · simp only [hm, ↓reduceIte, k4Dual_two_not_mem, iff_false]
      rintro ⟨S, hSV, hS⟩
      have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        have := hSV v hv; simp [hV_empty] at this
      rw [hS_empty] at hS
      have hc := hS.card_eq
      simp at hc
      exact hm hc.symm
  · have hpos : 0 < x.graph.distinctVertices.length := Nat.pos_of_ne_zero hN
    rw [independentSetToThreeDM2_of_pos hpos]
    exact toThreeDM2Nonempty_mem_iff x hpos

/-! ### Polynomial-time computability of `independentSetToThreeDM2` -/

private theorem computableInPolyTime_pathWidth :
    ComputableInPolyTime pathWidth encUnary encUnary := by
  have heq : pathWidth = fun N => 2 * N - 1 := funext pathWidth_eq_two_mul_sub
  rw [heq]
  fun_prop

attribute [local fun_prop] computableInPolyTime_pathWidth

private theorem computableInPolyTime_numVerts1 :
    ComputableInPolyTime numVerts1 encUnary encUnary := by
  have heq : numVerts1 = fun N => N * pathWidth N := funext numVerts1_eq_mul
  rw [heq]
  fun_prop

attribute [local fun_prop] computableInPolyTime_numVerts1

private theorem computableInPolyTime_pathEdges1 :
    ComputableInPolyTime pathEdges1 encUnary (encList (encPair encNat encNat)) := by
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range (pathWidth p.1 - 1)).map fun t =>
          (p.2 * pathWidth p.1 + t, p.2 * pathWidth p.1 + t + 1))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    refine mapWithInput (encIn := encPair encUnary encUnary) (encA := encUnary)
      (encB := encPair encNat encNat) (by fun_prop) ?_
    have h1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => q.1.2 * pathWidth q.1.1 + q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => q.1.2 * pathWidth q.1.1 + q.2 + 1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
    exact (unary_to_binary.comp h1).prod (unary_to_binary.comp h2)
  have heq : pathEdges1 = fun N =>
      (List.range N).flatMap fun i =>
        (List.range (pathWidth N - 1)).map fun t =>
          (i * pathWidth N + t, i * pathWidth N + t + 1) :=
    funext pathEdges1_eq_flatMap
  rw [heq]
  exact flatMapWithInput (encIn := encUnary) (encA := encUnary) (encB := encPair encNat encNat)
    (by fun_prop) hinner

attribute [local fun_prop] computableInPolyTime_pathEdges1

private theorem computableInPolyTime_crossEdges1 :
    ComputableInPolyTime crossEdges1 encGraph (encList (encPair encNat encNat)) := by
  let encQ := encPair (encPair encGraph encUnary) encUnary
  let encE := encList (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph :=
    (fst encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)
  have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)
  have hj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encUnary :=
    snd (encPair encGraph encUnary) encUnary
  have hV : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices)
      encQ (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hN : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.length)
      encQ encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hW : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => pathWidth q.1.1.distinctVertices.length) encQ encUnary :=
    computableInPolyTime_pathWidth.comp hN
  have hvi : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0) encQ encNat :=
    listGetDWithInput hV hi 0
  have hvj : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0) encQ encNat :=
    listGetDWithInput hV hj 0
  have hlt : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2)) encQ encBool :=
    unary_lt.comp (hi.prod hj)
  have hadj : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
          (q.1.1.distinctVertices.getD q.2 0)) encQ encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hvi hvj
  have hcond : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0)) encQ encBool :=
    bool_and.comp (hlt.prod hadj)
  have htwo : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => 2) encQ encUnary := const 2
  have ha : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.2 * pathWidth q.1.1.distinctVertices.length + 2 * q.2)
      encQ encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' hi hW) (unary_mul' htwo hj))
  have hb : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.2 * pathWidth q.1.1.distinctVertices.length + 2 * q.1.2)
      encQ encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' hj hW) (unary_mul' htwo hi))
  have hnil : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => ([] : List (ℕ × ℕ))) encQ encE :=
    const []
  have hsingle : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        [(q.1.2 * pathWidth q.1.1.distinctVertices.length + 2 * q.2,
          q.2 * pathWidth q.1.1.distinctVertices.length + 2 * q.1.2)]) encQ encE :=
    cons' (ha.prod hb) hnil
  have hcell : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        if decide (q.1.2 < q.2) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0) then
          [(q.1.2 * pathWidth q.1.1.distinctVertices.length + 2 * q.2,
            q.2 * pathWidth q.1.1.distinctVertices.length + 2 * q.1.2)]
        else []) encQ encE :=
    ite' hcond hsingle hnil
  have hlenG : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp Graph.computableInPolyTime_distinctVertices
  have hrangeP : ComputableInPolyTime (fun p : Graph × ℕ => List.range p.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) :=
    range.comp (hlenG.comp (fst encGraph encUnary))
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).flatMap fun j =>
          if decide (p.2 < j) &&
              p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0) then
            [(p.2 * pathWidth p.1.distinctVertices.length + 2 * j,
              j * pathWidth p.1.distinctVertices.length + 2 * p.2)]
          else [])
      (encPair encGraph encUnary) encE :=
    flatMapWithInput hrangeP hcell
  have hout : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (List.range G.distinctVertices.length).flatMap fun j =>
            if decide (i < j) &&
                G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) then
              [(i * pathWidth G.distinctVertices.length + 2 * j,
                j * pathWidth G.distinctVertices.length + 2 * i)]
            else []) encGraph encE :=
    flatMapWithInput (range.comp hlenG) hinner
  exact hout

attribute [local fun_prop] computableInPolyTime_crossEdges1

private theorem computableInPolyTime_edges1 :
    ComputableInPolyTime edges1 encGraph (encList (encPair encNat encNat)) := by
  have hp : ComputableInPolyTime (fun G : Graph => pathEdges1 G.distinctVertices.length)
      encGraph (encList (encPair encNat encNat)) := by fun_prop
  have heq : edges1 = fun G => pathEdges1 G.distinctVertices.length ++ crossEdges1 G :=
    funext edges1_eq_append
  rw [heq]
  exact (listAppend (encPair encNat encNat)).comp (hp.prod computableInPolyTime_crossEdges1)

attribute [local fun_prop] computableInPolyTime_edges1

private theorem computableInPolyTime_listDeg :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => listDeg p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encUnary := by
  have heq : (fun p : List (ℕ × ℕ) × ℕ => listDeg p.1 p.2) =
      fun p => p.1.countP fun e => decide (e.1 = p.2) || decide (e.2 = p.2) :=
    funext fun p => listDeg_eq_countP p.1 p.2
  rw [heq]
  exact countPWithInput (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_lollipopSlots :
    ComputableInPolyTime lollipopSlots encGraph (encList encUnary) := by
  have hdeg : ComputableInPolyTime (fun p : Graph × ℕ => listDeg (edges1 p.1) p.2)
      (encPair encGraph encUnary) encUnary :=
    computableInPolyTime_listDeg.comp
      ((computableInPolyTime_edges1.comp (fst encGraph encUnary)).prod
        (unary_to_binary.comp (snd encGraph encUnary)))
  have hcnt : ComputableInPolyTime (fun p : Graph × ℕ => 3 - listDeg (edges1 p.1) p.2)
      (encPair encGraph encUnary) encUnary := unary_sub.comp ((const 3).prod hdeg)
  have hrep : ComputableInPolyTime
      (fun p : Graph × ℕ => List.replicate (3 - listDeg (edges1 p.1) p.2) p.2)
      (encPair encGraph encUnary) (encList encUnary) :=
    replicate hcnt (snd encGraph encUnary)
  have heq : lollipopSlots = fun G =>
      (List.range (numVerts1 G.distinctVertices.length)).flatMap fun u =>
        List.replicate (3 - listDeg (edges1 G) u) u :=
    funext lollipopSlots_eq_flatMap
  rw [heq]
  exact flatMapWithInput (range.comp (by fun_prop)) hrep

attribute [local fun_prop] computableInPolyTime_lollipopSlots

private theorem computableInPolyTime_lollipopGadgetEdges :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => lollipopGadgetEdges q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  let encE := encList (encPair encNat encNat)
  have hM : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encQ encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encQ encNat :=
    unary_to_binary.comp ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
  have hidx : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encUnary :=
    snd (encPair encUnary encUnary) encUnary
  have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + 5 * q.2) encQ encUnary :=
    unary_add' hM (unary_mul' (const 5) hidx)
  have hb0 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + 5 * q.2) encQ encNat :=
    unary_to_binary.comp hb
  have hb1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + 5 * q.2 + 1) encQ encNat :=
    unary_to_binary.comp (unary_add' hb (const 1))
  have hb2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + 5 * q.2 + 2) encQ encNat :=
    unary_to_binary.comp (unary_add' hb (const 2))
  have hb3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + 5 * q.2 + 3) encQ encNat :=
    unary_to_binary.comp (unary_add' hb (const 3))
  have hb4 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + 5 * q.2 + 4) encQ encNat :=
    unary_to_binary.comp (unary_add' hb (const 4))
  have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => ([] : List (ℕ × ℕ))) encQ encE :=
    const []
  have h8 := cons' (hb3.prod hb4) hnil
  have h7 := cons' (hb2.prod hb4) h8
  have h6 := cons' (hb2.prod hb3) h7
  have h5 := cons' (hb1.prod hb4) h6
  have h4 := cons' (hb1.prod hb3) h5
  have h3 := cons' (hb0.prod hb2) h4
  have h2 := cons' (hb0.prod hb1) h3
  have h1 := cons' (hu.prod hb0) h2
  exact h1

private theorem computableInPolyTime_lollipopEdges :
    ComputableInPolyTime lollipopEdges encGraph (encList (encPair encNat encNat)) := by
  let encP := encPair encGraph (encPair encUnary encUnary)
  have hlenG : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp Graph.computableInPolyTime_distinctVertices
  have hm1 : ComputableInPolyTime (fun G : Graph => numVerts1 G.distinctVertices.length)
      encGraph encUnary :=
    computableInPolyTime_numVerts1.comp hlenG
  have hzip : ComputableInPolyTime (fun G : Graph => (lollipopSlots G).zipIdx)
      encGraph (encList (encPair encUnary encUnary)) :=
    (zipIdx encUnary).comp computableInPolyTime_lollipopSlots
  have hG : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.1) encP encGraph :=
    fst encGraph (encPair encUnary encUnary)
  have hpair : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2)
      encP (encPair encUnary encUnary) :=
    snd encGraph (encPair encUnary encUnary)
  have hgad : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) =>
        lollipopGadgetEdges (numVerts1 q.1.distinctVertices.length) q.2.1 q.2.2)
      encP (encList (encPair encNat encNat)) := by
    have hres := computableInPolyTime_lollipopGadgetEdges.comp'
      (((hm1.comp' hG).prod hpair.fst').prod hpair.snd')
    dsimp only at hres
    exact hres
  have hout : ComputableInPolyTime
      (fun G : Graph =>
        (lollipopSlots G).zipIdx.flatMap fun p =>
          lollipopGadgetEdges (numVerts1 G.distinctVertices.length) p.1 p.2)
      encGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput hzip hgad
  have heq : lollipopEdges = fun G : Graph =>
      (lollipopSlots G).zipIdx.flatMap fun p =>
        lollipopGadgetEdges (numVerts1 G.distinctVertices.length) p.1 p.2 := by
    funext G
    rfl
  rw [heq]
  exact hout

attribute [local fun_prop] computableInPolyTime_lollipopEdges

private theorem computableInPolyTime_edges2 :
    ComputableInPolyTime edges2 encGraph (encList (encPair encNat encNat)) := by
  have heq : edges2 = fun G => edges1 G ++ lollipopEdges G := funext edges2_eq_append
  rw [heq]
  exact (listAppend (encPair encNat encNat)).comp
    (computableInPolyTime_edges1.prod computableInPolyTime_lollipopEdges)

attribute [local fun_prop] computableInPolyTime_edges2

private theorem computableInPolyTime_numVerts2 :
    ComputableInPolyTime numVerts2 encGraph encUnary := by
  have hm1 : ComputableInPolyTime (fun G : Graph => numVerts1 G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun G : Graph => (lollipopSlots G).length)
      encGraph encUnary := (ComputableInPolyTime.length (enc := encUnary)).comp
        computableInPolyTime_lollipopSlots
  have heq : numVerts2 = fun G =>
      numVerts1 G.distinctVertices.length + 5 * (lollipopSlots G).length :=
    funext numVerts2_eq_add
  rw [heq]
  exact unary_add' hm1 (unary_mul' (const 5) hd)

attribute [local fun_prop] computableInPolyTime_numVerts2

private theorem computableInPolyTime_vertexTriple :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => vertexTriple p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat)
      (encPair encNat (encPair encNat encNat)) := by
  have hzip : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.zipIdx)
      (encPair (encList (encPair encNat encNat)) encNat)
      (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        p.1.zipIdx.filter fun q => decide (q.1.1 = p.2) || decide (q.1.2 = p.2))
      (encPair (encList (encPair encNat encNat)) encNat)
      (encList (encPair (encPair encNat encNat) encUnary)) :=
    filterWithInput hzip (by fun_prop)
  have hmapU : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => incidentEdgeIndices p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) (encList encUnary) :=
    (map (snd (encPair encNat encNat) encUnary)).comp hfilt
  have hinc : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => incidentEdgeIndices p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) (encList encNat) := by
    have hm := (map unary_to_binary).comp hmapU
    simpa only [Function.comp_def, List.map_id'] using hm
  have h0 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (incidentEdgeIndices p.1 p.2).getD 0 0)
      (encPair (encList (encPair encNat encNat)) encNat) encNat :=
    listGetDWithInput hinc (const 0) 0
  have h1 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (incidentEdgeIndices p.1 p.2).getD 1 0)
      (encPair (encList (encPair encNat encNat)) encNat) encNat :=
    listGetDWithInput hinc (const 1) 0
  have h2 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (incidentEdgeIndices p.1 p.2).getD 2 0)
      (encPair (encList (encPair encNat encNat)) encNat) encNat :=
    listGetDWithInput hinc (const 2) 0
  have heq : (fun p : List (ℕ × ℕ) × ℕ => vertexTriple p.1 p.2) =
      fun p => ((incidentEdgeIndices p.1 p.2).getD 0 0,
        ((incidentEdgeIndices p.1 p.2).getD 1 0, (incidentEdgeIndices p.1 p.2).getD 2 0)) :=
    funext fun p => vertexTriple_eq_getD p.1 p.2
  rw [heq]
  exact h0.prod (h1.prod h2)

/-- `independentSetToThreeDM2` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToThreeDM2 :
    ComputableInPolyTime independentSetToThreeDM2
      encIndependentSetInstance encThreeDM2Instance := by
  have hG : ComputableInPolyTime IndependentSetInstance.graph
      encIndependentSetInstance encGraph := by fun_prop
  have hm : ComputableInPolyTime IndependentSetInstance.m
      encIndependentSetInstance encNat := by fun_prop
  have hN : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hE2 : ComputableInPolyTime (fun x : IndependentSetInstance => edges2 x.graph)
      encIndependentSetInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_edges2.comp hG
  have hV2 : ComputableInPolyTime (fun x : IndependentSetInstance => numVerts2 x.graph)
      encIndependentSetInstance encUnary :=
    computableInPolyTime_numVerts2.comp hG
  have hD : ComputableInPolyTime (fun x : IndependentSetInstance => (lollipopSlots x.graph).length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp
      (computableInPolyTime_lollipopSlots.comp hG)
  have hvt : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ => vertexTriple (edges2 p.1.graph) p.2)
      (encPair encIndependentSetInstance encUnary) (encPair encNat (encPair encNat encNat)) := by
    have hres := computableInPolyTime_vertexTriple.comp'
      ((hE2.comp' (fst encIndependentSetInstance encUnary)).prod
        (unary_to_binary.comp' (snd encIndependentSetInstance encUnary)))
    dsimp only at hres
    exact hres
  have hsets : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (List.range (numVerts2 x.graph)).map (vertexTriple (edges2 x.graph)))
      encIndependentSetInstance (encList (encPair encNat (encPair encNat encNat))) :=
    mapWithInput (range.comp' hV2) hvt
  have hNsub : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length - 1)
      encIndependentSetInstance encUnary := unary_sub.comp (hN.prod (const 1))
  have hshift : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
          2 * (lollipopSlots x.graph).length)
      encIndependentSetInstance encUnary :=
    unary_add' (unary_mul' hN hNsub) (unary_mul' (const 2) hD)
  have htarg : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        x.m + x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
          2 * (lollipopSlots x.graph).length)
      encIndependentSetInstance encNat := by
    have h1 := binary_add' hm (unary_to_binary.comp hshift)
    have heq : (fun x : IndependentSetInstance =>
        x.m + x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
          2 * (lollipopSlots x.graph).length) =
      (fun x : IndependentSetInstance =>
        x.m + (x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
          2 * (lollipopSlots x.graph).length)) := by
      funext x; omega
    rw [heq]; exact h1
  have hlenE2 : ComputableInPolyTime (fun x : IndependentSetInstance => (edges2 x.graph).length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hE2
  have hnonempty : ComputableInPolyTime toThreeDM2Nonempty
      encIndependentSetInstance encThreeDM2Instance := by
    have heq : toThreeDM2Nonempty = fun x : IndependentSetInstance =>
        ThreeDM2Instance.mk (edges2 x.graph).length
          ((List.range (numVerts2 x.graph)).map (vertexTriple (edges2 x.graph)))
          (x.m + x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
            2 * (lollipopSlots x.graph).length) := by
      funext x
      rfl
    rw [heq]
    exact computableInPolyTime_mk_ThreeDM2Instance hlenE2 hsets htarg
  have hzeroNat : ComputableInPolyTime (fun _ : IndependentSetInstance => 0)
      encIndependentSetInstance encNat := const 0
  have hzeroU : ComputableInPolyTime (fun _ : IndependentSetInstance => 0)
      encIndependentSetInstance encUnary := const 0
  have hk0 : ComputableInPolyTime (fun _ : IndependentSetInstance => k4Dual 0)
      encIndependentSetInstance encThreeDM2Instance := const (k4Dual 0)
  have hk2 : ComputableInPolyTime (fun _ : IndependentSetInstance => k4Dual 2)
      encIndependentSetInstance encThreeDM2Instance := const (k4Dual 2)
  have hbeq_m : ComputableInPolyTime (fun x : IndependentSetInstance => x.m == 0)
      encIndependentSetInstance encBool := hm.beq hzeroNat
  have hbranch0 : ComputableInPolyTime
      (fun x : IndependentSetInstance => if x.m == 0 then k4Dual 0 else k4Dual 2)
      encIndependentSetInstance encThreeDM2Instance :=
    ite' hbeq_m hk0 hk2
  have hcond : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length == 0)
      encIndependentSetInstance encBool := hN.beq hzeroU
  have hfinal : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        if x.graph.distinctVertices.length == 0 then
          if x.m == 0 then k4Dual 0 else k4Dual 2
        else toThreeDM2Nonempty x)
      encIndependentSetInstance encThreeDM2Instance :=
    ite' hcond hbranch0 hnonempty
  have heq_all : independentSetToThreeDM2 = fun x : IndependentSetInstance =>
      if x.graph.distinctVertices.length == 0 then
        if x.m == 0 then k4Dual 0 else k4Dual 2
      else toThreeDM2Nonempty x := by
    funext x
    rfl
  rw [heq_all]
  exact hfinal

end ThreeDM2Reduction

/-- Polynomial-time many-one reduction from `IndependentSet` to `ThreeDM2`. -/
theorem polyTimeReducible_IndependentSet_ThreeDM2 :
    PolyTimeReducible encIndependentSetInstance encThreeDM2Instance IndependentSet ThreeDM2 :=
  ⟨ThreeDM2Reduction.independentSetToThreeDM2,
    ThreeDM2Reduction.computableInPolyTime_independentSetToThreeDM2,
    ThreeDM2Reduction.independentSetToThreeDM2_mem_iff⟩

/-- **2-bounded 3-set packing (`3DM-2`) is `NP`-hard** under standard Lean axioms. -/
theorem threeDM2_npHard : NPHard encThreeDM2Instance ThreeDM2 :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_ThreeDM2

end Papers.arxiv_2308_15936
