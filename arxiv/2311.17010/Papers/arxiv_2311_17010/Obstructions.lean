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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Complement Obstruction Equivalence and `4`-Obstruction Properties

Proves the complement-graph equivalence between `(n - d)`-Node-Connectivity Augmentation and
`d`-Obstruction Covering (`Theorem~\ref{thm:from_connectivity_to_obstructions}`,
`main.tex:159,178,254`), together with the exact structural characterization of `4`-Obstruction
Covering instances (`Δ(G) ≤ 3`, `K_{2,3}`-free, `K_{1,3}` + `C₄` obstructions, and corner
uniqueness in ladders and hexagons).

## Main results

* `Papers.arxiv_2311_17010.isVertexConnected_sub_add_one_iff_no_obstruction`: for `2 ≤ d ≤ n`,
  `H` is `(n - d + 1)`-vertex-connected iff `Hᶜ` has no `d`-obstruction.
* `Papers.arxiv_2311_17010.isVertexConnected_sub_iff_no_obstruction`: for `2 ≤ d ≤ n`, `H` is
  `(n - d)`-vertex-connected iff `Hᶜ` has no `(d + 1)`-obstruction.
* `Papers.arxiv_2311_17010.toObstructionCover`,
  `Papers.arxiv_2311_17010.isFeasibleAug_iff_isFeasibleObstructionCover`: exact reduction from
  `(n - d)`-Node-Connectivity Augmentation to `d`-Obstruction Covering.
* `Papers.arxiv_2311_17010.no_obstruction_five_iff`: `5`-obstruction-freeness is equivalent to
  maximum degree `≤ 3` and `K_{2,3}`-freeness.
* `Papers.arxiv_2311_17010.isFeasibleObstructionCover_four_iff`: a link set covers all
  `4`-obstructions iff it covers every degree-`3` vertex and every `4`-cycle.
* `Papers.arxiv_2311_17010.existsUnique_out_neighbor_of_mem_corners`: every corner of a ladder
  or hexagon in a subcubic graph has degree `3` and a unique edge in `δ(S)`.
-/

public section

namespace Papers.arxiv_2311_17010

open Finset SimpleGraph

/-! ### Complement Obstruction Characterization of `(n - d + 1)`-Connectivity -/

private lemma exists_subset_pair_card_eq {V : Type*} {A' B' : Finset V} {d : ℕ}
    (hA' : A'.Nonempty) (hB' : B'.Nonempty) (hd : d ≤ A'.card + B'.card) (hd2 : 2 ≤ d) :
    ∃ A B : Finset V, A ⊆ A' ∧ B ⊆ B' ∧ A.Nonempty ∧ B.Nonempty ∧ A.card + B.card = d := by
  classical
  let a := min A'.card (d - 1)
  have ha1 : 1 ≤ a := by
    have : 1 ≤ A'.card := Finset.card_pos.mpr hA'
    omega
  have haA : a ≤ A'.card := Nat.min_le_left _ _
  have ha_le : a ≤ d - 1 := Nat.min_le_right _ _
  have hab : d - a ≤ B'.card := by
    have hB1 : 1 ≤ B'.card := Finset.card_pos.mpr hB'
    have : a = A'.card ∨ a = d - 1 := min_choice A'.card (d - 1)
    omega
  have hb1 : 1 ≤ d - a := by omega
  obtain ⟨A, hAA', hAcard⟩ := Finset.exists_subset_card_eq haA
  obtain ⟨B, hBB', hBcard⟩ := Finset.exists_subset_card_eq hab
  refine ⟨A, B, hAA', hBB', Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), ?_⟩
  omega

/-- A graph `H` on `n` vertices (`2 ≤ d ≤ n`) is `(n - d + 1)`-vertex-connected if and only if its
complement `Hᶜ` contains no `d`-obstruction `K_{A, B}` (`|A| + |B| = d`). -/
theorem isVertexConnected_sub_add_one_iff_no_obstruction {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    (H : SimpleGraph (Fin n)) :
    H.IsVertexConnected (n - d + 1) ↔
      ∀ A B : Finset (Fin n), ¬ IsObstruction Hᶜ d A B := by
  classical
  constructor
  · intro hconn A B hobs
    obtain ⟨hA, hB, hdisj, hcard, hadj⟩ := hobs
    let X : Finset (Fin n) := (A ∪ B)ᶜ
    have hXcard : X.card = n - d := by
      rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hcard, Fintype.card_fin]
    have hXenc : (X : Set (Fin n)).encard < (n - d + 1 : ℕ) := by
      rw [Set.encard_coe_eq_coe_finsetCard, hXcard]
      exact_mod_cast Nat.lt_succ_self (n - d)
    have hsubconn := hconn.2 (X : Set (Fin n)) hXenc
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have haX : a ∉ (X : Set (Fin n)) := by simp [X, ha]
    have hbX : b ∉ (X : Set (Fin n)) := by simp [X, hb]
    obtain ⟨w⟩ := hsubconn.preconnected ⟨a, haX⟩ ⟨b, hbX⟩
    have hstep : ∀ (x y : ((X : Set (Fin n))ᶜ : Set (Fin n)))
        (p : (H.induce (X : Set (Fin n))ᶜ).Walk x y), x.1 ∈ A → y.1 ∈ A := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons u v w' huv _ ih =>
        intro huA
        apply ih
        have hvAB : v.1 ∈ A ∪ B := by
          have hvnotX : v.1 ∉ X := v.2
          simp only [X, Finset.mem_compl, not_not] at hvnotX
          exact hvnotX
        rcases Finset.mem_union.mp hvAB with hvA | hvB
        · exact hvA
        · exfalso
          have hc := hadj u.1 huA v.1 hvB
          exact hc.2 huv
    have hbA : b ∈ A := hstep ⟨a, haX⟩ ⟨b, hbX⟩ w ha
    exact Finset.disjoint_left.mp hdisj hbA hb
  · intro hno
    refine ⟨?_, ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (show n - d + 1 < n by omega)
    · intro X hXenc
      have hXfin : X.Finite := Set.toFinite X
      let Xf : Finset (Fin n) := hXfin.toFinset
      have hXf_eq : (Xf : Set (Fin n)) = X := hXfin.coe_toFinset
      have hXfcard : Xf.card < n - d + 1 := by
        rw [← hXf_eq, Set.encard_coe_eq_coe_finsetCard] at hXenc
        exact_mod_cast hXenc
      have hcompl_card : d ≤ Xfᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have hne_compl : Nonempty (Xᶜ : Set (Fin n)) := by
        have hpos : 0 < Xfᶜ.card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        refine ⟨⟨x, ?_⟩⟩
        rw [← hXf_eq]
        simpa using hx
      by_contra hnotconn
      have hnotpre : ¬ (H.induce Xᶜ).Preconnected := by
        intro hpre
        exact hnotconn ⟨hpre⟩
      simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
      obtain ⟨u, v, huv⟩ := hnotpre
      let A' : Finset (Fin n) :=
        Finset.univ.filter fun x => ∃ hx : x ∈ Xᶜ, (H.induce Xᶜ).Reachable u ⟨x, hx⟩
      let B' : Finset (Fin n) :=
        Finset.univ.filter fun x => ∃ hx : x ∈ Xᶜ, ¬ (H.induce Xᶜ).Reachable u ⟨x, hx⟩
      have hA'ne : A'.Nonempty :=
        ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, Reachable.refl u⟩⟩
      have hB'ne : B'.Nonempty :=
        ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, huv⟩⟩
      have hdisj' : Disjoint A' B' := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        obtain ⟨_, hr⟩ := hxA
        obtain ⟨_, hnr⟩ := hxB
        exact hnr hr
      have hunion' : A' ∪ B' = Xfᶜ := by
        ext x
        simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl]
        have hxiff : x ∉ Xf ↔ x ∈ Xᶜ := by
          rw [Set.mem_compl_iff, ← hXf_eq, Finset.mem_coe]
        rw [hxiff]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases hr : (H.induce Xᶜ).Reachable u ⟨x, hx⟩
          · exact Or.inl ⟨hx, hr⟩
          · exact Or.inr ⟨hx, hr⟩
      have hsum' : d ≤ A'.card + B'.card := by
        rw [← Finset.card_union_of_disjoint hdisj', hunion']; exact hcompl_card
      obtain ⟨A, B, hAA', hBB', hAne, hBne, hABcard⟩ :=
        exists_subset_pair_card_eq hA'ne hB'ne hsum' hd2
      have hdisj : Disjoint A B := Disjoint.mono hAA' hBB' hdisj'
      refine hno A B ⟨hAne, hBne, hdisj, hABcard, ?_⟩
      intro a ha b hb
      have ha' := hAA' ha
      have hb' := hBB' hb
      simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
      obtain ⟨haX, hra⟩ := ha'
      obtain ⟨hbX, hnrb⟩ := hb'
      refine ⟨fun hab => Finset.disjoint_left.mp hdisj ha (hab ▸ hb), fun hadj => ?_⟩
      have hreach : (H.induce Xᶜ).Reachable ⟨a, haX⟩ ⟨b, hbX⟩ :=
        SimpleGraph.Adj.reachable (show (H.induce Xᶜ).Adj ⟨a, haX⟩ ⟨b, hbX⟩ from hadj)
      exact hnrb (hra.trans hreach)

/-- A graph `H` on `n` vertices (`2 ≤ d ≤ n`) is `(n - d)`-vertex-connected if and only if its
complement `Hᶜ` contains no `(d + 1)`-obstruction. -/
theorem isVertexConnected_sub_iff_no_obstruction {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    (H : SimpleGraph (Fin n)) :
    H.IsVertexConnected (n - d) ↔
      ∀ A B : Finset (Fin n), ¬ IsObstruction Hᶜ (d + 1) A B := by
  by_cases hnd : d = n
  · subst hnd
    simp only [Nat.sub_self, SimpleGraph.isVertexConnected_zero]
    constructor
    · intro _ A B ⟨_, _, hdisj, hcard, _⟩
      have hle : (A ∪ B).card ≤ d := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
      rw [Finset.card_union_of_disjoint hdisj, hcard] at hle
      omega
    · intro _
      exact ⟨⟨0, by omega⟩⟩
  · have hdn1 : d + 1 ≤ n := by omega
    have hsub : n - (d + 1) + 1 = n - d := by omega
    rw [← hsub]
    exact isVertexConnected_sub_add_one_iff_no_obstruction (by omega) hdn1 H

/-! ### Reduction from `(n - d)`-Node-Connectivity Augmentation to `d`-Obstruction Covering -/

/-- Complement-graph reduction (`Theorem~\ref{thm:from_connectivity_to_obstructions}`,
`main.tex:159,178,254`): maps an `(n - d)`-Node-Connectivity Augmentation instance `(H, L, c)` to
the `d`-Obstruction Covering instance `(Hᶜ, d, L, c)`. -/
@[expose] def toObstructionCover {d : ℕ} (hd2 : 2 ≤ d) (inst : NodeConnAugInstance d) :
    ObstructionCoverInstance d where
  n := inst.n
  hd := inst.hd
  graph := inst.baseᶜ
  no_larger_obstruction :=
    (isVertexConnected_sub_iff_no_obstruction hd2 inst.hd inst.base).mp inst.base_connected
  links := inst.links
  links_subset_edges := inst.links_subset_compl
  cost := inst.cost

private lemma compl_augGraph_adj {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) (u v : Fin inst.n) :
    (augGraph inst F)ᶜ.Adj u v ↔ inst.baseᶜ.Adj u v ∧ s(u, v) ∉ F := by
  rw [augGraph_eq_sup]
  simp only [SimpleGraph.compl_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Finset.mem_coe, not_or, not_and]
  constructor
  · rintro ⟨hne, hnb, hnf⟩
    exact ⟨⟨hne, hnb⟩, fun hmem => hnf hmem hne⟩
  · rintro ⟨⟨hne, hnb⟩, hnm⟩
    exact ⟨hne, hnb, fun hmem _ => hnm hmem⟩

/-- **Theorem (`thm:from_connectivity_to_obstructions`)**: for `2 ≤ d`, a link subset `F` is
feasible for `(n - d)`-Node-Connectivity Augmentation on `inst` if and only if `F` is a feasible
`d`-obstruction cover of `toObstructionCover hd2 inst`. -/
theorem isFeasibleAug_iff_isFeasibleObstructionCover {d : ℕ} (hd2 : 2 ≤ d)
    (inst : NodeConnAugInstance d) (F : Finset (Sym2 (Fin inst.n))) :
    IsFeasibleAug inst F ↔ IsFeasibleObstructionCover (toObstructionCover hd2 inst) F := by
  have h2 : IsFeasibleObstructionCover (toObstructionCover hd2 inst) F ↔
      F ⊆ inst.links ∧ ∀ A B : Finset (Fin inst.n),
        IsObstruction inst.baseᶜ d A B → IsObstructionCovered F A B :=
    isFeasibleObstructionCover_iff (toObstructionCover hd2 inst) F
  rw [isFeasibleAug_iff, h2, isVertexConnected_sub_add_one_iff_no_obstruction hd2 inst.hd]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hno A B ⟨hA, hB, hdisj, hcard, hadj⟩
    by_contra hncov
    simp only [isObstructionCovered_iff, not_exists, not_and] at hncov
    refine hno A B ⟨hA, hB, hdisj, hcard, fun a ha b hb => ?_⟩
    exact (compl_augGraph_adj inst F a b).mpr ⟨hadj a ha b hb, hncov a ha b hb⟩
  · intro hcov A B ⟨hA, hB, hdisj, hcard, hadj⟩
    have hobs : IsObstruction inst.baseᶜ d A B :=
      ⟨hA, hB, hdisj, hcard,
        fun a ha b hb => ((compl_augGraph_adj inst F a b).mp (hadj a ha b hb)).1⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hcov A B hobs
    exact ((compl_augGraph_adj inst F a b).mp (hadj a ha b hb)).2 hab

theorem augCost_eq_coverCost {d : ℕ} (hd2 : 2 ≤ d) (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) :
    augCost inst F = coverCost (toObstructionCover hd2 inst) F :=
  rfl

theorem toObstructionCover_cost {d : ℕ} (hd2 : 2 ≤ d) (inst : NodeConnAugInstance d)
    (e : Sym2 (Fin inst.n)) :
    (toObstructionCover hd2 inst).cost e = inst.cost e :=
  rfl

/-! ### Characterization of `4`-Obstruction Covering Instances -/

/-- A graph `G` has no `5`-obstruction if and only if every vertex has degree at most `3` and
every pair of distinct vertices has at most `2` common neighbors (`K_{1,4}`- and `K_{2,3}`-free). -/
theorem no_obstruction_five_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ A B : Finset (Fin n), ¬ IsObstruction G 5 A B) ↔
      (∀ v : Fin n, G.degree v ≤ 3) ∧
      (∀ u v : Fin n, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2) := by
  constructor
  · intro hno
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · by_contra hgt
      have h4 : 4 ≤ (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq h4
      refine hno {v} B ⟨Finset.singleton_nonempty v, Finset.card_pos.mp (by omega), ?_, ?_, ?_⟩
      · rw [Finset.disjoint_singleton_left]
        intro hvB
        exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset _ _ _).mp (hBsub hvB))
      · simp [hBcard]
      · intro a ha b hb
        rw [Finset.mem_singleton.mp ha]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hBsub hb)
    · by_contra hgt
      have h3 : 3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq h3
      refine hno {u, v} B ⟨by simp, Finset.card_pos.mp (by omega), ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxA hxB
        have hmem := hBsub hxB
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl
        · exact G.loopless.irrefl x hmem.1
        · exact G.loopless.irrefl x hmem.2
      · rw [Finset.card_pair huv, hBcard]
      · intro a ha b hb
        have hmem := hBsub hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hmem.1
        · exact hmem.2
  · rintro ⟨hdeg, hk23⟩ A B ⟨hA, hB, _, hcard, hadj⟩
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
    have hcase : A.card = 1 ∨ B.card = 1 ∨
        (A.card = 2 ∧ B.card = 3) ∨ (A.card = 3 ∧ B.card = 2) := by
      omega
    rcases hcase with hA1 | hB1 | ⟨hA2, hB3⟩ | ⟨hA3, hB2⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have hBsub : B ⊆ G.neighborFinset a := fun b hb =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj a (by simp) b hb)
      have hle : B.card ≤ G.degree a := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hBsub
      have hda := hdeg a
      simp only [Finset.card_singleton] at hcard
      omega
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
      have hAsub : A ⊆ G.neighborFinset b := fun a ha =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj a ha b (by simp)).symm
      have hle : A.card ≤ G.degree b := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hAsub
      have hdb := hdeg b
      simp only [Finset.card_singleton] at hcard
      omega
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hA2
      have hBsub : B ⊆ G.neighborFinset u ∩ G.neighborFinset v := fun b hb => by
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj u (by simp) b hb, hadj v (by simp) b hb⟩
      have hle := (Finset.card_le_card hBsub).trans (hk23 u v huv)
      omega
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hB2
      have hAsub : A ⊆ G.neighborFinset u ∩ G.neighborFinset v := fun a ha => by
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨(hadj a ha u (by simp)).symm, (hadj a ha v (by simp)).symm⟩
      have hle := (Finset.card_le_card hAsub).trans (hk23 u v huv)
      omega

/-- Every vertex in a `4`-Obstruction Covering instance has degree at most `3`. -/
theorem ObstructionCoverInstance.degree_le_three (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (v : Fin inst.n) :
    inst.graph.degree v ≤ 3 :=
  ((no_obstruction_five_iff inst.graph).mp inst.no_larger_obstruction).1 v

/-- Any two distinct vertices in a `4`-Obstruction Covering instance share at most `2` common
neighbors. -/
theorem ObstructionCoverInstance.card_commonNeighbors_le_two (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {u v : Fin inst.n} (huv : u ≠ v) :
    (inst.graph.neighborFinset u ∩ inst.graph.neighborFinset v).card ≤ 2 :=
  ((no_obstruction_five_iff inst.graph).mp inst.no_larger_obstruction).2 u v huv

/-- Characterization of feasible `4`-obstruction covers: a link subset `F ⊆ inst.links` covers
every `4`-obstruction if and only if it covers every degree-`3` vertex and every `4`-cycle. -/
theorem isFeasibleObstructionCover_four_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F : Finset (Sym2 (Fin inst.n))) :
    IsFeasibleObstructionCover inst F ↔
      F ⊆ inst.links ∧
      (∀ v : Fin inst.n, inst.graph.degree v = 3 → ∃ e ∈ F, v ∈ e) ∧
      (∀ a b c d : Fin inst.n, IsSquare inst.graph a b c d →
        s(a, b) ∈ F ∨ s(b, c) ∈ F ∨ s(c, d) ∈ F ∨ s(d, a) ∈ F) := by
  rw [isFeasibleObstructionCover_iff]
  refine and_congr_right fun hFsub => ?_
  constructor
  · intro hcov
    refine ⟨fun v hvdeg => ?_, fun a b c d hsq => ?_⟩
    · have hobs : IsObstruction inst.graph 4 {v} (inst.graph.neighborFinset v) := by
        refine ⟨Finset.singleton_nonempty v, Finset.card_pos.mp (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hvdeg]; omega), ?_, ?_, ?_⟩
        · rw [Finset.disjoint_singleton_left]
          intro hv
          exact inst.graph.loopless.irrefl v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
        · simp [SimpleGraph.card_neighborFinset_eq_degree, hvdeg]
        · intro a ha b hb
          rw [Finset.mem_singleton.mp ha]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp hb
      obtain ⟨a, ha, b, _, hab⟩ := hcov {v} (inst.graph.neighborFinset v) hobs
      rw [Finset.mem_singleton.mp ha] at hab
      exact ⟨s(v, b), hab, by simp⟩
    · obtain ⟨hnodup, hab, hbc, hcd, hda⟩ := hsq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnodup
      obtain ⟨⟨hnab, hnac, hnad⟩, ⟨hnbc, hnbd⟩, hncd⟩ := hnodup
      have hobs : IsObstruction inst.graph 4 {a, c} {b, d} := by
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
          · exact hnab rfl
          · exact hnad rfl
          · exact hnbc rfl
          · exact hncd.1 rfl
        · rw [Finset.card_pair hnac, Finset.card_pair hnbd]
        · intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hab
          · exact hda.symm
          · exact hbc.symm
          · exact hcd
      obtain ⟨x, hx, y, hy, hxy⟩ := hcov {a, c} {b, d} hobs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl hxy
      · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))
      · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
      · exact Or.inr (Or.inr (Or.inl hxy))
  · rintro ⟨hdeg3, hsq⟩ A B ⟨hA, hB, hdisj, hcard, hadj⟩
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
    have hcase : (A.card = 1 ∧ B.card = 3) ∨ (A.card = 3 ∧ B.card = 1) ∨
        (A.card = 2 ∧ B.card = 2) := by omega
    rcases hcase with ⟨hA1, hB3⟩ | ⟨hA3, hB1⟩ | ⟨hA2, hB2⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have hBsub : B ⊆ inst.graph.neighborFinset a := fun b hb =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj a (by simp) b hb)
      have hdegle : inst.graph.degree a ≤ 3 := inst.degree_le_three a
      have hdegeq : inst.graph.degree a = 3 := by
        have := Finset.card_le_card hBsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at this
        omega
      have hBeq : B = inst.graph.neighborFinset a :=
        Finset.eq_of_subset_of_card_le hBsub
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
      obtain ⟨e, heF, hae⟩ := hdeg3 a hdegeq
      revert heF hae
      refine Sym2.ind (fun x y heF hae => ?_) e
      have hxy : inst.graph.Adj x y := inst.links_subset_edges s(x, y) (hFsub heF)
      simp only [Sym2.mem_iff] at hae
      rcases hae with rfl | rfl
      · exact ⟨a, by simp, y, hBeq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, heF⟩
      · exact ⟨a, by simp, x, hBeq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm,
          by rwa [Sym2.eq_swap]⟩
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
      have hAsub : A ⊆ inst.graph.neighborFinset b := fun a ha =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj a ha b (by simp)).symm
      have hdegle : inst.graph.degree b ≤ 3 := inst.degree_le_three b
      have hdegeq : inst.graph.degree b = 3 := by
        have := Finset.card_le_card hAsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at this
        omega
      have hAeq : A = inst.graph.neighborFinset b :=
        Finset.eq_of_subset_of_card_le hAsub
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
      obtain ⟨e, heF, hbe⟩ := hdeg3 b hdegeq
      revert heF hbe
      refine Sym2.ind (fun x y heF hbe => ?_) e
      have hxy : inst.graph.Adj x y := inst.links_subset_edges s(x, y) (hFsub heF)
      simp only [Sym2.mem_iff] at hbe
      rcases hbe with rfl | rfl
      · exact ⟨y, hAeq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy, b, by simp,
          by rwa [Sym2.eq_swap]⟩
      · exact ⟨x, hAeq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm, b, by simp, heF⟩
    · obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp hA2
      obtain ⟨b, d, hbd, rfl⟩ := Finset.card_eq_two.mp hB2
      have hnab : a ≠ b := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {c}) (by rw [h]; simp)
      have hnad : a ≠ d := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {c}) (by rw [h]; simp)
      have hncb : c ≠ b := fun h =>
        Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) (by rw [h]; simp)
      have hncd : c ≠ d := fun h =>
        Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) (by rw [h]; simp)
      have hsq_pf : IsSquare inst.graph a b c d := by
        refine ⟨?_, hadj a (by simp) b (by simp), (hadj c (by simp) b (by simp)).symm,
          hadj c (by simp) d (by simp), (hadj a (by simp) d (by simp)).symm⟩
        simp [hnab, hac, hnad, Ne.symm hncb, hbd, hncd]
      rcases hsq a b c d hsq_pf with h1 | h2 | h3 | h4
      · exact ⟨a, by simp, b, by simp, h1⟩
      · exact ⟨c, by simp, b, by simp, by rwa [Sym2.eq_swap]⟩
      · exact ⟨c, by simp, d, by simp, h3⟩
      · exact ⟨a, by simp, d, by simp, by rwa [Sym2.eq_swap]⟩

/-! ### Corners and Cut Degrees in Ladders and Hexagons -/

private lemma card_neighbors_in_ge_of_mem_ladder {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : List V}
    (hL : IsLadder G S u v) {x : V} (hx : x ∈ S) :
    2 ≤ (G.neighborFinset x ∩ S).card := by
  obtain ⟨hr, hvlen, hnodup, hS, hsq⟩ := hL
  have hxuv : x ∈ u ++ v := (hS x).mp hx
  have hmem_sq : ∀ (i : ℕ) (hi : i + 1 < u.length),
      let a := u[i]'(by omega)
      let b := v[i]'(by omega)
      let c := v[i + 1]'(by omega)
      let d := u[i + 1]'(by omega)
      (x = a ∨ x = b ∨ x = c ∨ x = d) → 2 ≤ (G.neighborFinset x ∩ S).card := by
    intro i hi a b c d hx4
    obtain ⟨hn, hab, hbc, hcd, hda⟩ := hsq i hi (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hn
    obtain ⟨⟨hnab, hnac, hnad⟩, ⟨hnbc, hnbd⟩, hncd⟩ := hn
    have haS : a ∈ S := (hS a).mpr (List.mem_append_left v (List.getElem_mem _))
    have hbS : b ∈ S := (hS b).mpr (List.mem_append_right u (List.getElem_mem _))
    have hcS : c ∈ S := (hS c).mpr (List.mem_append_right u (List.getElem_mem _))
    have hdS : d ∈ S := (hS d).mpr (List.mem_append_left v (List.getElem_mem _))
    rcases hx4 with rfl | rfl | rfl | rfl
    · have hsub : ({b, d} : Finset V) ⊆ G.neighborFinset a ∩ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hab, hbS⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hda.symm, hdS⟩
      exact (Finset.card_pair hnbd).symm.le.trans (Finset.card_le_card hsub)
    · have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b ∩ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm, haS⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbc, hcS⟩
      exact (Finset.card_pair hnac).symm.le.trans (Finset.card_le_card hsub)
    · have hsub : ({b, d} : Finset V) ⊆ G.neighborFinset c ∩ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbc.symm, hbS⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcd, hdS⟩
      exact (Finset.card_pair hnbd).symm.le.trans (Finset.card_le_card hsub)
    · have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset d ∩ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hda, haS⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcd.symm, hcS⟩
      exact (Finset.card_pair hnac).symm.le.trans (Finset.card_le_card hsub)
  rcases List.mem_append.mp hxuv with hxu | hxv
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
    by_cases hlt : i + 1 < u.length
    · exact hmem_sq i hlt (Or.inl rfl)
    · have hi' : i - 1 + 1 < u.length := by omega
      have heq : u[i] = u[i - 1 + 1]'(by omega) := by congr 1; omega
      exact hmem_sq (i - 1) hi' (Or.inr (Or.inr (Or.inr heq)))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxv
    by_cases hlt : i + 1 < u.length
    · exact hmem_sq i hlt (Or.inr (Or.inl rfl))
    · have hi' : i - 1 + 1 < u.length := by omega
      have heq : v[i] = v[i - 1 + 1]'(by omega) := by congr 1; omega
      exact hmem_sq (i - 1) hi' (Or.inr (Or.inr (Or.inl heq)))

private lemma card_neighbors_in_ge_three_of_ladder_internal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : List V}
    (hL : IsLadder G S u v) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < u.length) :
    3 ≤ (G.neighborFinset (u[i]'(by omega)) ∩ S).card ∧
    3 ≤ (G.neighborFinset (v[i]'(by have := hL.2.1; omega)) ∩ S).card := by
  obtain ⟨hr, hvlen, hnodup, hS, hsq⟩ := hL
  have hprev := hsq (i - 1) (by omega) (by omega)
  have hnext := hsq i hi1 (by omega)
  have hu_eq : u[i - 1 + 1]'(by omega) = u[i]'(by omega) := by congr 1; omega
  have hv_eq : v[i - 1 + 1]'(by omega) = v[i]'(by omega) := by congr 1; omega
  have ha1 : G.Adj (u[i]'(by omega)) (u[i - 1]'(by omega)) := by
    rw [← hu_eq]; exact hprev.2.2.2.2
  have ha2 : G.Adj (u[i]'(by omega)) (v[i]'(by omega)) := hnext.2.1
  have ha3 : G.Adj (u[i]'(by omega)) (u[i + 1]'(by omega)) := hnext.2.2.2.2.symm
  have hb1 : G.Adj (v[i]'(by omega)) (v[i - 1]'(by omega)) := by
    rw [← hv_eq]; exact hprev.2.2.1.symm
  have hb2 : G.Adj (v[i]'(by omega)) (u[i]'(by omega)) := hnext.2.1.symm
  have hb3 : G.Adj (v[i]'(by omega)) (v[i + 1]'(by omega)) := hnext.2.2.1
  have hnodup_u : u.Nodup := (List.nodup_append.mp hnodup).1
  have hnodup_v : v.Nodup := (List.nodup_append.mp hnodup).2.1
  have hdisj_uv : ∀ x ∈ u, ∀ y ∈ v, x ≠ y := (List.nodup_append.mp hnodup).2.2
  constructor
  · have hne12 : u[i - 1]'(by omega) ≠ v[i]'(by omega) :=
      hdisj_uv _ (List.getElem_mem _) _ (List.getElem_mem _)
    have hne13 : u[i - 1]'(by omega) ≠ u[i + 1]'(by omega) := by
      intro h; have := (List.Nodup.getElem_inj_iff hnodup_u).mp h; omega
    have hne23 : v[i]'(by omega) ≠ u[i + 1]'(by omega) :=
      (hdisj_uv _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    have hsub : ({u[i - 1]'(by omega), v[i]'(by omega), u[i + 1]'(by omega)} : Finset V) ⊆
        G.neighborFinset (u[i]'(by omega)) ∩ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha1,
          (hS _).mpr (List.mem_append_left v (List.getElem_mem _))⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha2,
          (hS _).mpr (List.mem_append_right u (List.getElem_mem _))⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ha3,
          (hS _).mpr (List.mem_append_left v (List.getElem_mem _))⟩
    have hcard3 :
        ({u[i - 1]'(by omega), v[i]'(by omega), u[i + 1]'(by omega)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp [hne12, hne13]
    exact hcard3.symm.le.trans (Finset.card_le_card hsub)
  · have hne12 : v[i - 1]'(by omega) ≠ u[i]'(by omega) :=
      (hdisj_uv _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    have hne13 : v[i - 1]'(by omega) ≠ v[i + 1]'(by omega) := by
      intro h; have := (List.Nodup.getElem_inj_iff hnodup_v).mp h; omega
    have hne23 : u[i]'(by omega) ≠ v[i + 1]'(by omega) :=
      hdisj_uv _ (List.getElem_mem _) _ (List.getElem_mem _)
    have hsub : ({v[i - 1]'(by omega), u[i]'(by omega), v[i + 1]'(by omega)} : Finset V) ⊆
        G.neighborFinset (v[i]'(by omega)) ∩ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb1,
          (hS _).mpr (List.mem_append_right u (List.getElem_mem _))⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb2,
          (hS _).mpr (List.mem_append_left v (List.getElem_mem _))⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hb3,
          (hS _).mpr (List.mem_append_right u (List.getElem_mem _))⟩
    have hcard3 :
        ({v[i - 1]'(by omega), u[i]'(by omega), v[i + 1]'(by omega)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp [hne12, hne13]
    exact hcard3.symm.le.trans (Finset.card_le_card hsub)

private lemma card_neighbors_in_ge_of_mem_hexagon {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V}
    (hH : IsHexagon G S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁) {x : V} (hx : x ∈ S) :
    (x ∈ ({z, a₁, a₂, a₃} : Finset V) → 3 ≤ (G.neighborFinset x ∩ S).card) ∧
    2 ≤ (G.neighborFinset x ∩ S).card := by
  obtain ⟨hnodup, hS, hza1, hza2, hza3, ha1b12, ha2b12, ha2b23, ha3b23, ha3b31, ha1b31⟩ := hH
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  obtain ⟨⟨hza1n, hza2n, hza3n, hzb12n, hzb23n, hzb31n⟩,
    ⟨ha1a2n, ha1a3n, ha1b12n, ha1b23n, ha1b31n⟩,
    ⟨ha2a3n, ha2b12n, ha2b23n, ha2b31n⟩,
    ⟨ha3b12n, ha3b23n, ha3b31n⟩,
    ⟨hb12b23n, hb12b31n⟩, hb23b31n, _⟩ := hnodup
  have hmemS : ∀ y ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁], y ∈ S := fun y hy => (hS y).mpr hy
  have hzS : z ∈ S := hmemS z (by simp)
  have ha1S : a₁ ∈ S := hmemS a₁ (by simp)
  have ha2S : a₂ ∈ S := hmemS a₂ (by simp)
  have ha3S : a₃ ∈ S := hmemS a₃ (by simp)
  have hb12S : b₁₂ ∈ S := hmemS b₁₂ (by simp)
  have hb23S : b₂₃ ∈ S := hmemS b₂₃ (by simp)
  have hb31S : b₃₁ ∈ S := hmemS b₃₁ (by simp)
  have hxL : x ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] := (hS x).mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
  have h3_of : ∀ (y₁ y₂ y₃ : V), y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      G.Adj x y₁ → G.Adj x y₂ → G.Adj x y₃ →
      y₁ ∈ S → y₂ ∈ S → y₃ ∈ S → 3 ≤ (G.neighborFinset x ∩ S).card := by
    intro y₁ y₂ y₃ h12 h13 h23 e1 e2 e3 s1 s2 s3
    have hsub : ({y₁, y₂, y₃} : Finset V) ⊆ G.neighborFinset x ∩ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr e1, s1⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr e2, s2⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr e3, s3⟩
    have hc : ({y₁, y₂, y₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
    exact hc.symm.le.trans (Finset.card_le_card hsub)
  have h2_of : ∀ (y₁ y₂ : V), y₁ ≠ y₂ → G.Adj x y₁ → G.Adj x y₂ → y₁ ∈ S → y₂ ∈ S →
      2 ≤ (G.neighborFinset x ∩ S).card := by
    intro y₁ y₂ h12 e1 e2 s1 s2
    have hsub : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset x ∩ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr e1, s1⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr e2, s2⟩
    exact (Finset.card_pair h12).symm.le.trans (Finset.card_le_card hsub)
  rcases hxL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := h3_of a₁ a₂ a₃ ha1a2n ha1a3n ha2a3n hza1 hza2 hza3 ha1S ha2S ha3S
    exact ⟨fun _ => h, by omega⟩
  · have h := h3_of z b₁₂ b₃₁ hzb12n hzb31n hb12b31n hza1.symm ha1b12 ha1b31 hzS hb12S hb31S
    exact ⟨fun _ => h, by omega⟩
  · have h := h3_of z b₁₂ b₂₃ hzb12n hzb23n hb12b23n hza2.symm ha2b12 ha2b23 hzS hb12S hb23S
    exact ⟨fun _ => h, by omega⟩
  · have h := h3_of z b₂₃ b₃₁ hzb23n hzb31n hb23b31n hza3.symm ha3b23 ha3b31 hzS hb23S hb31S
    exact ⟨fun _ => h, by omega⟩
  · refine ⟨fun h => by
      simp [Ne.symm hzb12n, Ne.symm ha1b12n, Ne.symm ha2b12n, Ne.symm ha3b12n] at h, ?_⟩
    exact h2_of a₁ a₂ ha1a2n ha1b12.symm ha2b12.symm ha1S ha2S
  · refine ⟨fun h => by
      simp [Ne.symm hzb23n, Ne.symm ha1b23n, Ne.symm ha2b23n, Ne.symm ha3b23n] at h, ?_⟩
    exact h2_of a₂ a₃ ha2a3n ha2b23.symm ha3b23.symm ha2S ha3S
  · refine ⟨fun h => by
      simp [Ne.symm hzb31n, Ne.symm ha1b31n, Ne.symm ha2b31n, Ne.symm ha3b31n] at h, ?_⟩
    exact h2_of a₃ a₁ (Ne.symm ha1a3n) ha3b31.symm ha1b31.symm ha3S ha1S

/-- Every vertex of a valid `ChainComponent` has at least `2` neighbors inside the component. -/
theorem ChainComponent.card_neighbors_in_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {comp : ChainComponent V}
    (hvalid : comp.IsValid G) {x : V} (hx : x ∈ comp.verts) :
    2 ≤ (G.neighborFinset x ∩ comp.verts).card := by
  cases comp with
  | ladder S u v => exact card_neighbors_in_ge_of_mem_ladder hvalid hx
  | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
    exact (card_neighbors_in_ge_of_mem_hexagon hvalid hx).2

/-- In a graph of maximum degree at most `3`, every corner `x` of a valid ladder or hexagon
component has degree `3` in `G` and has a unique neighbor outside the component. -/
theorem existsUnique_out_neighbor_of_mem_corners {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {comp : ChainComponent V} (hvalid : comp.IsValid G)
    {x : V} (hx : x ∈ corners G comp.verts) :
    G.degree x = 3 ∧ ∃! w : V, w ∉ comp.verts ∧ G.Adj x w := by
  rw [mem_corners_iff] at hx
  obtain ⟨hxS, w₀, hw₀S, hadj₀⟩ := hx
  have hin : 2 ≤ (G.neighborFinset x ∩ comp.verts).card :=
    comp.card_neighbors_in_ge_two hvalid hxS
  have hout_pos : 1 ≤ (G.neighborFinset x \ comp.verts).card :=
    Finset.card_pos.mpr
      ⟨w₀, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj₀, hw₀S⟩⟩
  have hsum : (G.neighborFinset x ∩ comp.verts).card + (G.neighborFinset x \ comp.verts).card =
      G.degree x := by
    rw [Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hle3 := hdeg x
  have hdeg3 : G.degree x = 3 := by omega
  have hout1 : (G.neighborFinset x \ comp.verts).card = 1 := by omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hout1
  refine ⟨hdeg3, w, ?_, ?_⟩
  · have hw_mem : w ∈ G.neighborFinset x \ comp.verts := by rw [hw_eq]; simp
    exact ⟨(Finset.mem_sdiff.mp hw_mem).2,
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hw_mem).1⟩
  · intro w' ⟨hw'S, hw'adj⟩
    have : w' ∈ G.neighborFinset x \ comp.verts :=
      Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw'adj, hw'S⟩
    rw [hw_eq, Finset.mem_singleton] at this
    exact this

/-- In a graph of maximum degree at most `3`, every corner of a valid ladder or hexagon component
has degree `3`. -/
theorem degree_eq_three_of_mem_corners {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {comp : ChainComponent V} (hvalid : comp.IsValid G)
    {x : V} (hx : x ∈ corners G comp.verts) :
    G.degree x = 3 :=
  (existsUnique_out_neighbor_of_mem_corners hdeg hvalid hx).1

/-- In a graph of maximum degree at most `3`, the cut degree `|δ_G(comp)|` of a valid ladder or
hexagon equals its number of corners. -/
theorem componentDegree_eq_card_corners {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {comp : ChainComponent V} (hvalid : comp.IsValid G) :
    componentDegree G comp.verts = (corners G comp.verts).card := by
  classical
  rw [componentDegree_eq_card]
  symm
  refine Finset.card_bij
    (fun (x : V) (hx : x ∈ corners G comp.verts) =>
      s(x, (existsUnique_out_neighbor_of_mem_corners hdeg hvalid hx).2.choose))
    ?_ ?_ ?_
  · intro x hx
    have hspec := (existsUnique_out_neighbor_of_mem_corners hdeg hvalid hx).2.choose_spec
    rw [mem_cutEdges_iff]
    refine ⟨hspec.1.2, ⟨x, (mem_corners_iff.mp hx).1, by simp⟩,
      ⟨_, hspec.1.1, by simp⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hs1 := (existsUnique_out_neighbor_of_mem_corners hdeg hvalid hx₁).2.choose_spec
    have hs2 := (existsUnique_out_neighbor_of_mem_corners hdeg hvalid hx₂).2.choose_spec
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      exact hs1.1.1 (h2 ▸ (mem_corners_iff.mp hx₂).1)
  · intro e he
    rw [mem_cutEdges_iff] at he
    obtain ⟨hedge, ⟨u, huS, hue⟩, ⟨w, hwS, hwe⟩⟩ := he
    have he_eq : e = s(u, w) := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hue hwe
        rcases hue with rfl | rfl <;> rcases hwe with rfl | rfl
        · exact absurd huS hwS
        · rfl
        · exact Sym2.eq_swap
        · exact absurd huS hwS
    subst he_eq
    have huw : G.Adj u w := hedge
    have hu_corner : u ∈ corners G comp.verts :=
      mem_corners_iff.mpr ⟨huS, w, hwS, huw⟩
    refine ⟨u, hu_corner, ?_⟩
    have huniq := (existsUnique_out_neighbor_of_mem_corners hdeg hvalid hu_corner).2.choose_spec.2
    rw [huniq w ⟨hwS, huw⟩]

/-- Every corner of a valid ladder in a subcubic graph is one of its four end vertices. -/
theorem IsLadder.corners_subset_ends {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {S : Finset V} {u v : List V} (hL : IsLadder G S u v) :
    corners G S ⊆ {u[0]'(by have := hL.1; omega), v[0]'(by have := hL.1; have := hL.2.1; omega),
      u[u.length - 1]'(by have := hL.1; omega),
      v[u.length - 1]'(by have := hL.1; have := hL.2.1; omega)} := by
  intro x hx
  have hL_save := hL
  obtain ⟨hr, hvlen, hnodup, hS, _⟩ := hL
  rw [mem_corners_iff] at hx
  obtain ⟨hxS, w, hwS, hxw⟩ := hx
  have hxuv := (hS x).mp hxS
  have hout : 1 ≤ (G.neighborFinset x \ S).card :=
    Finset.card_pos.mpr
      ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxw, hwS⟩⟩
  have hsum : (G.neighborFinset x ∩ S).card + (G.neighborFinset x \ S).card = G.degree x := by
    rw [Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hin_le2 : (G.neighborFinset x ∩ S).card ≤ 2 := by have := hdeg x; omega
  rcases List.mem_append.mp hxuv with hxu | hxv
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = u.length - 1
      · subst hi1; simp
      · exfalso
        have h3 :=
          (card_neighbors_in_ge_three_of_ladder_internal hL_save (i := i)
            (by omega) (by omega)).1
        omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxv
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = u.length - 1
      · subst hi1; simp
      · exfalso
        have h3 :=
          (card_neighbors_in_ge_three_of_ladder_internal hL_save (i := i)
            (by omega) (by omega)).2
        omega

/-- Every corner of a valid hexagon in a subcubic graph is one of its three outer corners
`b₁₂, b₂₃, b₃₁`. -/
theorem IsHexagon.corners_subset_outer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {S : Finset V} {z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V}
    (hH : IsHexagon G S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁) :
    corners G S ⊆ {b₁₂, b₂₃, b₃₁} := by
  intro x hx
  rw [mem_corners_iff] at hx
  obtain ⟨hxS, w, hwS, hxw⟩ := hx
  have hout : 1 ≤ (G.neighborFinset x \ S).card :=
    Finset.card_pos.mpr
      ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxw, hwS⟩⟩
  have hsum : (G.neighborFinset x ∩ S).card + (G.neighborFinset x \ S).card = G.degree x := by
    rw [Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hin_le2 : (G.neighborFinset x ∩ S).card ≤ 2 := by have := hdeg x; omega
  have hmem := (hH.2.1 x).mp hxS
  have h3 := (card_neighbors_in_ge_of_mem_hexagon hH hxS).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; have := h3 (by simp); omega
  · exfalso; have := h3 (by simp); omega
  · exfalso; have := h3 (by simp); omega
  · exfalso; have := h3 (by simp); omega
  · simp
  · simp
  · simp

/-- Any valid ladder or hexagon component in a subcubic graph has cut degree at most `4`. -/
theorem ChainComponent.componentDegree_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {comp : ChainComponent V} (hvalid : comp.IsValid G) :
    componentDegree G comp.verts ≤ 4 := by
  rw [componentDegree_eq_card_corners hdeg hvalid]
  cases comp with
  | ladder S u v =>
    have hL : IsLadder G S u v := hvalid
    refine (Finset.card_le_card (hL.corners_subset_ends hdeg)).trans ?_
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (v[0]'(by have := hL.1; have := hL.2.1; omega))
        ({u[u.length - 1]'(by have := hL.1; omega),
          v[u.length - 1]'(by have := hL.1; have := hL.2.1; omega)} : Finset V)
      have := Finset.card_insert_le (u[u.length - 1]'(by have := hL.1; omega))
        ({v[u.length - 1]'(by have := hL.1; have := hL.2.1; omega)} : Finset V)
      simp at this ⊢; omega)
  | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
    have hH : IsHexagon G S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ := hvalid
    refine (Finset.card_le_card (hH.corners_subset_outer hdeg)).trans ?_
    have := Finset.card_insert_le b₁₂ ({b₂₃, b₃₁} : Finset V)
    have := Finset.card_insert_le b₂₃ ({b₃₁} : Finset V)
    simp at this ⊢; omega

end Papers.arxiv_2311_17010
