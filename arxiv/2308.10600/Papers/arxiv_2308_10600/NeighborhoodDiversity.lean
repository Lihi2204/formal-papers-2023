module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import Papers.arxiv_2308_10600.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2308_10600.ForbiddenBipartite
import Papers.arxiv_2308_10600.ForbiddenClique
import Papers.arxiv_2308_10600.ForbiddenK44

/-!
# Neighborhood Diversity and Bend-Budget Clique/Bipartite Bounds (Section 6)

Formalizes the bend-budget bounds on cliques and complete bipartite subgraphs in a RAC polyline
drawing together with Lemma 8 (`lemma:ND_VC`, `main.tex:780`) of arXiv:2308.10600: every
`b`-bend RAC drawable graph `G` satisfies `vcn G ≤ 5 * G.neighborhoodDiversity + b`.

## Main results

* `card_clique_le_five_add_bent`: in a RAC polyline drawing `D`, any clique `S` has size at most
  `5` plus the number of bent edges of `D` with both endpoints in `S`.
* `card_bipartite_le_of_complete_bipartite`: in a RAC polyline drawing `D`, for disjoint vertex
  sets `A, B` with all edges between `A` and `B` present, if `A.card ≥ 3`, then
  `B.card ≤ max 2 (7 - A.card)` plus the number of bent edges between `A` and `B`.
* `vcn_le_five_mul_neighborhoodDiversity_add`: Lemma 8 (`lemma:ND_VC`, `main.tex:780`).
-/

public section

namespace Papers.arxiv_2308_10600

open scoped BigOperators

/-! ### 1. Bent-Edge Clique and Complete Bipartite Bounds -/

/-- The finset of edges of `G` that have at least one bend in `D`. -/
noncomputable def bentEdgeFinset {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PolylineDrawing G) : Finset G.edgeSet := by
  classical
  let _ := Fintype.ofFinite V
  exact Finset.univ.filter fun e => 0 < D.edgeBends e

/-- The finset of bent edges of `D` with both endpoints in `S`. -/
noncomputable def bentEdgesIn {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PolylineDrawing G) (S : Finset V) : Finset G.edgeSet := by
  classical
  exact (bentEdgeFinset D).filter fun e => ∀ v ∈ e.1, v ∈ S

/-- Membership characterization for `bentEdgesIn`. -/
theorem mem_bentEdgesIn_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PolylineDrawing G) (S : Finset V) (e : G.edgeSet) :
    e ∈ bentEdgesIn D S ↔ e ∈ bentEdgeFinset D ∧ ∀ v ∈ e.1, v ∈ S := by
  classical
  unfold bentEdgesIn; exact Finset.mem_filter

/-- The finset of bent edges of `D` with one endpoint in `A` and one endpoint in `B`. -/
noncomputable def bentEdgesBetween {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PolylineDrawing G) (A B : Finset V) : Finset G.edgeSet := by
  classical
  exact (bentEdgeFinset D).filter fun e => (∃ a ∈ A, a ∈ e.1) ∧ (∃ b ∈ B, b ∈ e.1)

/-- Membership characterization for `bentEdgesBetween`. -/
theorem mem_bentEdgesBetween_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PolylineDrawing G) (A B : Finset V) (e : G.edgeSet) :
    e ∈ bentEdgesBetween D A B ↔
      e ∈ bentEdgeFinset D ∧ (∃ a ∈ A, a ∈ e.1) ∧ (∃ b ∈ B, b ∈ e.1) := by
  classical
  unfold bentEdgesBetween; exact Finset.mem_filter

/-- The number of bent edges is at most `D.totalBends`. -/
theorem card_bentEdgeFinset_le_totalBends {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PolylineDrawing G) : (bentEdgeFinset D).card ≤ D.totalBends := by
  classical
  let _ := Fintype.ofFinite V
  rw [D.totalBends_eq_sum]
  calc (bentEdgeFinset D).card
      = ∑ _e ∈ bentEdgeFinset D, (1 : ℕ) := by simp
    _ ≤ ∑ e ∈ bentEdgeFinset D, D.edgeBends e :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
    _ ≤ ∑ e : G.edgeSet, D.edgeBends e :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Pulling back a RAC polyline drawing along an injective homomorphism whose image edges are
bend-free yields `HasStraightLineRACDrawing H`. -/
private theorem hasStraightLineRACDrawing_comap_of_zero_bends {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {D : PolylineDrawing G} (hD : D.IsRAC)
    (f : W → V) (hf : Function.Injective f) (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    (h0 : ∀ ⦃u v : W⦄ (h : H.Adj u v), (D.route (hm h)).bends = 0) :
    HasStraightLineRACDrawing H := by
  let D' : PolylineDrawing H :=
    { vertex := D.vertex ∘ f
      route := fun _ _ h => D.route (hm h)
      vertex_injective := D.vertex_injective.comp hf
      route_start := fun _ _ h => D.route_start (hm h)
      route_finish := fun _ _ h => D.route_finish (hm h)
      route_symm := fun _ _ h => D.route_symm (hm h)
      route_simple := fun _ _ h => D.route_simple (hm h)
      route_noCollinear := fun _ _ h => D.route_noCollinear (hm h)
      vertex_notMem_interior := fun _ _ h w => D.vertex_notMem_interior (hm h) (f w) }
  have hD'rac : D'.IsRAC := by
    rw [D'.isRAC_iff]
    intro u v u' v' h h' hne i j s t hs ht heq hi hj
    exact (D.isRAC_iff.mp hD) (hm h) (hm h') (fun hfeq => hne (Sym2.map.injective hf hfeq))
      i j s t hs ht heq hi hj
  rw [hasStraightLineRACDrawing_iff_hasBRACDrawing_zero H (fun _ => 0)]
  refine (hasBRACDrawing_iff _ _ _).mpr ⟨D', hD'rac, fun u v h => by
    change (D.route (hm h)).bends ≤ 0; rw [h0 h], ?_⟩
  classical
  let _ := Fintype.ofFinite W
  rw [D'.totalBends_eq_sum]
  have hsum : ∑ e : H.edgeSet, D'.edgeBends e = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change D'.edgeBends ⟨s(u, v), he⟩ = 0
      rw [D'.edgeBends_mk he]
      exact h0 he
  exact hsum.le

/-- In any RAC polyline drawing `D` of `G`, a clique `S` has cardinality at most `5` plus the
number of bent edges of `D` having both endpoints in `S`. -/
theorem card_clique_le_five_add_bent {V : Type*} [Finite V] {G : SimpleGraph V}
    {D : PolylineDrawing G} (hD : D.IsRAC) (S : Finset V) (hS : G.IsClique (S : Set V)) :
    S.card ≤ 5 + (bentEdgesIn D S).card := by
  classical
  let _ := Fintype.ofFinite V
  let E_S := bentEdgesIn D S
  let pick : G.edgeSet → V := fun e => e.1.out.1
  let S' : Finset V := S \ E_S.image pick
  have hS'_card : S.card ≤ S'.card + E_S.card := by
    have h1 : S.card ≤ (S \ E_S.image pick).card + (E_S.image pick).card := by
      have hsub : S ⊆ (S \ E_S.image pick) ∪ E_S.image pick := fun x hx => by
        by_cases hm : x ∈ E_S.image pick
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact h1.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hS'_le5 : S'.card ≤ 5 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, hTS', hTcard⟩ := Finset.exists_subset_card_eq hgt
    have hequiv : Fin 6 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let f : Fin 6 → V := fun i => (hequiv i).1
    have hf_inj : Function.Injective f := fun i j h => hequiv.injective (Subtype.ext h)
    have hf_mem : ∀ i, f i ∈ S' := fun i => hTS' (hequiv i).2
    have hmap : ∀ ⦃i j : Fin 6⦄,
        (SimpleGraph.completeGraph (Fin 6)).Adj i j → G.Adj (f i) (f j) := by
      intro i j hij
      exact hS (Finset.mem_sdiff.mp (hf_mem i)).1 (Finset.mem_sdiff.mp (hf_mem j)).1
        (fun h => hij (hf_inj h))
    have hzero : ∀ ⦃i j : Fin 6⦄ (h : (SimpleGraph.completeGraph (Fin 6)).Adj i j),
        (D.route (hmap h)).bends = 0 := by
      intro i j hij
      by_contra hpos
      have hbent : ⟨s(f i, f j), hmap hij⟩ ∈ E_S := by
        refine (mem_bentEdgesIn_iff D S _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [D.edgeBends_mk (hmap hij)]; exact Nat.pos_of_ne_zero hpos
        · intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact (Finset.mem_sdiff.mp (hf_mem i)).1
          · exact (Finset.mem_sdiff.mp (hf_mem j)).1
      have hp_mem : pick ⟨s(f i, f j), hmap hij⟩ ∈ s(f i, f j) := by
        dsimp only [pick]
        set p := (s(f i, f j)).out
        have hout : s(p.1, p.2) = s(f i, f j) := Quot.out_eq _
        rw [← hout]; exact Sym2.mem_mk_left _ _
      have himg : pick ⟨s(f i, f j), hmap hij⟩ ∈ E_S.image pick :=
        Finset.mem_image.mpr ⟨_, hbent, rfl⟩
      rcases Sym2.mem_iff.mp hp_mem with hpi | hpj
      · exact (Finset.mem_sdiff.mp (hf_mem i)).2 (hpi ▸ himg)
      · exact (Finset.mem_sdiff.mp (hf_mem j)).2 (hpj ▸ himg)
    exact not_hasStraightLineRACDrawing_completeGraph_six
      (hasStraightLineRACDrawing_comap_of_zero_bends hD f hf_inj hmap hzero)
  exact hS'_card.trans (Nat.add_le_add_right hS'_le5 _)

/-- In any RAC polyline drawing `D` of `G`, if `A` and `B` are disjoint vertex sets with all
edges between `A` and `B` present in `G` and `3 ≤ A.card`, then `B.card` is at most
`max 2 (7 - A.card)` plus the number of bent edges of `D` between `A` and `B`. -/
theorem card_bipartite_le_of_complete_bipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    {D : PolylineDrawing G} (hD : D.IsRAC) {A B : Finset V} (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hA : 3 ≤ A.card) :
    B.card ≤ max 2 (7 - A.card) + (bentEdgesBetween D A B).card := by
  classical
  let _ := Fintype.ofFinite V
  let E_AB := bentEdgesBetween D A B
  let pickB : G.edgeSet → V := fun e => if e.1.out.1 ∈ B then e.1.out.1 else e.1.out.2
  have hpickB_eq : ∀ {a b : V} (hab : G.Adj a b), a ∈ A → b ∈ B →
      pickB ⟨s(a, b), hab⟩ = b := by
    intro a b hab ha hb
    dsimp only [pickB]
    have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha_notB : a ∉ B := Finset.disjoint_left.mp hdisj ha
      rw [h1, h2]; simp [ha_notB]
    · rw [h1]; simp [hb]
  let B' : Finset V := B \ E_AB.image pickB
  have hB'_card : B.card ≤ B'.card + E_AB.card := by
    have hsub : B ⊆ B' ∪ E_AB.image pickB := fun x hx => by
      by_cases hm : x ∈ E_AB.image pickB
      · exact Finset.mem_union_right _ hm
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
  have hno_bip : ∀ {p q : ℕ}, p ≤ A.card → q ≤ B'.card →
      ¬ HasStraightLineRACDrawing (completeBipartiteGraph (Fin p) (Fin q)) → False := by
    intro p q hp hq hno
    obtain ⟨TA, hTA, hTAc⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨TB, hTB, hTBc⟩ := Finset.exists_subset_card_eq hq
    have eA : Fin p ≃ TA := (Fintype.equivFinOfCardEq (by simp [hTAc])).symm
    have eB : Fin q ≃ TB := (Fintype.equivFinOfCardEq (by simp [hTBc])).symm
    let f : Fin p ⊕ Fin q → V := Sum.elim (fun i => (eA i).1) (fun j => (eB j).1)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      rcases x with i | i <;> rcases y with j | j
      · exact congrArg Sum.inl (eA.injective (Subtype.ext hxy))
      · exfalso
        have hi : (eA i).1 ∈ A := hTA (eA i).2
        have hj : (eB j).1 ∈ B := (Finset.mem_sdiff.mp (hTB (eB j).2)).1
        have h' : (eA i).1 = (eB j).1 := hxy
        exact Finset.disjoint_left.mp hdisj hi (h' ▸ hj)
      · exfalso
        have hi : (eB i).1 ∈ B := (Finset.mem_sdiff.mp (hTB (eB i).2)).1
        have hj : (eA j).1 ∈ A := hTA (eA j).2
        have h' : (eA j).1 = (eB i).1 := hxy.symm
        exact Finset.disjoint_left.mp hdisj hj (h' ▸ hi)
      · exact congrArg Sum.inr (eB.injective (Subtype.ext hxy))
    have hmap : ∀ ⦃x y : Fin p ⊕ Fin q⦄,
        (completeBipartiteGraph (Fin p) (Fin q)).Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      rcases x with i | i <;> rcases y with j | j
      · simp [completeBipartiteGraph] at hxy
      · exact hadj _ (hTA (eA i).2) _ (Finset.mem_sdiff.mp (hTB (eB j).2)).1
      · exact (hadj _ (hTA (eA j).2) _ (Finset.mem_sdiff.mp (hTB (eB i).2)).1).symm
      · simp [completeBipartiteGraph] at hxy
    have hzero : ∀ ⦃x y : Fin p ⊕ Fin q⦄ (h : (completeBipartiteGraph (Fin p) (Fin q)).Adj x y),
        (D.route (hmap h)).bends = 0 := by
      intro x y hxy
      by_contra hpos
      have hab_zero : ∀ (i : Fin p) (j : Fin q) (had : G.Adj (eA i).1 (eB j).1),
          (D.route had).bends = 0 := by
        intro i j had
        by_contra hp'
        have ha : (eA i).1 ∈ A := hTA (eA i).2
        have hb' : (eB j).1 ∈ B' := hTB (eB j).2
        have hb : (eB j).1 ∈ B := (Finset.mem_sdiff.mp hb').1
        have hmemE : ⟨s((eA i).1, (eB j).1), had⟩ ∈ E_AB := by
          refine (mem_bentEdgesBetween_iff D A B _).mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              ⟨_, ha, Sym2.mem_mk_left _ _⟩, ⟨_, hb, Sym2.mem_mk_right _ _⟩⟩
          rw [D.edgeBends_mk had]; exact Nat.pos_of_ne_zero hp'
        have himg : (eB j).1 ∈ E_AB.image pickB :=
          Finset.mem_image.mpr ⟨_, hmemE, hpickB_eq had ha hb⟩
        exact (Finset.mem_sdiff.mp hb').2 himg
      rcases x with i | i <;> rcases y with j | j
      · simp [completeBipartiteGraph] at hxy
      · exact hpos (hab_zero i j (hmap hxy))
      · have hsym := D.route_symm (hmap hxy)
        have hbl : (D.route (hmap hxy)).bends = (D.route (hmap hxy).symm).bends := by
          rw [hsym]; rfl
        exact hpos (hbl.trans (hab_zero j i (hmap hxy).symm))
      · simp [completeBipartiteGraph] at hxy
    exact hno (hasStraightLineRACDrawing_comap_of_zero_bends hD f hf_inj hmap hzero)
  have hB'_bound : B'.card ≤ max 2 (7 - A.card) := by
    by_contra hgt; push Not at hgt
    by_cases hA5 : 5 ≤ A.card
    · have hB3 : 3 ≤ B'.card := by omega
      have hno53 : ¬ HasStraightLineRACDrawing (completeBipartiteGraph (Fin 5) (Fin 3)) := by
        intro h53
        have hiso : completeBipartiteGraph (Fin 3) (Fin 5) ≃g
            completeBipartiteGraph (Fin 5) (Fin 3) :=
          { toEquiv := Equiv.sumComm (Fin 3) (Fin 5)
            map_rel_iff' := fun {x y} => by
              rcases x with i | i <;> rcases y with j | j <;> simp [completeBipartiteGraph] }
        rw [hasStraightLineRACDrawing_iff_hasBRACDrawing_zero _ (fun _ => 0)] at h53
        have h35 := (Iso.hasBRACDrawing_iff hiso 0 (fun _ => 0)).mpr h53
        rw [← hasStraightLineRACDrawing_iff_hasBRACDrawing_zero] at h35
        exact not_hasStraightLineRACDrawing_completeBipartite_three_five h35
      exact hno_bip hA5 hB3 hno53
    · by_cases hA4 : 4 ≤ A.card
      · have hB4 : 4 ≤ B'.card := by omega
        exact hno_bip hA4 hB4 not_hasStraightLineRACDrawing_completeBipartite_four_four
      · have hB5 : 5 ≤ B'.card := by omega
        exact hno_bip hA hB5 not_hasStraightLineRACDrawing_completeBipartite_three_five
  exact hB'_card.trans (Nat.add_le_add_right hB'_bound _)

/-! ### 2. Lemma 8 (`lemma:ND_VC`, `main.tex:780`) -/

/-- **Lemma 8 (`lemma:ND_VC`, `main.tex:780`)**:
Every `b`-bend `β`-restricted RAC drawable graph `G` has vertex cover number at most
`5 * G.neighborhoodDiversity + b`. -/
theorem vcn_le_five_mul_neighborhoodDiversity_add {V : Type*} [Finite V] {G : SimpleGraph V}
    {b : ℕ} {β : Sym2 V → Fin 4} (hD : HasBRACDrawing G b β) :
    vcn G ≤ 5 * G.neighborhoodDiversity + b := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨D, hDbrac⟩ := (hasBRACDrawing_iff _ _ _).mp hD
  obtain ⟨P, hP, _⟩ := G.exists_isTwinPartition_neighborhoodDiversity
  let d := G.neighborhoodDiversity
  let S : Fin d → Finset V := fun i => (P i).toFinset
  have hS_mem : ∀ i v, v ∈ S i ↔ v ∈ P i := fun i v => Set.mem_toFinset
  have hS_disj : ∀ {i j : Fin d}, i ≠ j → Disjoint (S i) (S j) := fun {i j} hij =>
    Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      Set.disjoint_left.mp (hP.disjoint hij) ((hS_mem i v).mp hv₁) ((hS_mem j v).mp hv₂)
  -- Strict asymmetric total order on parts by `(card, index)`.
  let ltPart : Fin d → Fin d → Prop := fun i j =>
    (S i).card < (S j).card ∨ ((S i).card = (S j).card ∧ i.val < j.val)
  have hlt_asym : ∀ i j, ltPart i j → ¬ ltPart j i := by
    intro i j h1 h2
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩ <;> omega
  have hlt_tot : ∀ i j, i ≠ j → ltPart i j ∨ ltPart j i := by
    intro i j hne
    rcases lt_trichotomy (S i).card (S j).card with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hi | hj
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hj⟩)
    · exact Or.inr (Or.inl h)
  -- Select parts entering the vertex cover `C`: all clique parts, plus every independent part
  -- that has at least one `ltPart`-larger adjacent independent part.
  let isIndepPartner (i j : Fin d) : Prop :=
    ¬ G.IsClique (P j) ∧ i ≠ j ∧ (∀ u ∈ S i, ∀ v ∈ S j, G.Adj u v) ∧ ltPart i j
  let inCover (i : Fin d) : Prop :=
    G.IsClique (P i) ∨ (∃ j : Fin d, isIndepPartner i j)
  let coverParts : Finset (Fin d) := Finset.univ.filter inCover
  let C : Finset V := coverParts.biUnion S
  -- Step 1: `C` is a vertex cover of `G`.
  have hC_vc : G.IsVertexCover (C : Set V) := by
    intro u v hadj
    obtain ⟨i, hi, _⟩ := hP.exists_unique_mem u
    obtain ⟨j, hj, _⟩ := hP.exists_unique_mem v
    have huS : u ∈ S i := (hS_mem i u).mpr hi
    have hvS : v ∈ S j := (hS_mem j v).mpr hj
    have hmemC : ∀ k, inCover k → ∀ w ∈ S k, w ∈ C := fun k hk w hw =>
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, hw⟩
    by_cases hij : i = j
    · subst hij
      have hcl : G.IsClique (P i) := by
        rcases (hP.isTwinClass i).isClique_or_isIndepSet with hc | hind
        · exact hc
        · exact absurd hadj (hind hi hj hadj.ne)
      exact Or.inl (hmemC i (Or.inl hcl) u huS)
    · by_cases hci : G.IsClique (P i)
      · exact Or.inl (hmemC i (Or.inl hci) u huS)
      · by_cases hcj : G.IsClique (P j)
        · exact Or.inr (hmemC j (Or.inl hcj) v hvS)
        · have hall : ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y := by
            rcases (hP.isTwinClass i).adj_between_disjoint (hP.isTwinClass j)
                (hP.disjoint hij) with h | h
            · exact fun x hx y hy => h ((hS_mem i x).mp hx) ((hS_mem j y).mp hy)
            · exact absurd hadj (h hi hj)
          rcases hlt_tot i j hij with hlt | hgt
          · exact Or.inl (hmemC i (Or.inr ⟨j, hcj, hij, hall, hlt⟩) u huS)
          · exact Or.inr (hmemC j (Or.inr ⟨i, hci, Ne.symm hij,
              fun y hy x hx => (hall x hx y hy).symm, hgt⟩) v hvS)
  -- Step 2: Assign pairwise disjoint bent-edge sets `B i` to each `i ∈ coverParts`.
  let B : Fin d → Finset G.edgeSet := fun i =>
    if G.IsClique (P i) then bentEdgesIn D (S i)
    else if h : ∃ j : Fin d, isIndepPartner i j then bentEdgesBetween D (S h.choose) (S i)
    else ∅
  have hB_sub : ∀ i, B i ⊆ bentEdgeFinset D := by
    intro i e he
    dsimp only [B] at he
    split_ifs at he with hc hex
    · exact ((mem_bentEdgesIn_iff D (S i) e).mp he).1
    · exact ((mem_bentEdgesBetween_iff D _ (S i) e).mp he).1
    · exact (Finset.notMem_empty e he).elim
  have hB_disj : ∀ i₁ ∈ coverParts, ∀ i₂ ∈ coverParts, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    dsimp only [B] at h1 h2
    split_ifs at h1 with hc1 hex1 <;> split_ifs at h2 with hc2 hex2
    · obtain ⟨u, hu⟩ : ∃ u, u ∈ e.1 := by
        set p := e.1.out
        have hout : s(p.1, p.2) = e.1 := Quot.out_eq _
        exact ⟨p.1, hout ▸ Sym2.mem_mk_left _ _⟩
      exact Finset.disjoint_left.mp (hS_disj hne)
        (((mem_bentEdgesIn_iff D _ e).mp h1).2 u hu) (((mem_bentEdgesIn_iff D _ e).mp h2).2 u hu)
    · obtain ⟨b, hb, hbe⟩ := ((mem_bentEdgesBetween_iff D _ _ e).mp h2).2.2
      exact Finset.disjoint_left.mp (hS_disj hne) (((mem_bentEdgesIn_iff D _ e).mp h1).2 b hbe) hb
    · exact Finset.notMem_empty e h2
    · obtain ⟨b, hb, hbe⟩ := ((mem_bentEdgesBetween_iff D _ _ e).mp h1).2.2
      exact Finset.disjoint_left.mp (hS_disj hne.symm)
        (((mem_bentEdgesIn_iff D _ e).mp h2).2 b hbe) hb
    · set j₁ := hex1.choose
      set j₂ := hex2.choose
      have hp1 : isIndepPartner i₁ j₁ := hex1.choose_spec
      have hp2 : isIndepPartner i₂ j₂ := hex2.choose_spec
      obtain ⟨⟨a₁, ha1, ha1e⟩, ⟨b₁, hb1, hb1e⟩⟩ := ((mem_bentEdgesBetween_iff D _ _ e).mp h1).2
      obtain ⟨⟨a₂, ha2, ha2e⟩, ⟨b₂, hb2, hb2e⟩⟩ := ((mem_bentEdgesBetween_iff D _ _ e).mp h2).2
      have he_eq : e.1 = s(a₁, b₁) := by
        have hne1 : a₁ ≠ b₁ := fun h =>
          Finset.disjoint_left.mp (hS_disj hp1.2.1.symm) ha1 (h ▸ hb1)
        rcases Quot.exists_rep e.1 with ⟨⟨x, y⟩, hxy⟩
        change s(x, y) = e.1 at hxy
        rw [← hxy] at ha1e hb1e ⊢
        rcases Sym2.mem_iff.mp ha1e with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hb1e with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
      rw [he_eq] at ha2e hb2e
      -- `b₂ ∈ S i₂` equals `a₁` or `b₁`; since `i₂ ≠ i₁`, `b₂ ≠ b₁`, so `i₂ = j₁`.
      have hi2_eq_j1 : i₂ = j₁ := by
        rcases Sym2.mem_iff.mp hb2e with rfl | rfl
        · exact hP.eq_of_mem ((hS_mem i₂ b₂).mp hb2) ((hS_mem j₁ b₂).mp ha1)
        · exact absurd (hP.eq_of_mem ((hS_mem i₂ b₂).mp hb2) ((hS_mem i₁ b₂).mp hb1)) hne.symm
      -- Similarly `a₂ ∈ S j₂` must equal `b₁` (since `j₂ ≠ i₂ = j₁`), so `j₂ = i₁`!
      have hj2_eq_i1 : j₂ = i₁ := by
        rcases Sym2.mem_iff.mp ha2e with rfl | rfl
        · have : j₂ = j₁ := hP.eq_of_mem ((hS_mem j₂ a₂).mp ha2) ((hS_mem j₁ a₂).mp ha1)
          exact absurd (hi2_eq_j1.trans this.symm) hp2.2.1
        · exact hP.eq_of_mem ((hS_mem j₂ a₂).mp ha2) ((hS_mem i₁ a₂).mp hb1)
      have hlt1 : ltPart i₁ i₂ := hi2_eq_j1 ▸ hp1.2.2.2
      have hlt2 : ltPart i₂ i₁ := hj2_eq_i1 ▸ hp2.2.2.2
      exact hlt_asym i₁ i₂ hlt1 hlt2
    · exact Finset.notMem_empty e h2
    · exact Finset.notMem_empty e h1
    · exact Finset.notMem_empty e h1
    · exact Finset.notMem_empty e h1
  -- Step 3: Bound `(S i).card ≤ 5 + (B i).card` for every `i ∈ coverParts`.
  have hS_bound : ∀ i ∈ coverParts, (S i).card ≤ 5 + (B i).card := by
    intro i hi
    have hcov : inCover i := (Finset.mem_filter.mp hi).2
    dsimp only [B]
    split_ifs with hc hex
    · have hcl : G.IsClique (S i : Set V) := by
        intro u hu v hv hne
        exact hc ((hS_mem i u).mp hu) ((hS_mem i v).mp hv) hne
      exact card_clique_le_five_add_bent hDbrac.rac (S i) hcl
    · set j := hex.choose
      have hp : isIndepPartner i j := hex.choose_spec
      by_cases hSi : (S i).card ≤ 3
      · omega
      · push Not at hSi
        have hSj : 4 ≤ (S j).card := by
          rcases hp.2.2.2 with h | ⟨h, _⟩ <;> omega
        have hbip := card_bipartite_le_of_complete_bipartite hDbrac.rac (hS_disj hp.2.1.symm)
          (fun a ha b hb => (hp.2.2.1 b hb a ha).symm) (by omega : 3 ≤ (S j).card)
        have hmax : max 2 (7 - (S j).card) ≤ 3 := by omega
        omega
    · exfalso
      rcases hcov with h | h
      · exact hc h
      · exact hex h
  -- Step 4: Sum over `coverParts`!
  have hC_card : C.card ≤ 5 * d + b := by
    have hsum_B : ∑ i ∈ coverParts, (B i).card ≤ b := by
      calc ∑ i ∈ coverParts, (B i).card
          = (coverParts.biUnion B).card := (Finset.card_biUnion (fun i₁ h1 i₂ h2 hne =>
              hB_disj i₁ h1 i₂ h2 hne)).symm
        _ ≤ (bentEdgeFinset D).card := Finset.card_le_card (Finset.biUnion_subset.mpr
              fun i _ => hB_sub i)
        _ ≤ D.totalBends := card_bentEdgeFinset_le_totalBends D
        _ ≤ b := hDbrac.total_le
    calc C.card
        ≤ ∑ i ∈ coverParts, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ coverParts, (5 + (B i).card) := Finset.sum_le_sum hS_bound
      _ = 5 * coverParts.card + ∑ i ∈ coverParts, (B i).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 5 * d + b := by
            have hcp : coverParts.card ≤ d := by
              calc coverParts.card
                  ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
                _ = d := Fintype.card_fin d
            omega
  exact (vcn_le_card_of_isVertexCover hC_vc).trans hC_card

end Papers.arxiv_2308_10600
