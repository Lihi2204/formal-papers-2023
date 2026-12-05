module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.Tilings

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery

/-!
# Edge Deletion on Combinatorial Planar Maps and MPGs

Constructs combinatorial edge deletion `deleteEdge` on finite `2`-connected planar maps and proves
that deleting any edge `e = ab` (dart `d₀`) of a finite MPG `M` on `≥ 4` vertices preserves
`2`-vertex-connectivity and produces a `4`-semi-MPG (`IsSemiMPG`) bounded by the $e$-diamond
`4`-cycle $a	ext{-}S	ext{-}b	ext{-}N	ext{-}a$, together with `exists_mpg_extending` (every
`2`-connected planar map on `≥ 3` vertices embeds into an MPG on the same vertex set) and
`ofPlanarRotation`.

## Main declarations

* `Papers.«arxiv-2309.09999».isVertexConnected_two_deleteEdge_of_three`
* `Papers.«arxiv-2309.09999».dartInclDeleteEdge`, `Papers.«arxiv-2309.09999».dartLiftDeleteEdge`
* `Papers.«arxiv-2309.09999».deleteEdge`, `Papers.«arxiv-2309.09999».deleteEdgeOuterDart`,
  `Papers.«arxiv-2309.09999».isSemiMPG_deleteEdge`
* `Papers.«arxiv-2309.09999».exists_mpg_extending`,
  `Papers.«arxiv-2309.09999».IsExtremumNon4ColorableMPG.colorable_four_of_planarMap_lt`,
  `Papers.«arxiv-2309.09999».ofPlanarRotation`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Deleting an Edge from a `3`-Connected Graph / MPG (`Q = M - {e}`) -/

section DeleteEdge

variable {V : Type*}

/-- Deleting a single edge from a finite `3`-vertex-connected graph preserves
`2`-vertex-connectivity. -/
theorem isVertexConnected_two_deleteEdge_of_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (a b : V) :
    (G.deleteEdges {s(a, b)}).IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  obtain ⟨hcard4, hpair⟩ := (isVertexConnected_three_iff_pair G).mp h3
  rw [isVertexConnected_two_iff_card]
  refine ⟨by omega, fun w ↦ ?_⟩
  let H := G.deleteEdges {s(a, b)}
  by_cases hw_a : w = a
  · subst hw_a
    have hconn : (G.induce ({w}ᶜ : Set V)).Connected := by
      have heq : ({w, w} : Set V) = {w} := Set.pair_eq_singleton w
      have hw := hpair w w
      rwa [heq] at hw
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, hconn.nonempty⟩
    obtain ⟨p⟩ := hconn.preconnected x y
    have hmap : ∀ {r s : ({w}ᶜ : Set V)},
        (G.induce ({w}ᶜ : Set V)).Walk r s → (H.induce ({w}ᶜ : Set V)).Reachable r s := by
      intro r s q
      induction q with
      | nil => exact .refl _
      | @cons r₁ r₂ _ h12 _ ih =>
        have hne_edge : s(r₁.1, r₂.1) ≠ s(w, b) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact r₁.2 h1
          · exact r₂.2 h2
        have hadjH : (H.induce ({w}ᶜ : Set V)).Adj r₁ r₂ := by
          change H.Adj r₁.1 r₂.1
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨h12, hne_edge⟩
        exact hadjH.reachable.trans ih
    exact hmap p
  · have hconn_wa := hpair w a
    have hlift_wa : ∀ {r s : ({w, a}ᶜ : Set V)},
        (G.induce ({w, a}ᶜ : Set V)).Walk r s →
        (H.induce ({w}ᶜ : Set V)).Reachable
          ⟨r.1, fun h ↦ r.2 (Or.inl h)⟩ ⟨s.1, fun h ↦ s.2 (Or.inl h)⟩ := by
      intro r s q
      induction q with
      | nil => exact .refl _
      | @cons r₁ r₂ _ h12 _ ih =>
        have hne_edge : s(r₁.1, r₂.1) ≠ s(a, b) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact r₁.2 (Or.inr h1)
          · exact r₂.2 (Or.inr h2)
        have hadjH : (H.induce ({w}ᶜ : Set V)).Adj
            ⟨r₁.1, fun h ↦ r₁.2 (Or.inl h)⟩ ⟨r₂.1, fun h ↦ r₂.2 (Or.inl h)⟩ := by
          change H.Adj r₁.1 r₂.1
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨h12, hne_edge⟩
        exact hadjH.reachable.trans ih
    obtain ⟨u₀⟩ := hconn_wa.nonempty
    have hto_u₀ : ∀ x : ({w}ᶜ : Set V),
        (H.induce ({w}ᶜ : Set V)).Reachable x ⟨u₀.1, fun h ↦ u₀.2 (Or.inl h)⟩ := by
      intro x
      by_cases hxa : x.1 = a
      · let _ := Classical.decRel G.Adj
        let _ := Classical.decEq V
        have hdeg3 : 3 ≤ G.degree a := three_le_degree_of_isVertexConnected_three h3 a
        have hsub_le : ((G.neighborFinset a).filter (fun z ↦ z = w ∨ z = b)).card ≤ 2 := by
          have hsub : (G.neighborFinset a).filter (fun z ↦ z = w ∨ z = b) ⊆ {w, b} := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            exact hz.2
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le w {b})
        have hpos : 0 < ((G.neighborFinset a).filter (fun z ↦ ¬ (z = w ∨ z = b))).card := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := G.neighborFinset a) (p := fun z ↦ z = w ∨ z = b)
          rw [G.card_neighborFinset_eq_degree] at hpart
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, mem_neighborFinset, not_or] at hz
        obtain ⟨haz, hzw, hzb⟩ := hz
        have hza : z ≠ a := haz.ne'
        have hz_wa : z ∈ ({w, a}ᶜ : Set V) := by simp [hzw, hza]
        have hadj_ax : (H.induce ({w}ᶜ : Set V)).Adj x ⟨z, hzw⟩ := by
          change H.Adj x.1 z
          rw [hxa, deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨haz, fun heq ↦ ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hzb h2
          · exact hza h2
        obtain ⟨pz⟩ := hconn_wa.preconnected ⟨z, hz_wa⟩ u₀
        exact hadj_ax.reachable.trans (hlift_wa pz)
      · have hx_wa : x.1 ∈ ({w, a}ᶜ : Set V) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨x.2, hxa⟩
        obtain ⟨px⟩ := hconn_wa.preconnected ⟨x.1, hx_wa⟩ u₀
        exact hlift_wa px
    rw [connected_iff]
    exact ⟨fun x y ↦ (hto_u₀ x).trans (hto_u₀ y).symm, ⟨⟨u₀.1, fun h ↦ u₀.2 (Or.inl h)⟩⟩⟩

/-- Canonical inclusion of darts of `G.deleteEdges {s(d₀.fst, d₀.snd)}` into `G.Dart`. -/
def dartInclDeleteEdge {G : SimpleGraph V} (d₀ : G.Dart)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) : G.Dart :=
  ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩

@[simp]
theorem dartInclDeleteEdge_fst {G : SimpleGraph V} (d₀ : G.Dart)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) :
    (dartInclDeleteEdge d₀ d).fst = d.fst := by rfl

@[simp]
theorem dartInclDeleteEdge_snd {G : SimpleGraph V} (d₀ : G.Dart)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) :
    (dartInclDeleteEdge d₀ d).snd = d.snd := by rfl

@[simp]
theorem dartInclDeleteEdge_symm {G : SimpleGraph V} (d₀ : G.Dart)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) :
    (dartInclDeleteEdge d₀ d).symm = dartInclDeleteEdge d₀ d.symm := by rfl

theorem dartInclDeleteEdge_injective {G : SimpleGraph V} (d₀ : G.Dart) :
    Function.Injective (dartInclDeleteEdge d₀) := by
  intro d₁ d₂ h
  apply Dart.ext
  exact congrArg (fun x : G.Dart ↦ x.toProd) h

theorem dartInclDeleteEdge_ne {G : SimpleGraph V} (d₀ : G.Dart)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) :
    dartInclDeleteEdge d₀ d ≠ d₀ ∧ dartInclDeleteEdge d₀ d ≠ d₀.symm := by
  have hnot := (deleteEdges_adj.mp d.adj).2
  rw [Set.mem_singleton_iff] at hnot
  refine ⟨fun h ↦ hnot ?_, fun h ↦ hnot ?_⟩
  · have h1 : d.fst = d₀.fst := congrArg (fun x : G.Dart ↦ x.fst) h
    have h2 : d.snd = d₀.snd := congrArg (fun x : G.Dart ↦ x.snd) h
    rw [h1, h2]
  · have h1 : d.fst = d₀.snd := congrArg (fun x : G.Dart ↦ x.fst) h
    have h2 : d.snd = d₀.fst := congrArg (fun x : G.Dart ↦ x.snd) h
    rw [h1, h2, Sym2.eq_swap]

/-- Lift a dart `d` of `G` with `d ≠ d₀` and `d ≠ d₀.symm` to
`G.deleteEdges {s(d₀.fst, d₀.snd)}`. -/
def dartLiftDeleteEdge {G : SimpleGraph V} (d₀ d : G.Dart)
    (h1 : d ≠ d₀) (h2 : d ≠ d₀.symm) :
    (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart :=
  ⟨d.toProd, by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨d.adj, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h1 (Dart.ext _ _ (Prod.ext ha hb))
    · exact h2 (Dart.ext _ _ (Prod.ext ha hb))⟩

@[simp]
theorem dartInclDeleteEdge_dartLiftDeleteEdge {G : SimpleGraph V} (d₀ d : G.Dart)
    (h1 : d ≠ d₀) (h2 : d ≠ d₀.symm) :
    dartInclDeleteEdge d₀ (dartLiftDeleteEdge d₀ d h1 h2) = d := by rfl

@[simp]
theorem dartLiftDeleteEdge_dartInclDeleteEdge {G : SimpleGraph V} (d₀ : G.Dart)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) :
    dartLiftDeleteEdge d₀ (dartInclDeleteEdge d₀ d)
      (dartInclDeleteEdge_ne d₀ d).1 (dartInclDeleteEdge_ne d₀ d).2 = d := by
  apply Dart.ext; rfl

/-- Canonical bijection `(G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart ⊕ Bool ≃ G.Dart`, matching
`dartEquivAddEdge (G.deleteEdges {s(d₀.fst, d₀.snd)})` via `addEdgeGraph (G - e) a b = G`. -/
noncomputable def dartEquivDeleteEdge {G : SimpleGraph V} (d₀ : G.Dart) :
    (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart ⊕ Bool ≃ G.Dart := by
  classical
  have hsymm_ne : d₀.symm ≠ d₀ := fun h ↦
    d₀.fst_ne_snd (congrArg (fun x : G.Dart ↦ x.fst) h).symm
  exact
    { toFun := Sum.elim (dartInclDeleteEdge d₀) (fun b ↦ if b then d₀.symm else d₀)
      invFun := fun d ↦
        if h1 : d = d₀ then Sum.inr false
        else if h2 : d = d₀.symm then Sum.inr true
        else Sum.inl (dartLiftDeleteEdge d₀ d h1 h2)
      left_inv := by
        rintro (d | b)
        · obtain ⟨hne1, hne2⟩ := dartInclDeleteEdge_ne d₀ d
          simp only [Sum.elim_inl, hne1, hne2, ↓reduceDIte,
            dartLiftDeleteEdge_dartInclDeleteEdge]
        · cases b
          · simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          · simp only [Sum.elim_inr, ↓reduceIte, hsymm_ne, ↓reduceDIte]
      right_inv := by
        intro d
        by_cases h1 : d = d₀
        · subst h1
          simp only [↓reduceDIte, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
        · by_cases h2 : d = d₀.symm
          · subst h2
            simp only [h1, ↓reduceDIte, Sum.elim_inr, ↓reduceIte]
          · simp only [h1, h2, ↓reduceDIte, Sum.elim_inl,
              dartInclDeleteEdge_dartLiftDeleteEdge] }

/-- Graph isomorphism `addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) d₀.fst d₀.snd ≃g G`. -/
def addEdgeDeleteEdgeIso {G : SimpleGraph V} (d₀ : G.Dart) :
    addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) d₀.fst d₀.snd ≃g G where
  toEquiv := Equiv.refl V
  map_rel_iff' := by
    intro x y
    change G.Adj x y ↔ (addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) d₀.fst d₀.snd).Adj x y
    rw [addEdgeGraph_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro hG
      by_cases heq : (x = d₀.fst ∧ y = d₀.snd) ∨ (x = d₀.snd ∧ y = d₀.fst)
      · exact Or.inr ⟨hG.ne, heq⟩
      · exact Or.inl ⟨hG, heq⟩
    · rintro (⟨hG, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact hG
      · exact d₀.adj
      · exact d₀.adj.symm

/-- Vertex rotation on `(G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart` induced by skipping `d₀` and
`d₀.symm` in `M.rot` (well-defined whenever `d₀` and `d₀.symm` are not fixed points of `M.rot`,
which holds whenever all vertices have degree `≥ 2`). -/
noncomputable def deleteEdgeRot {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    (hrot_ne : ∀ d : G.Dart, M.rot d ≠ d) :
    Perm (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart := by
  classical
  let H := G.deleteEdges {s(d₀.fst, d₀.snd)}
  have hskip : ∀ d : H.Dart,
      (if M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
       then M.rot (M.rot (dartInclDeleteEdge d₀ d))
       else M.rot (dartInclDeleteEdge d₀ d)) ≠ d₀ ∧
      (if M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
       then M.rot (M.rot (dartInclDeleteEdge d₀ d))
       else M.rot (dartInclDeleteEdge d₀ d)) ≠ d₀.symm := by
    intro d
    have hd_ne := dartInclDeleteEdge_ne d₀ d
    split_ifs with h
    · rcases h with h1 | h2
      · rw [h1]
        refine ⟨hrot_ne d₀, fun heq ↦ ?_⟩
        have hfst := M.rot_fst d₀
        rw [heq] at hfst
        exact d₀.fst_ne_snd hfst.symm
      · rw [h2]
        refine ⟨fun heq ↦ ?_, hrot_ne d₀.symm⟩
        have hfst := M.rot_fst d₀.symm
        rw [heq] at hfst
        exact d₀.fst_ne_snd hfst
    · exact not_or.mp h
  have hskip_inv : ∀ d : H.Dart,
      (if M.rot⁻¹ (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot⁻¹ (dartInclDeleteEdge d₀ d) = d₀.symm
       then M.rot⁻¹ (M.rot⁻¹ (dartInclDeleteEdge d₀ d))
       else M.rot⁻¹ (dartInclDeleteEdge d₀ d)) ≠ d₀ ∧
      (if M.rot⁻¹ (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot⁻¹ (dartInclDeleteEdge d₀ d) = d₀.symm
       then M.rot⁻¹ (M.rot⁻¹ (dartInclDeleteEdge d₀ d))
       else M.rot⁻¹ (dartInclDeleteEdge d₀ d)) ≠ d₀.symm := by
    intro d
    have hrot_inv_ne : ∀ x : G.Dart, M.rot⁻¹ x ≠ x := fun x hx ↦
      hrot_ne x (by simpa using (congrArg M.rot hx).symm)
    have hrot_inv_fst : ∀ x : G.Dart, (M.rot⁻¹ x).fst = x.fst := fun x ↦ by
      have h := M.rot_fst (M.rot⁻¹ x)
      simpa using h.symm
    split_ifs with h
    · rcases h with h1 | h2
      · rw [h1]
        refine ⟨hrot_inv_ne d₀, fun heq ↦ ?_⟩
        have hfst := hrot_inv_fst d₀
        rw [heq] at hfst
        exact d₀.fst_ne_snd hfst.symm
      · rw [h2]
        refine ⟨fun heq ↦ ?_, hrot_inv_ne d₀.symm⟩
        have hfst := hrot_inv_fst d₀.symm
        rw [heq] at hfst
        exact d₀.fst_ne_snd hfst
    · exact not_or.mp h
  exact
    { toFun := fun d ↦
        dartLiftDeleteEdge d₀ _ (hskip d).1 (hskip d).2
      invFun := fun d ↦
        dartLiftDeleteEdge d₀ _ (hskip_inv d).1 (hskip_inv d).2
      left_inv := by
        intro d
        apply dartInclDeleteEdge_injective d₀
        simp only [dartInclDeleteEdge_dartLiftDeleteEdge]
        by_cases h : M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨
            M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
        · simp only [h, ↓reduceIte]
          have h1 : M.rot⁻¹ (M.rot (M.rot (dartInclDeleteEdge d₀ d))) =
              M.rot (dartInclDeleteEdge d₀ d) := by simp
          rw [h1]
          simp only [h, ↓reduceIte, Perm.inv_def, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceIte, Perm.inv_def, Equiv.symm_apply_apply]
          have hd_ne := dartInclDeleteEdge_ne d₀ d
          have hnot : ¬ (dartInclDeleteEdge d₀ d = d₀ ∨ dartInclDeleteEdge d₀ d = d₀.symm) :=
            not_or.mpr hd_ne
          simp [hnot]
      right_inv := by
        intro d
        apply dartInclDeleteEdge_injective d₀
        simp only [dartInclDeleteEdge_dartLiftDeleteEdge]
        by_cases h : M.rot⁻¹ (dartInclDeleteEdge d₀ d) = d₀ ∨
            M.rot⁻¹ (dartInclDeleteEdge d₀ d) = d₀.symm
        · simp only [h, ↓reduceIte]
          have h1 : M.rot (M.rot⁻¹ (M.rot⁻¹ (dartInclDeleteEdge d₀ d))) =
              M.rot⁻¹ (dartInclDeleteEdge d₀ d) := by simp
          rw [h1]
          simp only [h, ↓reduceIte]
          simp only [Perm.inv_def, Equiv.apply_symm_apply]
        · simp only [h, ↓reduceIte]
          have h1 : M.rot (M.rot⁻¹ (dartInclDeleteEdge d₀ d)) = dartInclDeleteEdge d₀ d := by simp
          rw [h1]
          have hd_ne := dartInclDeleteEdge_ne d₀ d
          have hnot : ¬ (dartInclDeleteEdge d₀ d = d₀ ∨ dartInclDeleteEdge d₀ d = d₀.symm) :=
            not_or.mpr hd_ne
          simp [hnot] }

theorem dartInclDeleteEdge_deleteEdgeRot_of_mem {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    (hrot_ne : ∀ d : G.Dart, M.rot d ≠ d)
    {d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart}
    (h : M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot (dartInclDeleteEdge d₀ d) = d₀.symm) :
    dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne d) =
      M.rot (M.rot (dartInclDeleteEdge d₀ d)) := by
  classical
  change (if M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
    then M.rot (M.rot (dartInclDeleteEdge d₀ d)) else M.rot (dartInclDeleteEdge d₀ d)) = _
  simp [h]

theorem dartInclDeleteEdge_deleteEdgeRot_of_not_mem {G : SimpleGraph V} (M : PlanarMap G)
    (d₀ : G.Dart) (hrot_ne : ∀ d : G.Dart, M.rot d ≠ d)
    {d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart}
    (h1 : M.rot (dartInclDeleteEdge d₀ d) ≠ d₀)
    (h2 : M.rot (dartInclDeleteEdge d₀ d) ≠ d₀.symm) :
    dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne d) =
      M.rot (dartInclDeleteEdge d₀ d) := by
  classical
  change (if M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
    then M.rot (M.rot (dartInclDeleteEdge d₀ d)) else M.rot (dartInclDeleteEdge d₀ d)) = _
  simp [h1, h2]

theorem deleteEdgeRot_fst {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    (hrot_ne : ∀ d : G.Dart, M.rot d ≠ d)
    (d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) :
    (deleteEdgeRot M d₀ hrot_ne d).fst = d.fst := by
  change (dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne d)).fst = d.fst
  by_cases h : M.rot (dartInclDeleteEdge d₀ d) = d₀ ∨ M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
  · rw [dartInclDeleteEdge_deleteEdgeRot_of_mem M d₀ hrot_ne h, M.rot_fst, M.rot_fst]; rfl
  · obtain ⟨h1, h2⟩ := not_or.mp h
    rw [dartInclDeleteEdge_deleteEdgeRot_of_not_mem M d₀ hrot_ne h1 h2, M.rot_fst]; rfl

/-- Under `dartEquivDeleteEdge d₀`, `M.rot` is obtained from `deleteEdgeRot M d₀ hrot_ne` by
splicing `Sum.inr false` (`d₀`) before `M.rot d₀` and `Sum.inr true` (`d₀.symm`) before
`M.rot d₀.symm`, matching `addChordSumRot`. -/
private lemma dartEquivDeleteEdge_rot_eq {G : SimpleGraph V} (M : PlanarMap G) (d₀ : G.Dart)
    [DecidableEq (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart]
    (hrot_ne : ∀ d : G.Dart, M.rot d ≠ d) :
    let d₁ := dartLiftDeleteEdge d₀ (M.rot d₀) (hrot_ne d₀)
      (fun h ↦ d₀.fst_ne_snd ((M.rot_fst d₀).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h)))
    let d₂ := dartLiftDeleteEdge d₀ (M.rot d₀.symm)
      (fun h ↦ d₀.fst_ne_snd ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (M.rot_fst d₀.symm)))
      (hrot_ne d₀.symm)
    (dartEquivDeleteEdge d₀).symm.permCongr M.rot =
      Equiv.swap (Sum.inr false) (Sum.inl d₁) *
        Equiv.swap (Sum.inr true) (Sum.inl d₂) * ((deleteEdgeRot M d₀ hrot_ne).sumCongr 1) := by
  intro d₁ d₂
  have hd₁_ne_d₂ : d₁ ≠ d₂ := fun h ↦ by
    have hfst : (dartInclDeleteEdge d₀ d₁).fst = (dartInclDeleteEdge d₀ d₂).fst :=
      congrArg (fun x ↦ (dartInclDeleteEdge d₀ x).fst) h
    simp only [d₁, d₂, dartInclDeleteEdge_dartLiftDeleteEdge, M.rot_fst] at hfst
    exact d₀.fst_ne_snd hfst
  apply Equiv.ext
  rintro (d | b)
  · apply (dartEquivDeleteEdge d₀).injective
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hlhs : dartEquivDeleteEdge d₀ (Sum.inl d) = dartInclDeleteEdge d₀ d := rfl
    rw [hlhs]
    simp only [Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    by_cases h1 : M.rot (dartInclDeleteEdge d₀ d) = d₀
    · have hrot_d : deleteEdgeRot M d₀ hrot_ne d = d₁ := by
        apply dartInclDeleteEdge_injective d₀
        rw [dartInclDeleteEdge_deleteEdgeRot_of_mem M d₀ hrot_ne (Or.inl h1), h1]
        rfl
      rw [hrot_d, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
        (fun h ↦ hd₁_ne_d₂ (Sum.inl.inj h)), Equiv.swap_apply_right, h1]
      rfl
    · by_cases h2 : M.rot (dartInclDeleteEdge d₀ d) = d₀.symm
      · have hrot_d : deleteEdgeRot M d₀ hrot_ne d = d₂ := by
          apply dartInclDeleteEdge_injective d₀
          rw [dartInclDeleteEdge_deleteEdgeRot_of_mem M d₀ hrot_ne (Or.inr h2), h2]
          rfl
        rw [hrot_d, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), h2]
        rfl
      · have hrot_d : dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne d) =
            M.rot (dartInclDeleteEdge d₀ d) :=
          dartInclDeleteEdge_deleteEdgeRot_of_not_mem M d₀ hrot_ne h1 h2
        have hne_d₁ : deleteEdgeRot M d₀ hrot_ne d ≠ d₁ := fun heq ↦ by
          have hinc : dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne d) = M.rot d₀ := by
            rw [heq]; rfl
          rw [hrot_d] at hinc
          exact (dartInclDeleteEdge_ne d₀ d).1 (M.rot.injective hinc)
        have hne_d₂ : deleteEdgeRot M d₀ hrot_ne d ≠ d₂ := fun heq ↦ by
          have hinc : dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne d) = M.rot d₀.symm := by
            rw [heq]; rfl
          rw [hrot_d] at hinc
          exact (dartInclDeleteEdge_ne d₀ d).2 (M.rot.injective hinc)
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne_d₂ (Sum.inl.inj h)),
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne_d₁ (Sum.inl.inj h))]
        exact hrot_d.symm
  · apply (dartEquivDeleteEdge d₀).injective
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    cases b
    · have hlhs : dartEquivDeleteEdge d₀ (Sum.inr false) = d₀ := rfl
      rw [hlhs]
      simp only [Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (a := Sum.inr true) (by simp) (by simp),
        Equiv.swap_apply_left]
      rfl
    · have hlhs : dartEquivDeleteEdge d₀ (Sum.inr true) = d₀.symm := rfl
      rw [hlhs]
      simp only [Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
      rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hd₁_ne_d₂.symm (Sum.inl.inj h))]
      rfl

theorem deleteEdgeRot_sameCycle_of_fst_eq [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) (hrot_ne : ∀ d : G.Dart, M.rot d ≠ d)
    (x y : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart) (hfst : x.fst = y.fst) :
    (deleteEdgeRot M d₀ hrot_ne).SameCycle x y := by
  let _ : Finite G.Dart := M.finite_dart
  have hsc : M.rot.SameCycle (dartInclDeleteEdge d₀ x) (dartInclDeleteEdge d₀ y) :=
    M.sameCycle_of_fst_eq _ _ hfst
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  suffices h : ∀ (m : ℕ) (a : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart),
      (M.rot ^ m) (dartInclDeleteEdge d₀ a) = dartInclDeleteEdge d₀ y →
      (deleteEdgeRot M d₀ hrot_ne).SameCycle a y from h n x hn
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ha
    rcases m with _ | m
    · simp only [pow_zero, Perm.one_apply] at ha
      rw [dartInclDeleteEdge_injective d₀ ha]
    · by_cases hskip : M.rot (dartInclDeleteEdge d₀ a) = d₀ ∨
          M.rot (dartInclDeleteEdge d₀ a) = d₀.symm
      · rcases m with _ | m'
        · rw [pow_one] at ha
          rcases hskip with h1 | h2
          · exact ((dartInclDeleteEdge_ne d₀ y).1 (ha.symm.trans h1)).elim
          · exact ((dartInclDeleteEdge_ne d₀ y).2 (ha.symm.trans h2)).elim
        · have hstep : dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne a) =
              M.rot (M.rot (dartInclDeleteEdge d₀ a)) :=
            dartInclDeleteEdge_deleteEdgeRot_of_mem M d₀ hrot_ne hskip
          have hrem : (M.rot ^ m') (dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne a)) =
              dartInclDeleteEdge d₀ y := by
            rw [hstep, ← Perm.mul_apply, ← pow_succ, ← Perm.mul_apply, ← pow_succ]
            exact ha
          have hstep_sc : (deleteEdgeRot M d₀ hrot_ne).SameCycle a (deleteEdgeRot M d₀ hrot_ne a) :=
            ⟨1, by rw [zpow_one]⟩
          exact hstep_sc.trans (ih m' (by omega) (deleteEdgeRot M d₀ hrot_ne a) hrem)
      · obtain ⟨h1, h2⟩ := not_or.mp hskip
        have hstep : dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne a) =
            M.rot (dartInclDeleteEdge d₀ a) :=
          dartInclDeleteEdge_deleteEdgeRot_of_not_mem M d₀ hrot_ne h1 h2
        have hrem : (M.rot ^ m) (dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ hrot_ne a)) =
            dartInclDeleteEdge d₀ y := by
          rw [hstep, ← Perm.mul_apply, ← pow_succ]
          exact ha
        have hstep_sc : (deleteEdgeRot M d₀ hrot_ne).SameCycle a (deleteEdgeRot M d₀ hrot_ne a) :=
          ⟨1, by rw [zpow_one]⟩
        exact hstep_sc.trans (ih m (by omega) (deleteEdgeRot M d₀ hrot_ne a) hrem)

/-- Deleting an edge `d₀` from a finite `2`-connected planar map `M` (when `G - {e}` remains
`2`-connected) produces a combinatorial `PlanarMap` on `G.deleteEdges {s(d₀.fst, d₀.snd)}`. -/
noncomputable def deleteEdge [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart)
    (h2_del : (G.deleteEdges {s(d₀.fst, d₀.snd)}).IsVertexConnected 2) :
    PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)}) := by
  let _ := Fintype.ofFinite V
  let H := G.deleteEdges {s(d₀.fst, d₀.snd)}
  let _ : Finite G.Dart := M.finite_dart
  let _ : Finite H.Dart := Finite.of_injective (dartInclDeleteEdge d₀)
    (dartInclDeleteEdge_injective d₀)
  classical
  have hrot_ne : ∀ d : G.Dart, M.rot d ≠ d := rot_ne_self h2 M
  refine
    { rot := deleteEdgeRot M d₀ hrot_ne
      rot_fst := deleteEdgeRot_fst M d₀ hrot_ne
      sameCycle_of_fst_eq := deleteEdgeRot_sameCycle_of_fst_eq M d₀ hrot_ne
      euler_eq_two := ?_ }
  let ρH := deleteEdgeRot M d₀ hrot_ne
  let αH := H.dartSymmPerm
  let φH := ρH * αH
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  let d₁ := dartLiftDeleteEdge d₀ (M.rot d₀) (hrot_ne d₀)
    (fun h ↦ d₀.fst_ne_snd ((M.rot_fst d₀).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h)))
  let d₂ := dartLiftDeleteEdge d₀ (M.rot d₀.symm)
    (fun h ↦ d₀.fst_ne_snd ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (M.rot_fst d₀.symm)))
    (hrot_ne d₀.symm)
  have hrot_conj := dartEquivDeleteEdge_rot_eq M d₀ hrot_ne
  have hsymm_conj : (dartEquivDeleteEdge d₀).symm.permCongr G.dartSymmPerm =
      addEdgeSumSymm H := by
    apply Equiv.ext
    rintro (d | b)
    · apply (dartEquivDeleteEdge d₀).injective
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      change G.dartSymmPerm (dartInclDeleteEdge d₀ d) =
        dartEquivDeleteEdge d₀ (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inl d.symm))
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
      rfl
    · apply (dartEquivDeleteEdge d₀).injective
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      cases b
      · change d₀.symm = dartEquivDeleteEdge d₀
          (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr false))
        rw [Equiv.swap_apply_left]; rfl
      · change d₀ = dartEquivDeleteEdge d₀
          (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr true))
        rw [Equiv.swap_apply_right]; rfl
  have hV_G : TauCeti.orbitCount M.rot = Fintype.card V :=
    M.orbitCount_rot_eq_card fun w ↦ by
      obtain ⟨u, _, hwu⟩ := h2.exists_adj_compl_of_two w w
      exact ⟨u, hwu⟩
  have hV_H : TauCeti.orbitCount ρH = Fintype.card V := by
    have hfst_zpow : ∀ (k : ℤ) (d : H.Dart), ((ρH ^ k) d).fst = d.fst := fun k ↦
      Int.induction_on k (fun d ↦ by rw [zpow_zero]; rfl)
        (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, deleteEdgeRot_fst])
        (fun n ih d ↦ by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          have h := deleteEdgeRot_fst M d₀ hrot_ne (ρH⁻¹ d)
          change (ρH (ρH⁻¹ d)).fst = (ρH⁻¹ d).fst at h
          simp only [Perm.inv_def, Equiv.apply_symm_apply] at h
          exact h.symm)
    let φV : Quotient (SameCycle.setoid ρH) → V :=
      Quotient.lift (fun d : H.Dart ↦ d.fst) fun a b ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
    have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact Quotient.sound (deleteEdgeRot_sameCycle_of_fst_eq M d₀ hrot_ne a b h)
    have hsurj : Function.Surjective φV := fun w ↦ by
      obtain ⟨u, _, hwu⟩ := h2_del.exists_adj_compl_of_two w w
      exact ⟨Quotient.mk _ ⟨(w, u), hwu⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card]
  have hD_card : Nat.card G.Dart = Nat.card H.Dart + 2 := by
    rw [← Nat.card_congr (dartEquivDeleteEdge d₀), Nat.card_sum, hbool]
  have hE_G : 2 * TauCeti.orbitCount G.dartSymmPerm = Nat.card G.Dart :=
    (G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have hE_H : 2 * TauCeti.orbitCount αH = Nat.card H.Dart :=
    (H.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have hface_conj : (dartEquivDeleteEdge d₀).symm.permCongr M.facePerm =
      Equiv.swap (Sum.inr false) (Sum.inl d₁) *
        Equiv.swap (Sum.inr true) (Sum.inl d₂) *
          Equiv.swap (Sum.inr false) (Sum.inr true) * (φH.sumCongr 1) := by
    rw [PlanarMap.facePerm_def, Equiv.permCongr_mul, hrot_conj, hsymm_conj]
    have hcomm : (ρH.sumCongr (1 : Perm Bool)) * Equiv.swap (Sum.inr false) (Sum.inr true) =
        Equiv.swap (Sum.inr false) (Sum.inr true) * (ρH.sumCongr 1) := by
      apply Equiv.ext; rintro (a | b)
      · change (ρH.sumCongr 1) (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inl a)) =
          Equiv.swap (Sum.inr false) (Sum.inr true) ((ρH.sumCongr 1) (Sum.inl a))
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
        simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
      · cases b
        · change (ρH.sumCongr 1) (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr false)) =
            Equiv.swap (Sum.inr false) (Sum.inr true) ((ρH.sumCongr 1) (Sum.inr false))
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
            Equiv.swap_apply_left]
        · change (ρH.sumCongr 1) (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr true)) =
            Equiv.swap (Sum.inr false) (Sum.inr true) ((ρH.sumCongr 1) (Sum.inr true))
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
            Equiv.swap_apply_right]
    have hprod : (ρH.sumCongr (1 : Perm Bool)) * (αH.sumCongr 1) = φH.sumCongr 1 := by
      apply Equiv.ext; rintro (a | b) <;> rfl
    calc
      (Equiv.swap (Sum.inr false) (Sum.inl d₁) *
          Equiv.swap (Sum.inr true) (Sum.inl d₂) * (ρH.sumCongr 1)) * addEdgeSumSymm H
          = Equiv.swap (Sum.inr false) (Sum.inl d₁) * Equiv.swap (Sum.inr true) (Sum.inl d₂) *
              ((ρH.sumCongr 1) * Equiv.swap (Sum.inr false) (Sum.inr true)) *
                (αH.sumCongr 1) := by
            simp only [addEdgeSumSymm_def, αH, mul_assoc]
      _ = Equiv.swap (Sum.inr false) (Sum.inl d₁) * Equiv.swap (Sum.inr true) (Sum.inl d₂) *
            Equiv.swap (Sum.inr false) (Sum.inr true) *
              ((ρH.sumCongr 1) * (αH.sumCongr 1)) := by
            rw [hcomm]; simp only [mul_assoc]
      _ = _ := by rw [hprod]
  have hnot_sf_symm : ¬ ((dartEquivDeleteEdge d₀).symm.permCongr M.facePerm).SameCycle
      (Sum.inr false) (Sum.inr true) := by
    intro ⟨k, hk⟩
    have hz : ((dartEquivDeleteEdge d₀).symm.permCongr M.facePerm) ^ k =
        (dartEquivDeleteEdge d₀).symm.permCongr (M.facePerm ^ k) :=
      (map_zpow (dartEquivDeleteEdge d₀).symm.permCongrHom _ k).symm
    rw [hz, Equiv.permCongr_apply, Equiv.symm_symm] at hk
    have hk' := congrArg (dartEquivDeleteEdge d₀) hk
    rw [Equiv.apply_symm_apply] at hk'
    exact not_sameFace_symm h2 M d₀ ⟨k, hk'⟩
  set ψ₀ : Perm (H.Dart ⊕ Bool) := φH.sumCongr 1
  set ψ₁ : Perm (H.Dart ⊕ Bool) := Equiv.swap (Sum.inr false) (Sum.inr true) * ψ₀
  set ψ₂ : Perm (H.Dart ⊕ Bool) := Equiv.swap (Sum.inr true) (Sum.inl d₂) * ψ₁
  set ψ₃ : Perm (H.Dart ⊕ Bool) := Equiv.swap (Sum.inr false) (Sum.inl d₁) * ψ₂
  have hψ₃_eq : (dartEquivDeleteEdge d₀).symm.permCongr M.facePerm = ψ₃ := by
    rw [hface_conj]; simp only [ψ₃, ψ₂, ψ₁, ψ₀, mul_assoc]
  have hψ₀ : TauCeti.orbitCount ψ₀ = TauCeti.orbitCount φH + 2 := by
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool]
  have hψ₁_not : ¬ ψ₀.SameCycle (Sum.inr false) (Sum.inr true) := by
    intro h; obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp h; simp at hk
  have hψ₁ : TauCeti.orbitCount ψ₁ + 1 = TauCeti.orbitCount ψ₀ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hψ₁_not
  have hψ₁_sc : ψ₁.SameCycle (Sum.inr false) (Sum.inr true) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ψ₀.injective.mem_periodicPts _) hψ₁_not
  have hψ₂_not : ¬ ψ₁.SameCycle (Sum.inr true) (Sum.inl d₂) := by
    intro h
    rcases h.sameCycle_or_of_swap_mul with h0 | ⟨_, h2'⟩
    · exact not_sameCycle_sumCongr_inl_inr φH 1 d₂ true h0.symm
    · rcases h2' with h2f | h2t
      · exact not_sameCycle_sumCongr_inl_inr φH 1 d₂ false h2f
      · exact not_sameCycle_sumCongr_inl_inr φH 1 d₂ true h2t
  have hψ₂ : TauCeti.orbitCount ψ₂ + 1 = TauCeti.orbitCount ψ₁ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hψ₂_not
  have hψ₂_sc : ψ₂.SameCycle (Sum.inr true) (Sum.inl d₂) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ψ₁.injective.mem_periodicPts _) hψ₂_not
  have hψ₂_sc_ft : ψ₂.SameCycle (Sum.inr false) (Sum.inr true) :=
    hψ₂_sc.swap_mul_of_sameCycle hψ₁_sc
  have hψ₂_sc1 : ψ₂.SameCycle (Sum.inr false) (Sum.inl d₁) := by
    by_contra hnot1
    have hψ₃_sc : ψ₃.SameCycle (Sum.inr false) (Sum.inl d₁) :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (ψ₂.injective.mem_periodicPts _) hnot1
    have hψ₃_sc_ft : ψ₃.SameCycle (Sum.inr false) (Sum.inr true) :=
      hψ₃_sc.swap_mul_of_sameCycle hψ₂_sc_ft
    rw [← hψ₃_eq] at hψ₃_sc_ft
    exact hnot_sf_symm hψ₃_sc_ft
  have hψ₃ : TauCeti.orbitCount ψ₃ = TauCeti.orbitCount ψ₂ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inr_ne_inl hψ₂_sc1
  have hF_G : TauCeti.orbitCount M.facePerm = TauCeti.orbitCount ψ₃ := by
    rw [← hψ₃_eq, Equiv.orbitCount_permCongr]
  have heu_G := M.euler_eq_two
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot] at heu_G
  change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
    TauCeti.orbitCount M.facePerm = (Nat.card G.Dart : ℤ) + 2 at heu_G
  rw [TauCeti.orbitCount_mul_comm αH ρH]
  change (TauCeti.orbitCount ρH : ℤ) + TauCeti.orbitCount αH + TauCeti.orbitCount φH =
    (Nat.card H.Dart : ℤ) + 2
  omega

/-- Face step formula on `deleteEdge`: if `M.facePerm (dartInclDeleteEdge d₀ d)` is neither `d₀`
nor `d₀.symm`, then `(deleteEdge h2 M d₀ h2_del).facePerm d` agrees with `M.facePerm`. -/
theorem dartInclDeleteEdge_deleteEdge_facePerm_of_ne [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart)
    (h2_del : (G.deleteEdges {s(d₀.fst, d₀.snd)}).IsVertexConnected 2)
    {d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart}
    (h1 : M.facePerm (dartInclDeleteEdge d₀ d) ≠ d₀)
    (h2' : M.facePerm (dartInclDeleteEdge d₀ d) ≠ d₀.symm) :
    dartInclDeleteEdge d₀ ((deleteEdge h2 M d₀ h2_del).facePerm d) =
      M.facePerm (dartInclDeleteEdge d₀ d) := by
  change dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ (rot_ne_self h2 M) d.symm) =
    M.rot (dartInclDeleteEdge d₀ d).symm
  exact dartInclDeleteEdge_deleteEdgeRot_of_not_mem M d₀ (rot_ne_self h2 M) h1 h2'

/-- Face step formula across `d₀` or `d₀.symm`: if `M.facePerm (dartInclDeleteEdge d₀ d) = e` where
`e ∈ {d₀, d₀.symm}`, then `(deleteEdge h2 M d₀ h2_del).facePerm d` jumps to `M.rot e`. -/
theorem dartInclDeleteEdge_deleteEdge_facePerm_of_eq [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart)
    (h2_del : (G.deleteEdges {s(d₀.fst, d₀.snd)}).IsVertexConnected 2)
    {d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart}
    (h : M.facePerm (dartInclDeleteEdge d₀ d) = d₀ ∨
         M.facePerm (dartInclDeleteEdge d₀ d) = d₀.symm) :
    dartInclDeleteEdge d₀ ((deleteEdge h2 M d₀ h2_del).facePerm d) =
      M.rot (M.facePerm (dartInclDeleteEdge d₀ d)) := by
  change dartInclDeleteEdge d₀ (deleteEdgeRot M d₀ (rot_ne_self h2 M) d.symm) =
    M.rot (M.rot (dartInclDeleteEdge d₀ d).symm)
  exact dartInclDeleteEdge_deleteEdgeRot_of_mem M d₀ (rot_ne_self h2 M) h

/-- Canonical outer-face dart `d_out` of `deleteEdge` on an MPG `M` at dart `d₀` (`a → b`):
namely `M.facePerm d₀.symm` lifted to `G - {e}`, which goes from `a = d₀.fst` to `S` so that the
`4`-gon outer face is `(a → S) → (S → b) → (b → N) → (N → a)`. -/
noncomputable def deleteEdgeOuterDart [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) :
    (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart := by
  have hrot_ne := rot_ne_self hM.2.1 M
  exact dartLiftDeleteEdge d₀ (M.facePerm d₀.symm)
    (by rw [M.facePerm_apply, Dart.symm_symm]; exact hrot_ne d₀)
    (fun h ↦ d₀.fst_ne_snd
      ((M.facePerm_fst d₀.symm).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h)))

/-- Deleting any edge `d₀` from a finite MPG `M` on `≥ 4` vertices produces a `4`-semi-MPG
(`IsSemiMPG`) whose `4`-gon outer face is `(a → S) → (S → b) → (b → N) → (N → a)`, where
`S = (M.facePerm d₀.symm).snd` and `N = (M.facePerm d₀).snd`. -/
theorem isSemiMPG_deleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    IsSemiMPG Q d_out 4 ∧
      (Q.facePerm d_out).fst = (M.facePerm d₀.symm).snd ∧
      ((Q.facePerm ^ 2) d_out).fst = d₀.snd ∧
      ((Q.facePerm ^ 3) d_out).fst = (M.facePerm d₀).snd := by
  intro h3 h2_del Q d_out
  have h2 := hM.2.1
  have hnot_symm : ¬ M.SameFace d₀ d₀.symm := not_sameFace_symm h2 M d₀
  let e₁ := M.facePerm d₀.symm
  let e₂ := M.facePerm e₁
  let f₁ := M.facePerm d₀
  let f₂ := M.facePerm f₁
  have htri_symm : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
    have hper := hM.2.2 d₀.symm
    have h : (M.facePerm ^ Function.minimalPeriod M.facePerm d₀.symm) d₀.symm = d₀.symm := by
      simpa only [Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := M.facePerm) (x := d₀.symm)
    rwa [hper] at h
  have htri_d₀ : (M.facePerm ^ 3) d₀ = d₀ := by
    have hper := hM.2.2 d₀
    have h : (M.facePerm ^ Function.minimalPeriod M.facePerm d₀) d₀ = d₀ := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d₀)
    rwa [hper] at h
  have he₂_next : M.facePerm e₂ = d₀.symm := by
    simpa [e₂, e₁, pow_succ', Perm.mul_apply] using htri_symm
  have hf₂_next : M.facePerm f₂ = d₀ := by
    simpa [f₂, f₁, pow_succ', Perm.mul_apply] using htri_d₀
  have he₁_ne : e₁ ≠ d₀ ∧ e₁ ≠ d₀.symm :=
    ⟨by rw [show e₁ = M.rot d₀ by simp [e₁, M.facePerm_apply]]; exact rot_ne_self h2 M d₀,
     fun h ↦ d₀.fst_ne_snd
       ((M.facePerm_fst d₀.symm).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h))⟩
  have he₂_ne : e₂ ≠ d₀ ∧ e₂ ≠ d₀.symm := by
    refine ⟨fun h ↦ hnot_symm (M.sameFace_symm ⟨2, by
      rw [zpow_two, Perm.mul_apply]; exact h⟩), fun h ↦ ?_⟩
    have h1 : M.facePerm d₀.symm = d₀.symm := by
      have h' := congrArg M.facePerm h
      rw [he₂_next] at h'
      exact h'.symm
    exact he₁_ne.2 h1
  have hf₁_ne : f₁ ≠ d₀ ∧ f₁ ≠ d₀.symm :=
    ⟨fun h ↦ d₀.fst_ne_snd
      ((M.facePerm_fst d₀).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h)).symm,
     by rw [show f₁ = M.rot d₀.symm by simp [f₁, M.facePerm_apply]]; exact rot_ne_self h2 M d₀.symm⟩
  have hf₂_ne : f₂ ≠ d₀ ∧ f₂ ≠ d₀.symm := by
    refine ⟨fun h ↦ ?_, fun h ↦ hnot_symm ⟨2, by rw [zpow_two, Perm.mul_apply]; exact h⟩⟩
    have h1 : M.facePerm d₀ = d₀ := by
      have h' := congrArg M.facePerm h
      rw [hf₂_next] at h'
      exact h'.symm
    exact hf₁_ne.1 h1
  let de₁ := d_out
  let de₂ := dartLiftDeleteEdge d₀ e₂ he₂_ne.1 he₂_ne.2
  let df₁ := dartLiftDeleteEdge d₀ f₁ hf₁_ne.1 hf₁_ne.2
  let df₂ := dartLiftDeleteEdge d₀ f₂ hf₂_ne.1 hf₂_ne.2
  have hde₁_inc : dartInclDeleteEdge d₀ de₁ = e₁ := rfl
  have hde₂_inc : dartInclDeleteEdge d₀ de₂ = e₂ := rfl
  have hdf₁_inc : dartInclDeleteEdge d₀ df₁ = f₁ := rfl
  have hdf₂_inc : dartInclDeleteEdge d₀ df₂ = f₂ := rfl
  have hstep1 : Q.facePerm de₁ = de₂ := by
    apply dartInclDeleteEdge_injective d₀
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2 M d₀ h2_del
      (by rw [hde₁_inc]; exact he₂_ne.1) (by rw [hde₁_inc]; exact he₂_ne.2), hde₁_inc]
    rfl
  have hstep2 : Q.facePerm de₂ = df₁ := by
    apply dartInclDeleteEdge_injective d₀
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_eq h2 M d₀ h2_del
      (Or.inr (by rw [hde₂_inc]; exact he₂_next)), hde₂_inc, he₂_next, hdf₁_inc]
    exact (M.facePerm_apply d₀).symm
  have hstep3 : Q.facePerm df₁ = df₂ := by
    apply dartInclDeleteEdge_injective d₀
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2 M d₀ h2_del
      (by rw [hdf₁_inc]; exact hf₂_ne.1) (by rw [hdf₁_inc]; exact hf₂_ne.2), hdf₁_inc]
    rfl
  have hstep4 : Q.facePerm df₂ = de₁ := by
    apply dartInclDeleteEdge_injective d₀
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_eq h2 M d₀ h2_del
      (Or.inl (by rw [hdf₂_inc]; exact hf₂_next)), hdf₂_inc, hf₂_next, hde₁_inc]
    exact (M.facePerm_apply d₀.symm).symm
  have hpow2 : (Q.facePerm ^ 2) de₁ = df₁ := by
    rw [pow_two, Perm.mul_apply, hstep1, hstep2]
  have hpow3 : (Q.facePerm ^ 3) de₁ = df₂ := by
    rw [show 3 = 2 + 1 by rfl, pow_succ', Perm.mul_apply, hpow2, hstep3]
  have hpow4 : (Q.facePerm ^ 4) de₁ = de₁ := by
    rw [show 4 = 3 + 1 by rfl, pow_succ', Perm.mul_apply, hpow3, hstep4]
  have hmin4 : Function.minimalPeriod Q.facePerm de₁ = 4 := by
    have hper4 : Function.IsPeriodicPt Q.facePerm 4 de₁ := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      exact hpow4
    have hle4 : Function.minimalPeriod Q.facePerm de₁ ≤ 4 := hper4.minimalPeriod_le (by decide)
    have hge3 : 3 ≤ Function.minimalPeriod Q.facePerm de₁ :=
      three_le_minimalPeriod_facePerm h2_del Q de₁
    have hne3 : Function.minimalPeriod Q.facePerm de₁ ≠ 3 := fun h3p ↦ by
      have hfix3 : (Q.facePerm ^ Function.minimalPeriod Q.facePerm de₁) de₁ = de₁ := by
        simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := Q.facePerm) (x := de₁)
      rw [h3p, hpow3] at hfix3
      have hinc : f₂ = e₁ := congrArg (dartInclDeleteEdge d₀) hfix3
      have hsc_f2 : M.SameFace d₀ f₂ := ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
      have hsc_e1 : M.SameFace e₁ d₀.symm := M.sameFace_symm ⟨1, by rw [zpow_one]⟩
      rw [hinc] at hsc_f2
      exact hnot_symm (hsc_f2.trans hsc_e1)
    omega
  have hinner3 : ∀ d : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart,
      ¬ Q.SameFace d de₁ → Function.minimalPeriod Q.facePerm d = 3 := by
    intro d hnot_out
    have havoid : ∀ k : ℕ, (M.facePerm ^ k) (dartInclDeleteEdge d₀ d) ≠ d₀ ∧
        (M.facePerm ^ k) (dartInclDeleteEdge d₀ d) ≠ d₀.symm := by
      intro k
      have hsf_k : M.SameFace (dartInclDeleteEdge d₀ d)
          ((M.facePerm ^ k) (dartInclDeleteEdge d₀ d)) := ⟨k, by rw [zpow_natCast]⟩
      refine ⟨fun hk0 ↦ hnot_out ?_, fun hks ↦ hnot_out ?_⟩
      · have hsf0 : M.SameFace d₀ (dartInclDeleteEdge d₀ d) := by
          rw [hk0] at hsf_k; exact hsf_k.symm
        obtain ⟨i, hi⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀ _).mp hsf0
        rw [hM.2.2 d₀] at hi
        obtain ⟨hi3, hi_eq⟩ := hi
        rcases i with _ | _ | _ | i
        · exact ((dartInclDeleteEdge_ne d₀ d).1 hi_eq.symm).elim
        · have hd_eq : d = df₁ :=
            dartInclDeleteEdge_injective d₀ (by simpa [hdf₁_inc, f₁] using hi_eq.symm)
          rw [hd_eq, ← hpow2]
          exact SameCycle.symm ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]⟩
        · have hd_eq : d = df₂ := dartInclDeleteEdge_injective d₀
            (by simpa [hdf₂_inc, f₂, f₁, pow_two, Perm.mul_apply] using hi_eq.symm)
          rw [hd_eq, ← hpow3]
          exact SameCycle.symm ⟨3, by rw [show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]⟩
        · omega
      · have hsfs : M.SameFace d₀.symm (dartInclDeleteEdge d₀ d) := by
          rw [hks] at hsf_k; exact hsf_k.symm
        obtain ⟨i, hi⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀.symm _).mp hsfs
        rw [hM.2.2 d₀.symm] at hi
        obtain ⟨hi3, hi_eq⟩ := hi
        rcases i with _ | _ | _ | i
        · exact ((dartInclDeleteEdge_ne d₀ d).2 hi_eq.symm).elim
        · have hd_eq : d = de₁ := dartInclDeleteEdge_injective d₀
            (by simpa [hde₁_inc, e₁] using hi_eq.symm)
          rw [hd_eq]
          exact Q.sameFace_refl de₁
        · have hd_eq : d = de₂ := dartInclDeleteEdge_injective d₀
            (by simpa [hde₂_inc, e₂, e₁, pow_two, Perm.mul_apply] using hi_eq.symm)
          rw [hd_eq, ← hstep1]
          exact SameCycle.symm ⟨1, by rw [zpow_one]⟩
        · omega
    have hpow_eq : ∀ k : ℕ, dartInclDeleteEdge d₀ ((Q.facePerm ^ k) d) =
        (M.facePerm ^ k) (dartInclDeleteEdge d₀ d) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2 M d₀ h2_del,
          ih, ← Perm.mul_apply, ← pow_succ']
        · rw [ih, ← Perm.mul_apply, ← pow_succ']; exact (havoid (k + 1)).1
        · rw [ih, ← Perm.mul_apply, ← pow_succ']; exact (havoid (k + 1)).2
    have hpow3_d : (Q.facePerm ^ 3) d = d := by
      apply dartInclDeleteEdge_injective d₀
      rw [hpow_eq 3]
      have hperM := hM.2.2 (dartInclDeleteEdge d₀ d)
      have h : (M.facePerm ^ Function.minimalPeriod M.facePerm (dartInclDeleteEdge d₀ d))
          (dartInclDeleteEdge d₀ d) = dartInclDeleteEdge d₀ d := by
        simpa only [Perm.coe_pow] using
          Function.iterate_minimalPeriod (f := M.facePerm) (x := dartInclDeleteEdge d₀ d)
      rwa [hperM] at h
    have hper3 : Function.IsPeriodicPt Q.facePerm 3 d := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      exact hpow3_d
    have hle3 := hper3.minimalPeriod_le (by decide)
    have hge3 := three_le_minimalPeriod_facePerm h2_del Q d
    omega
  refine ⟨⟨by omega, h2_del, hmin4, hinner3⟩, ?_, ?_, ?_⟩
  · rw [hstep1]; exact M.facePerm_fst e₁
  · rw [hpow2]; exact M.facePerm_fst d₀
  · rw [hpow3]; exact M.facePerm_fst f₁

end DeleteEdge

/-! ### 2. Triangulating `2`-Connected Planar Maps to MPGs -/

section MPGExtension

variable {V W : Type*}

/-- Every finite `2`-connected planar map on `≥ 3` vertices embeds as a spanning subgraph of a
maximal planar graph (`IsMPG`) on the same vertex set (by repeatedly inserting chords across
non-triangular faces using `PlanarMap.not_adj_of_face_quad` and `PlanarMap.addChord`). -/
theorem exists_mpg_extending [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard3 : 3 ≤ Nat.card V) (M : PlanarMap G) :
    ∃ (H : SimpleGraph V) (MH : PlanarMap H), G ≤ H ∧ IsMPG MH := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k →
      G.IsVertexConnected 2 →
      PlanarMap G →
      ∃ (H : SimpleGraph V) (MH : PlanarMap H), G ≤ H ∧ IsMPG MH from
    h (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl h2 M
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk h2 M
    by_cases htri : ∀ d : G.Dart, Function.minimalPeriod M.facePerm d = 3
    · exact ⟨G, M, le_rfl, hcard3, h2, htri⟩
    · push Not at htri
      obtain ⟨d₀, hne3_min⟩ := htri
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
      have hge3 : 3 ≤ Function.minimalPeriod M.facePerm d₀ :=
        three_le_minimalPeriod_facePerm h2 M d₀
      have hne3 : (M.facePerm ^ 3) d₀ ≠ d₀ := by
        intro h3
        have hper3 : Function.IsPeriodicPt M.facePerm 3 d₀ := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
          exact h3
        have hle3 := hper3.minimalPeriod_le (by decide)
        omega
      have hm4 : 4 ≤ m := by
        by_contra hlt
        have hm_eq : m = 3 := by omega
        subst hm_eq
        exact hne3 hper
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      let d₃ := (M.facePerm ^ 3) d₀
      have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
        have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ :=
          hc_inj (by simpa [d₂] using heq)
        have : (0 : ℕ) = 2 := congrArg Fin.val hEq
        omega
      have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
        have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ :=
          hc_inj (by simpa [d₁, d₃] using heq)
        have : (1 : ℕ) = 3 := congrArg Fin.val hEq
        omega
      have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst := by
        by_cases h02 : G.Adj d₀.fst d₂.fst
        · have hn13 : ¬ G.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
          refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13⟩
          dsimp only [d₁, d₃]
          rw [zpow_ofNat, ← Perm.mul_apply, ← pow_succ]
        · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02⟩
      obtain ⟨a, b, hface, hne, hnadj⟩ := hpair
      let G₁ := addEdgeGraph G a.fst b.fst
      let M₁ := M.addChord hface hne hnadj
      have hle₁ : G ≤ G₁ := le_addEdgeGraph G a.fst b.fst
      have h2₁ : G₁.IsVertexConnected 2 := isVertexConnected_two_of_le hle₁ h2
      have hcard_lt : G.edgeFinset.card < G₁.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ mem_edgeFinset.mpr (edgeSet_mono hle₁ (mem_edgeFinset.mp hx)),
          fun heq ↦ ?_⟩
        have hmem₁ : s(a.fst, b.fst) ∈ G₁.edgeFinset :=
          mem_edgeFinset.mpr (addEdgeGraph_adj_of_ne G hne)
        rw [← heq, mem_edgeFinset, mem_edgeSet] at hmem₁
        exact hnadj hmem₁
      have hle_univ : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have hk₁ : Fintype.card (Sym2 V) - G₁.edgeFinset.card < k := by omega
      obtain ⟨H, MH, hle₂, hMH⟩ := ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card) hk₁ G₁ rfl h2₁ M₁
      exact ⟨H, MH, hle₁.trans hle₂, hMH⟩

/-- Any finite `2`-connected planar map on strictly fewer vertices than an extremum
non-`4`-colorable MPG `EP` is `4`-colorable. -/
theorem IsExtremumNon4ColorableMPG.colorable_four_of_planarMap_lt [Finite W]
    {G : SimpleGraph V} {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M)
    {H : SimpleGraph W} (h2 : H.IsVertexConnected 2) (MH : PlanarMap H)
    (hlt : Nat.card W < Nat.card V) : H.Colorable 4 := by
  have hcard3 : 3 ≤ Nat.card W := by
    let _ := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card]
    exact ((isVertexConnected_two_iff_card H).mp h2).1
  obtain ⟨H', MH', hle, hMPG⟩ := exists_mpg_extending h2 hcard3 MH
  obtain ⟨C⟩ := hEP.colorable_four_of_lt MH' hMPG hlt
  exact ⟨C.comap (Hom.ofLE hle)⟩

/-- Convert a `SimpleGraph.PlanarRotation G` back into `SimpleGraph.PlanarMap G`. -/
def ofPlanarRotation {G : SimpleGraph V} (R : PlanarRotation G) : PlanarMap G where
  rot := R.rot
  rot_fst := R.fst_rot
  sameCycle_of_fst_eq := R.sameCycle_of_fst_eq
  euler_eq_two := by
    have h1 : G.dartSymmPerm = dartRev G := rfl
    rw [h1]
    exact R.euler_eq_two

end MPGExtension

end Papers.arxiv_2309_09999
