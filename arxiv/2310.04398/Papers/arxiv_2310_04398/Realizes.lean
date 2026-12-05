module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Johnson, Andrew Lavengood-Ryan,
   "Analysis and Algorithmic Construction of Self-Assembled DNA Complexes", arXiv:2310.04398 (v1),
   https://arxiv.org/abs/2310.04398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04398.Defs

/-!
# Pot Realizations, Half-Edge Bijections, and Realized Graph Orders

This module formalizes multigraph realization by pots (`Realizes`, `RealizesWithDist`) and its
equivalence with half-edge cohesive-end bijections (`realizes_iff_exists_halfEdge_bijection`),
together with looplessness and bipartiteness for pure-polarity pots, isomorphism invariance, and
universe-polymorphic characterizations of realized and disconnected realized graph orders
(`RealizesOrder`, `RealizesDisconnectedOrder`), from Cory Johnson and Andrew Lavengood-Ryan,
*Analysis and Algorithmic Construction of Self-Assembled DNA Complexes* (`arXiv:2310.04398v1`,
Section 2, `DNA_Graphs.tex` lines 54--65).

## Main declarations

* `Papers.«arxiv-2310.04398».Realizes`, `Papers.«arxiv-2310.04398».RealizesWithDist`: pot
  realization and tile-distribution realization on finite nonempty multigraphs.
* `Papers.«arxiv-2310.04398».HalfEdge`, `Papers.«arxiv-2310.04398».halfEdgeLabelMultiset`,
  `Papers.«arxiv-2310.04398».realizes_iff_exists_halfEdge_bijection`: equivalence between
  assembly-design realization and half-edge cohesive-end bijections.
* `Papers.«arxiv-2310.04398».Realizes.loopless_of_isPurePolarity`,
  `Papers.«arxiv-2310.04398».Realizes.isBipartite_of_isPurePolarity`: looplessness and
  bipartiteness of pure-polarity realizations.
* `Papers.«arxiv-2310.04398».RealizesOrder`, `Papers.«arxiv-2310.04398».RealizesDisconnectedOrder`,
  `Papers.«arxiv-2310.04398».realizesOrder_iff_univ`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_iff_univ`: realized and disconnected
  realized graph orders and their universe-polymorphic characterizations.

## Source correspondence

Source file: `DNA_Graphs.tex` (`\label{sec:DNAcomplexes}`):

* Pot-realization definition (`DNA_Graphs.tex` lines 54--65) and pure-polarity looplessness remark
  (`Results.tex` line 3):
  `Realizes`, `RealizesWithDist`, `HalfEdge`, `halfEdgeLabelMultiset`,
  `realizes_iff_exists_halfEdge_bijection`, `Realizes.loopless_of_isPurePolarity`,
  `Realizes.isBipartite_of_isPurePolarity`, `realizes_iff_of_iso`, `realizesWithDist_iff_of_iso`,
  `RealizesOrder`, `RealizesDisconnectedOrder`.
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

universe u v u' v' w

section Realizes

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {ι : Type w}

/-- A pot `P` *realizes* a multigraph `G` ($G \in \mathcal{O}(P)$) if `G` is finite and nonempty
and admits an assembly design whose tile at every actual vertex belongs to `P`. -/
def Realizes (P : Set (Tile ι)) (G : Graph α β) : Prop :=
  V(G).Finite ∧ V(G).Nonempty ∧ E(G).Finite ∧ ∃ d : AssemblyDesign G ι, ∀ v : V(G), d.tileAt v ∈ P

theorem realizes_def (P : Set (Tile ι)) (G : Graph α β) :
    Realizes P G ↔
      V(G).Finite ∧ V(G).Nonempty ∧ E(G).Finite ∧
        ∃ d : AssemblyDesign G ι, ∀ v : V(G), d.tileAt v ∈ P := Iff.rfl

/-- An indexed family of tiles `tiles : Fin p → Tile ι` realizes a multigraph `G` with tile
distribution `R : Fin p → ℕ` if `G` is finite and nonempty and admits an assembly design valued in
`Set.range tiles` with `d.tileCount (tiles j) = R j` for every `j`. -/
def RealizesWithDist {p : ℕ} (tiles : Fin p → Tile ι) (G : Graph α β) (R : Fin p → ℕ) : Prop :=
  V(G).Finite ∧ V(G).Nonempty ∧ E(G).Finite ∧
    ∃ d : AssemblyDesign G ι,
      (∀ v : V(G), d.tileAt v ∈ Set.range tiles) ∧ ∀ j : Fin p, d.tileCount (tiles j) = R j

theorem realizesWithDist_def {p : ℕ} (tiles : Fin p → Tile ι) (G : Graph α β) (R : Fin p → ℕ) :
    RealizesWithDist tiles G R ↔
      V(G).Finite ∧ V(G).Nonempty ∧ E(G).Finite ∧
        ∃ d : AssemblyDesign G ι,
          (∀ v : V(G), d.tileAt v ∈ Set.range tiles) ∧
            ∀ j : Fin p, d.tileCount (tiles j) = R j := Iff.rfl

theorem RealizesWithDist.realizes {p : ℕ} {tiles : Fin p → Tile ι} {G : Graph α β} {R : Fin p → ℕ}
    (h : RealizesWithDist tiles G R) : Realizes (Set.range tiles) G :=
  let ⟨hVf, hVne, hEf, d, hv, _⟩ := h; ⟨hVf, hVne, hEf, d, hv⟩

theorem Realizes.exists_realizesWithDist {p : ℕ} {tiles : Fin p → Tile ι} {G : Graph α β}
    (h : Realizes (Set.range tiles) G) : ∃ R : Fin p → ℕ, RealizesWithDist tiles G R :=
  let ⟨hVf, hVne, hEf, d, hv⟩ := h
  ⟨fun j ↦ d.tileCount (tiles j), hVf, hVne, hEf, d, hv, fun _ ↦ rfl⟩

/-- Subset monotonicity of pot realization: if $P \subseteq P_1$, then
$\mathcal{O}(P) \subseteq \mathcal{O}(P_1)$. -/
theorem Realizes.mono {P P₁ : Set (Tile ι)} {G : Graph α β}
    (hPP₁ : P ⊆ P₁) (hG : Realizes P G) : Realizes P₁ G :=
  let ⟨hVf, hVne, hEf, d, hd⟩ := hG; ⟨hVf, hVne, hEf, d, fun v ↦ hPP₁ (hd v)⟩

/-- Half-edges of a multigraph `G`, represented as pairs `(e, b)` of an actual edge `e : E(G)` and a
boolean side `b : Bool`. -/
abbrev HalfEdge (G : Graph α β) : Type v := E(G) × Bool

/-- Multiset of cohesive-end labels on the half-edges incident to vertex `v : V(G)` under endpoint
map `endOf` and label map `label` (or `0` if infinitely many half-edges map to `v`). -/
noncomputable def halfEdgeLabelMultiset {G : Graph α β} (endOf : HalfEdge G → V(G))
    (label : HalfEdge G → CohesiveEnd ι) (v : V(G)) : Multiset (CohesiveEnd ι) := by
  classical
  exact if h : {x : HalfEdge G | endOf x = v}.Finite then h.toFinset.val.map label else 0

private theorem map_halfEdges_eq {E X γ : Type*} [Fintype E] [DecidableEq X]
    {S : Set (E × Bool)} (hS : S.Finite) (equiv : E × Bool ≃ E × Bool)
    (endOf : E × Bool → X) (tail head : E → X) (v : X)
    (hf : ∀ e, endOf (equiv (e, false)) = tail e) (ht : ∀ e, endOf (equiv (e, true)) = head e)
    (hmem : ∀ x, x ∈ S ↔ endOf x = v) (label : E × Bool → γ) (lf lt : E → γ)
    (hlf : ∀ e, label (equiv (e, false)) = lf e) (hlt : ∀ e, label (equiv (e, true)) = lt e) :
    hS.toFinset.val.map label =
      (Finset.univ.filter fun e : E ↦ tail e = v).val.map lf +
        (Finset.univ.filter fun e : E ↦ head e = v).val.map lt := by
  let embF : E ↪ E × Bool :=
    ⟨fun e ↦ equiv (e, false), fun _ _ h ↦ (Prod.ext_iff.mp (equiv.injective h)).1⟩
  let embT : E ↪ E × Bool :=
    ⟨fun e ↦ equiv (e, true), fun _ _ h ↦ (Prod.ext_iff.mp (equiv.injective h)).1⟩
  have hdisj : Disjoint ((Finset.univ.filter fun e ↦ tail e = v).map embF)
      ((Finset.univ.filter fun e ↦ head e = v).map embT) := by
    rw [Finset.disjoint_left]; rintro _ hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨_, _, heq⟩
    exact Bool.false_ne_true (Prod.ext_iff.mp (equiv.injective heq)).2.symm
  have hset : hS.toFinset =
      ((Finset.univ.filter fun e ↦ tail e = v).map embF).disjUnion
        ((Finset.univ.filter fun e ↦ head e = v).map embT) hdisj := by
    ext x; obtain ⟨⟨e, b⟩, rfl⟩ := equiv.surjective x
    cases b
    · simp only [Set.Finite.mem_toFinset, hmem, hf, Finset.mem_disjUnion, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ .inl ⟨e, h, rfl⟩, ?_⟩
      rintro (⟨_, he', h'⟩ | ⟨_, _, h'⟩)
      · obtain ⟨rfl, -⟩ := Prod.ext_iff.mp (equiv.injective h'); exact he'
      · exact absurd (Prod.ext_iff.mp (equiv.injective h')).2.symm Bool.false_ne_true
    · simp only [Set.Finite.mem_toFinset, hmem, ht, Finset.mem_disjUnion, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ .inr ⟨e, h, rfl⟩, ?_⟩
      rintro (⟨_, _, h'⟩ | ⟨_, he', h'⟩)
      · exact absurd (Prod.ext_iff.mp (equiv.injective h')).2 Bool.false_ne_true
      · obtain ⟨rfl, -⟩ := Prod.ext_iff.mp (equiv.injective h'); exact he'
  rw [hset, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
    Multiset.map_map, Multiset.map_map]
  exact congrArg₂ _ (Multiset.map_congr rfl fun e _ ↦ hlf e)
    (Multiset.map_congr rfl fun e _ ↦ hlt e)

/-- Half-edge bijection characterization of pot realization: a finite nonempty multigraph `G` is
realized by `P` if and only if there exist an endpoint incidence map `endOf : HalfEdge G → V(G)`, a
vertex-to-tile assignment `f : V(G) → Tile ι` valued in `P`, and a half-edge cohesive-end assignment
`label : HalfEdge G → CohesiveEnd ι` such that at each vertex `v` the incident half-edge labels
match `(f v).arms` with multiplicity, and the two half-edges of every edge receive complementary
cohesive-ends. -/
theorem realizes_iff_exists_halfEdge_bijection {P : Set (Tile ι)} {G : Graph α β}
    (hV : V(G).Finite) (hVne : V(G).Nonempty) (hE : E(G).Finite) :
    Realizes P G ↔
      ∃ (endOf : HalfEdge G → V(G)) (f : V(G) → Tile ι) (label : HalfEdge G → CohesiveEnd ι),
        (∀ e : E(G), G.IsLink e.1 (endOf (e, false)).1 (endOf (e, true)).1) ∧
        (∀ v : V(G), f v ∈ P) ∧
        (∀ v : V(G), halfEdgeLabelMultiset endOf label v = (f v).arms) ∧
        (∀ e : E(G), label (e, true) = (label (e, false)).complement) := by
  classical
  let _ : Fintype E(G) := hE.fintype
  constructor
  · rintro ⟨_, _, _, d, hd⟩
    let endOf : HalfEdge G → V(G) := fun h ↦
      if h.2 then d.orientation.head h.1 else d.orientation.tail h.1
    let label : HalfEdge G → CohesiveEnd ι := fun h ↦
      if h.2 then .hat (d.bondType h.1) else .unhat (d.bondType h.1)
    refine ⟨endOf, d.tileAt, label, fun e ↦ d.orientation.isLink e, hd, fun v ↦ ?_,
      fun e ↦ (CohesiveEnd.complement_unhat (d.bondType e)).symm⟩
    have hfin : {x : HalfEdge G | endOf x = v}.Finite := Set.toFinite _
    unfold halfEdgeLabelMultiset
    rw [dite_eq_left_of_eq_true (eq_true hfin), AssemblyDesign.arms_tileAt_eq_filter]
    exact map_halfEdges_eq hfin (Equiv.refl _) endOf d.orientation.tail d.orientation.head v
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) label _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rintro ⟨endOf, f, label, hlink, hf, harms, hcomp⟩
    let o : G.Orientation :=
      { tail e :=
          match label (e, false) with | .unhat _ => endOf (e, false) | .hat _ => endOf (e, true)
        head e :=
          match label (e, false) with | .unhat _ => endOf (e, true) | .hat _ => endOf (e, false)
        isLink e := by
          cases label (e, false) with | unhat _ => exact hlink e | hat _ => exact (hlink e).symm }
    let d : AssemblyDesign G ι := ⟨o, fun e ↦ (label (e, false)).bondType⟩
    refine ⟨hV, hVne, hE, d, fun v ↦ ?_⟩
    suffices htile : d.tileAt v = f v from htile ▸ hf v
    rw [Tile.ext_iff, ← harms v]
    have hfin : {x : HalfEdge G | endOf x = v}.Finite := Set.toFinite _
    unfold halfEdgeLabelMultiset
    rw [dite_eq_left_of_eq_true (eq_true hfin), AssemblyDesign.arms_tileAt_eq_filter]
    let flipFun : HalfEdge G → HalfEdge G := fun ⟨e, b⟩ ↦
      match label (e, false) with | .unhat _ => (e, b) | .hat _ => (e, !b)
    have hflip_inv : Function.Involutive flipFun := fun ⟨e, b⟩ ↦ by
      dsimp [flipFun]; cases h : label (e, false) <;> simp [h]
    exact (map_halfEdges_eq hfin (hflip_inv.toPerm flipFun) endOf o.tail o.head v
      (fun e ↦ by change endOf (flipFun (e, false)) = o.tail e; dsimp [flipFun, o]
                  cases label (e, false) <;> rfl)
      (fun e ↦ by change endOf (flipFun (e, true)) = o.head e; dsimp [flipFun, o]
                  cases label (e, false) <;> rfl)
      (fun _ ↦ Iff.rfl) label _ _
      (fun e ↦ by change label (flipFun (e, false)) = _; dsimp [flipFun, d]
                  cases hlf : label (e, false) <;> simp [hcomp e, hlf])
      (fun e ↦ by change label (flipFun (e, true)) = _; dsimp [flipFun, d]
                  cases hlf : label (e, false) <;> simp [hcomp e, hlf])).symm

/-- Every multigraph realized by a pot of pure-polarity tiles is loopless. -/
theorem Realizes.loopless_of_isPurePolarity {P : Set (Tile ι)} {G : Graph α β}
    (hP : ∀ t ∈ P, t.IsPurePolarity) (hG : Realizes P G) : G.Loopless where
  not_isLoopAt e x hloop := by
    obtain ⟨_, _, hE, d, hd⟩ := hG
    let e' : E(G) := ⟨e, hloop.edge_mem⟩
    let v : V(G) := ⟨x, hloop.vertex_mem⟩
    have htail : d.orientation.tail e' = v :=
      Subtype.ext (hloop.eq_of_inc (d.orientation.tail_inc e')).symm
    have hhead : d.orientation.head e' = v :=
      Subtype.ext (hloop.eq_of_inc (d.orientation.head_inc e')).symm
    have _ : Finite E(G) := hE.to_subtype
    have hu : 0 < (d.tileAt v).unhatCount (d.bondType e') :=
      d.unhatCount_tileAt hE v _ ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨e', htail, rfl⟩
    have hh : 0 < (d.tileAt v).hatCount (d.bondType e') :=
      d.hatCount_tileAt hE v _ ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨e', hhead, rfl⟩
    rcases (Tile.isPurePolarity_def _).mp (hP (d.tileAt v) (hd v)) (d.bondType e') with
      hu0 | hh0 <;> omega

/-- Every multigraph realized by a pure-polarity pot over a single bond-edge type is bipartite. -/
theorem Realizes.isBipartite_of_isPurePolarity [Subsingleton ι] {P : Set (Tile ι)} {G : Graph α β}
    (hP : ∀ t ∈ P, t.IsPurePolarity) (hG : Realizes P G) : G.IsBipartite := by
  obtain ⟨_, _, hE, d, hd⟩ := hG
  have _ : Finite E(G) := hE.to_subtype
  let A : Set α := {x | ∃ hx : x ∈ V(G), ∀ i : ι, (d.tileAt ⟨x, hx⟩).hatCount i = 0}
  let B : Set α := {x | ∃ hx : x ∈ V(G), ∃ i : ι, 0 < (d.tileAt ⟨x, hx⟩).hatCount i}
  rw [G.isBipartite_def]; refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro x ⟨_, hA⟩ ⟨_, i, hB⟩; have h0 := hA i; omega
  · intro x hx
    by_cases h : ∃ i : ι, 0 < (d.tileAt ⟨x, hx⟩).hatCount i
    · exact .inr ⟨hx, h⟩
    · push Not at h; exact .inl ⟨hx, fun i ↦ Nat.eq_zero_of_le_zero (h i)⟩
  · intro e x y he
    let e' : E(G) := ⟨e, he.edge_mem⟩
    let u : V(G) := d.orientation.tail e'
    let w : V(G) := d.orientation.head e'
    have huA : u.1 ∈ A := ⟨u.2, fun i ↦
      ((Tile.isPurePolarity_def _).mp (hP (d.tileAt u) (hd u)) i).resolve_left <| Nat.ne_of_gt <|
        d.unhatCount_tileAt hE u i ▸ (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨e', rfl, Subsingleton.elim _ _⟩⟩
    have hwB : w.1 ∈ B := ⟨w.2, d.bondType e',
      d.hatCount_tileAt hE w _ ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨e', rfl, rfl⟩⟩
    rcases (d.orientation.isLink e').eq_and_eq_or_eq_and_eq he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨hx ▸ huA, hy ▸ hwB⟩
    · exact .inr ⟨hy ▸ hwB, hx ▸ huA⟩

private theorem realizes_of_iso {P : Set (Tile ι)} {G : Graph α β} {H : Graph α' β'}
    (φ : G.Iso H) (hG : Realizes P G) : Realizes P H := by
  obtain ⟨hVf, ⟨x, hx⟩, hEf, d, hd⟩ := hG
  have _ : Finite V(G) := hVf.to_subtype; have _ : Finite E(G) := hEf.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv V(G) φ.vertexEquiv),
    ⟨(φ.vertexEquiv ⟨x, hx⟩).1, (φ.vertexEquiv ⟨x, hx⟩).2⟩,
    Set.finite_coe_iff.mp (Finite.of_equiv E(G) φ.edgeEquiv), d.mapIso φ, fun w ↦ ?_⟩
  rw [d.tileAt_mapIso φ hEf]; exact hd (φ.vertexEquiv.symm w)

/-- Multigraph isomorphisms preserve and reflect pot realization. -/
theorem realizes_iff_of_iso {P : Set (Tile ι)} {G : Graph α β} {H : Graph α' β'} (φ : G.Iso H) :
    Realizes P G ↔ Realizes P H := ⟨realizes_of_iso φ, realizes_of_iso φ.symm⟩

private theorem realizesWithDist_of_iso {p : ℕ} {tiles : Fin p → Tile ι}
    {G : Graph α β} {H : Graph α' β'} {R : Fin p → ℕ}
    (φ : G.Iso H) (hG : RealizesWithDist tiles G R) : RealizesWithDist tiles H R := by
  obtain ⟨hVf, ⟨x, hx⟩, hEf, d, hd, hR⟩ := hG
  have _ : Finite V(G) := hVf.to_subtype; have _ : Finite E(G) := hEf.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv V(G) φ.vertexEquiv),
    ⟨(φ.vertexEquiv ⟨x, hx⟩).1, (φ.vertexEquiv ⟨x, hx⟩).2⟩,
    Set.finite_coe_iff.mp (Finite.of_equiv E(G) φ.edgeEquiv), d.mapIso φ,
    fun w ↦ d.tileAt_mapIso φ hEf w ▸ hd (φ.vertexEquiv.symm w),
    fun j ↦ (d.tileCount_mapIso φ hEf (tiles j)).trans (hR j)⟩

/-- Multigraph isomorphisms preserve and reflect realization with a prescribed tile distribution. -/
theorem realizesWithDist_iff_of_iso {p : ℕ} {tiles : Fin p → Tile ι}
    {G : Graph α β} {H : Graph α' β'} {R : Fin p → ℕ} (φ : G.Iso H) :
    RealizesWithDist tiles G R ↔ RealizesWithDist tiles H R :=
  ⟨realizesWithDist_of_iso φ, realizesWithDist_of_iso φ.symm⟩

private theorem exists_fin_iso_of_finite (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    ∃ G₀ : Graph (Fin V(G).ncard) (Fin E(G).ncard),
      Nonempty (G.Iso G₀) ∧ V(G₀).ncard = V(G).ncard := by
  have _ : Finite V(G) := hV.to_subtype; have _ : Finite E(G) := hE.to_subtype
  let eV : V(G) ≃ Fin V(G).ncard := (Finite.equivFin V(G)).trans (finCongr (Nat.card_coe_set_eq _))
  let eE : E(G) ≃ Fin E(G).ncard := (Finite.equivFin E(G)).trans (finCongr (Nat.card_coe_set_eq _))
  let o := Orientation.ofEdgeEnds G
  let G₀ := ofDirectedEdges (fun e ↦ eV (o.tail (eE.symm e))) (fun e ↦ eV (o.head (eE.symm e)))
  let φ : G.Iso G₀ :=
    { vertexEquiv := eV.trans (Equiv.Set.univ _).symm
      edgeEquiv := eE.trans (Equiv.Set.univ _).symm
      map_isLink_iff e x y := by
        change (eV x = eV (o.tail (eE.symm (eE e))) ∧ eV y = eV (o.head (eE.symm (eE e)))) ∨
          (eV x = eV (o.head (eE.symm (eE e))) ∧ eV y = eV (o.tail (eE.symm (eE e)))) ↔
          G.IsLink e.1 x.1 y.1
        rw [Equiv.symm_apply_apply, (o.isLink e).isLink_iff]
        simp only [eV.injective.eq_iff, Subtype.ext_iff, eq_comm]; tauto }
  exact ⟨G₀, ⟨φ⟩, by change (Set.univ : Set (Fin V(G).ncard)).ncard = V(G).ncard; simp⟩

private noncomputable def uliftGraph (G : Graph α β) : Graph (ULift.{u'} V(G)) (ULift.{v'} E(G)) :=
  ofDirectedEdges (fun e ↦ ULift.up.{u'} ((Orientation.ofEdgeEnds G).tail e.down))
    (fun e ↦ ULift.up.{u'} ((Orientation.ofEdgeEnds G).head e.down))

private noncomputable def uliftIso (G : Graph α β) : G.Iso (uliftGraph.{u, v, u', v'} G) where
  vertexEquiv := Equiv.ulift.symm.trans (Equiv.Set.univ _).symm
  edgeEquiv := Equiv.ulift.symm.trans (Equiv.Set.univ _).symm
  map_isLink_iff e x y := by
    let o := Orientation.ofEdgeEnds G
    change (ULift.up x = ULift.up (o.tail e) ∧ ULift.up y = ULift.up (o.head e)) ∨
      (ULift.up x = ULift.up (o.head e) ∧ ULift.up y = ULift.up (o.tail e)) ↔ G.IsLink e.1 x.1 y.1
    rw [(o.isLink e).isLink_iff]
    simp only [ULift.up.injEq, Subtype.ext_iff, eq_comm]; tauto

private theorem ncard_vertexSet_uliftGraph (G : Graph α β) :
    V(uliftGraph.{u, v, u', v'} G).ncard = V(G).ncard := by
  change (Set.univ : Set (ULift.{u'} V(G))).ncard = V(G).ncard
  rw [Set.ncard_univ, Nat.card_congr Equiv.ulift, Nat.card_coe_set_eq]

end Realizes

/-- Predicate stating that pot `P` realizes at least one multigraph of order `n`. -/
def RealizesOrder {ι : Type w} (P : Set (Tile ι)) (n : ℕ) : Prop :=
  ∃ (α β : Type) (G : Graph α β), Realizes P G ∧ V(G).ncard = n

theorem realizesOrder_def {ι : Type w} (P : Set (Tile ι)) (n : ℕ) :
    RealizesOrder P n ↔ ∃ (α β : Type) (G : Graph α β), Realizes P G ∧ V(G).ncard = n := Iff.rfl
theorem Realizes.realizesOrder {α : Type u} {β : Type v} {ι : Type w}
    {P : Set (Tile ι)} {G : Graph α β} (hG : Realizes P G) : RealizesOrder P V(G).ncard :=
  let ⟨G₀, ⟨φ⟩, hc⟩ := exists_fin_iso_of_finite G hG.1 hG.2.2.1
  ⟨_, _, G₀, (realizes_iff_of_iso φ).mp hG, hc⟩
theorem Realizes.realizesOrder_of_eq {α : Type u} {β : Type v} {ι : Type w}
    {P : Set (Tile ι)} {G : Graph α β} {n : ℕ} (hG : Realizes P G) (hn : V(G).ncard = n) :
    RealizesOrder P n := hn ▸ hG.realizesOrder

/-- Universe-polymorphic characterization of `RealizesOrder`. -/
theorem realizesOrder_iff_univ {ι : Type w} (P : Set (Tile ι)) (n : ℕ) :
    RealizesOrder P n ↔
      ∃ (α : Type u) (β : Type v) (G : Graph α β), Realizes P G ∧ V(G).ncard = n := by
  refine ⟨fun ⟨α₀, β₀, G₀, hG₀, hn⟩ ↦ ?_, fun ⟨_, _, G, hG, hn⟩ ↦ hG.realizesOrder_of_eq hn⟩
  exact ⟨_, _, uliftGraph.{0, 0, u, v} G₀,
    (realizes_iff_of_iso (uliftIso.{0, 0, u, v} G₀)).mp hG₀,
    (ncard_vertexSet_uliftGraph.{0, 0, u, v} G₀).trans hn⟩

theorem RealizesOrder.mono {ι : Type w} {P P₁ : Set (Tile ι)} {n : ℕ}
    (hPP₁ : P ⊆ P₁) (h : RealizesOrder P n) : RealizesOrder P₁ n :=
  let ⟨α, β, G, hG, hn⟩ := h; ⟨α, β, G, hG.mono hPP₁, hn⟩
theorem RealizesOrder.pos {ι : Type w} {P : Set (Tile ι)} {n : ℕ} (h : RealizesOrder P n) :
    0 < n := by obtain ⟨_, _, G, ⟨hVf, hVne, _⟩, rfl⟩ := h; exact (Set.ncard_pos hVf).mpr hVne

/-- Predicate stating that pot `P` realizes at least one disconnected multigraph of order `n`. -/
def RealizesDisconnectedOrder {ι : Type w} (P : Set (Tile ι)) (n : ℕ) : Prop :=
  ∃ (α β : Type) (G : Graph α β), Realizes P G ∧ ¬ G.Connected ∧ V(G).ncard = n

theorem realizesDisconnectedOrder_def {ι : Type w} (P : Set (Tile ι)) (n : ℕ) :
    RealizesDisconnectedOrder P n ↔
      ∃ (α β : Type) (G : Graph α β), Realizes P G ∧ ¬ G.Connected ∧ V(G).ncard = n := Iff.rfl
theorem Realizes.realizesDisconnectedOrder_of_eq {α : Type u} {β : Type v} {ι : Type w}
    {P : Set (Tile ι)} {G : Graph α β} {n : ℕ}
    (hG : Realizes P G) (hconn : ¬ G.Connected) (hn : V(G).ncard = n) :
    RealizesDisconnectedOrder P n :=
  let ⟨G₀, ⟨φ⟩, hc⟩ := exists_fin_iso_of_finite G hG.1 hG.2.2.1
  ⟨_, _, G₀, (realizes_iff_of_iso φ).mp hG, mt φ.connected_iff.mp hconn, hc.trans hn⟩

/-- Universe-polymorphic characterization of `RealizesDisconnectedOrder`. -/
theorem realizesDisconnectedOrder_iff_univ {ι : Type w} (P : Set (Tile ι)) (n : ℕ) :
    RealizesDisconnectedOrder P n ↔
      ∃ (α : Type u) (β : Type v) (G : Graph α β),
        Realizes P G ∧ ¬ G.Connected ∧ V(G).ncard = n := by
  refine ⟨fun ⟨α₀, β₀, G₀, hG₀, hconn, hn⟩ ↦ ?_,
    fun ⟨_, _, G, hG, hconn, hn⟩ ↦ hG.realizesDisconnectedOrder_of_eq hconn hn⟩
  let φ := uliftIso.{0, 0, u, v} G₀
  exact ⟨_, _, uliftGraph.{0, 0, u, v} G₀, (realizes_iff_of_iso φ).mp hG₀,
    mt φ.connected_iff.mp hconn, (ncard_vertexSet_uliftGraph.{0, 0, u, v} G₀).trans hn⟩

theorem RealizesDisconnectedOrder.realizesOrder {ι : Type w} {P : Set (Tile ι)} {n : ℕ}
    (h : RealizesDisconnectedOrder P n) : RealizesOrder P n :=
  let ⟨α, β, G, hG, _, hn⟩ := h; ⟨α, β, G, hG, hn⟩
theorem RealizesDisconnectedOrder.mono {ι : Type w} {P P₁ : Set (Tile ι)} {n : ℕ}
    (hPP₁ : P ⊆ P₁) (h : RealizesDisconnectedOrder P n) : RealizesDisconnectedOrder P₁ n :=
  let ⟨α, β, G, hG, hconn, hn⟩ := h; ⟨α, β, G, hG.mono hPP₁, hconn, hn⟩

end Papers.arxiv_2310_04398
