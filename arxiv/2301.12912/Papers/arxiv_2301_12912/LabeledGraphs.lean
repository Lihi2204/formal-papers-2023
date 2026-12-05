module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Overbeek, Jörg Endrullis, "A PBPO+
   Graph Rewriting Tutorial", arXiv:2301.12912, https://arxiv.org/abs/2301.12912, DOI:
   https://doi.org/10.4204/EPTCS.377.3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_2301_12912.Graphs

/-!
# Complete Lattices as Categories and Lattice-Labeled Graphs (`Graph^{(L, ≤)}`)

This module formalizes Section 5 (Definitions 12 and 14) of Overbeek and Endrullis,
*"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`): complete lattices viewed as categories
with meets as pullbacks and joins as pushouts, and the category `Graph^{(L, ≤)}` of node- and
edge-labeled directed multigraphs with label-monotone homomorphisms.

## Main definitions

* `LabeledGraph L`, `LabeledGraph.Hom`, `Category (LabeledGraph L)`: the category
  `Graph^{(L, ≤)}` for a complete lattice `(L, ≤)` (Definition 14).
* `LabeledGraph.pbObj`, `LabeledGraph.poObj`: explicit pullback (meet-labeled fibered product)
  and pushout (join-labeled gluing) constructions in `Graph^{(L, ≤)}`.

## Main results

* `completeLattice_isPullback_iff`, `completeLattice_isPushout_iff`,
  `completeLattice_pbpoStep_iff`: pullbacks correspond to meets, pushouts correspond to joins,
  and `PBPO+` steps in a complete lattice satisfy `y = (x ⊓ ρ.K') ⊔ ρ.R` (Definition 12).
* `LabeledGraph.mono_iff_injective`, `LabeledGraph.isIso_iff`: monomorphisms and isomorphisms
  in `Graph^{(L, ≤)}`.
* `LabeledGraph.isPullback_iff`, `LabeledGraph.isPushout_iff`,
  `LabeledGraph.isStrongMatch_iff_elements`: explicit characterizations of pullbacks, pushouts,
  and strong matches in `Graph^{(L, ≤)}`.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe u w

section CompleteLatticeCategory

variable {L : Type w} [CompleteLattice L]

/-- Definition 12: in a complete lattice viewed as a category, the pullback of `x ≤ z ≥ y` is the
meet `x ⊓ y`. -/
theorem completeLattice_isPullback_inf {x y z : L} (hxz : x ≤ z) (hyz : y ≤ z) :
    IsPullback (homOfLE (inf_le_left : x ⊓ y ≤ x)) (homOfLE (inf_le_right : x ⊓ y ≤ y))
      (homOfLE hxz) (homOfLE hyz) := by
  rw [isPullback_iff_universal]
  refine ⟨Subsingleton.elim _ _, fun {W} a b _ ↦ ?_⟩
  have hle : W ≤ x ⊓ y := le_inf (leOfHom a) (leOfHom b)
  exact ⟨homOfLE hle, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Definition 12: in a complete lattice viewed as a category, the pushout of `x ≥ z ≤ y` is the
join `x ⊔ y`. -/
theorem completeLattice_isPushout_sup {z x y : L} (hzx : z ≤ x) (hzy : z ≤ y) :
    IsPushout (homOfLE hzx) (homOfLE hzy)
      (homOfLE (le_sup_left : x ≤ x ⊔ y)) (homOfLE (le_sup_right : y ≤ x ⊔ y)) := by
  rw [isPushout_iff_universal]
  refine ⟨Subsingleton.elim _ _, fun {W} a b _ ↦ ?_⟩
  have hle : x ⊔ y ≤ W := sup_le (leOfHom a) (leOfHom b)
  exact ⟨homOfLE hle, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Characterization of pullback squares in a complete lattice category: `a = b ⊓ c`. -/
theorem completeLattice_isPullback_iff {a b c d : L}
    (hab : a ⟶ b) (hac : a ⟶ c) (hbd : b ⟶ d) (hcd : c ⟶ d) :
    IsPullback hab hac hbd hcd ↔ a = b ⊓ c := by
  constructor
  · intro h
    have hinf := completeLattice_isPullback_inf (leOfHom hbd) (leOfHom hcd)
    exact (h.isoIsPullback _ _ hinf).to_eq
  · rintro rfl
    have hinf := completeLattice_isPullback_inf (leOfHom hbd) (leOfHom hcd)
    have h1 : hab = homOfLE inf_le_left := Subsingleton.elim _ _
    have h2 : hac = homOfLE inf_le_right := Subsingleton.elim _ _
    have h3 : hbd = homOfLE (leOfHom hbd) := Subsingleton.elim _ _
    have h4 : hcd = homOfLE (leOfHom hcd) := Subsingleton.elim _ _
    rw [h1, h2, h3, h4]
    exact hinf

/-- Characterization of pushout squares in a complete lattice category: `d = b ⊔ c`. -/
theorem completeLattice_isPushout_iff {a b c d : L}
    (hab : a ⟶ b) (hac : a ⟶ c) (hbd : b ⟶ d) (hcd : c ⟶ d) :
    IsPushout hab hac hbd hcd ↔ d = b ⊔ c := by
  constructor
  · intro h
    have hsup := completeLattice_isPushout_sup (leOfHom hab) (leOfHom hac)
    exact (h.isoIsPushout _ _ hsup).to_eq
  · rintro rfl
    have hsup := completeLattice_isPushout_sup (leOfHom hab) (leOfHom hac)
    have h1 : hab = homOfLE (leOfHom hab) := Subsingleton.elim _ _
    have h2 : hac = homOfLE (leOfHom hac) := Subsingleton.elim _ _
    have h3 : hbd = homOfLE le_sup_left := Subsingleton.elim _ _
    have h4 : hcd = homOfLE le_sup_right := Subsingleton.elim _ _
    rw [h1, h2, h3, h4]
    exact hsup

/-- In any complete lattice viewed as a category, a `PBPO+` rule `ρ` with match `m : ρ.L ≤ x` and
adherence `α : x ≤ ρ.L'` rewrites `x` to `y` iff `y = (x ⊓ ρ.K') ⊔ ρ.R` (cf. Example 8). -/
theorem completeLattice_pbpoStep_iff (ρ : PBPORule L) {x y : L}
    (m : ρ.L ⟶ x) (α : x ⟶ ρ.L') :
    PBPOStep ρ m α y ↔ y = (x ⊓ ρ.K') ⊔ ρ.R := by
  rw [pbpoStep_iff]
  constructor
  · rintro ⟨_, G_K, gL, u', u, gR, w, hpb, _, hpo⟩
    have hGK : G_K = x ⊓ ρ.K' := (completeLattice_isPullback_iff gL u' α ρ.l').mp hpb
    have hy : y = G_K ⊔ ρ.R := (completeLattice_isPushout_iff u ρ.r gR w).mp hpo
    rw [hy, hGK]
  · rintro rfl
    have hsm : IsStrongMatch ρ.tL m α := by
      rw [isStrongMatch_iff, completeLattice_isPullback_iff]
      exact (inf_eq_left.mpr (leOfHom m)).symm
    have hK : ρ.K = ρ.L ⊓ ρ.K' :=
      (completeLattice_isPullback_iff ρ.l ρ.tK ρ.tL ρ.l').mp ρ.isPullback
    have hu : ρ.K ≤ x ⊓ ρ.K' := by
      rw [hK]
      exact inf_le_inf_right ρ.K' (leOfHom m)
    refine ⟨hsm, x ⊓ ρ.K', homOfLE inf_le_left, homOfLE inf_le_right, homOfLE hu,
      homOfLE le_sup_left, homOfLE le_sup_right, ?_, Subsingleton.elim _ _, ?_⟩
    · rw [completeLattice_isPullback_iff]
    · rw [completeLattice_isPushout_iff]

end CompleteLatticeCategory

section LabeledGraphs

variable (L : Type w) [CompleteLattice L]

/-- Definition 14 (`Graph^{(L, ≤)}`): a node- and edge-labeled directed multigraph with labels in
a complete lattice `(L, ≤)`. -/
structure LabeledGraph : Type (max (u + 1) w) where
  /-- The underlying unlabeled directed multigraph. -/
  graph : DirGraph.{u}
  /-- Vertex labeling function `ℓ^V : V → L`. -/
  labelV : graph.V → L
  /-- Edge labeling function `ℓ^E : E → L`. -/
  labelE : graph.E → L

variable {L}

namespace LabeledGraph

/-- Definition 14: a morphism in `Graph^{(L, ≤)}` is a homomorphism of the underlying directed
multigraphs satisfying `ℓ_G(x) ≤ ℓ_H(φ(x))` on all vertices and edges. -/
@[ext]
structure Hom (G H : LabeledGraph.{u, w} L) : Type u where
  /-- Underlying unlabeled graph homomorphism. -/
  toHom : G.graph ⟶ H.graph
  /-- Vertex label monotonicity `ℓ_G^V(v) ≤ ℓ_H^V(φ_V(v))`. -/
  le_labelV : ∀ v : G.graph.V, G.labelV v ≤ H.labelV (toHom.toV v)
  /-- Edge label monotonicity `ℓ_G^E(e) ≤ ℓ_H^E(φ_E(e))`. -/
  le_labelE : ∀ e : G.graph.E, G.labelE e ≤ H.labelE (toHom.toE e)

instance : Category.{u} (LabeledGraph.{u, w} L) where
  Hom G H := Hom G H
  id G := ⟨𝟙 G.graph, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  comp f g :=
    ⟨f.toHom ≫ g.toHom,
      fun v ↦ (f.le_labelV v).trans (g.le_labelV (f.toHom.toV v)),
      fun e ↦ (f.le_labelE e).trans (g.le_labelE (f.toHom.toE e))⟩

/-- Extensionality for morphisms in `LabeledGraph L`. -/
@[ext]
theorem hom_ext {G H : LabeledGraph.{u, w} L} {f g : G ⟶ H}
    (hV : ∀ v : G.graph.V, f.toHom.toV v = g.toHom.toV v)
    (hE : ∀ e : G.graph.E, f.toHom.toE e = g.toHom.toE e) : f = g :=
  Hom.ext (DirGraph.hom_ext hV hE)

@[simp]
theorem id_toHom (G : LabeledGraph.{u, w} L) : (𝟙 G : G ⟶ G).toHom = 𝟙 G.graph := rfl

@[simp]
theorem comp_toHom {G H K : LabeledGraph.{u, w} L} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The empty labeled graph. -/
@[expose]
def empty : LabeledGraph.{u, w} L where
  graph := DirGraph.empty
  labelV := PEmpty.elim
  labelE := PEmpty.elim

/-- The bottom-labeled single-vertex graph. -/
@[expose]
def botVertex : LabeledGraph.{u, w} L where
  graph := DirGraph.singleVertex
  labelV _ := ⊥
  labelE := PEmpty.elim

/-- The bottom-labeled single-edge graph. -/
@[expose]
def botEdge : LabeledGraph.{u, w} L where
  graph := DirGraph.singleEdge
  labelV _ := ⊥
  labelE _ := ⊥

/-- The unique morphism from the empty labeled graph. -/
@[expose]
def fromEmpty (G : LabeledGraph.{u, w} L) : empty ⟶ G where
  toHom := DirGraph.fromEmpty G.graph
  le_labelV v := PEmpty.elim v
  le_labelE e := PEmpty.elim e

/-- The empty labeled graph is initial in `LabeledGraph L`. -/
def isInitialEmpty : IsInitial (empty.{u, w} (L := L)) :=
  IsInitial.ofUniqueHom fromEmpty fun _ _ ↦ by
    ext x
    · exact PEmpty.elim x
    · exact PEmpty.elim x

instance : HasInitial (LabeledGraph.{u, w} L) := isInitialEmpty.hasInitial

instance : HasStrictInitialObjects (LabeledGraph.{u, w} L) :=
  hasStrictInitialObjects_of_initial_is_strict fun A f ↦ by
    let eI : (⊥_ LabeledGraph.{u, w} L) ≅ empty :=
      initialIsInitial.uniqueUpToIso isInitialEmpty
    let g : A ⟶ empty := f ≫ eI.hom
    have hV : IsEmpty A.graph.V := ⟨fun v ↦ PEmpty.elim (g.toHom.toV v)⟩
    have hE : IsEmpty A.graph.E := ⟨fun e ↦ PEmpty.elim (g.toHom.toE e)⟩
    let inv : (⊥_ LabeledGraph.{u, w} L) ⟶ A := initial.to A
    refine ⟨⟨inv, ?_, initial.hom_ext _ _⟩⟩
    ext x
    · exact hV.elim x
    · exact hE.elim x

/-- A morphism in `Graph^{(L, ≤)}` is a monomorphism iff both its vertex and edge maps are
injective. -/
theorem mono_iff_injective {G H : LabeledGraph.{u, w} L} (f : G ⟶ H) :
    Mono f ↔ Function.Injective f.toHom.toV ∧ Function.Injective f.toHom.toE := by
  constructor
  · intro hf
    have hV : Function.Injective f.toHom.toV := by
      intro v₁ v₂ hv
      let g₁ : botVertex ⟶ G :=
        ⟨⟨fun _ ↦ v₁, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
          fun _ ↦ bot_le, fun e ↦ PEmpty.elim e⟩
      let g₂ : botVertex ⟶ G :=
        ⟨⟨fun _ ↦ v₂, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
          fun _ ↦ bot_le, fun e ↦ PEmpty.elim e⟩
      have hcomp : g₁ ≫ f = g₂ ≫ f := by
        ext x
        · exact hv
        · exact PEmpty.elim x
      exact congrFun (congrArg (fun h : botVertex ⟶ G ↦ h.toHom.toV)
        ((cancel_mono f).mp hcomp)) PUnit.unit
    refine ⟨hV, fun e₁ e₂ he ↦ ?_⟩
    have hsrc : G.graph.src e₁ = G.graph.src e₂ :=
      hV (by rw [f.toHom.map_src, f.toHom.map_src, he])
    have htgt : G.graph.tgt e₁ = G.graph.tgt e₂ :=
      hV (by rw [f.toHom.map_tgt, f.toHom.map_tgt, he])
    let k₁ : botEdge ⟶ G :=
      ⟨⟨fun b ↦ if b.down then G.graph.tgt e₁ else G.graph.src e₁, fun _ ↦ e₁,
          fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun _ ↦ bot_le, fun _ ↦ bot_le⟩
    let k₂ : botEdge ⟶ G :=
      ⟨⟨fun b ↦ if b.down then G.graph.tgt e₂ else G.graph.src e₂, fun _ ↦ e₂,
          fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun _ ↦ bot_le, fun _ ↦ bot_le⟩
    have hcomp : k₁ ≫ f = k₂ ≫ f := by
      ext x
      · cases x with
        | up b =>
          cases b
          · exact congrArg f.toHom.toV hsrc
          · exact congrArg f.toHom.toV htgt
      · exact he
    exact congrFun (congrArg (fun h : botEdge ⟶ G ↦ h.toHom.toE)
      ((cancel_mono f).mp hcomp)) PUnit.unit
  · rintro ⟨hV, hE⟩
    refine ⟨fun {Z} g₁ g₂ hcomp ↦ ?_⟩
    ext x
    · exact hV (congrFun (congrArg (fun h : Z ⟶ H ↦ h.toHom.toV) hcomp) x)
    · exact hE (congrFun (congrArg (fun h : Z ⟶ H ↦ h.toHom.toE) hcomp) x)

/-- Build an isomorphism in `Graph^{(L, ≤)}` from label-preserving vertex and edge equivalences. -/
def isoOfEquiv {G H : LabeledGraph.{u, w} L} (eV : G.graph.V ≃ H.graph.V)
    (eE : G.graph.E ≃ H.graph.E)
    (hsrc : ∀ e : G.graph.E, eV (G.graph.src e) = H.graph.src (eE e))
    (htgt : ∀ e : G.graph.E, eV (G.graph.tgt e) = H.graph.tgt (eE e))
    (hlabV : ∀ v : G.graph.V, G.labelV v = H.labelV (eV v))
    (hlabE : ∀ e : G.graph.E, G.labelE e = H.labelE (eE e)) : G ≅ H where
  hom :=
    ⟨⟨eV, eE, hsrc, htgt⟩, fun v ↦ (hlabV v).le, fun e ↦ (hlabE e).le⟩
  inv :=
    ⟨⟨eV.symm, eE.symm,
      fun e ↦ by
        apply eV.injective
        rw [eV.apply_symm_apply, hsrc, eE.apply_symm_apply],
      fun e ↦ by
        apply eV.injective
        rw [eV.apply_symm_apply, htgt, eE.apply_symm_apply]⟩,
      fun v ↦ by
        have h := hlabV (eV.symm v)
        rw [eV.apply_symm_apply] at h
        exact h.ge,
      fun e ↦ by
        have h := hlabE (eE.symm e)
        rw [eE.apply_symm_apply] at h
        exact h.ge⟩
  hom_inv_id := by
    ext x
    · exact eV.symm_apply_apply x
    · exact eE.symm_apply_apply x
  inv_hom_id := by
    ext x
    · exact eV.apply_symm_apply x
    · exact eE.apply_symm_apply x

@[simp]
theorem isoOfEquiv_hom_toV {G H : LabeledGraph.{u, w} L} (eV : G.graph.V ≃ H.graph.V)
    (eE : G.graph.E ≃ H.graph.E)
    (hsrc : ∀ e : G.graph.E, eV (G.graph.src e) = H.graph.src (eE e))
    (htgt : ∀ e : G.graph.E, eV (G.graph.tgt e) = H.graph.tgt (eE e))
    (hlabV : ∀ v : G.graph.V, G.labelV v = H.labelV (eV v))
    (hlabE : ∀ e : G.graph.E, G.labelE e = H.labelE (eE e)) (v : G.graph.V) :
    (isoOfEquiv eV eE hsrc htgt hlabV hlabE).hom.toHom.toV v = eV v := by rfl

@[simp]
theorem isoOfEquiv_hom_toE {G H : LabeledGraph.{u, w} L} (eV : G.graph.V ≃ H.graph.V)
    (eE : G.graph.E ≃ H.graph.E)
    (hsrc : ∀ e : G.graph.E, eV (G.graph.src e) = H.graph.src (eE e))
    (htgt : ∀ e : G.graph.E, eV (G.graph.tgt e) = H.graph.tgt (eE e))
    (hlabV : ∀ v : G.graph.V, G.labelV v = H.labelV (eV v))
    (hlabE : ∀ e : G.graph.E, G.labelE e = H.labelE (eE e)) (e : G.graph.E) :
    (isoOfEquiv eV eE hsrc htgt hlabV hlabE).hom.toHom.toE e = eE e := by rfl

/-- A morphism in `Graph^{(L, ≤)}` is an isomorphism iff it is bijective on vertices and edges
and preserves all vertex and edge labels with equality. -/
theorem isIso_iff {G H : LabeledGraph.{u, w} L} (f : G ⟶ H) :
    IsIso f ↔
      Function.Bijective f.toHom.toV ∧ Function.Bijective f.toHom.toE ∧
      (∀ v : G.graph.V, G.labelV v = H.labelV (f.toHom.toV v)) ∧
      (∀ e : G.graph.E, G.labelE e = H.labelE (f.toHom.toE e)) := by
  constructor
  · intro hf
    let g : H ⟶ G := inv f
    have hgfV : ∀ v, g.toHom.toV (f.toHom.toV v) = v :=
      fun v ↦ congrFun (congrArg (fun h : G ⟶ G ↦ h.toHom.toV) (IsIso.hom_inv_id f)) v
    have hfgV : ∀ v, f.toHom.toV (g.toHom.toV v) = v :=
      fun v ↦ congrFun (congrArg (fun h : H ⟶ H ↦ h.toHom.toV) (IsIso.inv_hom_id f)) v
    have hgfE : ∀ e, g.toHom.toE (f.toHom.toE e) = e :=
      fun e ↦ congrFun (congrArg (fun h : G ⟶ G ↦ h.toHom.toE) (IsIso.hom_inv_id f)) e
    have hfgE : ∀ e, f.toHom.toE (g.toHom.toE e) = e :=
      fun e ↦ congrFun (congrArg (fun h : H ⟶ H ↦ h.toHom.toE) (IsIso.inv_hom_id f)) e
    refine ⟨⟨Function.HasLeftInverse.injective ⟨g.toHom.toV, hgfV⟩,
        Function.HasRightInverse.surjective ⟨g.toHom.toV, hfgV⟩⟩,
      ⟨Function.HasLeftInverse.injective ⟨g.toHom.toE, hgfE⟩,
        Function.HasRightInverse.surjective ⟨g.toHom.toE, hfgE⟩⟩,
      fun v ↦ le_antisymm (f.le_labelV v) (by simpa only [hgfV] using g.le_labelV (f.toHom.toV v)),
      fun e ↦ le_antisymm (f.le_labelE e) (by simpa only [hgfE] using g.le_labelE (f.toHom.toE e))⟩
  · rintro ⟨hV, hE, hlabV, hlabE⟩
    let e := isoOfEquiv (Equiv.ofBijective f.toHom.toV hV) (Equiv.ofBijective f.toHom.toE hE)
      f.toHom.map_src f.toHom.map_tgt hlabV hlabE
    have hEq : f = e.hom := rfl
    rw [hEq]
    infer_instance

section Pullbacks

/-- Definition 14 (Pullback in `Graph^{(L, ≤)}`): the pullback on the underlying unlabeled graphs
with each element labeled by the meet `ℓ_X(f(x)) ⊓ ℓ_Y(g(x))`. -/
@[expose]
def pbObj {X Y Z : LabeledGraph.{u, w} L} (f : X ⟶ Z) (g : Y ⟶ Z) : LabeledGraph.{u, w} L where
  graph := DirGraph.pbObj f.toHom g.toHom
  labelV p := X.labelV p.1.1 ⊓ Y.labelV p.1.2
  labelE p := X.labelE p.1.1 ⊓ Y.labelE p.1.2

/-- First projection from `LabeledGraph.pbObj f g`. -/
@[expose]
def pbFst {X Y Z : LabeledGraph.{u, w} L} (f : X ⟶ Z) (g : Y ⟶ Z) : pbObj f g ⟶ X where
  toHom := DirGraph.pbFst f.toHom g.toHom
  le_labelV _ := inf_le_left
  le_labelE _ := inf_le_left

/-- Second projection from `LabeledGraph.pbObj f g`. -/
@[expose]
def pbSnd {X Y Z : LabeledGraph.{u, w} L} (f : X ⟶ Z) (g : Y ⟶ Z) : pbObj f g ⟶ Y where
  toHom := DirGraph.pbSnd f.toHom g.toHom
  le_labelV _ := inf_le_right
  le_labelE _ := inf_le_right

/-- The meet-labeled fibered product `pbObj f g` is a pullback in `Graph^{(L, ≤)}`. -/
theorem isPullback_pbObj {X Y Z : LabeledGraph.{u, w} L} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pbFst f g) (pbSnd f g) f g := by
  have hU := DirGraph.isPullback_pbObj f.toHom g.toHom
  rw [isPullback_iff_universal]
  refine ⟨Hom.ext hU.w, fun {W} a b hw ↦ ?_⟩
  have hwU : a.toHom ≫ f.toHom = b.toHom ≫ g.toHom := congrArg Hom.toHom hw
  let uU : W.graph ⟶ (pbObj f g).graph := hU.lift a.toHom b.toHom hwU
  have hu₁ : uU ≫ (pbFst f g).toHom = a.toHom := hU.lift_fst _ _ hwU
  have hu₂ : uU ≫ (pbSnd f g).toHom = b.toHom := hU.lift_snd _ _ hwU
  let u : W ⟶ pbObj f g :=
    ⟨uU,
      fun v ↦ le_inf
        (by
          have h1 : (uU.toV v).1.1 = a.toHom.toV v := congrFun (congrArg DirGraph.Hom.toV hu₁) v
          simpa only [pbObj, h1] using a.le_labelV v)
        (by
          have h2 : (uU.toV v).1.2 = b.toHom.toV v := congrFun (congrArg DirGraph.Hom.toV hu₂) v
          simpa only [pbObj, h2] using b.le_labelV v),
      fun e ↦ le_inf
        (by
          have h1 : (uU.toE e).1.1 = a.toHom.toE e := congrFun (congrArg DirGraph.Hom.toE hu₁) e
          simpa only [pbObj, h1] using a.le_labelE e)
        (by
          have h2 : (uU.toE e).1.2 = b.toHom.toE e := congrFun (congrArg DirGraph.Hom.toE hu₂) e
          simpa only [pbObj, h2] using b.le_labelE e)⟩
  refine ⟨u, ⟨Hom.ext hu₁, Hom.ext hu₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  have hy₁' : y.toHom ≫ DirGraph.pbFst f.toHom g.toHom = a.toHom := congrArg Hom.toHom hy₁
  have hy₂' : y.toHom ≫ DirGraph.pbSnd f.toHom g.toHom = b.toHom := congrArg Hom.toHom hy₂
  exact Hom.ext (hU.hom_ext (hy₁'.trans hu₁.symm) (hy₂'.trans hu₂.symm))

instance {X Y Z : LabeledGraph.{u, w} L} (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  (isPullback_pbObj f g).hasPullback

instance : HasPullbacks (LabeledGraph.{u, w} L) :=
  hasPullbacks_of_hasLimit_cospan (LabeledGraph.{u, w} L)

/-- Characterization of pullback squares in `Graph^{(L, ≤)}` (Section 5, below Definition 14):
a square is a pullback iff the underlying unlabeled square is a pullback and every vertex and
edge label is the meet of its image labels. -/
theorem isPullback_iff {P X Y Z : LabeledGraph.{u, w} L}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g ↔
      IsPullback fst.toHom snd.toHom f.toHom g.toHom ∧
      (∀ v : P.graph.V, P.labelV v = X.labelV (fst.toHom.toV v) ⊓ Y.labelV (snd.toHom.toV v)) ∧
      (∀ e : P.graph.E, P.labelE e = X.labelE (fst.toHom.toE e) ⊓ Y.labelE (snd.toHom.toE e)) := by
  constructor
  · intro h
    let e : P ≅ pbObj f g := h.isoIsPullback _ _ (isPullback_pbObj f g)
    obtain ⟨hVbi, hEbi, hlabV, hlabE⟩ := (isIso_iff e.hom).mp inferInstance
    have hfst : e.hom.toHom ≫ (pbFst f g).toHom = fst.toHom :=
      congrArg Hom.toHom (h.isoIsPullback_hom_fst _ _ (isPullback_pbObj f g))
    have hsnd : e.hom.toHom ≫ (pbSnd f g).toHom = snd.toHom :=
      congrArg Hom.toHom (h.isoIsPullback_hom_snd _ _ (isPullback_pbObj f g))
    let eU : P.graph ≅ (pbObj f g).graph :=
      ⟨e.hom.toHom, e.inv.toHom, congrArg Hom.toHom e.hom_inv_id, congrArg Hom.toHom e.inv_hom_id⟩
    have hfstInv : e.inv.toHom ≫ fst.toHom = DirGraph.pbFst f.toHom g.toHom :=
      congrArg Hom.toHom (h.isoIsPullback_inv_fst _ _ (isPullback_pbObj f g))
    have hsndInv : e.inv.toHom ≫ snd.toHom = DirGraph.pbSnd f.toHom g.toHom :=
      congrArg Hom.toHom (h.isoIsPullback_inv_snd _ _ (isPullback_pbObj f g))
    refine ⟨?_, fun v ↦ ?_, fun x ↦ ?_⟩
    · refine IsPullback.of_iso (DirGraph.isPullback_pbObj f.toHom g.toHom)
        eU.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp only [Iso.refl_hom, Category.comp_id]
        exact hfstInv.symm
      · simp only [Iso.refl_hom, Category.comp_id]
        exact hsndInv.symm
      · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · rw [hlabV v]
      have h1 : (e.hom.toHom.toV v).1.1 = fst.toHom.toV v :=
        congrFun (congrArg DirGraph.Hom.toV hfst) v
      have h2 : (e.hom.toHom.toV v).1.2 = snd.toHom.toV v :=
        congrFun (congrArg DirGraph.Hom.toV hsnd) v
      simp only [pbObj, h1, h2]
    · rw [hlabE x]
      have h1 : (e.hom.toHom.toE x).1.1 = fst.toHom.toE x :=
        congrFun (congrArg DirGraph.Hom.toE hfst) x
      have h2 : (e.hom.toHom.toE x).1.2 = snd.toHom.toE x :=
        congrFun (congrArg DirGraph.Hom.toE hsnd) x
      simp only [pbObj, h1, h2]
  · rintro ⟨hU, hlabV, hlabE⟩
    rw [isPullback_iff_universal]
    refine ⟨Hom.ext hU.w, fun {W} a b hw ↦ ?_⟩
    have hwU : a.toHom ≫ f.toHom = b.toHom ≫ g.toHom := congrArg Hom.toHom hw
    let uU : W.graph ⟶ P.graph := hU.lift a.toHom b.toHom hwU
    have hu₁ : uU ≫ fst.toHom = a.toHom := hU.lift_fst _ _ hwU
    have hu₂ : uU ≫ snd.toHom = b.toHom := hU.lift_snd _ _ hwU
    let u : W ⟶ P :=
      ⟨uU,
        fun v ↦ by
          rw [hlabV (uU.toV v)]
          have h1 : fst.toHom.toV (uU.toV v) = a.toHom.toV v :=
            congrFun (congrArg DirGraph.Hom.toV hu₁) v
          have h2 : snd.toHom.toV (uU.toV v) = b.toHom.toV v :=
            congrFun (congrArg DirGraph.Hom.toV hu₂) v
          rw [h1, h2]
          exact le_inf (a.le_labelV v) (b.le_labelV v),
        fun e ↦ by
          rw [hlabE (uU.toE e)]
          have h1 : fst.toHom.toE (uU.toE e) = a.toHom.toE e :=
            congrFun (congrArg DirGraph.Hom.toE hu₁) e
          have h2 : snd.toHom.toE (uU.toE e) = b.toHom.toE e :=
            congrFun (congrArg DirGraph.Hom.toE hu₂) e
          rw [h1, h2]
          exact le_inf (a.le_labelE e) (b.le_labelE e)⟩
    refine ⟨u, ⟨Hom.ext hu₁, Hom.ext hu₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    have hy₁' : y.toHom ≫ fst.toHom = a.toHom := congrArg Hom.toHom hy₁
    have hy₂' : y.toHom ≫ snd.toHom = b.toHom := congrArg Hom.toHom hy₂
    exact Hom.ext (hU.hom_ext (hy₁'.trans hu₁.symm) (hy₂'.trans hu₂.symm))

end Pullbacks

section Pushouts

/-- Definition 14 (Pushout in `Graph^{(L, ≤)}`): the pushout on the underlying unlabeled graphs
with each vertex or edge labeled by the join (supremum) of the labels of all preimage elements
from `X` and `Y`. -/
@[expose]
noncomputable def poObj {S X Y : LabeledGraph.{u, w} L} (f : S ⟶ X) (g : S ⟶ Y) :
    LabeledGraph.{u, w} L where
  graph := DirGraph.poObj f.toHom g.toHom
  labelV p :=
    (⨆ (x : X.graph.V) (_ : (DirGraph.poInl f.toHom g.toHom).toV x = p), X.labelV x) ⊔
    (⨆ (y : Y.graph.V) (_ : (DirGraph.poInr f.toHom g.toHom).toV y = p), Y.labelV y)
  labelE p :=
    (⨆ (x : X.graph.E) (_ : (DirGraph.poInl f.toHom g.toHom).toE x = p), X.labelE x) ⊔
    (⨆ (y : Y.graph.E) (_ : (DirGraph.poInr f.toHom g.toHom).toE y = p), Y.labelE y)

/-- Left coprojection into `LabeledGraph.poObj f g`. -/
@[expose]
noncomputable def poInl {S X Y : LabeledGraph.{u, w} L} (f : S ⟶ X) (g : S ⟶ Y) :
    X ⟶ poObj f g where
  toHom := DirGraph.poInl f.toHom g.toHom
  le_labelV x := le_sup_of_le_left (le_iSup₂ (f := fun x' _ ↦ X.labelV x') x rfl)
  le_labelE e := le_sup_of_le_left (le_iSup₂ (f := fun e' _ ↦ X.labelE e') e rfl)

/-- Right coprojection into `LabeledGraph.poObj f g`. -/
@[expose]
noncomputable def poInr {S X Y : LabeledGraph.{u, w} L} (f : S ⟶ X) (g : S ⟶ Y) :
    Y ⟶ poObj f g where
  toHom := DirGraph.poInr f.toHom g.toHom
  le_labelV y := le_sup_of_le_right (le_iSup₂ (f := fun y' _ ↦ Y.labelV y') y rfl)
  le_labelE e := le_sup_of_le_right (le_iSup₂ (f := fun e' _ ↦ Y.labelE e') e rfl)

/-- The join-labeled gluing graph `poObj f g` is a pushout in `Graph^{(L, ≤)}`. -/
theorem isPushout_poObj {S X Y : LabeledGraph.{u, w} L} (f : S ⟶ X) (g : S ⟶ Y) :
    IsPushout f g (poInl f g) (poInr f g) := by
  have hU := DirGraph.isPushout_poObj f.toHom g.toHom
  rw [isPushout_iff_universal]
  refine ⟨Hom.ext hU.w, fun {W} a b hw ↦ ?_⟩
  have hwU : f.toHom ≫ a.toHom = g.toHom ≫ b.toHom := congrArg Hom.toHom hw
  let dU : DirGraph.poObj f.toHom g.toHom ⟶ W.graph := hU.desc a.toHom b.toHom hwU
  have hd₁ : DirGraph.poInl f.toHom g.toHom ≫ dU = a.toHom := hU.inl_desc _ _ hwU
  have hd₂ : DirGraph.poInr f.toHom g.toHom ≫ dU = b.toHom := hU.inr_desc _ _ hwU
  let d : poObj f g ⟶ W :=
    ⟨dU,
      fun p ↦ sup_le
        (iSup₂_le fun x hx ↦ by
          rw [← hx]
          have h1 : dU.toV ((DirGraph.poInl f.toHom g.toHom).toV x) = a.toHom.toV x :=
            congrFun (congrArg DirGraph.Hom.toV hd₁) x
          rw [h1]
          exact a.le_labelV x)
        (iSup₂_le fun y hy ↦ by
          rw [← hy]
          have h2 : dU.toV ((DirGraph.poInr f.toHom g.toHom).toV y) = b.toHom.toV y :=
            congrFun (congrArg DirGraph.Hom.toV hd₂) y
          rw [h2]
          exact b.le_labelV y),
      fun p ↦ sup_le
        (iSup₂_le fun x hx ↦ by
          rw [← hx]
          have h1 : dU.toE ((DirGraph.poInl f.toHom g.toHom).toE x) = a.toHom.toE x :=
            congrFun (congrArg DirGraph.Hom.toE hd₁) x
          rw [h1]
          exact a.le_labelE x)
        (iSup₂_le fun y hy ↦ by
          rw [← hy]
          have h2 : dU.toE ((DirGraph.poInr f.toHom g.toHom).toE y) = b.toHom.toE y :=
            congrFun (congrArg DirGraph.Hom.toE hd₂) y
          rw [h2]
          exact b.le_labelE y)⟩
  refine ⟨d, ⟨Hom.ext hd₁, Hom.ext hd₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  have hy₁' : DirGraph.poInl f.toHom g.toHom ≫ y.toHom = a.toHom := congrArg Hom.toHom hy₁
  have hy₂' : DirGraph.poInr f.toHom g.toHom ≫ y.toHom = b.toHom := congrArg Hom.toHom hy₂
  exact Hom.ext (hU.hom_ext (hy₁'.trans hd₁.symm) (hy₂'.trans hd₂.symm))

instance {S X Y : LabeledGraph.{u, w} L} (f : S ⟶ X) (g : S ⟶ Y) : HasColimit (span f g) :=
  (isPushout_poObj f g).hasPushout

instance : HasPushouts (LabeledGraph.{u, w} L) :=
  hasPushouts_of_hasColimit_span (LabeledGraph.{u, w} L)

/-- Characterization of pushout squares in `Graph^{(L, ≤)}`: a square is a pushout iff the
underlying unlabeled square is a pushout and every vertex and edge label in `P` equals the join
of the labels of its preimages under `inl` and `inr`. -/
theorem isPushout_iff {S X Y P : LabeledGraph.{u, w} L}
    (f : S ⟶ X) (g : S ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    IsPushout f g inl inr ↔
      IsPushout f.toHom g.toHom inl.toHom inr.toHom ∧
      (∀ p : P.graph.V, P.labelV p =
        (⨆ (x : X.graph.V) (_ : inl.toHom.toV x = p), X.labelV x) ⊔
        (⨆ (y : Y.graph.V) (_ : inr.toHom.toV y = p), Y.labelV y)) ∧
      (∀ p : P.graph.E, P.labelE p =
        (⨆ (x : X.graph.E) (_ : inl.toHom.toE x = p), X.labelE x) ⊔
        (⨆ (y : Y.graph.E) (_ : inr.toHom.toE y = p), Y.labelE y)) := by
  constructor
  · intro h
    let e : poObj f g ≅ P := (isPushout_poObj f g).isoIsPushout _ _ h
    obtain ⟨hVbi, hEbi, hlabV, hlabE⟩ := (isIso_iff e.hom).mp inferInstance
    have hinl : (poInl f g).toHom ≫ e.hom.toHom = inl.toHom :=
      congrArg Hom.toHom ((isPushout_poObj f g).inl_isoIsPushout_hom _ _ h)
    have hinr : (poInr f g).toHom ≫ e.hom.toHom = inr.toHom :=
      congrArg Hom.toHom ((isPushout_poObj f g).inr_isoIsPushout_hom _ _ h)
    let eU : (poObj f g).graph ≅ P.graph :=
      ⟨e.hom.toHom, e.inv.toHom, congrArg Hom.toHom e.hom_inv_id, congrArg Hom.toHom e.inv_hom_id⟩
    refine ⟨?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · refine IsPushout.of_iso (DirGraph.isPushout_poObj f.toHom g.toHom)
        (Iso.refl _) (Iso.refl _) (Iso.refl _) eU ?_ ?_ ?_ ?_
      · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      · simp only [Iso.refl_hom, Category.id_comp]
        exact hinl
      · simp only [Iso.refl_hom, Category.id_comp]
        exact hinr
    · obtain ⟨q, rfl⟩ := hVbi.2 p
      rw [← hlabV q]
      simp only [poObj]
      congr 1
      · refine iSup_congr fun x ↦ ?_
        have hEq : ((DirGraph.poInl f.toHom g.toHom).toV x = q) ↔
            (inl.toHom.toV x = e.hom.toHom.toV q) := by
          rw [← congrFun (congrArg DirGraph.Hom.toV hinl) x]
          exact hVbi.1.eq_iff.symm
        simp only [hEq]
      · refine iSup_congr fun y ↦ ?_
        have hEq : ((DirGraph.poInr f.toHom g.toHom).toV y = q) ↔
            (inr.toHom.toV y = e.hom.toHom.toV q) := by
          rw [← congrFun (congrArg DirGraph.Hom.toV hinr) y]
          exact hVbi.1.eq_iff.symm
        simp only [hEq]
    · obtain ⟨q, rfl⟩ := hEbi.2 p
      rw [← hlabE q]
      simp only [poObj]
      congr 1
      · refine iSup_congr fun x ↦ ?_
        have hEq : ((DirGraph.poInl f.toHom g.toHom).toE x = q) ↔
            (inl.toHom.toE x = e.hom.toHom.toE q) := by
          rw [← congrFun (congrArg DirGraph.Hom.toE hinl) x]
          exact hEbi.1.eq_iff.symm
        simp only [hEq]
      · refine iSup_congr fun y ↦ ?_
        have hEq : ((DirGraph.poInr f.toHom g.toHom).toE y = q) ↔
            (inr.toHom.toE y = e.hom.toHom.toE q) := by
          rw [← congrFun (congrArg DirGraph.Hom.toE hinr) y]
          exact hEbi.1.eq_iff.symm
        simp only [hEq]
  · rintro ⟨hU, hlabV, hlabE⟩
    rw [isPushout_iff_universal]
    refine ⟨Hom.ext hU.w, fun {W} a b hw ↦ ?_⟩
    have hwU : f.toHom ≫ a.toHom = g.toHom ≫ b.toHom := congrArg Hom.toHom hw
    let dU : P.graph ⟶ W.graph := hU.desc a.toHom b.toHom hwU
    have hd₁ : inl.toHom ≫ dU = a.toHom := hU.inl_desc _ _ hwU
    have hd₂ : inr.toHom ≫ dU = b.toHom := hU.inr_desc _ _ hwU
    let d : P ⟶ W :=
      ⟨dU,
        fun p ↦ by
          rw [hlabV p]
          exact sup_le
            (iSup₂_le fun x hx ↦ by
              rw [← hx]
              have h1 : dU.toV (inl.toHom.toV x) = a.toHom.toV x :=
                congrFun (congrArg DirGraph.Hom.toV hd₁) x
              rw [h1]
              exact a.le_labelV x)
            (iSup₂_le fun y hy ↦ by
              rw [← hy]
              have h2 : dU.toV (inr.toHom.toV y) = b.toHom.toV y :=
                congrFun (congrArg DirGraph.Hom.toV hd₂) y
              rw [h2]
              exact b.le_labelV y),
        fun p ↦ by
          rw [hlabE p]
          exact sup_le
            (iSup₂_le fun x hx ↦ by
              rw [← hx]
              have h1 : dU.toE (inl.toHom.toE x) = a.toHom.toE x :=
                congrFun (congrArg DirGraph.Hom.toE hd₁) x
              rw [h1]
              exact a.le_labelE x)
            (iSup₂_le fun y hy ↦ by
              rw [← hy]
              have h2 : dU.toE (inr.toHom.toE y) = b.toHom.toE y :=
                congrFun (congrArg DirGraph.Hom.toE hd₂) y
              rw [h2]
              exact b.le_labelE y)⟩
    refine ⟨d, ⟨Hom.ext hd₁, Hom.ext hd₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    have hy₁' : inl.toHom ≫ y.toHom = a.toHom := congrArg Hom.toHom hy₁
    have hy₂' : inr.toHom ≫ y.toHom = b.toHom := congrArg Hom.toHom hy₂
    exact Hom.ext (hU.hom_ext (hy₁'.trans hd₁.symm) (hy₂'.trans hd₂.symm))

end Pushouts

section StrongMatch

/-- Elementwise characterization of strong matches in `Graph^{(L, ≤)}`: `(m, α)` is a strong
match for `tL : L ⟶ L'` iff `m ≫ α = tL` and every vertex/edge of `G` mapped by `α` into
`tL(u)` must equal `m(u)`. -/
theorem isStrongMatch_iff_elements {A B G : LabeledGraph.{u, w} L}
    (tL : A ⟶ B) (m : A ⟶ G) (α : G ⟶ B) :
    IsStrongMatch tL m α ↔
      m ≫ α = tL ∧
      (∀ (u : A.graph.V) (v : G.graph.V),
        α.toHom.toV v = tL.toHom.toV u → v = m.toHom.toV u) ∧
      (∀ (e₀ : A.graph.E) (e : G.graph.E),
        α.toHom.toE e = tL.toHom.toE e₀ → e = m.toHom.toE e₀) := by
  rw [isStrongMatch_iff, isPullback_iff, DirGraph.isPullback_iff, Types.isPullback_iff,
    Types.isPullback_iff]
  constructor
  · rintro ⟨⟨⟨hwV, _, hexV⟩, ⟨hwE, _, hexE⟩⟩, _, _⟩
    refine ⟨by
        ext x
        · exact (ConcreteCategory.congr_hom hwV x).symm
        · exact (ConcreteCategory.congr_hom hwE x).symm,
      fun u v hv ↦ ?_, fun e₀ e he ↦ ?_⟩
    · obtain ⟨y, hy₁, hy₂⟩ := hexV u v hv.symm
      have hy : y = u := by
        simpa only [id_toHom, DirGraph.id_toV, TypeCat.ofHom_apply, id_eq] using hy₁
      rw [← hy]
      simpa only [TypeCat.ofHom_apply] using hy₂.symm
    · obtain ⟨y, hy₁, hy₂⟩ := hexE e₀ e he.symm
      have hy : y = e₀ := by
        simpa only [id_toHom, DirGraph.id_toE, TypeCat.ofHom_apply, id_eq] using hy₁
      rw [← hy]
      simpa only [TypeCat.ofHom_apply] using hy₂.symm
  · rintro ⟨hw, hV, hE⟩
    refine ⟨⟨⟨by ext x; exact (congrFun (congrArg (fun h : A ⟶ B ↦ h.toHom.toV) hw) x).symm,
        fun _ _ ⟨h₁, _⟩ ↦ by
          simpa only [id_toHom, DirGraph.id_toV, TypeCat.ofHom_apply, id_eq] using h₁,
        fun u v hv ↦ ⟨u, rfl, (hV u v hv.symm).symm⟩⟩,
      ⟨by ext x; exact (congrFun (congrArg (fun h : A ⟶ B ↦ h.toHom.toE) hw) x).symm,
        fun _ _ ⟨h₁, _⟩ ↦ by
          simpa only [id_toHom, DirGraph.id_toE, TypeCat.ofHom_apply, id_eq] using h₁,
        fun e₀ e he ↦ ⟨e₀, rfl, (hE e₀ e he.symm).symm⟩⟩⟩,
      fun v ↦ (inf_eq_left.mpr (m.le_labelV v)).symm,
      fun e ↦ (inf_eq_left.mpr (m.le_labelE e)).symm⟩

end StrongMatch

end LabeledGraph

end LabeledGraphs

end Papers.arxiv_2301_12912
