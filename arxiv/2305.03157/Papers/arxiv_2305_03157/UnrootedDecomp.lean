module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira M. Gessel, "Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees",
arXiv:2305.03157 (v1), https://arxiv.org/abs/2305.03157. Original paper copyright (c) 2023
Ira M. Gessel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_03157.Dissymmetry
public import Papers.arxiv_2305_03157.RootedDecomp

/-!
# Unlabeled Unrooted Trees, Dissymmetry Generating Series, and Root-Edge Decompositions

Isomorphism classes of finite unrooted, edge-rooted, and vertex-edge-rooted trees, the global
unlabeled dissymmetry bijection, the generating-series dissymmetry identity for isomorphism-closed
classes of trees, root-edge splitting/joining decompositions, and homeomorphically irreducible
specializations via $S$-trees from Ira M. Gessel, *Good Will Hunting's Problem: Counting
Homeomorphically Irreducible Trees* (`arXiv:2305.03157v1`).

## Main declarations
- `unlabeledTreeSetoid`, `UnlabeledTree`, `toUnlabeledTree`, `toUnlabeledTree_eq_iff`,
  `UnlabeledTree.ind`, `UnlabeledTree.exists_rep`, `UnlabeledTree.size`, `UnlabeledTree.size_pos`,
  `hasFiniteSizeFibers_unlabeledTree_size`, `UnlabeledTree.IsHomeomorphicallyIrreducible`,
  `isHomeomorphicallyIrreducible_toUnlabeledTree`.
- `unlabeledEdgeRootedTreeSetoid`, `UnlabeledEdgeRootedTree`, `toUnlabeledEdgeRootedTree`,
  `toUnlabeledEdgeRootedTree_eq_iff`, `UnlabeledEdgeRootedTree.ind`,
  `UnlabeledEdgeRootedTree.size`, `UnlabeledEdgeRootedTree.size_ge_two`,
  `UnlabeledEdgeRootedTree.size_pos`, `hasFiniteSizeFibers_unlabeledEdgeRootedTree_size`,
  `unlabeledVertexEdgeRootedTreeSetoid`, `UnlabeledVertexEdgeRootedTree`,
  `toUnlabeledVertexEdgeRootedTree`, `toUnlabeledVertexEdgeRootedTree_eq_iff`,
  `UnlabeledVertexEdgeRootedTree.ind`, `UnlabeledVertexEdgeRootedTree.size`,
  `UnlabeledVertexEdgeRootedTree.size_ge_two`, `UnlabeledVertexEdgeRootedTree.size_pos`,
  `hasFiniteSizeFibers_unlabeledVertexEdgeRootedTree_size`, `UnlabeledRootedTree.toUnlabeledTree`,
  `UnlabeledEdgeRootedTree.toUnlabeledTree`, `UnlabeledVertexEdgeRootedTree.toUnlabeledTree`,
  `UnlabeledVertexEdgeRootedTree.toUnlabeledEdgeRootedTree`.
- `unlabeledDissymmetryEquiv`, `toUnlabeledTree_unlabeledDissymmetryEquiv`,
  `size_unlabeledDissymmetryEquiv`, `unlabeledDissymmetrySubtypeEquiv`,
  `size_unlabeledDissymmetrySubtypeEquiv`,
  `sizeGeneratingSeries_unlabeledTree_add_vertexEdgeRooted`,
  `sizeGeneratingSeries_unlabeledTree_eq_sub`, `IsIsoClosedTreeClass`, `UnlabeledTree.InTreeClass`,
  `inTreeClass_toUnlabeledTree`, `isIsoClosedTreeClass_true`,
  `isIsoClosedTreeClass_isHomeomorphicallyIrreducible`,
  `inTreeClass_isHomeomorphicallyIrreducible_iff`, `sizeGeneratingSeries_inTreeClass_eq_sub`.
- `mapVertexEdgeRooting_otherVertex`, `unlabeledVertexEdgeRootedTreeEquivProd`,
  `size_unlabeledVertexEdgeRootedTreeEquivProd`,
  `isHomeomorphicallyIrreducible_unlabeledVertexEdgeRootedTreeEquivProd_iff`,
  `unlabeledEdgeRootedTreeEquivSym2`, `unlabeledEdgeRootedTreeEquivMultisetTwo`,
  `size_unlabeledEdgeRootedTreeEquivMultisetTwo`,
  `isHomeomorphicallyIrreducible_unlabeledEdgeRootedTreeEquivMultisetTwo_iff`,
  `unlabeledHIVertexEdgeRootedTreeEquivProd`, `size_unlabeledHIVertexEdgeRootedTreeEquivProd`,
  `unlabeledHIEdgeRootedTreeEquivMultisetTwo`, `size_unlabeledHIEdgeRootedTreeEquivMultisetTwo`,
  `UnlabeledRootedTree.isHomeomorphicallyIrreducible_toUnlabeledTree_iff`,
  `unlabeledHIRootedTreeEquivMultiset`, `size_unlabeledHIRootedTreeEquivMultiset`.

## Source correspondence
Corresponds to `hunting-5-2-23-for_arXiv.tex` (`arXiv:2305.03157v1`):
- Section 2 (`\label{s-basics}`, lines 204–231): `UnlabeledTree`, `toUnlabeledTree`,
  `UnlabeledTree.size`, `UnlabeledTree.IsHomeomorphicallyIrreducible`.
- Section 4.2 (`\label{s-unrooted}`, lines 428–504):
  `UnlabeledEdgeRootedTree`, `UnlabeledVertexEdgeRootedTree`, `unlabeledDissymmetryEquiv`,
  `unlabeledDissymmetrySubtypeEquiv`, `sizeGeneratingSeries_unlabeledTree_eq_sub`,
  `IsIsoClosedTreeClass`, `UnlabeledTree.InTreeClass`, `sizeGeneratingSeries_inTreeClass_eq_sub`.
- Section 4.2 (lines 523–531) and Section 5 (lines 583–599):
  `unlabeledVertexEdgeRootedTreeEquivProd`, `unlabeledEdgeRootedTreeEquivMultisetTwo`,
  `unlabeledHIVertexEdgeRootedTreeEquivProd`, `unlabeledHIEdgeRootedTreeEquivMultisetTwo`,
  `UnlabeledRootedTree.isHomeomorphicallyIrreducible_toUnlabeledTree_iff`,
  `unlabeledHIRootedTreeEquivMultiset`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03157

open SimpleGraph

/-! ### 1. Unlabeled Unrooted, Edge-Rooted, and Vertex-Edge-Rooted Finite Trees -/

section UnlabeledCarriers
variable {V V₁ V₂ : Type*}

/-- Setoid on finite `Fin n`-labeled trees identifying pairs related by a graph isomorphism. -/
def unlabeledTreeSetoid : Setoid (Σ n : ℕ, {T : SimpleGraph (Fin n) // T.IsTree}) :=
  ⟨fun x y ↦ Nonempty (x.2.1 ≃g y.2.1),
    ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩
@[simp, grind =] theorem unlabeledTreeSetoid_rel_iff
    {x y : Σ n : ℕ, {T : SimpleGraph (Fin n) // T.IsTree}} :
    unlabeledTreeSetoid x y ↔ Nonempty (x.2.1 ≃g y.2.1) := Iff.rfl
/-- The type of **unlabeled finite unrooted trees** (isomorphism classes of finite trees). -/
abbrev UnlabeledTree : Type := Quotient unlabeledTreeSetoid
/-- Map any finite tree `T` to its unlabeled isomorphism class in `UnlabeledTree`. -/
noncomputable def toUnlabeledTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    UnlabeledTree := Quotient.mk unlabeledTreeSetoid ⟨Nat.card V,
  ⟨T.comap (Finite.equivFin V).symm, (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩
private theorem quotient_mk_eq_toUnlabeledTree
    (x : Σ n : ℕ, {T : SimpleGraph (Fin n) // T.IsTree}) :
    Quotient.mk unlabeledTreeSetoid x = toUnlabeledTree x.2.2 :=
  Quotient.sound ⟨(Iso.comap (Finite.equivFin (Fin x.1)).symm x.2.1).symm⟩
/-- Two finite trees determine the same `UnlabeledTree` iff they are isomorphic. -/
theorem toUnlabeledTree_eq_iff [Finite V₁] [Finite V₂] {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree} :
    toUnlabeledTree hT₁ = toUnlabeledTree hT₂ ↔ Nonempty (T₁ ≃g T₂) := by
  rw [toUnlabeledTree, toUnlabeledTree, Quotient.eq, unlabeledTreeSetoid_rel_iff]
  let i₁ := Iso.comap (Finite.equivFin V₁).symm T₁
  let i₂ := Iso.comap (Finite.equivFin V₂).symm T₂
  exact ⟨fun ⟨e⟩ ↦ ⟨i₁.symm.trans (e.trans i₂)⟩, fun ⟨e⟩ ↦ ⟨i₁.trans (e.trans i₂.symm)⟩⟩
/-- Induction principle for `UnlabeledTree` via `Fin n` representatives. -/
@[elab_as_elim] theorem UnlabeledTree.ind {motive : UnlabeledTree → Prop}
    (mk : ∀ {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree), motive (toUnlabeledTree hT))
    (t : UnlabeledTree) : motive t :=
  Quotient.inductionOn t fun x ↦ quotient_mk_eq_toUnlabeledTree x ▸ mk x.2.1 x.2.2
/-- Every unlabeled tree is represented by some finite tree on `Fin n`. -/
theorem UnlabeledTree.exists_rep (t : UnlabeledTree) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree), toUnlabeledTree hT = t :=
  UnlabeledTree.ind (fun T hT ↦ ⟨_, T, hT, rfl⟩) t
/-- The **size** (number of vertices) of an unlabeled finite tree. -/
def UnlabeledTree.size : UnlabeledTree → ℕ := Quotient.lift (fun x ↦ x.1) fun _ _ ⟨e⟩ ↦ by
  simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv
theorem UnlabeledTree.size_def (t : UnlabeledTree) : t.size = Quotient.lift
    (s := unlabeledTreeSetoid) (fun x ↦ x.1)
    (fun _ _ ⟨e⟩ ↦ by simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv) t := rfl
@[simp, grind =] theorem size_toUnlabeledTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    (toUnlabeledTree hT).size = Nat.card V := rfl
/-- Every unlabeled finite tree has at least one vertex. -/
theorem UnlabeledTree.size_pos (t : UnlabeledTree) : 0 < t.size := by
  induction t using UnlabeledTree.ind with | mk _ hT =>
    have : Nonempty _ := hT.connected.nonempty; rw [size_toUnlabeledTree]; exact Nat.card_pos
/-- For every $n \in \mathbb{N}$, there are only finitely many unlabeled trees of size $n$. -/
theorem hasFiniteSizeFibers_unlabeledTree_size :
    HasFiniteSizeFibers UnlabeledTree.size := fun n ↦ by
  refine (Set.finite_range fun p : {T : SimpleGraph (Fin n) // T.IsTree} ↦
    Quotient.mk unlabeledTreeSetoid ⟨n, p⟩).subset fun t ht ↦ ?_
  obtain ⟨⟨m, p⟩, rfl⟩ := Quotient.exists_rep t; obtain rfl : m = n := ht; exact ⟨p, rfl⟩
/-- Descended homeomorphic irreducibility predicate on `UnlabeledTree`. -/
def UnlabeledTree.IsHomeomorphicallyIrreducible : UnlabeledTree → Prop :=
  Quotient.lift (fun x ↦ Papers.arxiv_2305_03157.IsHomeomorphicallyIrreducible x.2.1)
    fun _ _ ⟨e⟩ ↦ propext (iso_isHomeomorphicallyIrreducible_iff e)
theorem UnlabeledTree.isHomeomorphicallyIrreducible_def (t : UnlabeledTree) :
    t.IsHomeomorphicallyIrreducible = Quotient.lift (s := unlabeledTreeSetoid)
      (fun x ↦ Papers.arxiv_2305_03157.IsHomeomorphicallyIrreducible x.2.1)
      (fun _ _ ⟨e⟩ ↦ propext (iso_isHomeomorphicallyIrreducible_iff e)) t := rfl
@[simp, grind =] theorem isHomeomorphicallyIrreducible_toUnlabeledTree [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (toUnlabeledTree hT).IsHomeomorphicallyIrreducible ↔ IsHomeomorphicallyIrreducible T :=
  iso_isHomeomorphicallyIrreducible_iff (Iso.comap (Finite.equivFin V).symm T)

private theorem mapEdgeSet_trans {V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (α : G₁ ≃g G₂) (β : G₂ ≃g G₃) (e : G₁.edgeSet) :
    Iso.mapEdgeSet (α.trans β) e = β.mapEdgeSet (α.mapEdgeSet e) :=
  Subtype.ext (Sym2.map_map (g := β) (f := α) e.1).symm
private theorem mapEdgeSet_apply_symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (α : G₁ ≃g G₂) (e : G₂.edgeSet) : α.mapEdgeSet (α.symm.mapEdgeSet e) = e :=
  α.mapEdgeSet.right_inv e
private theorem mapVertexEdgeRooting_apply_symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (α : G₁ ≃g G₂) (ve : VertexEdgeRooting G₂) :
    mapVertexEdgeRooting α (mapVertexEdgeRooting α.symm ve) = ve :=
  (mapVertexEdgeRooting α).right_inv ve

/-- Setoid on finite `Fin n`-labeled edge-rooted trees up to root-edge-preserving isomorphism. -/
def unlabeledEdgeRootedTreeSetoid :
    Setoid (Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × T.edgeSet // p.1.IsTree}) :=
  ⟨fun x y ↦ ∃ α : x.2.1.1 ≃g y.2.1.1, α.mapEdgeSet x.2.1.2 = y.2.1.2,
    ⟨fun x ↦ ⟨Iso.refl, Subtype.ext (congrFun Sym2.map_id' x.2.1.2.1)⟩,
      fun ⟨α, hα⟩ ↦ ⟨α.symm, hα ▸ α.mapEdgeSet.left_inv _⟩,
      fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α.trans β, by rw [mapEdgeSet_trans, hα, hβ]⟩⟩⟩
@[simp, grind =] theorem unlabeledEdgeRootedTreeSetoid_rel_iff
    {x y : Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × T.edgeSet // p.1.IsTree}} :
    unlabeledEdgeRootedTreeSetoid x y ↔ ∃ α : x.2.1.1 ≃g y.2.1.1, α.mapEdgeSet x.2.1.2 = y.2.1.2 :=
  Iff.rfl
/-- The type of **unlabeled finite edge-rooted trees**. -/
abbrev UnlabeledEdgeRootedTree : Type := Quotient unlabeledEdgeRootedTreeSetoid
/-- Map any finite edge-rooted tree `(T, e)` to its class in `UnlabeledEdgeRootedTree`. -/
noncomputable def toUnlabeledEdgeRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (e : T.edgeSet) : UnlabeledEdgeRootedTree :=
  Quotient.mk unlabeledEdgeRootedTreeSetoid ⟨Nat.card V, ⟨⟨T.comap (Finite.equivFin V).symm,
    (Iso.comap (Finite.equivFin V).symm T).symm.mapEdgeSet e⟩,
    (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩
private theorem quotient_mk_eq_toUnlabeledEdgeRootedTree
    (x : Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × T.edgeSet // p.1.IsTree}) :
    Quotient.mk unlabeledEdgeRootedTreeSetoid x = toUnlabeledEdgeRootedTree x.2.2 x.2.1.2 :=
  Quotient.sound ⟨(Iso.comap (Finite.equivFin (Fin x.1)).symm x.2.1.1).symm, rfl⟩
/-- Two finite edge-rooted trees determine the same `UnlabeledEdgeRootedTree` iff some graph
isomorphism maps the first root edge to the second. -/
theorem toUnlabeledEdgeRootedTree_eq_iff [Finite V₁] [Finite V₂] {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree} {e₁ : T₁.edgeSet} {e₂ : T₂.edgeSet} :
    toUnlabeledEdgeRootedTree hT₁ e₁ = toUnlabeledEdgeRootedTree hT₂ e₂ ↔
      ∃ α : T₁ ≃g T₂, α.mapEdgeSet e₁ = e₂ := by
  rw [toUnlabeledEdgeRootedTree, toUnlabeledEdgeRootedTree, Quotient.eq,
    unlabeledEdgeRootedTreeSetoid_rel_iff]
  let i₁ := Iso.comap (Finite.equivFin V₁).symm T₁
  let i₂ := Iso.comap (Finite.equivFin V₂).symm T₂
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨i₁.symm.trans (α.trans i₂), ?_⟩,
    fun ⟨α, hα⟩ ↦ ⟨i₁.trans (α.trans i₂.symm), ?_⟩⟩
  · dsimp only at hα ⊢; rw [mapEdgeSet_trans, mapEdgeSet_trans, hα, mapEdgeSet_apply_symm]
  · dsimp only; rw [mapEdgeSet_trans, mapEdgeSet_trans, mapEdgeSet_apply_symm, hα]
/-- Induction principle for `UnlabeledEdgeRootedTree`. -/
@[elab_as_elim] theorem UnlabeledEdgeRootedTree.ind {motive : UnlabeledEdgeRootedTree → Prop}
    (mk : ∀ {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (e : T.edgeSet),
      motive (toUnlabeledEdgeRootedTree hT e)) (t : UnlabeledEdgeRootedTree) : motive t :=
  Quotient.inductionOn t fun x ↦
    quotient_mk_eq_toUnlabeledEdgeRootedTree x ▸ mk x.2.1.1 x.2.2 x.2.1.2
/-- The **size** (number of vertices) of an unlabeled edge-rooted tree. -/
def UnlabeledEdgeRootedTree.size : UnlabeledEdgeRootedTree → ℕ :=
  Quotient.lift (fun x ↦ x.1) fun _ _ ⟨α, _⟩ ↦ by
    simpa only [Nat.card_fin] using Nat.card_congr α.toEquiv
theorem UnlabeledEdgeRootedTree.size_def (t : UnlabeledEdgeRootedTree) : t.size = Quotient.lift
    (s := unlabeledEdgeRootedTreeSetoid) (fun x ↦ x.1)
    (fun _ _ ⟨α, _⟩ ↦ by simpa only [Nat.card_fin] using Nat.card_congr α.toEquiv) t := rfl
@[simp, grind =] theorem size_toUnlabeledEdgeRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (e : T.edgeSet) : (toUnlabeledEdgeRootedTree hT e).size = Nat.card V := rfl
/-- Every unlabeled edge-rooted tree has at least two vertices. -/
theorem UnlabeledEdgeRootedTree.size_ge_two (t : UnlabeledEdgeRootedTree) : 2 ≤ t.size := by
  induction t using UnlabeledEdgeRootedTree.ind with | mk _ _ e =>
    rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
      have hadj : _ := hz; have : Nontrivial _ := ⟨⟨u, v, hadj.ne⟩⟩
      rw [size_toUnlabeledEdgeRootedTree, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
/-- Every unlabeled edge-rooted tree has positive vertex size. -/
theorem UnlabeledEdgeRootedTree.size_pos (t : UnlabeledEdgeRootedTree) : 0 < t.size :=
  lt_of_lt_of_le Nat.zero_lt_two t.size_ge_two
/-- For each $n \in \mathbb{N}$, there are finitely many unlabeled edge-rooted trees of size $n$. -/
theorem hasFiniteSizeFibers_unlabeledEdgeRootedTree_size :
    HasFiniteSizeFibers UnlabeledEdgeRootedTree.size := fun n ↦ by
  refine (Set.finite_range fun p : {p : (T : SimpleGraph (Fin n)) × T.edgeSet // p.1.IsTree} ↦
    Quotient.mk unlabeledEdgeRootedTreeSetoid ⟨n, p⟩).subset fun t ht ↦ ?_
  obtain ⟨⟨m, p⟩, rfl⟩ := Quotient.exists_rep t; obtain rfl : m = n := ht; exact ⟨p, rfl⟩

/-- Setoid on finite `Fin n`-labeled vertex-edge-rooted trees up to rooting-preserving isomorphism.
-/
def unlabeledVertexEdgeRootedTreeSetoid :
    Setoid (Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × VertexEdgeRooting T // p.1.IsTree}) :=
  ⟨fun x y ↦ ∃ α : x.2.1.1 ≃g y.2.1.1, mapVertexEdgeRooting α x.2.1.2 = y.2.1.2,
    ⟨fun _ ↦ ⟨Iso.refl, by rw [mapVertexEdgeRooting_refl]; rfl⟩,
      fun ⟨α, hα⟩ ↦ ⟨α.symm, hα ▸ (mapVertexEdgeRooting α).left_inv _⟩,
      fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦
        ⟨α.trans β, by rw [mapVertexEdgeRooting_trans, Equiv.trans_apply, hα, hβ]⟩⟩⟩
@[simp, grind =] theorem unlabeledVertexEdgeRootedTreeSetoid_rel_iff
    {x y : Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × VertexEdgeRooting T // p.1.IsTree}} :
    unlabeledVertexEdgeRootedTreeSetoid x y ↔
      ∃ α : x.2.1.1 ≃g y.2.1.1, mapVertexEdgeRooting α x.2.1.2 = y.2.1.2 := Iff.rfl
/-- The type of **unlabeled finite vertex-edge-rooted trees**. -/
abbrev UnlabeledVertexEdgeRootedTree : Type := Quotient unlabeledVertexEdgeRootedTreeSetoid
/-- Map any finite vertex-edge-rooted tree `(T, ve)` to `UnlabeledVertexEdgeRootedTree`. -/
noncomputable def toUnlabeledVertexEdgeRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (ve : VertexEdgeRooting T) : UnlabeledVertexEdgeRootedTree :=
  Quotient.mk unlabeledVertexEdgeRootedTreeSetoid ⟨Nat.card V, ⟨⟨T.comap (Finite.equivFin V).symm,
    mapVertexEdgeRooting (Iso.comap (Finite.equivFin V).symm T).symm ve⟩,
    (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩
private theorem quotient_mk_eq_toUnlabeledVertexEdgeRootedTree
    (x : Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × VertexEdgeRooting T // p.1.IsTree}) :
    Quotient.mk unlabeledVertexEdgeRootedTreeSetoid x =
      toUnlabeledVertexEdgeRootedTree x.2.2 x.2.1.2 :=
  Quotient.sound ⟨(Iso.comap (Finite.equivFin (Fin x.1)).symm x.2.1.1).symm, rfl⟩
/-- Two finite vertex-edge-rooted trees determine the same `UnlabeledVertexEdgeRootedTree` iff some
graph isomorphism maps the first vertex-edge rooting to the second. -/
theorem toUnlabeledVertexEdgeRootedTree_eq_iff [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree}
    {ve₁ : VertexEdgeRooting T₁} {ve₂ : VertexEdgeRooting T₂} :
    toUnlabeledVertexEdgeRootedTree hT₁ ve₁ = toUnlabeledVertexEdgeRootedTree hT₂ ve₂ ↔
      ∃ α : T₁ ≃g T₂, mapVertexEdgeRooting α ve₁ = ve₂ := by
  rw [toUnlabeledVertexEdgeRootedTree, toUnlabeledVertexEdgeRootedTree, Quotient.eq,
    unlabeledVertexEdgeRootedTreeSetoid_rel_iff]
  let i₁ := Iso.comap (Finite.equivFin V₁).symm T₁
  let i₂ := Iso.comap (Finite.equivFin V₂).symm T₂
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨i₁.symm.trans (α.trans i₂), ?_⟩,
    fun ⟨α, hα⟩ ↦ ⟨i₁.trans (α.trans i₂.symm), ?_⟩⟩
  · dsimp only at hα ⊢; rw [mapVertexEdgeRooting_trans, mapVertexEdgeRooting_trans,
      Equiv.trans_apply, Equiv.trans_apply, hα, mapVertexEdgeRooting_apply_symm]
  · dsimp only; rw [mapVertexEdgeRooting_trans, mapVertexEdgeRooting_trans,
      Equiv.trans_apply, Equiv.trans_apply, mapVertexEdgeRooting_apply_symm, hα]
/-- Induction principle for `UnlabeledVertexEdgeRootedTree`. -/
@[elab_as_elim] theorem UnlabeledVertexEdgeRootedTree.ind
    {motive : UnlabeledVertexEdgeRootedTree → Prop}
    (mk : ∀ {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (ve : VertexEdgeRooting T),
      motive (toUnlabeledVertexEdgeRootedTree hT ve)) (t : UnlabeledVertexEdgeRootedTree) :
    motive t := Quotient.inductionOn t fun x ↦
  quotient_mk_eq_toUnlabeledVertexEdgeRootedTree x ▸ mk x.2.1.1 x.2.2 x.2.1.2
/-- The **size** (number of vertices) of an unlabeled vertex-edge-rooted tree. -/
def UnlabeledVertexEdgeRootedTree.size : UnlabeledVertexEdgeRootedTree → ℕ :=
  Quotient.lift (fun x ↦ x.1) fun _ _ ⟨α, _⟩ ↦ by
    simpa only [Nat.card_fin] using Nat.card_congr α.toEquiv
theorem UnlabeledVertexEdgeRootedTree.size_def (t : UnlabeledVertexEdgeRootedTree) :
    t.size = Quotient.lift (s := unlabeledVertexEdgeRootedTreeSetoid) (fun x ↦ x.1)
      (fun _ _ ⟨α, _⟩ ↦ by simpa only [Nat.card_fin] using Nat.card_congr α.toEquiv) t := rfl
@[simp, grind =] theorem size_toUnlabeledVertexEdgeRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    (toUnlabeledVertexEdgeRootedTree hT ve).size = Nat.card V := rfl
/-- Every unlabeled vertex-edge-rooted tree has at least two vertices. -/
theorem UnlabeledVertexEdgeRootedTree.size_ge_two (t : UnlabeledVertexEdgeRootedTree) :
    2 ≤ t.size := by
  induction t using UnlabeledVertexEdgeRootedTree.ind with | mk _ _ ve =>
    have : Nontrivial _ := ⟨⟨ve.vertex, ve.otherVertex, ve.adj_otherVertex.ne⟩⟩
    rw [size_toUnlabeledVertexEdgeRootedTree, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
/-- Every unlabeled vertex-edge-rooted tree has positive vertex size. -/
theorem UnlabeledVertexEdgeRootedTree.size_pos (t : UnlabeledVertexEdgeRootedTree) : 0 < t.size :=
  lt_of_lt_of_le Nat.zero_lt_two t.size_ge_two
/-- For every $n \in \mathbb{N}$, there are finitely many unlabeled vertex-edge-rooted trees of
size $n$. -/
theorem hasFiniteSizeFibers_unlabeledVertexEdgeRootedTree_size :
    HasFiniteSizeFibers UnlabeledVertexEdgeRootedTree.size := fun n ↦ by
  refine (Set.finite_range
    fun p : {p : (T : SimpleGraph (Fin n)) × VertexEdgeRooting T // p.1.IsTree} ↦
      Quotient.mk unlabeledVertexEdgeRootedTreeSetoid ⟨n, p⟩).subset fun t ht ↦ ?_
  obtain ⟨⟨m, p⟩, rfl⟩ := Quotient.exists_rep t; obtain rfl : m = n := ht; exact ⟨p, rfl⟩

/-- Forgetful map sending an unlabeled vertex-rooted tree to its underlying `UnlabeledTree`. -/
def UnlabeledRootedTree.toUnlabeledTree : UnlabeledRootedTree → UnlabeledTree :=
  Quotient.lift (fun x ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨e.toIso⟩
theorem UnlabeledRootedTree.toUnlabeledTree_def (t : UnlabeledRootedTree) :
    t.toUnlabeledTree = Quotient.lift (s := unlabeledRootedTreeSetoid)
      (fun x ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
      (fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨e.toIso⟩) t := rfl
@[simp, grind =] theorem toUnlabeledTree_toUnlabeledRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (toUnlabeledRootedTree hT o).toUnlabeledTree = toUnlabeledTree hT := rfl
@[simp, grind =] theorem size_toUnlabeledTree_rooted (t : UnlabeledRootedTree) :
    t.toUnlabeledTree.size = t.size := by refine Quotient.inductionOn t fun _ ↦ rfl
/-- Forgetful map sending an unlabeled edge-rooted tree to its underlying `UnlabeledTree`. -/
def UnlabeledEdgeRootedTree.toUnlabeledTree : UnlabeledEdgeRootedTree → UnlabeledTree :=
  Quotient.lift (fun x ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
    fun _ _ ⟨α, _⟩ ↦ Quotient.sound ⟨α⟩
theorem UnlabeledEdgeRootedTree.toUnlabeledTree_def (t : UnlabeledEdgeRootedTree) :
    t.toUnlabeledTree = Quotient.lift (s := unlabeledEdgeRootedTreeSetoid)
      (fun x ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
      (fun _ _ ⟨α, _⟩ ↦ Quotient.sound ⟨α⟩) t := rfl
@[simp, grind =] theorem toUnlabeledTree_toUnlabeledEdgeRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (e : T.edgeSet) :
    (toUnlabeledEdgeRootedTree hT e).toUnlabeledTree = toUnlabeledTree hT := rfl
@[simp, grind =] theorem size_toUnlabeledTree_edgeRooted (t : UnlabeledEdgeRootedTree) :
    t.toUnlabeledTree.size = t.size := by refine Quotient.inductionOn t fun _ ↦ rfl
/-- Forgetful map sending an unlabeled vertex-edge-rooted tree to its underlying `UnlabeledTree`. -/
def UnlabeledVertexEdgeRootedTree.toUnlabeledTree : UnlabeledVertexEdgeRootedTree → UnlabeledTree :=
  Quotient.lift (fun x ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
    fun _ _ ⟨α, _⟩ ↦ Quotient.sound ⟨α⟩
theorem UnlabeledVertexEdgeRootedTree.toUnlabeledTree_def (t : UnlabeledVertexEdgeRootedTree) :
    t.toUnlabeledTree = Quotient.lift (s := unlabeledVertexEdgeRootedTreeSetoid)
      (fun x ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
      (fun _ _ ⟨α, _⟩ ↦ Quotient.sound ⟨α⟩) t := rfl
@[simp, grind =] theorem toUnlabeledTree_toUnlabeledVertexEdgeRootedTree [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    (toUnlabeledVertexEdgeRootedTree hT ve).toUnlabeledTree = toUnlabeledTree hT := rfl
@[simp, grind =] theorem size_toUnlabeledTree_vertexEdgeRooted (t : UnlabeledVertexEdgeRootedTree) :
    t.toUnlabeledTree.size = t.size := by refine Quotient.inductionOn t fun _ ↦ rfl
/-- Forgetful map sending an unlabeled vertex-edge-rooted tree to `UnlabeledEdgeRootedTree`. -/
def UnlabeledVertexEdgeRootedTree.toUnlabeledEdgeRootedTree :
    UnlabeledVertexEdgeRootedTree → UnlabeledEdgeRootedTree :=
  Quotient.lift (fun x ↦ Quotient.mk unlabeledEdgeRootedTreeSetoid
    ⟨x.1, ⟨⟨x.2.1.1, x.2.1.2.edge⟩, x.2.2⟩⟩) fun _ _ ⟨α, hα⟩ ↦
      Quotient.sound ⟨α, by rw [← hα]; rfl⟩
theorem UnlabeledVertexEdgeRootedTree.toUnlabeledEdgeRootedTree_def
    (t : UnlabeledVertexEdgeRootedTree) :
    t.toUnlabeledEdgeRootedTree = Quotient.lift (s := unlabeledVertexEdgeRootedTreeSetoid)
      (fun x ↦ Quotient.mk unlabeledEdgeRootedTreeSetoid ⟨x.1, ⟨⟨x.2.1.1, x.2.1.2.edge⟩, x.2.2⟩⟩)
      (fun _ _ ⟨α, hα⟩ ↦ Quotient.sound ⟨α, by rw [← hα]; rfl⟩) t := rfl
@[simp, grind =] theorem toUnlabeledEdgeRootedTree_toUnlabeledVertexEdgeRootedTree [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    (toUnlabeledVertexEdgeRootedTree hT ve).toUnlabeledEdgeRootedTree =
      toUnlabeledEdgeRootedTree hT ve.edge := rfl
end UnlabeledCarriers

/-! ### 2. Global Unlabeled Dissymmetry Bijection and Generating-Series Dissymmetry Identity -/

section UnlabeledDissymmetry
variable {V : Type*}

private theorem quotient_mk_unlabeledRootedTree_eq
    (x : Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}) :
    Quotient.mk unlabeledRootedTreeSetoid x = toUnlabeledRootedTree x.2.2 x.2.1.2 :=
  Quotient.sound ⟨⟨(Iso.comap (Finite.equivFin (Fin x.1)).symm x.2.1.1).symm, rfl⟩⟩
private theorem exists_rep_treeRootedIso [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (o : V) :
    ∃ x : Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree},
      Quotient.mk unlabeledRootedTreeSetoid x = toUnlabeledRootedTree hT o ∧
        Nonempty (TreeRootedIso x.2.2 x.2.1.2 hT o) :=
  let ⟨x, hx⟩ := Quotient.exists_rep (toUnlabeledRootedTree hT o)
  ⟨x, hx, toUnlabeledRootedTree_eq_iff.mp
    ((quotient_mk_unlabeledRootedTree_eq x).symm.trans hx)⟩
private theorem exists_rep_edgeRootedIso [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (e : T.edgeSet) : ∃ x : Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × T.edgeSet // p.1.IsTree},
      Quotient.mk unlabeledEdgeRootedTreeSetoid x = toUnlabeledEdgeRootedTree hT e ∧
        ∃ α : x.2.1.1 ≃g T, α.mapEdgeSet x.2.1.2 = e :=
  let ⟨x, hx⟩ := Quotient.exists_rep (toUnlabeledEdgeRootedTree hT e)
  ⟨x, hx, toUnlabeledEdgeRootedTree_eq_iff.mp
    ((quotient_mk_eq_toUnlabeledEdgeRootedTree x).symm.trans hx)⟩
private theorem exists_rep_vertexEdgeRootedIso [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (ve : VertexEdgeRooting T) :
    ∃ x : Σ n : ℕ, {p : (T : SimpleGraph (Fin n)) × VertexEdgeRooting T // p.1.IsTree},
      Quotient.mk unlabeledVertexEdgeRootedTreeSetoid x = toUnlabeledVertexEdgeRootedTree hT ve ∧
        ∃ α : x.2.1.1 ≃g T, mapVertexEdgeRooting α x.2.1.2 = ve :=
  let ⟨x, hx⟩ := Quotient.exists_rep (toUnlabeledVertexEdgeRootedTree hT ve)
  ⟨x, hx, toUnlabeledVertexEdgeRootedTree_eq_iff.mp
    ((quotient_mk_eq_toUnlabeledVertexEdgeRootedTree x).symm.trans hx)⟩
private theorem dissymmetry_eval_aux [Finite V] {n : ℕ} {T₀ : SimpleGraph (Fin n)}
    {T : SimpleGraph V} (hT₀ : T₀.IsTree) (hT : T.IsTree) (α : T₀ ≃g T) (w : Fin n ⊕ T₀.edgeSet) :
    Sum.map (fun _ ↦ Quotient.mk unlabeledTreeSetoid ⟨n, ⟨T₀, hT₀⟩⟩)
        (fun ve ↦ Quotient.mk unlabeledVertexEdgeRootedTreeSetoid ⟨n, ⟨⟨T₀, ve⟩, hT₀⟩⟩)
        (dissymmetryEquiv hT₀ w) =
      Sum.map (fun _ ↦ toUnlabeledTree hT) (toUnlabeledVertexEdgeRootedTree hT)
        (dissymmetryEquiv hT (Sum.map α α.mapEdgeSet w)) := by
  rw [← dissymmetryEquiv_naturality hT₀ hT α w]; rcases dissymmetryEquiv hT₀ w with ⟨⟩ | _
  · simp only [Sum.map_inl, Sum.inl.injEq, quotient_mk_eq_toUnlabeledTree]
    exact toUnlabeledTree_eq_iff.mpr ⟨α⟩
  · simp only [Sum.map_inr, Sum.inr.injEq, quotient_mk_eq_toUnlabeledVertexEdgeRootedTree]
    exact toUnlabeledVertexEdgeRootedTree_eq_iff.mpr ⟨α, rfl⟩
private theorem dissymmetry_symm_eval_aux [Finite V] {n : ℕ} {T₀ : SimpleGraph (Fin n)}
    {T : SimpleGraph V} (hT₀ : T₀.IsTree) (hT : T.IsTree) (α : T₀ ≃g T)
    (y : Unit ⊕ VertexEdgeRooting T₀) :
    Sum.map (fun v ↦ Quotient.mk unlabeledRootedTreeSetoid ⟨n, ⟨(T₀, v), hT₀⟩⟩)
        (fun e ↦ Quotient.mk unlabeledEdgeRootedTreeSetoid ⟨n, ⟨⟨T₀, e⟩, hT₀⟩⟩)
        ((dissymmetryEquiv hT₀).symm y) =
      Sum.map (toUnlabeledRootedTree hT) (toUnlabeledEdgeRootedTree hT)
        ((dissymmetryEquiv hT).symm (Sum.map id (mapVertexEdgeRooting α) y)) := by
  rw [← dissymmetryEquiv_symm_naturality hT₀ hT α y]
  rcases (dissymmetryEquiv hT₀).symm y with _ | _
  · simp only [Sum.map_inl, Sum.inl.injEq, quotient_mk_unlabeledRootedTree_eq]
    exact toUnlabeledRootedTree_eq_iff.mpr ⟨⟨α, rfl⟩⟩
  · simp only [Sum.map_inr, Sum.inr.injEq, quotient_mk_eq_toUnlabeledEdgeRootedTree]
    exact toUnlabeledEdgeRootedTree_eq_iff.mpr ⟨α, rfl⟩

/-- **Global unlabeled dissymmetry bijection**: canonical equivalence between unlabeled
vertex-rooted plus unlabeled edge-rooted finite trees and unlabeled unrooted plus unlabeled
vertex-edge-rooted finite trees, descended directly from Leroux's `dissymmetryEquiv`. -/
noncomputable def unlabeledDissymmetryEquiv :
    UnlabeledRootedTree ⊕ UnlabeledEdgeRootedTree ≃
      UnlabeledTree ⊕ UnlabeledVertexEdgeRootedTree where
  toFun
    | Sum.inl qr => Quotient.lift (s := unlabeledRootedTreeSetoid)
        (fun x ↦ Sum.map (fun _ ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
          (fun ve ↦ Quotient.mk unlabeledVertexEdgeRootedTreeSetoid ⟨x.1, ⟨⟨x.2.1.1, ve⟩, x.2.2⟩⟩)
          (dissymmetryEquiv x.2.2 (Sum.inl x.2.1.2)))
        (fun x y ⟨e⟩ ↦ by
          have h1 := dissymmetry_eval_aux x.2.2 y.2.2 e.toIso (Sum.inl x.2.1.2)
          have h2 := dissymmetry_eval_aux y.2.2 y.2.2 Iso.refl (Sum.inl y.2.1.2)
          rw [Sum.map_inl, TreeRootedIso.coe_toIso, e.map_root] at h1; exact h1.trans h2.symm) qr
    | Sum.inr qe => Quotient.lift (s := unlabeledEdgeRootedTreeSetoid)
        (fun x ↦ Sum.map (fun _ ↦ Quotient.mk unlabeledTreeSetoid ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩)
          (fun ve ↦ Quotient.mk unlabeledVertexEdgeRootedTreeSetoid ⟨x.1, ⟨⟨x.2.1.1, ve⟩, x.2.2⟩⟩)
          (dissymmetryEquiv x.2.2 (Sum.inr x.2.1.2)))
        (fun x y ⟨α, hα⟩ ↦ by
          have h1 := dissymmetry_eval_aux x.2.2 y.2.2 α (Sum.inr x.2.1.2)
          have h2 := dissymmetry_eval_aux y.2.2 y.2.2 Iso.refl (Sum.inr y.2.1.2)
          have hid : (Iso.refl : y.2.1.1 ≃g y.2.1.1).mapEdgeSet y.2.1.2 = y.2.1.2 :=
            Subtype.ext (congrFun Sym2.map_id' y.2.1.2.1)
          rw [Sum.map_inr, hα] at h1; rw [Sum.map_inr, hid] at h2; exact h1.trans h2.symm) qe
  invFun
    | Sum.inl qt => Quotient.lift (s := unlabeledTreeSetoid)
        (fun x ↦ Sum.map (fun v ↦ Quotient.mk unlabeledRootedTreeSetoid ⟨x.1, ⟨(x.2.1, v), x.2.2⟩⟩)
          (fun e ↦ Quotient.mk unlabeledEdgeRootedTreeSetoid ⟨x.1, ⟨⟨x.2.1, e⟩, x.2.2⟩⟩)
          ((dissymmetryEquiv x.2.2).symm (Sum.inl ())))
        (fun x y ⟨α⟩ ↦ by
          exact (dissymmetry_symm_eval_aux x.2.2 y.2.2 α (Sum.inl ())).trans
            (dissymmetry_symm_eval_aux y.2.2 y.2.2 Iso.refl (Sum.inl ())).symm) qt
    | Sum.inr qve => Quotient.lift (s := unlabeledVertexEdgeRootedTreeSetoid)
        (fun x ↦
          Sum.map (fun v ↦ Quotient.mk unlabeledRootedTreeSetoid ⟨x.1, ⟨(x.2.1.1, v), x.2.2⟩⟩)
            (fun e ↦ Quotient.mk unlabeledEdgeRootedTreeSetoid ⟨x.1, ⟨⟨x.2.1.1, e⟩, x.2.2⟩⟩)
            ((dissymmetryEquiv x.2.2).symm (Sum.inr x.2.1.2)))
        (fun x y ⟨α, hα⟩ ↦ by
          have h1 := dissymmetry_symm_eval_aux x.2.2 y.2.2 α (Sum.inr x.2.1.2)
          have h2 := dissymmetry_symm_eval_aux y.2.2 y.2.2 Iso.refl (Sum.inr y.2.1.2)
          rw [Sum.map_inr, hα] at h1
          rw [Sum.map_inr, mapVertexEdgeRooting_refl, Equiv.refl_apply] at h2
          exact h1.trans h2.symm) qve
  left_inv := by
    rintro (qr | qe)
    · refine Quotient.inductionOn qr fun x ↦ ?_; dsimp only [Quotient.lift_mk]
      rcases hy : dissymmetryEquiv x.2.2 (Sum.inl x.2.1.2) with ⟨⟩ | _ <;>
        (dsimp only [Sum.map_inl, Sum.map_inr, Quotient.lift_mk]; rw [← hy, Equiv.symm_apply_apply];
         rfl)
    · refine Quotient.inductionOn qe fun x ↦ ?_; dsimp only [Quotient.lift_mk]
      rcases hy : dissymmetryEquiv x.2.2 (Sum.inr x.2.1.2) with ⟨⟩ | _ <;>
        (dsimp only [Sum.map_inl, Sum.map_inr, Quotient.lift_mk]; rw [← hy, Equiv.symm_apply_apply];
         rfl)
  right_inv := by
    rintro (qt | qve)
    · refine Quotient.inductionOn qt fun x ↦ ?_; dsimp only [Quotient.lift_mk]
      rcases hx : (dissymmetryEquiv x.2.2).symm (Sum.inl ()) with _ | _ <;>
        (dsimp only [Sum.map_inl, Sum.map_inr, Quotient.lift_mk]; rw [← hx, Equiv.apply_symm_apply];
         rfl)
    · refine Quotient.inductionOn qve fun x ↦ ?_; dsimp only [Quotient.lift_mk]
      rcases hx : (dissymmetryEquiv x.2.2).symm (Sum.inr x.2.1.2) with _ | _ <;>
        (dsimp only [Sum.map_inl, Sum.map_inr, Quotient.lift_mk]; rw [← hx, Equiv.apply_symm_apply];
         rfl)

@[simp] theorem unlabeledDissymmetryEquiv_inl_toUnlabeledRootedTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    unlabeledDissymmetryEquiv (Sum.inl (toUnlabeledRootedTree hT v)) =
      Sum.map (fun _ ↦ toUnlabeledTree hT) (toUnlabeledVertexEdgeRootedTree hT)
        (dissymmetryEquiv hT (Sum.inl v)) := by
  obtain ⟨x, hx, ⟨e⟩⟩ := exists_rep_treeRootedIso hT v; rw [← hx]
  have h := dissymmetry_eval_aux x.2.2 hT e.toIso (Sum.inl x.2.1.2)
  rw [Sum.map_inl, TreeRootedIso.coe_toIso, e.map_root] at h; exact h
@[simp] theorem unlabeledDissymmetryEquiv_inr_toUnlabeledEdgeRootedTree [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (e : T.edgeSet) :
    unlabeledDissymmetryEquiv (Sum.inr (toUnlabeledEdgeRootedTree hT e)) =
      Sum.map (fun _ ↦ toUnlabeledTree hT) (toUnlabeledVertexEdgeRootedTree hT)
        (dissymmetryEquiv hT (Sum.inr e)) := by
  obtain ⟨x, hx, α, hα⟩ := exists_rep_edgeRootedIso hT e; rw [← hx]
  have h := dissymmetry_eval_aux x.2.2 hT α (Sum.inr x.2.1.2); rw [Sum.map_inr, hα] at h; exact h
@[simp] theorem unlabeledDissymmetryEquiv_symm_inl_toUnlabeledTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : unlabeledDissymmetryEquiv.symm (Sum.inl (toUnlabeledTree hT)) =
      Sum.map (toUnlabeledRootedTree hT) (toUnlabeledEdgeRootedTree hT) (treeCenter hT) := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep (toUnlabeledTree hT)
  obtain ⟨α⟩ := toUnlabeledTree_eq_iff.mp ((quotient_mk_eq_toUnlabeledTree x).symm.trans hx)
  rw [← hx]; exact dissymmetry_symm_eval_aux x.2.2 hT α (Sum.inl ())
@[simp] theorem unlabeledDissymmetryEquiv_symm_inr_toUnlabeledVertexEdgeRootedTree [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    unlabeledDissymmetryEquiv.symm (Sum.inr (toUnlabeledVertexEdgeRootedTree hT ve)) =
      Sum.map (toUnlabeledRootedTree hT) (toUnlabeledEdgeRootedTree hT)
        ((dissymmetryEquiv hT).symm (Sum.inr ve)) := by
  obtain ⟨x, hx, α, hα⟩ := exists_rep_vertexEdgeRootedIso hT ve; rw [← hx]
  have h := dissymmetry_symm_eval_aux x.2.2 hT α (Sum.inr x.2.1.2); rw [Sum.map_inr, hα] at h
  exact h
/-- `unlabeledDissymmetryEquiv` preserves the underlying unlabeled unrooted tree on every summand.
-/
theorem toUnlabeledTree_unlabeledDissymmetryEquiv
    (x : UnlabeledRootedTree ⊕ UnlabeledEdgeRootedTree) :
    Sum.elim id UnlabeledVertexEdgeRootedTree.toUnlabeledTree (unlabeledDissymmetryEquiv x) =
      Sum.elim UnlabeledRootedTree.toUnlabeledTree UnlabeledEdgeRootedTree.toUnlabeledTree x := by
  rcases x with qr | qe
  · refine Quotient.inductionOn qr fun x ↦ ?_
    dsimp only [unlabeledDissymmetryEquiv, Equiv.coe_fn_mk, Quotient.lift_mk]
    rcases dissymmetryEquiv x.2.2 (Sum.inl x.2.1.2) with ⟨⟩ | _ <;> rfl
  · refine Quotient.inductionOn qe fun x ↦ ?_
    dsimp only [unlabeledDissymmetryEquiv, Equiv.coe_fn_mk, Quotient.lift_mk]
    rcases dissymmetryEquiv x.2.2 (Sum.inr x.2.1.2) with ⟨⟩ | _ <;> rfl
/-- `unlabeledDissymmetryEquiv` preserves vertex counts across all summands. -/
theorem size_unlabeledDissymmetryEquiv (x : UnlabeledRootedTree ⊕ UnlabeledEdgeRootedTree) :
    Sum.elim UnlabeledTree.size UnlabeledVertexEdgeRootedTree.size (unlabeledDissymmetryEquiv x) =
      Sum.elim UnlabeledRootedTree.size UnlabeledEdgeRootedTree.size x := by
  have hL : ∀ y : UnlabeledTree ⊕ UnlabeledVertexEdgeRootedTree,
      Sum.elim UnlabeledTree.size UnlabeledVertexEdgeRootedTree.size y =
        (Sum.elim id UnlabeledVertexEdgeRootedTree.toUnlabeledTree y).size := by
    rintro (_ | _) <;> simp
  have hR : ∀ z : UnlabeledRootedTree ⊕ UnlabeledEdgeRootedTree,
      Sum.elim UnlabeledRootedTree.size UnlabeledEdgeRootedTree.size z =
        (Sum.elim UnlabeledRootedTree.toUnlabeledTree
          UnlabeledEdgeRootedTree.toUnlabeledTree z).size := by rintro (_ | _) <;> simp
  rw [hL, hR, toUnlabeledTree_unlabeledDissymmetryEquiv]

/-- Restriction of `unlabeledDissymmetryEquiv` to any subset `𝒯 : Set UnlabeledTree` of unlabeled
trees (equivalently, any isomorphism-closed class of finite trees). -/
noncomputable def unlabeledDissymmetrySubtypeEquiv (𝒯 : Set UnlabeledTree) :
    {t : UnlabeledRootedTree // t.toUnlabeledTree ∈ 𝒯} ⊕
      {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ≃
    {t : UnlabeledTree // t ∈ 𝒯} ⊕
      {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} :=
  ({ toFun := fun | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
     invFun := fun | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩ | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
     left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
     right_inv := by rintro ⟨_ | _, _⟩ <;> rfl } :
    _ ≃ {x : UnlabeledRootedTree ⊕ UnlabeledEdgeRootedTree //
      Sum.elim UnlabeledRootedTree.toUnlabeledTree UnlabeledEdgeRootedTree.toUnlabeledTree x ∈ 𝒯})
  |>.trans <| (Equiv.subtypeEquiv unlabeledDissymmetryEquiv
    (p := fun x ↦ Sum.elim UnlabeledRootedTree.toUnlabeledTree
      UnlabeledEdgeRootedTree.toUnlabeledTree x ∈ 𝒯)
    (q := fun y ↦ Sum.elim id UnlabeledVertexEdgeRootedTree.toUnlabeledTree y ∈ 𝒯)
    fun x ↦ by rw [toUnlabeledTree_unlabeledDissymmetryEquiv]).trans
  { toFun := fun | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩ | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
    invFun := fun | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
    left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
    right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
/-- `unlabeledDissymmetrySubtypeEquiv 𝒯` preserves vertex counts on every summand. -/
theorem size_unlabeledDissymmetrySubtypeEquiv (𝒯 : Set UnlabeledTree)
    (x : {t : UnlabeledRootedTree // t.toUnlabeledTree ∈ 𝒯} ⊕
      {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯}) :
    Sum.elim (fun t : {t : UnlabeledTree // t ∈ 𝒯} ↦ t.1.size)
      (fun t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size)
      (unlabeledDissymmetrySubtypeEquiv 𝒯 x) =
    Sum.elim (fun t : {t : UnlabeledRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size)
      (fun t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) x := by
  have hval : ∀ z : {y : UnlabeledTree ⊕ UnlabeledVertexEdgeRootedTree //
      Sum.elim id UnlabeledVertexEdgeRootedTree.toUnlabeledTree y ∈ 𝒯},
      Sum.elim (fun t : {t : UnlabeledTree // t ∈ 𝒯} ↦ t.1.size)
        (fun t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size)
        (match z with | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩ | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩) =
        Sum.elim UnlabeledTree.size UnlabeledVertexEdgeRootedTree.size z.1 := by
    rintro ⟨_ | _, _⟩ <;> rfl
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
    (dsimp only [unlabeledDissymmetrySubtypeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk];
     rw [hval, Equiv.subtypeEquiv_apply, size_unlabeledDissymmetryEquiv]; rfl)
private theorem hasFiniteSizeFibers_subtype {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (P : A → Prop) :
    HasFiniteSizeFibers (fun x : {a : A // P a} ↦ s x.1) := fun n ↦
  (hs n).preimage fun _ _ _ _ h ↦ Subtype.ext h
/-- **Additive generating-series dissymmetry identity**: for any `𝒯 : Set UnlabeledTree` and
semiring `R`, $t(X) + t^{\bullet-}(X) = t^\bullet(X) + t^-(X)$ in `R⟦X⟧`. -/
theorem sizeGeneratingSeries_unlabeledTree_add_vertexEdgeRooted (R : Type*) [Semiring R]
    (𝒯 : Set UnlabeledTree) :
    sizeGeneratingSeries R (fun t : {t : UnlabeledTree // t ∈ 𝒯} ↦ t.1.size) +
      sizeGeneratingSeries R
        (fun t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) =
    sizeGeneratingSeries R
        (fun t : {t : UnlabeledRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) +
      sizeGeneratingSeries R
        (fun t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) := by
  rw [← sizeGeneratingSeries_sum R
      (hasFiniteSizeFibers_subtype hasFiniteSizeFibers_unlabeledTree_size _)
      (hasFiniteSizeFibers_subtype hasFiniteSizeFibers_unlabeledVertexEdgeRootedTree_size _),
    ← sizeGeneratingSeries_sum R
      (hasFiniteSizeFibers_subtype hasFiniteSizeFibers_unlabeledRootedTree_size _)
      (hasFiniteSizeFibers_subtype hasFiniteSizeFibers_unlabeledEdgeRootedTree_size _)]
  exact (sizeGeneratingSeries_congr_equiv R
    (unlabeledDissymmetrySubtypeEquiv 𝒯) (size_unlabeledDissymmetrySubtypeEquiv 𝒯)).symm
/-- **Generating-series dissymmetry identity (`Set UnlabeledTree` form)**: for any
`𝒯 : Set UnlabeledTree` and ring `R`, $t(X) = t^\bullet(X) + t^-(X) - t^{\bullet-}(X)$ in `R⟦X⟧`.
-/
theorem sizeGeneratingSeries_unlabeledTree_eq_sub (R : Type*) [Ring R] (𝒯 : Set UnlabeledTree) :
    sizeGeneratingSeries R (fun t : {t : UnlabeledTree // t ∈ 𝒯} ↦ t.1.size) =
    sizeGeneratingSeries R
        (fun t : {t : UnlabeledRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) +
      sizeGeneratingSeries R
        (fun t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) -
      sizeGeneratingSeries R
        (fun t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree ∈ 𝒯} ↦ t.1.size) :=
  eq_sub_of_add_eq (sizeGeneratingSeries_unlabeledTree_add_vertexEdgeRooted R 𝒯)
end UnlabeledDissymmetry

section IsoClosedTreeClass
universe u

/-- A universe-polymorphic predicate `P` on `SimpleGraph` defines an **isomorphism-closed class of
finite trees** if `P` is preserved under graph isomorphisms between finite trees in `Type u`. -/
def IsIsoClosedTreeClass (P : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop :=
  ∀ ⦃V₁ V₂ : Type u⦄ [Finite V₁] [Finite V₂] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂},
    T₁.IsTree → T₂.IsTree → (T₁ ≃g T₂) → P T₁ → P T₂
theorem isIsoClosedTreeClass_def (P : ∀ {V : Type u}, SimpleGraph V → Prop) :
    IsIsoClosedTreeClass @P = ∀ ⦃V₁ V₂ : Type u⦄ [Finite V₁] [Finite V₂]
      {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂},
      T₁.IsTree → T₂.IsTree → (T₁ ≃g T₂) → P T₁ → P T₂ := rfl
@[simp, grind =] theorem isIsoClosedTreeClass_iff {P : ∀ {V : Type u}, SimpleGraph V → Prop} :
    IsIsoClosedTreeClass @P ↔ ∀ ⦃V₁ V₂ : Type u⦄ [Finite V₁] [Finite V₂]
      {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂},
      T₁.IsTree → T₂.IsTree → (T₁ ≃g T₂) → P T₁ → P T₂ := Iff.rfl
/-- Descend any isomorphism-closed finite-tree predicate `P` on `Type u` to `UnlabeledTree` via
`ULift.{u} (Fin n)`. -/
def UnlabeledTree.InTreeClass (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (hP : IsIsoClosedTreeClass @P) : UnlabeledTree → Prop :=
  Quotient.lift (fun x ↦ P (x.2.1.comap (Equiv.ulift : ULift.{u} (Fin x.1) ≃ Fin x.1)))
    fun x y ⟨e⟩ ↦ by
      let i₁ := Iso.comap (Equiv.ulift : ULift.{u} (Fin x.1) ≃ Fin x.1) x.2.1
      let i₂ := Iso.comap (Equiv.ulift : ULift.{u} (Fin y.1) ≃ Fin y.1) y.2.1
      exact propext ⟨hP (i₁.isTree_iff.mpr x.2.2) (i₂.isTree_iff.mpr y.2.2)
          ((i₁.trans e).trans i₂.symm),
        hP (i₂.isTree_iff.mpr y.2.2) (i₁.isTree_iff.mpr x.2.2) ((i₁.trans e).trans i₂.symm).symm⟩
theorem UnlabeledTree.inTreeClass_def (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (hP : IsIsoClosedTreeClass @P) (t : UnlabeledTree) :
    t.InTreeClass @P hP = Quotient.lift (s := unlabeledTreeSetoid)
      (fun x ↦ P (x.2.1.comap (Equiv.ulift : ULift.{u} (Fin x.1) ≃ Fin x.1)))
      (fun x y ⟨e⟩ ↦ by
        let i₁ := Iso.comap (Equiv.ulift : ULift.{u} (Fin x.1) ≃ Fin x.1) x.2.1
        let i₂ := Iso.comap (Equiv.ulift : ULift.{u} (Fin y.1) ≃ Fin y.1) y.2.1
        exact propext ⟨hP (i₁.isTree_iff.mpr x.2.2) (i₂.isTree_iff.mpr y.2.2)
            ((i₁.trans e).trans i₂.symm),
          hP (i₂.isTree_iff.mpr y.2.2) (i₁.isTree_iff.mpr x.2.2)
            ((i₁.trans e).trans i₂.symm).symm⟩) t := rfl
/-- Membership of `toUnlabeledTree hT` in `UnlabeledTree.InTreeClass @P hP` agrees with `P T`. -/
@[simp, grind =] theorem inTreeClass_toUnlabeledTree {P : ∀ {V : Type u}, SimpleGraph V → Prop}
    {hP : IsIsoClosedTreeClass @P} {V : Type u} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    (toUnlabeledTree hT).InTreeClass @P hP ↔ P T := by
  let i₀ := Iso.comap (Finite.equivFin V).symm T
  let iu := Iso.comap (Equiv.ulift : ULift.{u} (Fin (Nat.card V)) ≃ Fin (Nat.card V))
    (T.comap (Finite.equivFin V).symm)
  have hTu := iu.isTree_iff.mpr (i₀.isTree_iff.mpr hT)
  exact ⟨hP hTu hT (iu.trans i₀), hP hT hTu (iu.trans i₀).symm⟩
/-- The class of all finite trees (`fun _ ↦ True`) is closed under graph isomorphism. -/
theorem isIsoClosedTreeClass_true : IsIsoClosedTreeClass.{u} (fun {_} _ ↦ True) :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ trivial
@[simp] theorem inTreeClass_true_iff (t : UnlabeledTree) :
    t.InTreeClass (fun {_ : Type u} _ ↦ True) isIsoClosedTreeClass_true ↔ True := by
  refine Quotient.inductionOn t fun _ ↦ Iff.rfl
/-- The class of homeomorphically irreducible finite trees is closed under graph isomorphism. -/
theorem isIsoClosedTreeClass_isHomeomorphicallyIrreducible :
    IsIsoClosedTreeClass.{u} (@IsHomeomorphicallyIrreducible) :=
  fun _ _ _ _ _ _ _ _ e h ↦ (iso_isHomeomorphicallyIrreducible_iff e).mp h
/-- `UnlabeledTree.InTreeClass` on `IsHomeomorphicallyIrreducible` agrees with
`UnlabeledTree.IsHomeomorphicallyIrreducible`. -/
@[simp, grind =] theorem inTreeClass_isHomeomorphicallyIrreducible_iff (t : UnlabeledTree) :
    t.InTreeClass (@IsHomeomorphicallyIrreducible.{u})
      isIsoClosedTreeClass_isHomeomorphicallyIrreducible ↔ t.IsHomeomorphicallyIrreducible := by
  induction t using UnlabeledTree.ind with | mk T hT =>
    let iu := Iso.comap (Equiv.ulift : ULift.{u} (Fin _) ≃ Fin _) T
    have hTu : (T.comap (Equiv.ulift : ULift.{u} (Fin _) ≃ Fin _)).IsTree := iu.isTree_iff.mpr hT
    rw [(toUnlabeledTree_eq_iff (hT₂ := hTu)).mpr ⟨iu.symm⟩, inTreeClass_toUnlabeledTree,
      isHomeomorphicallyIrreducible_toUnlabeledTree]
/-- **Generating-series dissymmetry theorem for isomorphism-closed tree classes**: for any
isomorphism-closed class `P` of finite trees in `Type u` and any ring `R`,
$t_{\mathcal{T}}(X) =
  t_{\mathcal{T}}^\bullet(X) + t_{\mathcal{T}}^-(X) - t_{\mathcal{T}}^{\bullet-}(X)$ in `R⟦X⟧`. -/
theorem sizeGeneratingSeries_inTreeClass_eq_sub (R : Type*) [Ring R]
    (P : ∀ {V : Type u}, SimpleGraph V → Prop) (hP : IsIsoClosedTreeClass @P) :
    sizeGeneratingSeries R
      (fun t : {t : UnlabeledTree // t.InTreeClass @P hP} ↦ t.1.size) =
    sizeGeneratingSeries R
        (fun t : {t : UnlabeledRootedTree // t.toUnlabeledTree.InTreeClass @P hP} ↦ t.1.size) +
      sizeGeneratingSeries R
        (fun t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree.InTreeClass @P hP} ↦ t.1.size) -
      sizeGeneratingSeries R
        (fun t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree.InTreeClass @P hP} ↦
          t.1.size) :=
  sizeGeneratingSeries_unlabeledTree_eq_sub R {t | t.InTreeClass @P hP}
end IsoClosedTreeClass

/-! ### 3. Root-Edge Splitting Bijections and Homeomorphically Irreducible Specializations -/

section RootEdgeDecompositions
variable {V V₁ V₂ : Type*}

/-- Graph isomorphisms commute with `VertexEdgeRooting.otherVertex`. -/
@[simp] theorem mapVertexEdgeRooting_otherVertex {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (α : G₁ ≃g G₂) (ve : VertexEdgeRooting G₁) :
    (mapVertexEdgeRooting α ve).otherVertex = α ve.otherVertex := by
  have h1 := (mapVertexEdgeRooting α ve).sym2_vertex_otherVertex
  rw [mapVertexEdgeRooting_vertex] at h1
  have h2 : ((mapVertexEdgeRooting α ve).edge : Sym2 V₂) = s(α ve.vertex, α ve.otherVertex) := by
    change Sym2.map α ve.edge.1 = s(α ve.vertex, α ve.otherVertex)
    rw [← ve.sym2_vertex_otherVertex]; rfl
  rcases Sym2.eq_iff.mp (h1.trans h2) with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact (ve.adj_otherVertex.ne (α.injective h)).elim
private theorem splitPair_congr_iso [Finite V₁] [Finite V₂] {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (α : T₁ ≃g T₂) {u v : V₁}
    (huv : T₁.Adj u v) :
    (toUnlabeledRootedTree (isTree_induce_splitSide hT₁ u v) ⟨u, hT₁.self_mem_splitSide u v⟩,
      toUnlabeledRootedTree (isTree_induce_splitSide hT₁ v u) ⟨v, hT₁.self_mem_splitSide v u⟩) =
    (toUnlabeledRootedTree (isTree_induce_splitSide hT₂ (α u) (α v))
        ⟨α u, hT₂.self_mem_splitSide (α u) (α v)⟩,
      toUnlabeledRootedTree (isTree_induce_splitSide hT₂ (α v) (α u))
        ⟨α v, hT₂.self_mem_splitSide (α v) (α u)⟩) :=
  Prod.ext (toUnlabeledRootedTree_eq_iff.mpr ⟨splitSideRootedIso hT₁ hT₂ α huv⟩)
    (toUnlabeledRootedTree_eq_iff.mpr ⟨splitSideRootedIso hT₁ hT₂ α huv.symm⟩)
private theorem otherVertex_mk_pair {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (⟨u, ⟨s(u, v), h⟩, Sym2.mem_mk_left u v⟩ : VertexEdgeRooting G).otherVertex = v := by
  let ve : VertexEdgeRooting G := ⟨u, ⟨s(u, v), h⟩, Sym2.mem_mk_left u v⟩
  rcases Sym2.eq_iff.mp (ve.sym2_vertex_otherVertex : s(u, ve.otherVertex) = s(u, v)) with
    ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · exact (h.ne h1).elim

/-- **Ordered root-edge decomposition of unlabeled vertex-edge-rooted trees**: canonical bijection
between unlabeled finite vertex-edge-rooted trees and ordered pairs of unlabeled finite
vertex-rooted trees. -/
noncomputable def unlabeledVertexEdgeRootedTreeEquivProd :
    UnlabeledVertexEdgeRootedTree ≃ UnlabeledRootedTree × UnlabeledRootedTree where
  toFun := Quotient.lift (s := unlabeledVertexEdgeRootedTreeSetoid)
    (fun x ↦
      (toUnlabeledRootedTree (isTree_induce_splitSide x.2.2 x.2.1.2.vertex x.2.1.2.otherVertex)
          ⟨x.2.1.2.vertex, x.2.2.self_mem_splitSide x.2.1.2.vertex x.2.1.2.otherVertex⟩,
        toUnlabeledRootedTree (isTree_induce_splitSide x.2.2 x.2.1.2.otherVertex x.2.1.2.vertex)
          ⟨x.2.1.2.otherVertex, x.2.2.self_mem_splitSide x.2.1.2.otherVertex x.2.1.2.vertex⟩))
    fun x y ⟨α, hα⟩ ↦ by
      have h := splitPair_congr_iso x.2.2 y.2.2 α x.2.1.2.adj_otherVertex
      rw [← mapVertexEdgeRooting_vertex α x.2.1.2,
        ← mapVertexEdgeRooting_otherVertex α x.2.1.2, hα] at h; exact h
  invFun p := Quotient.lift₂ (s₁ := unlabeledRootedTreeSetoid) (s₂ := unlabeledRootedTreeSetoid)
    (fun x₁ x₂ ↦ toUnlabeledVertexEdgeRootedTree
      (isTree_joinRootedTrees x₁.2.2 x₂.2.2 x₁.2.1.2 x₂.2.1.2)
      ⟨Sum.inl x₁.2.1.2, ⟨s(Sum.inl x₁.2.1.2, Sum.inr x₂.2.1.2),
        joinRootedTrees_adj_roots x₁.2.1.1 x₂.2.1.1 x₁.2.1.2 x₂.2.1.2⟩,
        Sym2.mem_mk_left (Sum.inl x₁.2.1.2) (Sum.inr x₂.2.1.2)⟩)
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ by
      exact toUnlabeledVertexEdgeRootedTree_eq_iff.mpr ⟨joinRootedTreesIso e₁ e₂,
        VertexEdgeRooting.ext (by simp) (Subtype.ext (joinRootedTreesIso_map_bridge e₁ e₂))⟩)
    p.1 p.2
  left_inv t := by
    refine Quotient.inductionOn t fun x ↦ ?_; dsimp only [Quotient.lift_mk]
    let hT := x.2.2; let ve := x.2.1.2
    obtain ⟨x₁, hx₁, ⟨e₁⟩⟩ := exists_rep_treeRootedIso
      (isTree_induce_splitSide hT ve.vertex ve.otherVertex) ⟨ve.vertex, hT.self_mem_splitSide _ _⟩
    obtain ⟨x₂, hx₂, ⟨e₂⟩⟩ := exists_rep_treeRootedIso
      (isTree_induce_splitSide hT ve.otherVertex ve.vertex)
      ⟨ve.otherVertex, hT.self_mem_splitSide _ _⟩
    rw [← hx₁, ← hx₂, Quotient.lift₂_mk, quotient_mk_eq_toUnlabeledVertexEdgeRootedTree]
    refine toUnlabeledVertexEdgeRootedTree_eq_iff.mpr
      ⟨(joinRootedTreesIso e₁ e₂).trans (joinSplitSideIso hT ve.adj_otherVertex), ?_⟩
    rw [mapVertexEdgeRooting_trans, Equiv.trans_apply]
    refine VertexEdgeRooting.ext (by simp; rfl) (Subtype.ext ?_)
    change Sym2.map (joinSplitSideIso hT ve.adj_otherVertex)
      (Sym2.map (joinRootedTreesIso e₁ e₂) s(Sum.inl x₁.2.1.2, Sum.inr x₂.2.1.2)) = ve.edge.1
    rw [joinRootedTreesIso_map_bridge, joinSplitSideIso_map_bridge, ve.sym2_vertex_otherVertex]
  right_inv := fun ⟨t₁, t₂⟩ ↦ by
    refine Quotient.inductionOn₂ t₁ t₂ fun x₁ x₂ ↦ ?_; dsimp only [Quotient.lift₂_mk]
    let hJ := isTree_joinRootedTrees x₁.2.2 x₂.2.2 x₁.2.1.2 x₂.2.1.2
    let veJ : VertexEdgeRooting (joinRootedTrees x₁.2.1.1 x₂.2.1.1 x₁.2.1.2 x₂.2.1.2) :=
      ⟨Sum.inl x₁.2.1.2, ⟨s(Sum.inl x₁.2.1.2, Sum.inr x₂.2.1.2),
        joinRootedTrees_adj_roots x₁.2.1.1 x₂.2.1.1 x₁.2.1.2 x₂.2.1.2⟩,
        Sym2.mem_mk_left (Sum.inl x₁.2.1.2) (Sum.inr x₂.2.1.2)⟩
    obtain ⟨y, hy, α, hα⟩ := exists_rep_vertexEdgeRootedIso hJ veJ; rw [← hy, Quotient.lift_mk]
    have hto := splitPair_congr_iso y.2.2 hJ α y.2.1.2.adj_otherVertex
    rw [← mapVertexEdgeRooting_vertex α y.2.1.2,
      ← mapVertexEdgeRooting_otherVertex α y.2.1.2, hα] at hto
    rw [hto, show veJ.vertex = Sum.inl x₁.2.1.2 from rfl,
      otherVertex_mk_pair (joinRootedTrees_adj_roots x₁.2.1.1 x₂.2.1.1 x₁.2.1.2 x₂.2.1.2),
      quotient_mk_unlabeledRootedTree_eq x₁, quotient_mk_unlabeledRootedTree_eq x₂]
    exact Prod.ext
      (toUnlabeledRootedTree_eq_iff.mpr
        ⟨(joinRootedTreesSplitLeftIso x₁.2.2 x₂.2.2 x₁.2.1.2 x₂.2.1.2).symm⟩)
      (toUnlabeledRootedTree_eq_iff.mpr
        ⟨(joinRootedTreesSplitRightIso x₁.2.2 x₂.2.2 x₁.2.1.2 x₂.2.1.2).symm⟩)

@[simp] theorem unlabeledVertexEdgeRootedTreeEquivProd_toUnlabeledVertexEdgeRootedTree
    [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    unlabeledVertexEdgeRootedTreeEquivProd (toUnlabeledVertexEdgeRootedTree hT ve) =
      (toUnlabeledRootedTree (isTree_induce_splitSide hT ve.vertex ve.otherVertex)
          ⟨ve.vertex, hT.self_mem_splitSide ve.vertex ve.otherVertex⟩,
        toUnlabeledRootedTree (isTree_induce_splitSide hT ve.otherVertex ve.vertex)
          ⟨ve.otherVertex, hT.self_mem_splitSide ve.otherVertex ve.vertex⟩) := by
  obtain ⟨x, hx, α, hα⟩ := exists_rep_vertexEdgeRootedIso hT ve; rw [← hx]
  have h := splitPair_congr_iso x.2.2 hT α x.2.1.2.adj_otherVertex
  rw [← mapVertexEdgeRooting_vertex α x.2.1.2,
    ← mapVertexEdgeRooting_otherVertex α x.2.1.2, hα] at h; exact h
@[simp] theorem unlabeledVertexEdgeRootedTreeEquivProd_symm_apply [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁)
    (r₂ : V₂) : unlabeledVertexEdgeRootedTreeEquivProd.symm
      (toUnlabeledRootedTree h₁ r₁, toUnlabeledRootedTree h₂ r₂) =
    toUnlabeledVertexEdgeRootedTree (isTree_joinRootedTrees h₁ h₂ r₁ r₂)
      ⟨Sum.inl r₁, ⟨s(Sum.inl r₁, Sum.inr r₂), joinRootedTrees_adj_roots G₁ G₂ r₁ r₂⟩,
        Sym2.mem_mk_left (Sum.inl r₁) (Sum.inr r₂)⟩ := by
  obtain ⟨x₁, hx₁, ⟨e₁⟩⟩ := exists_rep_treeRootedIso h₁ r₁
  obtain ⟨x₂, hx₂, ⟨e₂⟩⟩ := exists_rep_treeRootedIso h₂ r₂; rw [← hx₁, ← hx₂]
  dsimp only [unlabeledVertexEdgeRootedTreeEquivProd, Equiv.coe_fn_symm_mk, Quotient.lift₂_mk]
  exact toUnlabeledVertexEdgeRootedTree_eq_iff.mpr ⟨joinRootedTreesIso e₁ e₂,
    VertexEdgeRooting.ext (by simp) (Subtype.ext (joinRootedTreesIso_map_bridge e₁ e₂))⟩
/-- **Size preservation of `unlabeledVertexEdgeRootedTreeEquivProd`**. -/
theorem size_unlabeledVertexEdgeRootedTreeEquivProd (t : UnlabeledVertexEdgeRootedTree) :
    t.size = (unlabeledVertexEdgeRootedTreeEquivProd t).1.size +
      (unlabeledVertexEdgeRootedTreeEquivProd t).2.size := by
  obtain ⟨⟨t₁, t₂⟩, rfl⟩ := unlabeledVertexEdgeRootedTreeEquivProd.symm.surjective t
  rw [Equiv.apply_symm_apply]; induction t₁ using UnlabeledRootedTree.ind with
  | mk _ h₁ r₁ => induction t₂ using UnlabeledRootedTree.ind with | mk _ h₂ r₂ =>
    rw [unlabeledVertexEdgeRootedTreeEquivProd_symm_apply, size_toUnlabeledVertexEdgeRootedTree,
      size_toUnlabeledRootedTree, size_toUnlabeledRootedTree, Nat.card_sum]
/-- An unlabeled vertex-edge-rooted tree is homeomorphically irreducible iff both rooted trees in
`unlabeledVertexEdgeRootedTreeEquivProd t` are $S$-trees. -/
theorem isHomeomorphicallyIrreducible_unlabeledVertexEdgeRootedTreeEquivProd_iff
    (t : UnlabeledVertexEdgeRootedTree) :
    t.toUnlabeledTree.IsHomeomorphicallyIrreducible ↔
      (unlabeledVertexEdgeRootedTreeEquivProd t).1.IsSTree ∧
        (unlabeledVertexEdgeRootedTreeEquivProd t).2.IsSTree := by
  obtain ⟨⟨t₁, t₂⟩, rfl⟩ := unlabeledVertexEdgeRootedTreeEquivProd.symm.surjective t
  rw [Equiv.apply_symm_apply]; induction t₁ using UnlabeledRootedTree.ind with
  | mk _ h₁ r₁ => induction t₂ using UnlabeledRootedTree.ind with | mk _ h₂ r₂ =>
    classical
    rw [unlabeledVertexEdgeRootedTreeEquivProd_symm_apply,
      toUnlabeledTree_toUnlabeledVertexEdgeRootedTree,
      isHomeomorphicallyIrreducible_toUnlabeledTree,
      isHomeomorphicallyIrreducible_iff_degree_ne_two,
      forall_degree_ne_two_joinRootedTrees_iff h₁ h₂ r₁ r₂,
      isSTree_toUnlabeledRootedTree, isSTree_toUnlabeledRootedTree]

private theorem splitSym2_congr_iso [Finite V₁] [Finite V₂] {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (α : T₁ ≃g T₂) (e : T₁.edgeSet) :
    Sym2.lift ⟨fun u v ↦ s(toUnlabeledRootedTree (isTree_induce_splitSide hT₁ u v)
        ⟨u, hT₁.self_mem_splitSide u v⟩,
      toUnlabeledRootedTree (isTree_induce_splitSide hT₁ v u) ⟨v, hT₁.self_mem_splitSide v u⟩),
      fun _ _ ↦ Sym2.eq_swap⟩ e.1 =
    Sym2.lift ⟨fun u v ↦ s(toUnlabeledRootedTree (isTree_induce_splitSide hT₂ u v)
        ⟨u, hT₂.self_mem_splitSide u v⟩,
      toUnlabeledRootedTree (isTree_induce_splitSide hT₂ v u) ⟨v, hT₂.self_mem_splitSide v u⟩),
      fun _ _ ↦ Sym2.eq_swap⟩ (α.mapEdgeSet e).1 := by
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
    have hadj : T₁.Adj u v := hz
    rw [show (α.mapEdgeSet ⟨s(u, v), hz⟩).1 = s(α u, α v) from rfl]; dsimp only [Sym2.lift_mk]
    rw [toUnlabeledRootedTree_eq_iff.mpr ⟨splitSideRootedIso hT₁ hT₂ α hadj⟩,
      toUnlabeledRootedTree_eq_iff.mpr ⟨splitSideRootedIso hT₁ hT₂ α hadj.symm⟩]

/-- Canonical bijection between unlabeled finite edge-rooted trees and unordered pairs
(`Sym2 UnlabeledRootedTree`) of unlabeled finite vertex-rooted trees. -/
noncomputable def unlabeledEdgeRootedTreeEquivSym2 :
    UnlabeledEdgeRootedTree ≃ Sym2 UnlabeledRootedTree where
  toFun := Quotient.lift (s := unlabeledEdgeRootedTreeSetoid)
    (fun x ↦ Sym2.lift ⟨fun u v ↦ s(toUnlabeledRootedTree (isTree_induce_splitSide x.2.2 u v)
        ⟨u, x.2.2.self_mem_splitSide u v⟩,
      toUnlabeledRootedTree (isTree_induce_splitSide x.2.2 v u)
        ⟨v, x.2.2.self_mem_splitSide v u⟩), fun _ _ ↦ Sym2.eq_swap⟩ x.2.1.2.1)
    fun x y ⟨α, hα⟩ ↦ by
      have h := splitSym2_congr_iso x.2.2 y.2.2 α x.2.1.2; rw [hα] at h; exact h
  invFun := Sym2.lift
    ⟨fun t₁ t₂ ↦ (unlabeledVertexEdgeRootedTreeEquivProd.symm (t₁, t₂)).toUnlabeledEdgeRootedTree,
      fun t₁ t₂ ↦ by
        induction t₁ using UnlabeledRootedTree.ind with | mk G₁ h₁ r₁ =>
          induction t₂ using UnlabeledRootedTree.ind with | mk G₂ h₂ r₂ =>
            dsimp only; rw [unlabeledVertexEdgeRootedTreeEquivProd_symm_apply,
              unlabeledVertexEdgeRootedTreeEquivProd_symm_apply,
              toUnlabeledEdgeRootedTree_toUnlabeledVertexEdgeRootedTree,
              toUnlabeledEdgeRootedTree_toUnlabeledVertexEdgeRootedTree]
            exact toUnlabeledEdgeRootedTree_eq_iff.mpr ⟨joinRootedTreesSymmIso G₁ G₂ r₁ r₂,
              Subtype.ext (joinRootedTreesSymmIso_map_bridge _ _ _ _)⟩⟩
  left_inv t := by
    refine Quotient.inductionOn t fun x ↦ ?_
    rcases x with ⟨n, ⟨⟨T, ⟨z, hz⟩⟩, hT⟩⟩; induction z using Sym2.ind with | _ u v =>
      let ve : VertexEdgeRooting T := ⟨u, ⟨s(u, v), hz⟩, Sym2.mem_mk_left u v⟩
      have hve := unlabeledVertexEdgeRootedTreeEquivProd_toUnlabeledVertexEdgeRootedTree hT ve
      generalize hw : ve.otherVertex = w at hve; rw [otherVertex_mk_pair hz] at hw; subst hw
      dsimp only [Quotient.lift_mk, Sym2.lift_mk]
      change (unlabeledVertexEdgeRootedTreeEquivProd.symm (_, _)).toUnlabeledEdgeRootedTree = _
      rw [← hve, Equiv.symm_apply_apply,
        toUnlabeledEdgeRootedTree_toUnlabeledVertexEdgeRootedTree,
        quotient_mk_eq_toUnlabeledEdgeRootedTree]
  right_inv z := by
    induction z using Sym2.ind with | _ t₁ t₂ =>
      induction t₁ using UnlabeledRootedTree.ind with | mk G₁ h₁ r₁ =>
        induction t₂ using UnlabeledRootedTree.ind with | mk G₂ h₂ r₂ =>
          dsimp only [Sym2.lift_mk]; rw [unlabeledVertexEdgeRootedTreeEquivProd_symm_apply,
            toUnlabeledEdgeRootedTree_toUnlabeledVertexEdgeRootedTree]
          let hJ := isTree_joinRootedTrees h₁ h₂ r₁ r₂
          let eJ : (joinRootedTrees G₁ G₂ r₁ r₂).edgeSet :=
            ⟨s(Sum.inl r₁, Sum.inr r₂), joinRootedTrees_adj_roots G₁ G₂ r₁ r₂⟩
          obtain ⟨y, hy, α, hα⟩ := exists_rep_edgeRootedIso hJ eJ; rw [← hy, Quotient.lift_mk]
          have hto := splitSym2_congr_iso y.2.2 hJ α y.2.1.2
          rw [hα] at hto; rw [hto]; dsimp only [eJ, Sym2.lift_mk]
          rw [toUnlabeledRootedTree_eq_iff.mpr
              ⟨(joinRootedTreesSplitLeftIso h₁ h₂ r₁ r₂).symm⟩,
            toUnlabeledRootedTree_eq_iff.mpr
              ⟨(joinRootedTreesSplitRightIso h₁ h₂ r₁ r₂).symm⟩]
@[simp] theorem unlabeledEdgeRootedTreeEquivSym2_symm_mk [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁)
    (r₂ : V₂) : unlabeledEdgeRootedTreeEquivSym2.symm
      s(toUnlabeledRootedTree h₁ r₁, toUnlabeledRootedTree h₂ r₂) =
    toUnlabeledEdgeRootedTree (isTree_joinRootedTrees h₁ h₂ r₁ r₂)
      ⟨s(Sum.inl r₁, Sum.inr r₂), joinRootedTrees_adj_roots G₁ G₂ r₁ r₂⟩ := by
  dsimp only [unlabeledEdgeRootedTreeEquivSym2, Equiv.coe_fn_symm_mk, Sym2.lift_mk]
  rw [unlabeledVertexEdgeRootedTreeEquivProd_symm_apply]; rfl
/-- **Unordered root-edge decomposition of unlabeled edge-rooted trees**: canonical bijection
between unlabeled finite edge-rooted trees and $2$-element multisets of unlabeled finite
vertex-rooted trees, obtained by deleting the root edge without choosing an edge orientation. -/
noncomputable def unlabeledEdgeRootedTreeEquivMultisetTwo :
    UnlabeledEdgeRootedTree ≃ {m : Multiset UnlabeledRootedTree // m.card = 2} :=
  unlabeledEdgeRootedTreeEquivSym2.trans (Sym2.equivMultiset UnlabeledRootedTree)
theorem unlabeledEdgeRootedTreeEquivMultisetTwo_def :
    unlabeledEdgeRootedTreeEquivMultisetTwo =
      unlabeledEdgeRootedTreeEquivSym2.trans (Sym2.equivMultiset UnlabeledRootedTree) := rfl
/-- **Size preservation of `unlabeledEdgeRootedTreeEquivMultisetTwo`**. -/
theorem size_unlabeledEdgeRootedTreeEquivMultisetTwo (t : UnlabeledEdgeRootedTree) :
    t.size = multisetSize UnlabeledRootedTree.size
      (unlabeledEdgeRootedTreeEquivMultisetTwo t).1 := by
  obtain ⟨z, rfl⟩ := unlabeledEdgeRootedTreeEquivSym2.symm.surjective t
  rw [unlabeledEdgeRootedTreeEquivMultisetTwo_def, Equiv.trans_apply, Equiv.apply_symm_apply]
  induction z using Sym2.ind with | _ t₁ t₂ =>
    induction t₁ using UnlabeledRootedTree.ind with | mk _ h₁ r₁ =>
      induction t₂ using UnlabeledRootedTree.ind with | mk _ h₂ r₂ =>
        have hm : (Sym2.equivMultiset UnlabeledRootedTree
            s(toUnlabeledRootedTree h₁ r₁, toUnlabeledRootedTree h₂ r₂)).1 =
            {toUnlabeledRootedTree h₁ r₁, toUnlabeledRootedTree h₂ r₂} := rfl
        rw [unlabeledEdgeRootedTreeEquivSym2_symm_mk, size_toUnlabeledEdgeRootedTree, hm,
          Multiset.insert_eq_cons, multisetSize_cons, multisetSize_singleton,
          size_toUnlabeledRootedTree, size_toUnlabeledRootedTree, Nat.card_sum]
/-- An unlabeled edge-rooted tree is homeomorphically irreducible iff both rooted trees in
`unlabeledEdgeRootedTreeEquivMultisetTwo t` are $S$-trees. -/
theorem isHomeomorphicallyIrreducible_unlabeledEdgeRootedTreeEquivMultisetTwo_iff
    (t : UnlabeledEdgeRootedTree) :
    t.toUnlabeledTree.IsHomeomorphicallyIrreducible ↔
      ∀ s ∈ (unlabeledEdgeRootedTreeEquivMultisetTwo t).1, s.IsSTree := by
  obtain ⟨z, rfl⟩ := unlabeledEdgeRootedTreeEquivSym2.symm.surjective t
  rw [unlabeledEdgeRootedTreeEquivMultisetTwo_def, Equiv.trans_apply, Equiv.apply_symm_apply]
  induction z using Sym2.ind with | _ t₁ t₂ =>
    induction t₁ using UnlabeledRootedTree.ind with | mk _ h₁ r₁ =>
      induction t₂ using UnlabeledRootedTree.ind with | mk _ h₂ r₂ =>
        classical
        have hm : (Sym2.equivMultiset UnlabeledRootedTree
            s(toUnlabeledRootedTree h₁ r₁, toUnlabeledRootedTree h₂ r₂)).1 =
            {toUnlabeledRootedTree h₁ r₁, toUnlabeledRootedTree h₂ r₂} := rfl
        rw [unlabeledEdgeRootedTreeEquivSym2_symm_mk, toUnlabeledTree_toUnlabeledEdgeRootedTree,
          isHomeomorphicallyIrreducible_toUnlabeledTree,
          isHomeomorphicallyIrreducible_iff_degree_ne_two,
          forall_degree_ne_two_joinRootedTrees_iff h₁ h₂ r₁ r₂, hm]
        simp [isSTree_toUnlabeledRootedTree]

/-- **Homeomorphically irreducible vertex-edge-rooted decomposition**: canonical bijection between
unlabeled homeomorphically irreducible vertex-edge-rooted trees and ordered pairs of unlabeled
$S$-trees. -/
noncomputable def unlabeledHIVertexEdgeRootedTreeEquivProd :
    {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ≃
      UnlabeledSTree × UnlabeledSTree where
  toFun t :=
    let h := (isHomeomorphicallyIrreducible_unlabeledVertexEdgeRootedTreeEquivProd_iff t.1).mp t.2
    (⟨(unlabeledVertexEdgeRootedTreeEquivProd t.1).1, h.1⟩,
      ⟨(unlabeledVertexEdgeRootedTreeEquivProd t.1).2, h.2⟩)
  invFun p := ⟨unlabeledVertexEdgeRootedTreeEquivProd.symm (p.1.1, p.2.1), by
    rw [isHomeomorphicallyIrreducible_unlabeledVertexEdgeRootedTreeEquivProd_iff,
      Equiv.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩⟩
  left_inv t := Subtype.ext (unlabeledVertexEdgeRootedTreeEquivProd.symm_apply_apply t.1)
  right_inv := fun ⟨s₁, s₂⟩ ↦ by
    have h := unlabeledVertexEdgeRootedTreeEquivProd.apply_symm_apply (s₁.1, s₂.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
@[simp] theorem fst_val_unlabeledHIVertexEdgeRootedTreeEquivProd
    (t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    (unlabeledHIVertexEdgeRootedTreeEquivProd t).1.1 =
      (unlabeledVertexEdgeRootedTreeEquivProd t.1).1 := rfl
@[simp] theorem snd_val_unlabeledHIVertexEdgeRootedTreeEquivProd
    (t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    (unlabeledHIVertexEdgeRootedTreeEquivProd t).2.1 =
      (unlabeledVertexEdgeRootedTreeEquivProd t.1).2 := rfl
/-- Size preservation for `unlabeledHIVertexEdgeRootedTreeEquivProd`. -/
theorem size_unlabeledHIVertexEdgeRootedTreeEquivProd
    (t : {t : UnlabeledVertexEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    t.1.size = (unlabeledHIVertexEdgeRootedTreeEquivProd t).1.size +
      (unlabeledHIVertexEdgeRootedTreeEquivProd t).2.size :=
  size_unlabeledVertexEdgeRootedTreeEquivProd t.1

private theorem map_val_pmap_stree (m : Multiset UnlabeledRootedTree) (hm : ∀ s ∈ m, s.IsSTree) :
    (m.pmap (fun s hs ↦ (⟨s, hs⟩ : UnlabeledSTree)) hm).map Subtype.val = m := by
  rw [Multiset.map_pmap, Multiset.pmap_eq_map _ _ _, Multiset.map_id']
/-- **Homeomorphically irreducible edge-rooted decomposition**: canonical bijection between
unlabeled homeomorphically irreducible edge-rooted trees and $2$-element multisets of unlabeled
$S$-trees. -/
noncomputable def unlabeledHIEdgeRootedTreeEquivMultisetTwo :
    {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ≃
      {m : Multiset UnlabeledSTree // m.card = 2} where
  toFun t :=
    let h := (isHomeomorphicallyIrreducible_unlabeledEdgeRootedTreeEquivMultisetTwo_iff t.1).mp t.2
    ⟨(unlabeledEdgeRootedTreeEquivMultisetTwo t.1).1.pmap (fun s hs ↦ ⟨s, hs⟩) h, by
      rw [Multiset.card_pmap]; exact (unlabeledEdgeRootedTreeEquivMultisetTwo t.1).2⟩
  invFun m := ⟨unlabeledEdgeRootedTreeEquivMultisetTwo.symm
      ⟨m.1.map Subtype.val, by rw [Multiset.card_map]; exact m.2⟩, by
    rw [isHomeomorphicallyIrreducible_unlabeledEdgeRootedTreeEquivMultisetTwo_iff,
      Equiv.apply_symm_apply]; intro s hs; obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hs; exact u.2⟩
  left_inv t := Subtype.ext <| unlabeledEdgeRootedTreeEquivMultisetTwo.injective <| by
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (map_val_pmap_stree _ _)
  right_inv m := by
    apply Subtype.ext; dsimp only
    have heq : (unlabeledEdgeRootedTreeEquivMultisetTwo
        (unlabeledEdgeRootedTreeEquivMultisetTwo.symm
          ⟨m.1.map Subtype.val, by rw [Multiset.card_map]; exact m.2⟩)).1 = m.1.map Subtype.val :=
      congrArg Subtype.val (unlabeledEdgeRootedTreeEquivMultisetTwo.apply_symm_apply _)
    generalize_proofs _ hp; revert hp; rw [heq]; intro hp
    exact Multiset.map_injective Subtype.val_injective (map_val_pmap_stree _ _)
@[simp] theorem map_val_unlabeledHIEdgeRootedTreeEquivMultisetTwo
    (t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    (unlabeledHIEdgeRootedTreeEquivMultisetTwo t).1.map Subtype.val =
      (unlabeledEdgeRootedTreeEquivMultisetTwo t.1).1 := map_val_pmap_stree _ _
/-- Size preservation for `unlabeledHIEdgeRootedTreeEquivMultisetTwo`. -/
theorem size_unlabeledHIEdgeRootedTreeEquivMultisetTwo
    (t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    t.1.size = multisetSize UnlabeledSTree.size
      (unlabeledHIEdgeRootedTreeEquivMultisetTwo t).1 := by
  rw [size_unlabeledEdgeRootedTreeEquivMultisetTwo t.1, multisetSize_def, multisetSize_def,
    ← map_val_unlabeledHIEdgeRootedTreeEquivMultisetTwo t, Multiset.map_map]; rfl

/-- **Characterization of vertex-rooted homeomorphically irreducible trees**: an unlabeled
vertex-rooted tree has homeomorphically irreducible underlying tree iff its child-sector multiset
has cardinality different from $2$ and every child-sector subtree is an $S$-tree. -/
theorem UnlabeledRootedTree.isHomeomorphicallyIrreducible_toUnlabeledTree_iff
    (t : UnlabeledRootedTree) :
    t.toUnlabeledTree.IsHomeomorphicallyIrreducible ↔
      (unlabeledRootedTreeEquivMultiset t).card ≠ 2 ∧
        ∀ s ∈ unlabeledRootedTreeEquivMultiset t, s.IsSTree := by
  induction t using UnlabeledRootedTree.ind with | mk T hT o =>
    classical
    rw [toUnlabeledTree_toUnlabeledRootedTree, isHomeomorphicallyIrreducible_toUnlabeledTree,
      isHomeomorphicallyIrreducible_iff_degree_ne_two,
      card_unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree, card_childrenFinset_self hT o]
    have hsplit : (∀ v : Fin _, T.degree v ≠ 2) ↔
        T.degree o ≠ 2 ∧ ∀ v : Fin _, v ≠ o → T.degree v ≠ 2 :=
      ⟨fun h ↦ ⟨h o, fun v _ ↦ h v⟩,
        fun ⟨ho, hne⟩ v ↦ if hv : v = o then by rw [hv]; exact ho else hne v hv⟩
    rw [hsplit]; refine and_congr_right' ?_
    have hnonroot : (∀ v : Fin _, v ≠ o → T.degree v ≠ 2) ↔
        ∀ v : Fin _, v ≠ o → ¬ ∃! w : Fin _, hT.IsChild o v w :=
      forall_congr' fun v ↦ imp_congr_right fun hv ↦ by
        rw [← card_childrenFinset_add_one_eq_degree hT hv,
          show (hT.childrenFinset o v).card + 1 ≠ 2 ↔ (hT.childrenFinset o v).card ≠ 1 by omega]
        refine not_congr ?_; rw [Finset.card_eq_one]
        simp_rw [Finset.eq_singleton_iff_unique_mem, hT.mem_childrenFinset_iff]; rfl
    have hsec : ∀ (c : hT.children o o) (x : hT.sector o c.1),
        (∃! y, (hT.isTree_sectorGraph o c.1).IsChild (hT.sectorRoot o c.1) x y) ↔
          (∃! w, hT.IsChild o x.1 w) := fun c x ↦
      ⟨fun ⟨y, hxy, huniq⟩ ↦ ⟨y.1, hT.isChild_sectorGraph_iff.mp hxy, fun w hw ↦
          congrArg Subtype.val (huniq ⟨w, hT.isAncestor_trans x.2 hw.isAncestor⟩
            (hT.isChild_sectorGraph_iff.mpr hw))⟩,
        fun ⟨w, hxw, huniq⟩ ↦ ⟨⟨w, hT.isAncestor_trans x.2 hxw.isAncestor⟩,
          hT.isChild_sectorGraph_iff.mpr hxw,
          fun y hy ↦ Subtype.ext (huniq y.1 (hT.isChild_sectorGraph_iff.mp hy))⟩⟩
    have hsectors : (∀ v : Fin _, v ≠ o → ¬ ∃! w : Fin _, hT.IsChild o v w) ↔
        ∀ c : hT.children o o, Papers.arxiv_2305_03157.IsSTree
          (hT.isTree_sectorGraph o c.1) (hT.sectorRoot o c.1) :=
      ⟨fun h c x hx ↦ h x.1 (fun hxo ↦ hT.notMem_sector_of_isChild c.2
          (by have hm := x.2; rwa [hxo] at hm)) ((hsec c x).mp hx), fun hs v hv ↦ by
        let p := (hT.sigmaChildrenSectorEquiv o o).symm ⟨v, hT.isAncestor_root o v, hv⟩
        have hp : p.2.1 = v := hT.sigmaChildrenSectorEquiv_symm_snd_val o o _
        rw [← hp, ← hsec p.1 p.2]; exact hs p.1 p.2⟩
    rw [hnonroot, hsectors, unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, isSTree_toUnlabeledRootedTree]

/-- **Homeomorphically irreducible vertex-rooted decomposition**: canonical bijection between
unlabeled homeomorphically irreducible vertex-rooted trees and multisets of unlabeled $S$-trees of
cardinality different from $2$. -/
noncomputable def unlabeledHIRootedTreeEquivMultiset :
    {t : UnlabeledRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ≃
      {m : Multiset UnlabeledSTree // m.card ≠ 2} where
  toFun t :=
    let h := (UnlabeledRootedTree.isHomeomorphicallyIrreducible_toUnlabeledTree_iff t.1).mp t.2
    ⟨(unlabeledRootedTreeEquivMultiset t.1).pmap (fun s hs ↦ ⟨s, hs⟩) h.2, by
      rw [Multiset.card_pmap]; exact h.1⟩
  invFun m := ⟨unlabeledRootedTreeEquivMultiset.symm (m.1.map Subtype.val), by
    rw [UnlabeledRootedTree.isHomeomorphicallyIrreducible_toUnlabeledTree_iff,
      unlabeledRootedTreeEquivMultiset.apply_symm_apply, Multiset.card_map]
    refine ⟨m.2, fun s hs ↦ ?_⟩; obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hs; exact u.2⟩
  left_inv t := Subtype.ext <| unlabeledRootedTreeEquivMultiset.injective <| by
    rw [Equiv.apply_symm_apply]; exact map_val_pmap_stree _ _
  right_inv m := by
    apply Subtype.ext; dsimp only
    have heq : unlabeledRootedTreeEquivMultiset
        (unlabeledRootedTreeEquivMultiset.symm (m.1.map Subtype.val)) = m.1.map Subtype.val :=
      unlabeledRootedTreeEquivMultiset.apply_symm_apply _
    generalize_proofs hp; revert hp; rw [heq]; intro hp
    exact Multiset.map_injective Subtype.val_injective (map_val_pmap_stree _ _)
@[simp] theorem map_val_unlabeledHIRootedTreeEquivMultiset
    (t : {t : UnlabeledRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    (unlabeledHIRootedTreeEquivMultiset t).1.map Subtype.val =
      unlabeledRootedTreeEquivMultiset t.1 := map_val_pmap_stree _ _
/-- **Size preservation of `unlabeledHIRootedTreeEquivMultiset`**. -/
theorem size_unlabeledHIRootedTreeEquivMultiset
    (t : {t : UnlabeledRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible}) :
    t.1.size = 1 + multisetSize UnlabeledSTree.size
      (unlabeledHIRootedTreeEquivMultiset t).1 := by
  rw [size_eq_one_add_multisetSize_decomp t.1]; congr 1
  rw [multisetSize_def, multisetSize_def,
    ← map_val_unlabeledHIRootedTreeEquivMultiset t, Multiset.map_map]; rfl
end RootEdgeDecompositions

end Papers.arxiv_2305_03157
