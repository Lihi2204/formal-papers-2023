module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navaneetha Madaparambu Rajan, "A Study of
   Abstract Elementary Classes in the context of Graphs", arXiv:2311.09801,
   https://arxiv.org/abs/2311.09801. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2311_09801.Defs

/-!
# Versions of `Forb-con(G)` (Section 5)

This module formalizes Section 5 (`main.tex:567–660`) of Navaneetha Madaparambu Rajan,
*A Study of Abstract Elementary Classes in the context of Graphs* (`arXiv:2311.09801`),
analyzing two strong substructure relations on the class `ForbCon G` of graphs having no
connected component isomorphic to a fixed connected graph `G`:

1. **Clique-closure relation** (Definition 5.1, Propositions 5.2–5.6): `M ⪯ N` iff every
   clique embedded in `G` meeting `M` lies inside `M`. Satisfies isomorphism closure,
   partial order, JEP, strong coherence, Tarski–Vaught chain union, and smoothness.
2. **Component-closure relation** (Definition 5.7, Propositions 5.8–5.11): `M ⪯ N` iff every
   connected component of `M` embedded in `G` is a connected component of `N`. Satisfies
   isomorphism closure, partial order, JEP, strong coherence, Tarski–Vaught chain union, and
   smoothness.

All declarations live strictly in `namespace Papers.arxiv_2311_09801`.
-/

namespace Papers.arxiv_2311_09801

public section

open SimpleGraph

universe u

/-! ## Private Graph-Isomorphism and Component Helpers -/

private def isoComp {V W : Type*} {M : SimpleGraph V} {N : SimpleGraph W}
    (e : M ≃g N) (C : M.ConnectedComponent) :
    C.toSimpleGraph ≃g (e.connectedComponentEquiv C).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp e C
  map_rel_iff' := e.map_rel_iff

private def isoInduceImage {V W : Type*} {M : SimpleGraph V} {N : SimpleGraph W}
    (e : M ≃g N) (S : Set V) : M.induce S ≃g N.induce (e '' S) where
  toEquiv :=
    { toFun := fun x => ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := e.map_rel_iff

private noncomputable def isoInduceRange {V W : Type*} {M : SimpleGraph V} {N : SimpleGraph W}
    (f : M ↪g N) : M ≃g N.induce (Set.range f) where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨f x, x, rfl⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  map_rel_iff' := f.map_rel_iff

private def isoInduceUniv {V : Type*} (M : SimpleGraph V) : M ≃g M.induce Set.univ where
  toEquiv :=
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private def isoInduceInduce {V : Type*} (N : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    (N.induce T).induce {x : T | (x : V) ∈ S} ≃g N.induce S where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hST x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private noncomputable def isoCompOfEmbEq {V W : Type*} {M : SimpleGraph V} {N : SimpleGraph W}
    (f : M ↪g N) (C : M.ConnectedComponent) (D : N.ConnectedComponent)
    (h : D.supp = f '' C.supp) : C.toSimpleGraph ≃g D.toSimpleGraph where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨f x.1, (Set.ext_iff.1 h (f x.1)).2 ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun _ _ hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)),
     fun ⟨w, hw⟩ => by
       rcases (Set.ext_iff.1 h w).1 hw with ⟨x, hx, rfl⟩
       exact ⟨⟨x, hx⟩, rfl⟩⟩
  map_rel_iff' := f.map_rel_iff

private def embCompOfEmbSubset {V W : Type*} {M : SimpleGraph V} {N : SimpleGraph W}
    (f : M ↪g N) (C : M.ConnectedComponent) (D : N.ConnectedComponent)
    (h : f '' C.supp ⊆ D.supp) : C.toSimpleGraph ↪g D.toSimpleGraph where
  toFun x := ⟨f x.1, h ⟨x.1, x.2, rfl⟩⟩
  inj' _ _ hxy := Subtype.ext (f.injective (congrArg Subtype.val hxy))
  map_rel_iff' := f.map_rel_iff


/-! ## Shared Class `ForbCon` -/

/-- The class `Forb-con(G)` of graphs whose connected components are all non-isomorphic to `G`
(Section 5, Definitions 5.1 and 5.7, `main.tex:571,623`). -/
def ForbCon (G : GraphModel.{u}) {V : Type u} (M : SimpleGraph V) : Prop :=
  ∀ C : M.ConnectedComponent, IsEmpty (C.toSimpleGraph ≃g G.graph)

lemma forbCon_def (G : GraphModel.{u}) {V : Type u} (M : SimpleGraph V) :
    ForbCon G M = (∀ C : M.ConnectedComponent, IsEmpty (C.toSimpleGraph ≃g G.graph)) := by
  rfl

@[simp]
lemma forbCon_iff {G : GraphModel.{u}} {V : Type u} {M : SimpleGraph V} :
    ForbCon G M ↔ ∀ C : M.ConnectedComponent, IsEmpty (C.toSimpleGraph ≃g G.graph) := by
  rfl

/-- `ForbCon G` is closed under graph isomorphism. -/
lemma forbCon_iso {G : GraphModel.{u}} {V W : Type u} {M : SimpleGraph V} {N : SimpleGraph W}
    (hM : ForbCon G M) (e : M ≃g N) : ForbCon G N := by
  intro D
  refine ⟨fun φ => ?_⟩
  let C : M.ConnectedComponent := e.connectedComponentEquiv.symm D
  have hC : e.connectedComponentEquiv C = D := e.connectedComponentEquiv.apply_symm_apply D
  have hψ : C.toSimpleGraph ≃g D.toSimpleGraph := by
    rw [← hC]
    exact isoComp e C
  exact (hM C).false (hψ.trans φ)

private lemma sum_reachable_inl {V₁ V₂ : Type*} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    {x : V₁} {z : V₁ ⊕ V₂} :
    (M₁ ⊕g M₂).Reachable (Sum.inl x) z ↔ ∃ y : V₁, z = Sum.inl y ∧ M₁.Reachable x y := by
  constructor
  · rintro ⟨p⟩
    have haux : ∀ {a b : V₁ ⊕ V₂}, (M₁ ⊕g M₂).Walk a b →
        ∀ x : V₁, a = Sum.inl x → ∃ y : V₁, b = Sum.inl y ∧ M₁.Reachable x y := by
      intro a b q
      induction q with
      | nil =>
        rintro x rfl
        exact ⟨x, rfl, Reachable.refl x⟩
      | @cons u v w hadj q ih =>
        rintro x rfl
        cases v with
        | inl y =>
          have hxy : M₁.Adj x y := hadj
          rcases ih y rfl with ⟨z', hz', hyz'⟩
          exact ⟨z', hz', hxy.reachable.trans hyz'⟩
        | inr y =>
          simp at hadj
    exact haux p x rfl
  · rintro ⟨y, rfl, hxy⟩
    exact hxy.map Embedding.sumInl.toHom

private lemma sum_reachable_inr {V₁ V₂ : Type*} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    {x : V₂} {z : V₁ ⊕ V₂} :
    (M₁ ⊕g M₂).Reachable (Sum.inr x) z ↔ ∃ y : V₂, z = Sum.inr y ∧ M₂.Reachable x y := by
  constructor
  · rintro ⟨p⟩
    have haux : ∀ {a b : V₁ ⊕ V₂}, (M₁ ⊕g M₂).Walk a b →
        ∀ x : V₂, a = Sum.inr x → ∃ y : V₂, b = Sum.inr y ∧ M₂.Reachable x y := by
      intro a b q
      induction q with
      | nil =>
        rintro x rfl
        exact ⟨x, rfl, Reachable.refl x⟩
      | @cons u v w hadj q ih =>
        rintro x rfl
        cases v with
        | inl y =>
          simp at hadj
        | inr y =>
          have hxy : M₂.Adj x y := hadj
          rcases ih y rfl with ⟨z', hz', hyz'⟩
          exact ⟨z', hz', hxy.reachable.trans hyz'⟩
    exact haux p x rfl
  · rintro ⟨y, rfl, hxy⟩
    exact hxy.map Embedding.sumInr.toHom

private lemma forbCon_sum {G : GraphModel.{u}} {V₁ V₂ : Type u}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (h₁ : ForbCon G M₁) (h₂ : ForbCon G M₂) : ForbCon G (M₁ ⊕g M₂) := by
  intro C
  rcases C.nonempty_supp with ⟨z, hz⟩
  cases z with
  | inl x =>
    let D : M₁.ConnectedComponent := M₁.connectedComponentMk x
    have hsupp : C.supp = (Embedding.sumInl (G := M₁) (H := M₂)) '' D.supp := by
      ext w
      constructor
      · intro hw
        have hr : (M₁ ⊕g M₂).Reachable (Sum.inl x) w := C.reachable_of_mem_supp hz hw
        rcases (sum_reachable_inl.1 hr) with ⟨y, rfl, hxy⟩
        exact ⟨y, ConnectedComponent.sound hxy.symm, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hxy : M₁.Reachable x y := ConnectedComponent.exact hy.symm
        have hr : (M₁ ⊕g M₂).Reachable (Sum.inl x) (Sum.inl y) :=
          hxy.map Embedding.sumInl.toHom
        rw [ConnectedComponent.mem_supp_iff] at hz ⊢
        rw [← hz]
        exact ConnectedComponent.sound hr.symm
    have hiso : D.toSimpleGraph ≃g C.toSimpleGraph :=
      isoCompOfEmbEq (Embedding.sumInl (G := M₁) (H := M₂)) D C hsupp
    exact ⟨fun φ => (h₁ D).false (hiso.trans φ)⟩
  | inr x =>
    let D : M₂.ConnectedComponent := M₂.connectedComponentMk x
    have hsupp : C.supp = (Embedding.sumInr (G := M₁) (H := M₂)) '' D.supp := by
      ext w
      constructor
      · intro hw
        have hr : (M₁ ⊕g M₂).Reachable (Sum.inr x) w := C.reachable_of_mem_supp hz hw
        rcases (sum_reachable_inr.1 hr) with ⟨y, rfl, hxy⟩
        exact ⟨y, ConnectedComponent.sound hxy.symm, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hxy : M₂.Reachable x y := ConnectedComponent.exact hy.symm
        have hr : (M₁ ⊕g M₂).Reachable (Sum.inr x) (Sum.inr y) :=
          hxy.map Embedding.sumInr.toHom
        rw [ConnectedComponent.mem_supp_iff] at hz ⊢
        rw [← hz]
        exact ConnectedComponent.sound hr.symm
    have hiso : D.toSimpleGraph ≃g C.toSimpleGraph :=
      isoCompOfEmbEq (Embedding.sumInr (G := M₁) (H := M₂)) D C hsupp
    exact ⟨fun φ => (h₂ D).false (hiso.trans φ)⟩

/-! ## Version 1: Clique-Closure Relation (Definition 5.1, Propositions 5.2–5.6) -/

/-- Definition 5.1 (`main.tex:570–573`): strong substructure relation on `ForbCon G` requiring
every clique in `N` that embeds into `G` and meets `S` to be contained in `S`. -/
def ForbConCliqueStrong (G : GraphModel.{u}) {V : Type u} (N : SimpleGraph V) (S : Set V) :
    Prop :=
  ForbCon G (N.induce S) ∧ ForbCon G N ∧
    ∀ C : Set V, N.IsClique C → Nonempty (N.induce C ↪g G.graph) → (C ∩ S).Nonempty → C ⊆ S

@[simp]
lemma forbConCliqueStrong_iff {G : GraphModel.{u}} {V : Type u} {N : SimpleGraph V} {S : Set V} :
    ForbConCliqueStrong G N S ↔
      ForbCon G (N.induce S) ∧ ForbCon G N ∧
        ∀ C : Set V, N.IsClique C → Nonempty (N.induce C ↪g G.graph) →
          (C ∩ S).Nonempty → C ⊆ S := by
  rfl

/-- The graph class `(Forb-con(G), ⪯)` with the clique-closure relation of Definition 5.1. -/
def forbConCliqueClass (G : GraphModel.{u}) : GraphClass.{u} where
  mem := ForbCon G
  strong := ForbConCliqueStrong G

@[simp]
lemma forbConCliqueClass_mem {G : GraphModel.{u}} {V : Type u} {M : SimpleGraph V} :
    (forbConCliqueClass G).mem M ↔ ForbCon G M := by
  rfl

@[simp]
lemma forbConCliqueClass_strong {G : GraphModel.{u}} {V : Type u}
    {N : SimpleGraph V} {S : Set V} :
    (forbConCliqueClass G).strong N S ↔ ForbConCliqueStrong G N S := by
  rfl

/-- Axiom (1) for `(Forb-con(G), ⪯)` (clique-closure): closure under graph isomorphisms. -/
theorem isoClosed_forbConCliqueClass (G : GraphModel.{u}) :
    IsoClosed (forbConCliqueClass G) := by
  rw [isoClosed_iff]
  refine ⟨fun hM ⟨e⟩ => forbCon_iso hM e, ?_⟩
  intro V W M N S e ⟨hMS, hM, hcl⟩
  refine ⟨forbCon_iso hMS (isoInduceImage e S), forbCon_iso hM e, ?_⟩
  rintro C hC ⟨emb⟩ ⟨w, hwC, v, hvS, rfl⟩
  let C' : Set V := e ⁻¹' C
  have hC' : M.IsClique C' := by
    intro a ha b hb hab
    exact (e.map_rel_iff).1 (hC ha hb (e.injective.ne hab))
  have heC' : e '' C' = C := Set.image_preimage_eq C e.surjective
  have hiso : M.induce C' ≃g N.induce C := by
    rw [← heC']
    exact isoInduceImage e C'
  have hsub : C' ⊆ S :=
    hcl C' hC' ⟨emb.comp hiso.toEmbedding⟩ ⟨v, hwC, hvS⟩
  intro u huC
  exact ⟨e.symm u, hsub (by simpa [C'] using huC), e.apply_symm_apply u⟩

/-- Proposition 5.2 (`main.tex:576–582`): `(Forb-con(G), ⪯)` satisfies JEP via disjoint union. -/
theorem hasJEP_forbConCliqueClass (G : GraphModel.{u}) :
    HasJEP (forbConCliqueClass G) := by
  rw [hasJEP_iff]
  intro V₁ V₂ M₁ M₂ h₁ h₂
  have hsum : ForbCon G (M₁ ⊕g M₂) := forbCon_sum h₁ h₂
  refine ⟨V₁ ⊕ V₂, M₁ ⊕g M₂, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { toEmbedding := Embedding.sumInl
        mem_dom := h₁
        mem_cod := hsum
        strong_range := ?_ }
    refine ⟨forbCon_iso h₁ (isoInduceRange Embedding.sumInl), hsum, ?_⟩
    intro C hC _ ⟨z₀, hz₀C, x₀, hx₀⟩ z hzC
    by_cases hzz : z = z₀
    · exact hzz ▸ ⟨x₀, hx₀⟩
    · have hadj : (M₁ ⊕g M₂).Adj z₀ z := hC hz₀C hzC (Ne.symm hzz)
      rw [← hx₀] at hadj
      cases z with
      | inl x => exact ⟨x, rfl⟩
      | inr _ => simp at hadj
  · refine
      { toEmbedding := Embedding.sumInr
        mem_dom := h₂
        mem_cod := hsum
        strong_range := ?_ }
    refine ⟨forbCon_iso h₂ (isoInduceRange Embedding.sumInr), hsum, ?_⟩
    intro C hC _ ⟨z₀, hz₀C, y₀, hy₀⟩ z hzC
    by_cases hzz : z = z₀
    · exact hzz ▸ ⟨y₀, hy₀⟩
    · have hadj : (M₁ ⊕g M₂).Adj z₀ z := hC hz₀C hzC (Ne.symm hzz)
      rw [← hy₀] at hadj
      cases z with
      | inl _ => simp at hadj
      | inr y => exact ⟨y, rfl⟩

/-- Proposition 5.3 (`main.tex:585–591`): `(Forb-con(G), ⪯)` satisfies transitivity. -/
theorem trans_forbConCliqueClass (G : GraphModel.{u}) :
    ∀ {V : Type u} {N : SimpleGraph V} {S T : Set V},
      S ⊆ T →
      (forbConCliqueClass G).strong (N.induce T) {x : T | (x : V) ∈ S} →
      (forbConCliqueClass G).strong N T →
      (forbConCliqueClass G).strong N S := by
  intro V N S T hST ⟨hS', _, hcl₁⟩ ⟨_, hN, hcl₂⟩
  refine ⟨forbCon_iso hS' (isoInduceInduce N hST), hN, ?_⟩
  intro C hC ⟨emb⟩ ⟨v, hvC, hvS⟩
  have hCT : C ⊆ T := hcl₂ C hC ⟨emb⟩ ⟨v, hvC, hST hvS⟩
  let C' : Set T := {x : T | (x : V) ∈ C}
  have hC' : (N.induce T).IsClique C' := by
    intro a ha b hb hab
    exact hC ha hb (Subtype.coe_ne_coe.mpr hab)
  have hiso : (N.induce T).induce C' ≃g N.induce C := isoInduceInduce N hCT
  have hsub : C' ⊆ {x : T | (x : V) ∈ S} :=
    hcl₁ C' hC' ⟨emb.comp hiso.toEmbedding⟩ ⟨⟨v, hST hvS⟩, hvC, hvS⟩
  intro u huC
  exact hsub (show (⟨u, hCT huC⟩ : T) ∈ C' from huC)

/-- Axiom (2) for `(Forb-con(G), ⪯)` (clique-closure): `⪯` is a strong partial order. -/
theorem isStrongPartialOrder_forbConCliqueClass (G : GraphModel.{u}) :
    IsStrongPartialOrder (forbConCliqueClass G) := by
  rw [isStrongPartialOrder_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_, fun hST h₁ h₂ => trans_forbConCliqueClass G hST h₁ h₂⟩
  intro V N hN
  exact ⟨forbCon_iso hN (isoInduceUniv N), hN, fun _ _ _ _ => Set.subset_univ _⟩

/-- Proposition 5.4 (`main.tex:593–599`): `(Forb-con(G), ⪯)` satisfies strong coherence. -/
theorem strongCoherence_forbConCliqueClass (G : GraphModel.{u}) :
    StrongCoherence (forbConCliqueClass G) := by
  rw [strongCoherence_iff]
  intro V N S T hST hT ⟨hNS, _, hcl⟩
  refine ⟨forbCon_iso hNS (isoInduceInduce N hST).symm, hT, ?_⟩
  intro C hC ⟨emb⟩ ⟨x, hxC, hxS⟩
  let C' : Set V := Subtype.val '' C
  have hC' : N.IsClique C' := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hC ha hb (fun h => hab (congrArg Subtype.val h))
  have hC'T : C' ⊆ T := by
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  have hC'eq : {y : T | (y : V) ∈ C'} = C := by
    ext y
    constructor
    · rintro ⟨a, ha, hay⟩
      exact Subtype.ext hay ▸ ha
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hiso : N.induce C' ≃g (N.induce T).induce C := by
    rw [← hC'eq]
    exact (isoInduceInduce N hC'T).symm
  have hsub : C' ⊆ S := hcl C' hC' ⟨emb.comp hiso.toEmbedding⟩ ⟨x.1, ⟨x, hxC, rfl⟩, hxS⟩
  intro y hyC
  exact hsub ⟨y, hyC, rfl⟩

/-- Axiom (4) for `(Forb-con(G), ⪯)` (clique-closure): coherence follows from strong coherence. -/
theorem coherence_forbConCliqueClass (G : GraphModel.{u}) :
    Coherence (forbConCliqueClass G) := by
  rw [coherence_iff]
  exact fun hST hS hT => strongCoherence_iff.1 (strongCoherence_forbConCliqueClass G) hST hT.1 hS

private lemma clique_no_crossing_edge {G : GraphModel.{u}} {V : Type u}
    {N : SimpleGraph V} {S : Set V}
    (hEdge : ∃ u v : G.V, G.graph.Adj u v)
    (hstrong : ForbConCliqueStrong G N S)
    {a b : V} (ha : a ∈ S) (hab : N.Adj a b) : b ∈ S := by
  classical
  rcases hEdge with ⟨u, v, huv⟩
  let P : Set V := {a, b}
  have hP : N.IsClique P := by
    intro x hx y hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hab.symm
    · exact absurd rfl hxy
  have hne_ab : a ≠ b := hab.ne
  have hne_uv : u ≠ v := huv.ne
  let emb : N.induce P ↪g G.graph :=
    { toFun := fun x => if x.1 = a then u else v
      inj' := by
        intro x y hxy
        dsimp only at hxy
        rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
        · exact Subtype.ext (hx.trans hy.symm)
        · rw [Set.mem_singleton_iff] at hy
          simp only [hx, hy, hne_ab.symm, ↓reduceIte] at hxy
          exact absurd hxy hne_uv
        · rw [Set.mem_singleton_iff] at hx
          simp only [hx, hy, hne_ab.symm, ↓reduceIte] at hxy
          exact absurd hxy.symm hne_uv
        · rw [Set.mem_singleton_iff] at hx hy
          exact Subtype.ext (hx.trans hy.symm)
      map_rel_iff' := by
        intro x y
        change G.graph.Adj (if x.1 = a then u else v) (if y.1 = a then u else v) ↔ N.Adj x.1 y.1
        rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
        · simp only [hx, hy, ↓reduceIte, SimpleGraph.irrefl]
        · rw [Set.mem_singleton_iff] at hy
          simp only [hx, hy, hne_ab.symm, ↓reduceIte]
          exact ⟨fun _ => hab, fun _ => huv⟩
        · rw [Set.mem_singleton_iff] at hx
          simp only [hx, hy, hne_ab.symm, ↓reduceIte]
          exact ⟨fun _ => hab.symm, fun _ => huv.symm⟩
        · rw [Set.mem_singleton_iff] at hx hy
          simp only [hx, hy, hne_ab.symm, ↓reduceIte, SimpleGraph.irrefl] }
  have hsub : P ⊆ S := hstrong.2.2 P hP ⟨emb⟩ ⟨a, Or.inl rfl, ha⟩
  exact hsub (Or.inr rfl)

private lemma clique_chain_no_exit {G : GraphModel.{u}}
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (C : GraphChain (forbConCliqueClass G) ι)
    (hEdge : ∃ u v : G.V, G.graph.Adj u v)
    (i : ι) (x : (C.models i).V) {z : ChainUnionVert C}
    (hadj : (chainUnionGraph C).Adj (chainUnionOf C i x) z) :
    ∃ y : (C.models i).V, z = chainUnionOf C i y ∧ (C.models i).graph.Adj x y := by
  rcases exists_chainUnionOf C z with ⟨k, w, rfl⟩
  let j := max i k
  have hij : i ≤ j := le_max_left i k
  have hkj : k ≤ j := le_max_right i k
  have hadj_j : (C.models j).graph.Adj (C.trans hij x) (C.trans hkj w) := by
    rw [← (chainUnionOf C j).map_rel_iff, chainUnionOf_trans, chainUnionOf_trans]
    exact hadj
  have hmem : C.trans hkj w ∈ Set.range (C.trans hij) :=
    clique_no_crossing_edge hEdge (C.trans_strong hij) ⟨x, rfl⟩ hadj_j
  rcases hmem with ⟨y, hy⟩
  refine ⟨y, ?_, ?_⟩
  · rw [← chainUnionOf_trans C hkj w, ← hy, chainUnionOf_trans C hij y]
  · rw [← (C.trans hij).map_rel_iff, hy]
    exact hadj_j

private lemma forbCon_chainUnion_clique {G : GraphModel.{u}} (hG : G.graph.Connected)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (C : GraphChain (forbConCliqueClass G) ι) :
    ForbCon G (chainUnionGraph C) := by
  rcases subsingleton_or_nontrivial G.V with hsub | hnt
  · intro K
    refine ⟨fun φ => ?_⟩
    rcases K.nonempty_supp with ⟨z₀, hz₀⟩
    rcases exists_chainUnionOf C z₀ with ⟨i, x₀, rfl⟩
    by_cases hnbr : ∃ y : (C.models i).V, (C.models i).graph.Adj x₀ y
    · rcases hnbr with ⟨y, hxy⟩
      have hadj : (chainUnionGraph C).Adj (chainUnionOf C i x₀) (chainUnionOf C i y) :=
        (chainUnionOf C i).map_rel_iff.2 hxy
      have hyK : chainUnionOf C i y ∈ K.supp := K.mem_supp_of_adj_mem_supp hz₀ hadj
      have hsubK : Subsingleton K := φ.toEquiv.subsingleton
      have heq : (⟨chainUnionOf C i x₀, hz₀⟩ : K) = ⟨chainUnionOf C i y, hyK⟩ :=
        Subsingleton.elim _ _
      exact hadj.ne (congrArg Subtype.val heq)
    · push Not at hnbr
      let D : (C.models i).graph.ConnectedComponent := (C.models i).graph.connectedComponentMk x₀
      have hDsub : Subsingleton D := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have haux : ∀ {u v : (C.models i).V}, (C.models i).graph.Walk u v → u = x₀ → v = x₀ := by
          intro u v q
          induction q with
          | nil => intro h; exact h
          | @cons u' v' w' hadj' _ _ =>
            rintro rfl
            exact False.elim (hnbr v' hadj')
        rcases D.reachable_of_mem_supp ConnectedComponent.connectedComponentMk_mem a.2 with ⟨pa⟩
        rcases D.reachable_of_mem_supp ConnectedComponent.connectedComponentMk_mem b.2 with ⟨pb⟩
        exact (haux pa rfl).trans (haux pb rfl).symm
      let ψ : D.toSimpleGraph ≃g G.graph :=
        { toEquiv :=
            { toFun := fun _ => hG.nonempty.some
              invFun := fun _ => ⟨x₀, rfl⟩
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ }
          map_rel_iff' := by
            intro a b
            have hab : a = b := Subsingleton.elim a b
            subst hab
            simp only [SimpleGraph.irrefl] }
      exact (C.mem_models i D).false ψ
  · rcases hnt.exists_pair_ne with ⟨g₁, g₂, hne⟩
    rcases hG.preconnected g₁ g₂ with ⟨p⟩
    have hEdge : ∃ u v : G.V, G.graph.Adj u v := by
      cases p with
      | nil => exact absurd rfl hne
      | cons hadj _ => exact ⟨_, _, hadj⟩
    intro K
    refine ⟨fun φ => ?_⟩
    rcases K.nonempty_supp with ⟨z₀, hz₀⟩
    rcases exists_chainUnionOf C z₀ with ⟨i, x₀, rfl⟩
    let D : (C.models i).graph.ConnectedComponent := (C.models i).graph.connectedComponentMk x₀
    have hsupp : K.supp = chainUnionOf C i '' D.supp := by
      ext z
      constructor
      · intro hz
        rcases K.reachable_of_mem_supp hz₀ hz with ⟨p⟩
        have hwalk : ∀ {a b : ChainUnionVert C}, (chainUnionGraph C).Walk a b →
            ∀ x : (C.models i).V, a = chainUnionOf C i x →
              ∃ y : (C.models i).V, b = chainUnionOf C i y ∧ (C.models i).graph.Reachable x y := by
          intro a b q
          induction q with
          | nil =>
            rintro x rfl
            exact ⟨x, rfl, Reachable.refl x⟩
          | @cons u v w hadj q ih =>
            rintro x rfl
            rcases clique_chain_no_exit C hEdge i x hadj with ⟨y, rfl, hxy⟩
            rcases ih y rfl with ⟨y', rfl, hyy'⟩
            exact ⟨y', rfl, hxy.reachable.trans hyy'⟩
        rcases hwalk p x₀ rfl with ⟨y, rfl, hxy⟩
        exact ⟨y, ConnectedComponent.sound hxy.symm, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hxy : (C.models i).graph.Reachable x₀ y := ConnectedComponent.exact hy.symm
        have hr : (chainUnionGraph C).Reachable (chainUnionOf C i x₀) (chainUnionOf C i y) :=
          hxy.map (chainUnionOf C i).toHom
        rw [ConnectedComponent.mem_supp_iff] at hz₀ ⊢
        rw [← hz₀]
        exact ConnectedComponent.sound hr.symm
    have hiso : D.toSimpleGraph ≃g K.toSimpleGraph := isoCompOfEmbEq (chainUnionOf C i) D K hsupp
    exact (C.mem_models i D).false (hiso.trans φ)

/-- Proposition 5.5 (`main.tex:601–607`): `(Forb-con(G), ⪯)` satisfies Axiom (3)(a)
(Tarski–Vaught union of increasing continuous chains) when `G` is connected. -/
theorem tarskiVaughtUnion_forbConCliqueClass (G : GraphModel.{u}) (hG : G.graph.Connected) :
    TarskiVaughtUnion (forbConCliqueClass G) := by
  rw [tarskiVaughtUnion_iff]
  intro ι _ _ _ C
  have hUnion : ForbCon G (chainUnionGraph C) := forbCon_chainUnion_clique hG C
  refine ⟨hUnion, ?_⟩
  let i₀ := chainMinIdx ι
  refine ⟨forbCon_iso (C.mem_models i₀) (isoInduceRange (chainUnionOf C i₀)), hUnion, ?_⟩
  intro K hK ⟨emb⟩ ⟨z₀, hz₀K, x₀, hx₀⟩ z hzK
  by_cases hzz : z = z₀
  · exact hzz ▸ ⟨x₀, hx₀⟩
  · rcases exists_chainUnionOf C z with ⟨i, y, rfl⟩
    have hle : i₀ ≤ i := chainMinIdx_le i
    let x' : (C.models i).V := C.trans hle x₀
    have hx' : chainUnionOf C i x' = z₀ := by
      rw [chainUnionOf_trans C hle x₀, hx₀]
    have hadj : (C.models i).graph.Adj x' y := by
      rw [← (chainUnionOf C i).map_rel_iff, hx']
      exact hK hz₀K hzK (Ne.symm hzz)
    let P : Set (C.models i).V := {x', y}
    have hP : (C.models i).graph.IsClique P := by
      intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab
    let fP : (C.models i).graph.induce P ↪g (chainUnionGraph C).induce K :=
      { toFun := fun a => ⟨chainUnionOf C i a.1, by
          rcases a.2 with h | h
          · rw [h, hx']; exact hz₀K
          · rw [h]; exact hzK⟩
        inj' := fun _ _ h => Subtype.ext ((chainUnionOf C i).injective (congrArg Subtype.val h))
        map_rel_iff' := (chainUnionOf C i).map_rel_iff }
    have hsub : P ⊆ Set.range (C.trans hle) :=
      (C.trans_strong hle).2.2 P hP ⟨emb.comp fP⟩ ⟨x', Or.inl rfl, x₀, rfl⟩
    rcases hsub (Or.inr rfl) with ⟨x₁, hx₁⟩
    exact ⟨x₁, by rw [← chainUnionOf_trans C hle x₁, hx₁]⟩

/-- Proposition 5.6 (`main.tex:610–617`): `(Forb-con(G), ⪯)` satisfies smoothness when `G` is
connected. -/
theorem smoothness_forbConCliqueClass (G : GraphModel.{u}) (hG : G.graph.Connected) :
    Smoothness (forbConCliqueClass G) := by
  rw [smoothness_iff]
  intro ι _ _ _ C W N g hcompat hN hstrong
  have hUnion : ForbCon G (chainUnionGraph C) := forbCon_chainUnion_clique hG C
  let f := chainUnionLift C g hcompat
  refine ⟨forbCon_iso hUnion (isoInduceRange f), hN, ?_⟩
  intro K hK hEmb ⟨w, hwK, hwRange⟩
  rw [range_chainUnionLift] at hwRange
  rcases Set.mem_iUnion.1 hwRange with ⟨i, hwi⟩
  have hsub : K ⊆ Set.range (g i) := (hstrong i).2.2 K hK hEmb ⟨w, hwK, hwi⟩
  intro u huK
  rw [range_chainUnionLift]
  exact Set.mem_iUnion.2 ⟨i, hsub huK⟩

/-! ## Version 2: Component-Closure Relation (Definition 5.7, Propositions 5.8–5.11) -/

/-- Definition 5.7 (`main.tex:622–624`): strong substructure relation on `ForbCon G` requiring
every connected component of `N.induce S` that embeds into `G` to be a connected component of
`N`. -/
def ForbConCompStrong (G : GraphModel.{u}) {V : Type u} (N : SimpleGraph V) (S : Set V) : Prop :=
  ForbCon G (N.induce S) ∧ ForbCon G N ∧
    ∀ C : (N.induce S).ConnectedComponent, Nonempty (C.toSimpleGraph ↪g G.graph) →
      ∃ C' : N.ConnectedComponent, C'.supp = Subtype.val '' C.supp

@[simp]
lemma forbConCompStrong_iff {G : GraphModel.{u}} {V : Type u} {N : SimpleGraph V} {S : Set V} :
    ForbConCompStrong G N S ↔
      ForbCon G (N.induce S) ∧ ForbCon G N ∧
        ∀ C : (N.induce S).ConnectedComponent, Nonempty (C.toSimpleGraph ↪g G.graph) →
          ∃ C' : N.ConnectedComponent, C'.supp = Subtype.val '' C.supp := by
  rfl

/-- The graph class `(Forb-con(G), ⪯)` with the component-closure relation of Definition 5.7. -/
def forbConCompClass (G : GraphModel.{u}) : GraphClass.{u} where
  mem := ForbCon G
  strong := ForbConCompStrong G

@[simp]
lemma forbConCompClass_mem {G : GraphModel.{u}} {V : Type u} {M : SimpleGraph V} :
    (forbConCompClass G).mem M ↔ ForbCon G M := by
  rfl

@[simp]
lemma forbConCompClass_strong {G : GraphModel.{u}} {V : Type u}
    {N : SimpleGraph V} {S : Set V} :
    (forbConCompClass G).strong N S ↔ ForbConCompStrong G N S := by
  rfl

/-- A connected component `C` of `N.induce S` is a connected component of `N` if and only if
no edge of `N` leaves `C` to a vertex outside `S`. -/
lemma exists_comp_eq_image_iff {V : Type*} {N : SimpleGraph V} {S : Set V}
    (C : (N.induce S).ConnectedComponent) :
    (∃ C' : N.ConnectedComponent, C'.supp = Subtype.val '' C.supp) ↔
      ∀ x ∈ C.supp, ∀ y : V, N.Adj x.1 y → y ∈ S := by
  constructor
  · rintro ⟨C', hC'⟩ x hx y hxy
    have hx' : x.1 ∈ C'.supp := hC' ▸ ⟨x, hx, rfl⟩
    have hy' : y ∈ C'.supp := C'.mem_supp_of_adj_mem_supp hx' hxy
    rcases hC' ▸ hy' with ⟨z, _, rfl⟩
    exact z.2
  · intro hno
    rcases C.nonempty_supp with ⟨x₀, hx₀⟩
    refine ⟨N.connectedComponentMk x₀.1, ?_⟩
    ext v
    constructor
    · intro hv
      have hr : N.Reachable x₀.1 v := ConnectedComponent.exact hv.symm
      rcases hr with ⟨p⟩
      have hwalk : ∀ {a b : V}, N.Walk a b →
          (∃ x ∈ C.supp, x.1 = a) → ∃ y ∈ C.supp, y.1 = b := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons u w z hadj q ih =>
          rintro ⟨x, hx, rfl⟩
          have hwS : w ∈ S := hno x hx w hadj
          have hwC : (⟨w, hwS⟩ : S) ∈ C.supp := C.mem_supp_of_adj_mem_supp hx hadj
          exact ih ⟨⟨w, hwS⟩, hwC, rfl⟩
      exact hwalk p ⟨x₀, hx₀, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hrS : (N.induce S).Reachable x₀ x := C.reachable_of_mem_supp hx₀ hx
      have hrN : N.Reachable x₀.1 x.1 := by
        simpa [induceEmb_apply] using hrS.map (induceEmb N S).toHom
      exact ConnectedComponent.sound hrN.symm

/-- Axiom (1) for `(Forb-con(G), ⪯)` (component-closure): closure under graph isomorphisms. -/
theorem isoClosed_forbConCompClass (G : GraphModel.{u}) :
    IsoClosed (forbConCompClass G) := by
  rw [isoClosed_iff]
  refine ⟨fun hM ⟨e⟩ => forbCon_iso hM e, ?_⟩
  intro V W M N S e ⟨hMS, hM, hcomp⟩
  refine ⟨forbCon_iso hMS (isoInduceImage e S), forbCon_iso hM e, ?_⟩
  intro D ⟨emb⟩
  let eS : M.induce S ≃g N.induce (e '' S) := isoInduceImage e S
  let C : (M.induce S).ConnectedComponent := eS.connectedComponentEquiv.symm D
  have hCD : eS.connectedComponentEquiv C = D := eS.connectedComponentEquiv.apply_symm_apply D
  have hiso : C.toSimpleGraph ≃g D.toSimpleGraph := by
    rw [← hCD]
    exact isoComp eS C
  have hnoC : ∀ x ∈ C.supp, ∀ y : V, M.Adj x.1 y → y ∈ S :=
    (exists_comp_eq_image_iff C).1 (hcomp C ⟨emb.comp hiso.toEmbedding⟩)
  refine (exists_comp_eq_image_iff D).2 ?_
  intro y hy w hyw
  have hy' : eS.symm y ∈ C.supp := by
    have hmem : y ∈ (eS.connectedComponentEquiv C).supp := hCD.symm ▸ hy
    exact (ConnectedComponent.isoEquivSupp eS C).symm ⟨y, hmem⟩ |>.2
  have hadj : M.Adj (eS.symm y).1 (e.symm w) := by
    have h1 : e (eS.symm y).1 = y.1 := congrArg Subtype.val (eS.apply_symm_apply y)
    have h2 : e (e.symm w) = w := e.apply_symm_apply w
    exact e.map_rel_iff.1 (by rw [h1, h2]; exact hyw)
  exact ⟨e.symm w, hnoC (eS.symm y) hy' (e.symm w) hadj, e.apply_symm_apply w⟩

/-- Proposition 5.8 (`main.tex:626–632`): `(Forb-con(G), ⪯)` (component-closure) satisfies
transitivity. -/
theorem trans_forbConCompClass (G : GraphModel.{u}) :
    ∀ {V : Type u} {N : SimpleGraph V} {S T : Set V},
      S ⊆ T →
      (forbConCompClass G).strong (N.induce T) {x : T | (x : V) ∈ S} →
      (forbConCompClass G).strong N T →
      (forbConCompClass G).strong N S := by
  intro V N S T hST ⟨hS', _, hcomp₁⟩ ⟨_, hN, hcomp₂⟩
  refine ⟨forbCon_iso hS' (isoInduceInduce N hST), hN, ?_⟩
  intro C ⟨emb⟩
  let e : (N.induce T).induce {x : T | (x : V) ∈ S} ≃g N.induce S := isoInduceInduce N hST
  let C₁ : ((N.induce T).induce {x : T | (x : V) ∈ S}).ConnectedComponent :=
    e.connectedComponentEquiv.symm C
  have hC₁C : e.connectedComponentEquiv C₁ = C := e.connectedComponentEquiv.apply_symm_apply C
  have hiso₁ : C₁.toSimpleGraph ≃g C.toSimpleGraph := by
    rw [← hC₁C]
    exact isoComp e C₁
  rcases hcomp₁ C₁ ⟨emb.comp hiso₁.toEmbedding⟩ with ⟨D, hD⟩
  have hD' : D.supp = (induceEmb (N.induce T) {x : T | (x : V) ∈ S}) '' C₁.supp := by
    rw [hD]
    ext y
    simp only [Set.mem_image, induceEmb_apply]
  have hisoD : C₁.toSimpleGraph ≃g D.toSimpleGraph :=
    isoCompOfEmbEq (induceEmb (N.induce T) {x : T | (x : V) ∈ S}) C₁ D hD'
  let hisoDC : D.toSimpleGraph ≃g C.toSimpleGraph := hisoD.symm.trans hiso₁
  rcases hcomp₂ D ⟨emb.comp hisoDC.toEmbedding⟩ with ⟨C', hC'⟩
  refine ⟨C', ?_⟩
  rw [hC', hD]
  ext v
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : e x ∈ C.supp := by
      rw [← hC₁C]
      exact (ConnectedComponent.isoEquivSupp e C₁ ⟨x, hx⟩).2
    exact ⟨e x, hx', rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : e.symm y ∈ C₁.supp := by
      have hmem : y ∈ (e.connectedComponentEquiv C₁).supp := hC₁C.symm ▸ hy
      exact ((ConnectedComponent.isoEquivSupp e C₁).symm ⟨y, hmem⟩).2
    exact ⟨(e.symm y).1, ⟨e.symm y, hy', rfl⟩, rfl⟩

/-- Axiom (2) for `(Forb-con(G), ⪯)` (component-closure): `⪯` is a strong partial order. -/
theorem isStrongPartialOrder_forbConCompClass (G : GraphModel.{u}) :
    IsStrongPartialOrder (forbConCompClass G) := by
  rw [isStrongPartialOrder_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_, fun hST h₁ h₂ => trans_forbConCompClass G hST h₁ h₂⟩
  intro V N hN
  refine ⟨forbCon_iso hN (isoInduceUniv N), hN, fun C _ => ?_⟩
  exact (exists_comp_eq_image_iff C).2 (fun _ _ _ _ => trivial)

/-- Proposition 5.9 (`main.tex:634–640`): `(Forb-con(G), ⪯)` (component-closure) satisfies
strong coherence. -/
theorem strongCoherence_forbConCompClass (G : GraphModel.{u}) :
    StrongCoherence (forbConCompClass G) := by
  rw [strongCoherence_iff]
  intro V N S T hST hT ⟨hNS, _, hcomp⟩
  refine ⟨forbCon_iso hNS (isoInduceInduce N hST).symm, hT, ?_⟩
  intro C₁ ⟨emb⟩
  let e : (N.induce T).induce {x : T | (x : V) ∈ S} ≃g N.induce S := isoInduceInduce N hST
  let C : (N.induce S).ConnectedComponent := e.connectedComponentEquiv C₁
  have hiso : C.toSimpleGraph ≃g C₁.toSimpleGraph := (isoComp e C₁).symm
  have hnoC : ∀ x ∈ C.supp, ∀ y : V, N.Adj x.1 y → y ∈ S :=
    (exists_comp_eq_image_iff C).1 (hcomp C ⟨emb.comp hiso.toEmbedding⟩)
  refine (exists_comp_eq_image_iff C₁).2 ?_
  intro x hx y hxy
  have hxC : e x ∈ C.supp := (ConnectedComponent.isoEquivSupp e C₁ ⟨x, hx⟩).2
  exact hnoC (e x) hxC y.1 hxy

/-- Axiom (4) for `(Forb-con(G), ⪯)` (component-closure): coherence follows from strong
coherence. -/
theorem coherence_forbConCompClass (G : GraphModel.{u}) :
    Coherence (forbConCompClass G) := by
  rw [coherence_iff]
  exact fun hST hS hT => strongCoherence_iff.1 (strongCoherence_forbConCompClass G) hST hT.1 hS

private lemma comp_chain_no_exit {G : GraphModel.{u}}
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (C : GraphChain (forbConCompClass G) ι)
    (i : ι) (D : (C.models i).graph.ConnectedComponent)
    (hEmb : Nonempty (D.toSimpleGraph ↪g G.graph))
    {x : (C.models i).V} (hx : x ∈ D.supp) {z : ChainUnionVert C}
    (hadj : (chainUnionGraph C).Adj (chainUnionOf C i x) z) :
    ∃ y ∈ D.supp, z = chainUnionOf C i y := by
  rcases hEmb with ⟨emb⟩
  rcases exists_chainUnionOf C z with ⟨k, w, rfl⟩
  let j := max i k
  have hij : i ≤ j := le_max_left i k
  have hkj : k ≤ j := le_max_right i k
  have hadj_j : (C.models j).graph.Adj (C.trans hij x) (C.trans hkj w) := by
    rw [← (chainUnionOf C j).map_rel_iff, chainUnionOf_trans, chainUnionOf_trans]
    exact hadj
  let e : (C.models i).graph ≃g (C.models j).graph.induce (Set.range (C.trans hij)) :=
    isoInduceRange (C.trans hij)
  let Dj := e.connectedComponentEquiv D
  have hiso : Dj.toSimpleGraph ≃g D.toSimpleGraph := (isoComp e D).symm
  have hno := (exists_comp_eq_image_iff Dj).1
    ((C.trans_strong hij).2.2 Dj ⟨emb.comp hiso.toEmbedding⟩)
  have hxDj : e x ∈ Dj.supp := (ConnectedComponent.isoEquivSupp e D ⟨x, hx⟩).2
  have hmem : C.trans hkj w ∈ Set.range (C.trans hij) := hno (e x) hxDj (C.trans hkj w) hadj_j
  rcases hmem with ⟨y, hy⟩
  have hxy : (C.models i).graph.Adj x y := by
    rw [← (C.trans hij).map_rel_iff, hy]
    exact hadj_j
  refine ⟨y, D.mem_supp_of_adj_mem_supp hx hxy, ?_⟩
  rw [← chainUnionOf_trans C hkj w, ← hy, chainUnionOf_trans C hij y]

private lemma comp_chain_supp_eq {G : GraphModel.{u}}
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (C : GraphChain (forbConCompClass G) ι)
    (i : ι) (D : (C.models i).graph.ConnectedComponent)
    (hEmb : Nonempty (D.toSimpleGraph ↪g G.graph))
    {x₀ : (C.models i).V} (hx₀ : x₀ ∈ D.supp) :
    ((chainUnionGraph C).connectedComponentMk (chainUnionOf C i x₀)).supp =
      chainUnionOf C i '' D.supp := by
  ext z
  constructor
  · intro hz
    have hr : (chainUnionGraph C).Reachable (chainUnionOf C i x₀) z :=
      ConnectedComponent.exact hz.symm
    rcases hr with ⟨p⟩
    have hwalk : ∀ {a b : ChainUnionVert C}, (chainUnionGraph C).Walk a b →
        (∃ x ∈ D.supp, chainUnionOf C i x = a) → ∃ y ∈ D.supp, chainUnionOf C i y = b := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v w hadj q ih =>
        rintro ⟨x, hx, rfl⟩
        rcases comp_chain_no_exit C i D hEmb hx hadj with ⟨y, hy, rfl⟩
        exact ih ⟨y, hy, rfl⟩
    exact hwalk p ⟨x₀, hx₀, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hr : (C.models i).graph.Reachable x₀ x := D.reachable_of_mem_supp hx₀ hx
    have hr' : (chainUnionGraph C).Reachable (chainUnionOf C i x₀) (chainUnionOf C i x) :=
      hr.map (chainUnionOf C i).toHom
    exact ConnectedComponent.sound hr'.symm

private lemma forbCon_chainUnion_comp {G : GraphModel.{u}}
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (C : GraphChain (forbConCompClass G) ι) :
    ForbCon G (chainUnionGraph C) := by
  intro K
  refine ⟨fun φ => ?_⟩
  rcases K.nonempty_supp with ⟨z₀, hz₀⟩
  rcases exists_chainUnionOf C z₀ with ⟨i, x₀, rfl⟩
  let D : (C.models i).graph.ConnectedComponent := (C.models i).graph.connectedComponentMk x₀
  have hsub : chainUnionOf C i '' D.supp ⊆ K.supp := by
    rintro _ ⟨x, hx, rfl⟩
    have hr : (C.models i).graph.Reachable x₀ x := ConnectedComponent.exact hx.symm
    have hr' : (chainUnionGraph C).Reachable (chainUnionOf C i x₀) (chainUnionOf C i x) :=
      hr.map (chainUnionOf C i).toHom
    rw [ConnectedComponent.mem_supp_iff] at hz₀ ⊢
    rw [← hz₀]
    exact ConnectedComponent.sound hr'.symm
  have hEmb : Nonempty (D.toSimpleGraph ↪g G.graph) :=
    ⟨φ.toEmbedding.comp (embCompOfEmbSubset (chainUnionOf C i) D K hsub)⟩
  have hKeq : K = (chainUnionGraph C).connectedComponentMk (chainUnionOf C i x₀) :=
    (ConnectedComponent.mem_supp_iff K _).1 hz₀ |>.symm
  have hsupp : K.supp = chainUnionOf C i '' D.supp := by
    rw [hKeq]
    exact comp_chain_supp_eq C i D hEmb ConnectedComponent.connectedComponentMk_mem
  have hiso : D.toSimpleGraph ≃g K.toSimpleGraph := isoCompOfEmbEq (chainUnionOf C i) D K hsupp
  exact (C.mem_models i D).false (hiso.trans φ)

/-- Proposition 5.10 (`main.tex:642–647`): `(Forb-con(G), ⪯)` (component-closure) satisfies
Axiom (3)(a) (Tarski–Vaught union of increasing continuous chains). -/
theorem tarskiVaughtUnion_forbConCompClass (G : GraphModel.{u}) :
    TarskiVaughtUnion (forbConCompClass G) := by
  rw [tarskiVaughtUnion_iff]
  intro ι _ _ _ C
  have hUnion : ForbCon G (chainUnionGraph C) := forbCon_chainUnion_comp C
  refine ⟨hUnion, ?_⟩
  let i₀ := chainMinIdx ι
  refine ⟨forbCon_iso (C.mem_models i₀) (isoInduceRange (chainUnionOf C i₀)), hUnion, ?_⟩
  intro D₀ ⟨emb⟩
  let e : (C.models i₀).graph ≃g (chainUnionGraph C).induce (Set.range (chainUnionOf C i₀)) :=
    isoInduceRange (chainUnionOf C i₀)
  let D : (C.models i₀).graph.ConnectedComponent := e.connectedComponentEquiv.symm D₀
  have hDD₀ : e.connectedComponentEquiv D = D₀ := e.connectedComponentEquiv.apply_symm_apply D₀
  have hiso : D.toSimpleGraph ≃g D₀.toSimpleGraph := by
    rw [← hDD₀]
    exact isoComp e D
  rcases D.nonempty_supp with ⟨x₀, hx₀⟩
  refine ⟨(chainUnionGraph C).connectedComponentMk (chainUnionOf C i₀ x₀), ?_⟩
  rw [comp_chain_supp_eq C i₀ D ⟨emb.comp hiso.toEmbedding⟩ hx₀]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : e x ∈ D₀.supp := by
      rw [← hDD₀]
      exact (ConnectedComponent.isoEquivSupp e D ⟨x, hx⟩).2
    exact ⟨e x, hx', rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : e.symm y ∈ D.supp := by
      have hmem : y ∈ (e.connectedComponentEquiv D).supp := hDD₀.symm ▸ hy
      exact ((ConnectedComponent.isoEquivSupp e D).symm ⟨y, hmem⟩).2
    exact ⟨e.symm y, hy', congrArg Subtype.val (e.apply_symm_apply y)⟩

/-- Proposition 5.11 (`main.tex:651–657`): `(Forb-con(G), ⪯)` (component-closure) satisfies
smoothness. -/
theorem smoothness_forbConCompClass (G : GraphModel.{u}) :
    Smoothness (forbConCompClass G) := by
  rw [smoothness_iff]
  intro ι _ _ _ C W N g hcompat hN hstrong
  have hUnion : ForbCon G (chainUnionGraph C) := forbCon_chainUnion_comp C
  let f := chainUnionLift C g hcompat
  refine ⟨forbCon_iso hUnion (isoInduceRange f), hN, ?_⟩
  intro K ⟨emb⟩
  rcases K.nonempty_supp with ⟨w₀, hw₀⟩
  have hw₀' : w₀.1 ∈ ⋃ i : ι, Set.range (g i) := by
    rw [← range_chainUnionLift C g hcompat]
    exact w₀.2
  rcases Set.mem_iUnion.1 hw₀' with ⟨i, x₀, hx₀⟩
  have hsub_range : Set.range (g i) ⊆ Set.range f := by
    rw [range_chainUnionLift]
    exact Set.subset_iUnion (fun j => Set.range (g j)) i
  let u₀ : Set.range (g i) := ⟨w₀.1, x₀, hx₀⟩
  let D : (N.induce (Set.range (g i))).ConnectedComponent :=
    (N.induce (Set.range (g i))).connectedComponentMk u₀
  let inc : N.induce (Set.range (g i)) ↪g N.induce (Set.range f) :=
    { toFun := Set.inclusion hsub_range
      inj' := Set.inclusion_injective hsub_range
      map_rel_iff' := Iff.rfl }
  have hDK : inc '' D.supp ⊆ K.supp := by
    rintro _ ⟨u, hu, rfl⟩
    have hr : (N.induce (Set.range (g i))).Reachable u₀ u := ConnectedComponent.exact hu.symm
    have hr' : (N.induce (Set.range f)).Reachable w₀ (inc u) := hr.map inc.toHom
    rw [ConnectedComponent.mem_supp_iff] at hw₀ ⊢
    rw [← hw₀]
    exact ConnectedComponent.sound hr'.symm
  have hEmbD : Nonempty (D.toSimpleGraph ↪g G.graph) :=
    ⟨emb.comp (embCompOfEmbSubset inc D K hDK)⟩
  rcases (hstrong i).2.2 D hEmbD with ⟨C', hC'⟩
  refine ⟨C', ?_⟩
  have hw₀C' : w₀.1 ∈ C'.supp := hC' ▸ ⟨u₀, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  ext v
  constructor
  · intro hv
    rcases hC' ▸ hv with ⟨u, hu, rfl⟩
    exact ⟨inc u, hDK ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hr : (N.induce (Set.range f)).Reachable w₀ w := K.reachable_of_mem_supp hw₀ hw
    have hrN : N.Reachable w₀.1 w.1 := by
      simpa [induceEmb_apply] using hr.map (induceEmb N (Set.range f)).toHom
    rw [ConnectedComponent.mem_supp_iff] at hw₀C' ⊢
    rw [← hw₀C']
    exact ConnectedComponent.sound hrN.symm

/-- `(Forb-con(G), ⪯)` (component-closure) satisfies JEP via disjoint union. -/
theorem hasJEP_forbConCompClass (G : GraphModel.{u}) :
    HasJEP (forbConCompClass G) := by
  rw [hasJEP_iff]
  intro V₁ V₂ M₁ M₂ h₁ h₂
  have hsum : ForbCon G (M₁ ⊕g M₂) := forbCon_sum h₁ h₂
  refine ⟨V₁ ⊕ V₂, M₁ ⊕g M₂, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { toEmbedding := Embedding.sumInl
        mem_dom := h₁
        mem_cod := hsum
        strong_range := ?_ }
    refine ⟨forbCon_iso h₁ (isoInduceRange Embedding.sumInl), hsum, fun C _ => ?_⟩
    refine (exists_comp_eq_image_iff C).2 ?_
    rintro ⟨_, x, rfl⟩ _ z hadj
    cases z with
    | inl y => exact ⟨y, rfl⟩
    | inr _ => simp at hadj
  · refine
      { toEmbedding := Embedding.sumInr
        mem_dom := h₂
        mem_cod := hsum
        strong_range := ?_ }
    refine ⟨forbCon_iso h₂ (isoInduceRange Embedding.sumInr), hsum, fun C _ => ?_⟩
    refine (exists_comp_eq_image_iff C).2 ?_
    rintro ⟨_, x, rfl⟩ _ z hadj
    cases z with
    | inl _ => simp at hadj
    | inr y => exact ⟨y, rfl⟩

end

end Papers.arxiv_2311_09801
