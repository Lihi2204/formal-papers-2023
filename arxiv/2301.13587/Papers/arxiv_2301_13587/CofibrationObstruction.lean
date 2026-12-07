module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Localization.Homotopical
public import Papers.arxiv_2301_13587.XHomotopyAndStiff

/-!
# Cofibration Category Axioms, 2-out-of-6 for `\mathcal{W}_\times`, and Odd-Cycle Attachments

This module formalizes Definition 2.4 (`CofibrationCategoryStructure`), Lemma 3.1 (the
2-out-of-6 property for `\mathcal{W}_\times`), and the two-odd-cycle attachment construction
used in the cobase-change obstructions of Proposition 3.2 and Corollary 3.3 of Goyal and
Santhanam (`arXiv:2301.13587`).

## Main declarations

- `CofibrationCategoryStructure`: Baues's cofibration category axioms on a category `C`
  (Definition 2.4).
- `FinSymGraph.xHomotopyEquivProperty_hasTwoOutOfSix`: `\mathcal{W}_\times` satisfies the
  2-out-of-6 property (Lemma 3.1).
- `FinSymGraph.attachTwoCycles`, `FinSymGraph.attachTwoCyclesInl`,
  `FinSymGraph.attachTwoCyclesMap`, `FinSymGraph.isPushout_attachTwoCycles`: attaching odd
  cycles `C_{2N+1}` and `C_{2N+3}` at two vertices and its pushout universal property.
- `FinSymGraph.IsDeg2Loopless`, `FinSymGraph.HasCycleChain`, `FinSymGraph.IsRigidCoreSet`,
  `FinSymGraph.exists_stiffSubgraph_containing_core`: rigidity of the attached odd-cycle core
  under arbitrary vertex-folding sequences.

## Source correspondence

- `main.tex`:
  - Section 2, Definition 2.4 (`main.tex:189–199`): `CofibrationCategoryStructure`.
  - Section 3, Lemma 3.1 (`main.tex:208–210`): `FinSymGraph.xHomotopyEquivProperty_hasTwoOutOfSix`.
  - Section 3, Proposition 3.2 & Corollary 3.3 (`main.tex:237–257`):
    `FinSymGraph.attachTwoCycles` and `FinSymGraph.isPushout_attachTwoCycles`.
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory CategoryTheory.Limits

/-- A cofibration category structure on a category `C` (Definition 2.4, `main.tex:189–199`;
Szumiło 2016, Definition 1.1): distinguished wide subcategories of weak equivalences and
cofibrations satisfying the cofibration category axioms (including closure of cofibrations under
composition). -/
structure CofibrationCategoryStructure (C : Type*) [Category C] where
  /-- The class of weak equivalences. -/
  weakEquivalences : MorphismProperty C
  /-- The class of cofibrations. -/
  cofibrations : MorphismProperty C
  /-- Axiom (1): weak equivalences satisfy the 2-out-of-6 property. -/
  twoOutOfSix : weakEquivalences.HasTwoOutOfSix
  /-- Cofibrations are closed under composition (subcategory axiom of Szumiło 2016, Definition 1.1;
  omitted from the printed list at `main.tex:191–198`). -/
  cofibrations_comp : cofibrations.IsStableUnderComposition
  /-- Axiom (2): every isomorphism is an acyclic cofibration. -/
  iso_mem : ∀ {X Y : C} (f : X ⟶ Y) [IsIso f],
    weakEquivalences f ∧ cofibrations f
  /-- Axiom (3): `C` has an initial object. -/
  hasInitial : HasInitial C
  /-- Axiom (4): every object is cofibrant. -/
  cofibrant : ∀ X : C, @cofibrations _ _ (@initial.to C _ hasInitial X)
  /-- Axiom (5a): cofibrations are preserved under cobase change. -/
  pushout_cofibration : ∀ {A B D P : C} {f : A ⟶ B} {g : A ⟶ D}
    {inl : B ⟶ P} {inr : D ⟶ P},
    IsPushout f g inl inr → cofibrations f → cofibrations inr
  /-- Axiom (5b): acyclic cofibrations are preserved under cobase change. -/
  pushout_acyclicCofibration : ∀ {A B D P : C} {f : A ⟶ B} {g : A ⟶ D}
    {inl : B ⟶ P} {inr : D ⟶ P},
    IsPushout f g inl inr → weakEquivalences f → cofibrations f →
    weakEquivalences inr ∧ cofibrations inr
  /-- Axiom (6): every morphism factors as a cofibration followed by a weak equivalence. -/
  factorization : ∀ {X Y : C} (f : X ⟶ Y),
    ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      cofibrations i ∧ weakEquivalences p ∧ i ≫ p = f

/-- Non-vacuity witness: `FinSymGraph` admits a non-trivial `CofibrationCategoryStructure`
(with `weakEquivalences = isomorphisms FinSymGraph` and `cofibrations = ⊤`). -/
theorem exists_cofibrationCategoryStructure_finSymGraph :
    ∃ S : CofibrationCategoryStructure FinSymGraph,
      S.weakEquivalences = MorphismProperty.isomorphisms FinSymGraph := by
  have hInit : HasInitial FinSymGraph :=
    FinSymGraph.isInitialEmptyGraph.hasInitial
  refine ⟨{
    weakEquivalences := MorphismProperty.isomorphisms FinSymGraph
    cofibrations := ⊤
    twoOutOfSix := by
      rw [MorphismProperty.hasTwoOutOfSix_iff]
      intro A B C D f g h hfg hgh
      have : IsIso (f ≫ g) := hfg
      have : IsIso (g ≫ h) := hgh
      have hre : IsIso (f ≫ g ≫ h) := by
        refine ⟨⟨inv (g ≫ h) ≫ g ≫ inv (f ≫ g), ?_, ?_⟩⟩
        · calc (f ≫ g ≫ h) ≫ inv (g ≫ h) ≫ g ≫ inv (f ≫ g)
              = f ≫ ((g ≫ h) ≫ inv (g ≫ h)) ≫ g ≫ inv (f ≫ g) := by simp only [Category.assoc]
            _ = (f ≫ g) ≫ inv (f ≫ g) := by rw [IsIso.hom_inv_id, Category.id_comp, Category.assoc]
            _ = 𝟙 A := IsIso.hom_inv_id _
        · calc (inv (g ≫ h) ≫ g ≫ inv (f ≫ g)) ≫ f ≫ g ≫ h
              = inv (g ≫ h) ≫ g ≫ (inv (f ≫ g) ≫ (f ≫ g)) ≫ h := by simp only [Category.assoc]
            _ = inv (g ≫ h) ≫ (g ≫ h) := by rw [IsIso.inv_hom_id, Category.id_comp]
            _ = 𝟙 D := IsIso.inv_hom_id _
      have hf : IsIso f := by
        refine ⟨⟨g ≫ inv (f ≫ g), ?_, ?_⟩⟩
        · rw [← Category.assoc, IsIso.hom_inv_id]
        · calc (g ≫ inv (f ≫ g)) ≫ f
              = (g ≫ inv (f ≫ g)) ≫ f ≫ ((g ≫ h) ≫ inv (g ≫ h)) := by
                  rw [IsIso.hom_inv_id, Category.comp_id]
            _ = g ≫ (inv (f ≫ g) ≫ (f ≫ g)) ≫ h ≫ inv (g ≫ h) := by simp only [Category.assoc]
            _ = (g ≫ h) ≫ inv (g ≫ h) := by rw [IsIso.inv_hom_id, Category.id_comp, Category.assoc]
            _ = 𝟙 B := IsIso.hom_inv_id _
      have hh : IsIso h := by
        refine ⟨⟨inv (g ≫ h) ≫ g, ?_, ?_⟩⟩
        · calc h ≫ inv (g ≫ h) ≫ g
              = (inv (f ≫ g) ≫ (f ≫ g)) ≫ h ≫ inv (g ≫ h) ≫ g := by
                  rw [IsIso.inv_hom_id, Category.id_comp]
            _ = inv (f ≫ g) ≫ f ≫ ((g ≫ h) ≫ inv (g ≫ h)) ≫ g := by simp only [Category.assoc]
            _ = inv (f ≫ g) ≫ (f ≫ g) := by rw [IsIso.hom_inv_id, Category.id_comp]
            _ = 𝟙 C := IsIso.inv_hom_id _
        · rw [Category.assoc, IsIso.inv_hom_id]
      have hg : IsIso g := by
        have : IsIso f := hf
        have h1 : inv f ≫ (f ≫ g) = g := by rw [IsIso.inv_hom_id_assoc]
        rw [← h1]
        infer_instance
      exact ⟨hf, hg, hh, hre⟩
    cofibrations_comp := ⟨fun _ _ _ _ ↦ trivial⟩
    iso_mem := fun f hf ↦ ⟨hf, trivial⟩
    hasInitial := hInit
    cofibrant := fun _ ↦ trivial
    pushout_cofibration := fun _ _ ↦ trivial
    pushout_acyclicCofibration := fun {A B D P f g inl inr} hpo hf _ ↦ by
      have : IsIso f := hf
      refine ⟨⟨⟨hpo.desc (inv f ≫ g) (𝟙 D) (by rw [IsIso.hom_inv_id_assoc, Category.comp_id]),
        hpo.inr_desc _ _ _, ?_⟩⟩, trivial⟩
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc, Category.comp_id, Category.assoc, ← hpo.w, IsIso.inv_hom_id_assoc]
      · rw [hpo.inr_desc_assoc, Category.id_comp, Category.comp_id]
    factorization := fun f ↦ ⟨_, f, 𝟙 _, trivial, inferInstance, Category.comp_id f⟩
  }, rfl⟩

namespace FinSymGraph

/-- Lemma 3.1 (`main.tex:208–210`): the class `\mathcal{W}_\times` of
`\times`-homotopy equivalences satisfies the 2-out-of-6 property. -/
theorem xHomotopyEquivProperty_hasTwoOutOfSix :
    xHomotopyEquivProperty.HasTwoOutOfSix := by
  rw [MorphismProperty.hasTwoOutOfSix_iff]
  intro A B C D f g h hfg hgh
  obtain ⟨α, hfgα, hαfg⟩ := hfg
  obtain ⟨β, hghβ, hβgh⟩ := hgh
  have h1 : XHomotopic ((f ≫ g ≫ h) ≫ (β ≫ g ≫ α)) (𝟙 A) := by
    have heq : (f ≫ g ≫ h) ≫ (β ≫ g ≫ α) = f ≫ ((g ≫ h) ≫ β) ≫ g ≫ α := by
      simp only [Category.assoc]
    rw [heq]
    have hs1 : XHomotopic (f ≫ ((g ≫ h) ≫ β) ≫ g ≫ α) (f ≫ 𝟙 B ≫ g ≫ α) :=
      (hghβ.whiskerRight (g ≫ α)).whiskerLeft f
    have hs2 : f ≫ 𝟙 B ≫ g ≫ α = (f ≫ g) ≫ α := by simp only [Category.id_comp, Category.assoc]
    exact hs1.trans (hs2 ▸ hfgα)
  have h2 : XHomotopic ((β ≫ g ≫ α) ≫ (f ≫ g ≫ h)) (𝟙 D) := by
    have heq : (β ≫ g ≫ α) ≫ (f ≫ g ≫ h) = β ≫ (g ≫ (α ≫ (f ≫ g))) ≫ h := by
      simp only [Category.assoc]
    rw [heq]
    have hs1 : XHomotopic (β ≫ (g ≫ (α ≫ (f ≫ g))) ≫ h) (β ≫ (g ≫ 𝟙 C) ≫ h) :=
      ((hαfg.whiskerLeft g).whiskerRight h).whiskerLeft β
    have hs2 : β ≫ (g ≫ 𝟙 C) ≫ h = β ≫ (g ≫ h) := by simp only [Category.comp_id]
    exact hs1.trans (hs2 ▸ hβgh)
  have hfgh : IsXHomotopyEquiv (f ≫ g ≫ h) := ⟨β ≫ g ≫ α, h1, h2⟩
  have hβ : IsXHomotopyEquiv β := ⟨g ≫ h, hβgh, hghβ⟩
  have hf_hom : XHomotopic ((f ≫ g ≫ h) ≫ β) f := by
    have heq : (f ≫ g ≫ h) ≫ β = f ≫ ((g ≫ h) ≫ β) := by simp only [Category.assoc]
    rw [heq]
    exact (hghβ.whiskerLeft f).trans (by simp [XHomotopic.refl])
  have hf : IsXHomotopyEquiv f := (hfgh.comp hβ).of_xHomotopic hf_hom
  have hα : IsXHomotopyEquiv α := ⟨f ≫ g, hαfg, hfgα⟩
  have hh_hom : XHomotopic (α ≫ (f ≫ g ≫ h)) h := by
    have heq : α ≫ (f ≫ g ≫ h) = (α ≫ (f ≫ g)) ≫ h := by simp only [Category.assoc]
    rw [heq]
    exact (hαfg.whiskerRight h).trans (by simp [XHomotopic.refl])
  have hh : IsXHomotopyEquiv h := (hα.comp hfgh).of_xHomotopic hh_hom
  have hg_inv2 : XHomotopic ((h ≫ β) ≫ g) (𝟙 C) := by
    have hs1 : XHomotopic ((h ≫ β) ≫ g) ((α ≫ (f ≫ g)) ≫ (h ≫ β) ≫ g) :=
      hαfg.symm.whiskerRight ((h ≫ β) ≫ g)
    have heq : (α ≫ (f ≫ g)) ≫ (h ≫ β) ≫ g = α ≫ f ≫ ((g ≫ h) ≫ β) ≫ g := by
      simp only [Category.assoc]
    have hs2 : XHomotopic (α ≫ f ≫ ((g ≫ h) ≫ β) ≫ g) (α ≫ f ≫ 𝟙 B ≫ g) :=
      ((hghβ.whiskerRight g).whiskerLeft f).whiskerLeft α
    have heq2 : α ≫ f ≫ 𝟙 B ≫ g = α ≫ (f ≫ g) := by simp only [Category.id_comp]
    exact hs1.trans ((heq ▸ hs2).trans (heq2 ▸ hαfg))
  have hg : IsXHomotopyEquiv g := ⟨h ≫ β, hghβ, hg_inv2⟩
  exact ⟨hf, hg, hh, hfgh⟩

/-- Graph obtained by adding an undirected edge between `a₁` and `a₂` to `A`. -/
@[expose] def addEdgeGraph (A : FinSymGraph) (a₁ a₂ : A.V) : FinSymGraph where
  V := A.V
  graph := ⟨fun x y ↦ A.Adj x y ∨ (x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁)⟩
  symm _ _ h := by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (A.symm h)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)

/-- Canonical inclusion `A ⟶ addEdgeGraph A a₁ a₂`. -/
@[expose] def addEdgeHom (A : FinSymGraph) (a₁ a₂ : A.V) : A ⟶ addEdgeGraph A a₁ a₂ where
  toFun x := x
  map_rel' h := Or.inl h

/-- Adding an edge between distinct vertices of a simple graph yields a simple graph. -/
theorem isSimple_addEdgeGraph {A : FinSymGraph} (hA : A.IsSimple) {a₁ a₂ : A.V}
    (hne : a₁ ≠ a₂) : (addEdgeGraph A a₁ a₂).IsSimple := by
  intro v hv
  rcases hv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hA v h
  · exact hne (h1.symm.trans h2)
  · exact hne (h2.symm.trans h1)

/-- Adjacency relation on `H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2)` attaching `C_{2N+1}` at `u₁`
and `C_{2N+3}` at `u₂`. -/
@[expose] def attachTwoCyclesRel (H : FinSymGraph) (u₁ u₂ : H.V) (N : ℕ) :
    (H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2)) →
      (H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2)) → Prop
  | .inl h₁, .inl h₂ => H.Adj h₁ h₂
  | .inl h, .inr (.inl i) => h = u₁ ∧ (i.1 = 0 ∨ i.1 + 1 = 2 * N)
  | .inr (.inl i), .inl h => h = u₁ ∧ (i.1 = 0 ∨ i.1 + 1 = 2 * N)
  | .inl h, .inr (.inr j) => h = u₂ ∧ (j.1 = 0 ∨ j.1 + 1 = 2 * N + 2)
  | .inr (.inr j), .inl h => h = u₂ ∧ (j.1 = 0 ∨ j.1 + 1 = 2 * N + 2)
  | .inr (.inl i₁), .inr (.inl i₂) => i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1
  | .inr (.inr j₁), .inr (.inr j₂) => j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1
  | _, _ => False

/-- Graph obtained from `H` by attaching a cycle `C_{2N+1}` at `u₁` and a cycle `C_{2N+3}`
at `u₂`. -/
@[expose] def attachTwoCycles (H : FinSymGraph) (u₁ u₂ : H.V) (N : ℕ) : FinSymGraph :=
  FinSymGraph.ofRel (attachTwoCyclesRel H u₁ u₂ N) fun x y h ↦ by
    cases x with
    | inl h₁ =>
      cases y with
      | inl h₂ => exact H.symm h
      | inr y' => cases y' <;> exact h
    | inr x' =>
      cases x' with
      | inl i₁ =>
        cases y with
        | inl h₂ => exact h
        | inr y' =>
          cases y' with
          | inl i₂ => exact h.symm
          | inr j₂ => exact False.elim h
      | inr j₁ =>
        cases y with
        | inl h₂ => exact h
        | inr y' =>
          cases y' with
          | inl i₂ => exact False.elim h
          | inr j₂ => exact h.symm

/-- Adjacency in `attachTwoCycles H u₁ u₂ N` unfolds to `attachTwoCyclesRel`. -/
@[simp] theorem attachTwoCycles_adj (H : FinSymGraph) (u₁ u₂ : H.V) (N : ℕ)
    (x y : (attachTwoCycles H u₁ u₂ N).V) :
    (attachTwoCycles H u₁ u₂ N).Adj x y ↔ attachTwoCyclesRel H u₁ u₂ N x y := by rfl

/-- Canonical inclusion `H ⟶ attachTwoCycles H u₁ u₂ N`. -/
@[expose] def attachTwoCyclesInl (H : FinSymGraph) (u₁ u₂ : H.V) (N : ℕ) :
    H ⟶ attachTwoCycles H u₁ u₂ N where
  toFun := Sum.inl
  map_rel' h := h

/-- Functorial map `attachTwoCycles A a₁ a₂ N ⟶ attachTwoCycles B (f a₁) (f a₂) N` induced by
`f : A ⟶ B`. -/
@[expose] def attachTwoCyclesMap {A B : FinSymGraph} (f : A ⟶ B) (a₁ a₂ : A.V) (N : ℕ) :
    attachTwoCycles A a₁ a₂ N ⟶ attachTwoCycles B (f a₁) (f a₂) N where
  toFun x := match x with
    | .inl a => .inl (f a)
    | .inr y => .inr y
  map_rel' {x y} h := by
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact map_adj f h
      | inr y' =>
        cases y' with
        | inl i => exact ⟨congrArg f h.1, h.2⟩
        | inr j => exact ⟨congrArg f h.1, h.2⟩
    | inr x' =>
      cases x' with
      | inl i =>
        cases y with
        | inl a => exact ⟨congrArg f h.1, h.2⟩
        | inr y' => cases y' <;> exact h
      | inr j =>
        cases y with
        | inl a => exact ⟨congrArg f h.1, h.2⟩
        | inr y' => cases y' <;> exact h

/-- `attachTwoCycles B (f a₁) (f a₂) N` is a pushout of `B \xleftarrow{f} A \xrightarrow{inl}
attachTwoCycles A a₁ a₂ N`. -/
theorem isPushout_attachTwoCycles {A B : FinSymGraph} (f : A ⟶ B) (a₁ a₂ : A.V) (N : ℕ) :
    IsPushout f (attachTwoCyclesInl A a₁ a₂ N)
      (attachTwoCyclesInl B (f a₁) (f a₂) N) (attachTwoCyclesMap f a₁ a₂ N) where
  w := hom_ext fun _ ↦ rfl
  isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦
      { toFun := fun x ↦ match x with
          | .inl b => s.inl b
          | .inr y => s.inr (.inr y)
        map_rel' := fun {x y} h ↦ by
          have hcomm : ∀ a : A.V, s.inl (f a) = s.inr (.inl a) :=
            fun a ↦ congrArg (fun k : A ⟶ s.pt ↦ k a) s.condition
          cases x with
          | inl b₁ =>
            cases y with
            | inl b₂ => exact map_adj s.inl h
            | inr y' =>
              cases y' with
              | inl i =>
                rcases h with ⟨rfl, hi⟩
                dsimp only
                rw [hcomm a₁]
                exact map_adj s.inr ⟨rfl, hi⟩
              | inr j =>
                rcases h with ⟨rfl, hj⟩
                dsimp only
                rw [hcomm a₂]
                exact map_adj s.inr ⟨rfl, hj⟩
          | inr x' =>
            cases x' with
            | inl i =>
              cases y with
              | inl b₂ =>
                rcases h with ⟨rfl, hi⟩
                dsimp only
                rw [hcomm a₁]
                exact map_adj s.inr ⟨rfl, hi⟩
              | inr y' =>
                cases y' with
                | inl i₂ => exact map_adj s.inr h
                | inr j₂ => exact False.elim h
            | inr j =>
              cases y with
              | inl b₂ =>
                rcases h with ⟨rfl, hj⟩
                dsimp only
                rw [hcomm a₂]
                exact map_adj s.inr ⟨rfl, hj⟩
              | inr y' =>
                cases y' with
                | inl i₂ => exact False.elim h
                | inr j₂ => exact map_adj s.inr h })
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun s ↦ hom_ext fun x ↦ by
      cases x with
      | inl a =>
        change s.inl (f a) = s.inr (.inl a)
        exact congrArg (fun k : A ⟶ s.pt ↦ k a) s.condition
      | inr y => rfl)
    (fun s m hml hmr ↦ hom_ext fun x ↦ by
      cases x with
      | inl b => exact congrArg (fun k : B ⟶ s.pt ↦ k b) hml
      | inr y => exact congrArg (fun k : attachTwoCycles A a₁ a₂ N ⟶ s.pt ↦ k (.inr y)) hmr)⟩

/-- A vertex `v` in `G` is loopless of degree 2 if it has no self-loop and has exactly two
distinct neighbors. -/
@[expose] def IsDeg2Loopless (G : FinSymGraph) (v : G.V) : Prop :=
  ¬ G.Adj v v ∧ ∃ x y : G.V, x ≠ y ∧ ∀ z : G.V, G.Adj v z ↔ z = x ∨ z = y

/-- Isomorphisms preserve and reflect `IsDeg2Loopless`. -/
theorem isDeg2Loopless_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) (v : G.V) :
    IsDeg2Loopless G v ↔ IsDeg2Loopless H (e.hom v) := by
  let φ := isoToDigraphIso e
  change IsDeg2Loopless G v ↔ IsDeg2Loopless H (φ v)
  refine ⟨fun ⟨hloop, x, y, hxy, hnbr⟩ ↦ ⟨fun h ↦ hloop (φ.map_rel_iff.mp h), φ x, φ y,
    fun h ↦ hxy (φ.injective h), fun z ↦ ?_⟩,
    fun ⟨hloop, x, y, hxy, hnbr⟩ ↦ ⟨fun h ↦ hloop (φ.map_rel_iff.mpr h), φ.symm x, φ.symm y,
    fun h ↦ hxy (φ.symm.injective h), fun z ↦ ?_⟩⟩
  · have h1 : H.Adj (φ v) z ↔ G.Adj v (φ.symm z) := by
      have h2 := φ.map_rel_iff (a := v) (b := φ.symm z)
      rwa [φ.apply_symm_apply z] at h2
    rw [h1, hnbr]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (φ.symm.injective (by simpa using h)))
      (fun h ↦ Or.inr (φ.symm.injective (by simpa using h))),
      fun h ↦ h.elim (fun h ↦ Or.inl (by subst h; exact φ.symm_apply_apply x))
        (fun h ↦ Or.inr (by subst h; exact φ.symm_apply_apply y))⟩
  · have h1 : G.Adj v z ↔ H.Adj (φ v) (φ z) := φ.map_rel_iff.symm
    rw [h1, hnbr]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by rw [← φ.symm_apply_apply z, h]))
      (fun h ↦ Or.inr (by rw [← φ.symm_apply_apply z, h])),
      fun h ↦ h.elim (fun h ↦ Or.inl (by subst h; exact φ.apply_symm_apply x))
        (fun h ↦ Or.inr (by subst h; exact φ.apply_symm_apply y))⟩

/-- `HasCycleChain G k v` means `v` starts a path of `k + 1` distinct loopless degree-2
vertices in `G`. -/
@[expose] def HasCycleChain (G : FinSymGraph) (k : ℕ) (v : G.V) : Prop :=
  ∃ f : Fin (k + 1) → G.V, Function.Injective f ∧ f 0 = v ∧
    (∀ i : Fin (k + 1), IsDeg2Loopless G (f i)) ∧
    (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ))

/-- Isomorphisms preserve and reflect `HasCycleChain`. -/
theorem hasCycleChain_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) (k : ℕ) (v : G.V) :
    HasCycleChain G k v ↔ HasCycleChain H k (e.hom v) := by
  let φ := isoToDigraphIso e
  change HasCycleChain G k v ↔ HasCycleChain H k (φ v)
  refine ⟨fun ⟨f, hinj, hf0, hdeg, hadj⟩ ↦ ⟨fun i ↦ φ (f i), φ.injective.comp hinj,
    congrArg φ hf0, fun i ↦ (isDeg2Loopless_iff_of_iso e (f i)).mp (hdeg i),
    fun i ↦ φ.map_rel_iff.mpr (hadj i)⟩,
    fun ⟨f, hinj, hf0, hdeg, hadj⟩ ↦ ⟨fun i ↦ φ.symm (f i), φ.symm.injective.comp hinj,
    by simp [φ, hf0], fun i ↦ (isDeg2Loopless_iff_of_iso e.symm (f i)).mp (hdeg i),
    fun i ↦ φ.symm.map_rel_iff.mpr (hadj i)⟩⟩

private theorem attachTwoCyclesRel_left_nbr (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) (i : Fin (2 * N)) :
    ∃ x y : H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2), x ≠ y ∧
      ∀ z, attachTwoCyclesRel H u₁ u₂ N (.inr (.inl i)) z ↔ z = x ∨ z = y := by
  by_cases hi0 : i.1 = 0
  · refine ⟨.inl u₁, .inr (.inl ⟨1, by omega⟩), nofun, fun z ↦ ?_⟩
    cases z with
    | inl h => simp [attachTwoCyclesRel, hi0]
    | inr z' =>
      cases z' with
      | inl i' =>
        simp only [attachTwoCyclesRel, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
        exact ⟨fun h ↦ Fin.ext (by dsimp at *; omega), fun h ↦ by cases h; dsimp; omega⟩
      | inr j' => simp [attachTwoCyclesRel]
  · by_cases hilast : i.1 + 1 = 2 * N
    · refine ⟨.inl u₁, .inr (.inl ⟨2 * N - 2, by omega⟩), nofun, fun z ↦ ?_⟩
      cases z with
      | inl h => simp [attachTwoCyclesRel, hilast]
      | inr z' =>
        cases z' with
        | inl i' =>
          simp only [attachTwoCyclesRel, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
          exact ⟨fun h ↦ Fin.ext (by dsimp at *; omega), fun h ↦ by cases h; dsimp; omega⟩
        | inr j' => simp [attachTwoCyclesRel]
    · refine ⟨.inr (.inl ⟨i.1 - 1, by omega⟩), .inr (.inl ⟨i.1 + 1, by omega⟩),
        fun h ↦ by
          injection h with h1
          injection h1 with h2
          have := congrArg Fin.val h2
          dsimp at this
          omega,
        fun z ↦ ?_⟩
      cases z with
      | inl h =>
        simp only [attachTwoCyclesRel, reduceCtorEq, or_self, iff_false]
        rintro ⟨_, hi⟩
        omega
      | inr z' =>
        cases z' with
        | inl i' =>
          simp only [attachTwoCyclesRel, Sum.inr.injEq, Sum.inl.injEq]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Fin.ext (by dsimp at *; omega)))
              (fun h2 ↦ Or.inl (Fin.ext (by dsimp at *; omega))),
            fun h ↦ h.elim (fun h1 ↦ by cases h1; dsimp; omega)
              (fun h2 ↦ by cases h2; dsimp; omega)⟩
        | inr j' => simp [attachTwoCyclesRel]

private theorem attachTwoCyclesRel_right_nbr (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) (j : Fin (2 * N + 2)) :
    ∃ x y : H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2), x ≠ y ∧
      ∀ z, attachTwoCyclesRel H u₁ u₂ N (.inr (.inr j)) z ↔ z = x ∨ z = y := by
  by_cases hj0 : j.1 = 0
  · refine ⟨.inl u₂, .inr (.inr ⟨1, by omega⟩), nofun, fun z ↦ ?_⟩
    cases z with
    | inl h => simp [attachTwoCyclesRel, hj0]
    | inr z' =>
      cases z' with
      | inl i' => simp [attachTwoCyclesRel]
      | inr j' =>
        simp only [attachTwoCyclesRel, Sum.inr.injEq, reduceCtorEq, false_or]
        exact ⟨fun h ↦ by
            simp only [hj0, Nat.zero_add] at h
            rcases h with h1 | h2
            · exact Fin.ext h1.symm
            · exact Fin.ext (by dsimp at *; omega),
          fun h ↦ by
            cases h
            exact Or.inl (by simp [hj0])⟩
  · by_cases hjlast : j.1 + 1 = 2 * N + 2
    · refine ⟨.inl u₂, .inr (.inr ⟨2 * N, by omega⟩), nofun, fun z ↦ ?_⟩
      cases z with
      | inl h => simp [attachTwoCyclesRel, hjlast]
      | inr z' =>
        cases z' with
        | inl i' => simp [attachTwoCyclesRel]
        | inr j' =>
          simp only [attachTwoCyclesRel, Sum.inr.injEq, reduceCtorEq, false_or]
          exact ⟨fun h ↦ Fin.ext (by dsimp at *; omega), fun h ↦ by cases h; dsimp; omega⟩
    · refine ⟨.inr (.inr ⟨j.1 - 1, by omega⟩), .inr (.inr ⟨j.1 + 1, by omega⟩),
        fun h ↦ by
          injection h with h1
          injection h1 with h2
          have := congrArg Fin.val h2
          dsimp at this
          omega,
        fun z ↦ ?_⟩
      cases z with
      | inl h =>
        simp only [attachTwoCyclesRel, reduceCtorEq, or_self, iff_false]
        rintro ⟨_, hj⟩
        omega
      | inr z' =>
        cases z' with
        | inl i' => simp [attachTwoCyclesRel]
        | inr j' =>
          simp only [attachTwoCyclesRel, Sum.inr.injEq]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Fin.ext (by dsimp at *; omega)))
              (fun h2 ↦ Or.inl (Fin.ext (by dsimp at *; omega))),
            fun h ↦ h.elim (fun h1 ↦ by cases h1; dsimp; omega)
              (fun h2 ↦ by cases h2; dsimp; omega)⟩

/-- Every vertex in the `C_{2N+1}` cycle of `attachTwoCycles H u₁ u₂ N` (`4 ≤ N`) is loopless
of degree 2. -/
theorem isDeg2Loopless_attachTwoCycles_left (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) (i : Fin (2 * N)) :
    IsDeg2Loopless (attachTwoCycles H u₁ u₂ N) (.inr (.inl i)) :=
  ⟨by
    change ¬ attachTwoCyclesRel H u₁ u₂ N (.inr (.inl i)) (.inr (.inl i))
    simp only [attachTwoCyclesRel]
    omega,
   attachTwoCyclesRel_left_nbr H u₁ u₂ hN i⟩

/-- Every vertex in the `C_{2N+3}` cycle of `attachTwoCycles H u₁ u₂ N` (`4 ≤ N`) is loopless
of degree 2. -/
theorem isDeg2Loopless_attachTwoCycles_right (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) (j : Fin (2 * N + 2)) :
    IsDeg2Loopless (attachTwoCycles H u₁ u₂ N) (.inr (.inr j)) :=
  ⟨by
    change ¬ attachTwoCyclesRel H u₁ u₂ N (.inr (.inr j)) (.inr (.inr j))
    simp only [attachTwoCyclesRel]
    omega,
   attachTwoCyclesRel_right_nbr H u₁ u₂ hN j⟩

private theorem no_common_nbr_left (H : FinSymGraph) (u₁ u₂ : H.V) {N : ℕ} (hN : 4 ≤ N)
    (i : Fin (2 * N)) {w : H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2)}
    (hw : w ≠ .inr (.inl i))
    (hcommon : ∀ z, attachTwoCyclesRel H u₁ u₂ N (.inr (.inl i)) z →
      attachTwoCyclesRel H u₁ u₂ N w z) : False := by
  by_cases hi0 : i.1 = 0
  · have ha1 := hcommon (.inl u₁) (by simp [attachTwoCyclesRel, hi0])
    have ha2 := hcommon (.inr (.inl ⟨1, by omega⟩)) (by simp [attachTwoCyclesRel, hi0])
    cases w with
    | inl h =>
      have h2 := ha2.2
      dsimp at h2
      omega
    | inr w' =>
      cases w' with
      | inl i' =>
        simp only [attachTwoCyclesRel] at ha1 ha2
        dsimp at ha1 ha2
        have : i' = i := Fin.ext (by omega)
        exact hw (congrArg Sum.inr (congrArg Sum.inl this))
      | inr j' => simp [attachTwoCyclesRel] at ha2
  · by_cases hilast : i.1 + 1 = 2 * N
    · have ha1 := hcommon (.inl u₁) (by simp [attachTwoCyclesRel, hilast])
      have ha2 := hcommon (.inr (.inl ⟨2 * N - 2, by omega⟩))
        (by simp only [attachTwoCyclesRel]; omega)
      cases w with
      | inl h =>
        have h2 := ha2.2
        dsimp at h2
        omega
      | inr w' =>
        cases w' with
        | inl i' =>
          simp only [attachTwoCyclesRel] at ha1 ha2
          have : i' = i := Fin.ext (by omega)
          exact hw (congrArg Sum.inr (congrArg Sum.inl this))
        | inr j' => simp [attachTwoCyclesRel] at ha2
    · have ha1 := hcommon (.inr (.inl ⟨i.1 - 1, by omega⟩))
        (by simp only [attachTwoCyclesRel]; omega)
      have ha2 := hcommon (.inr (.inl ⟨i.1 + 1, by omega⟩)) (Or.inl rfl)
      cases w with
      | inl h =>
        have h1 := ha1.2
        have h2 := ha2.2
        dsimp at h1 h2
        omega
      | inr w' =>
        cases w' with
        | inl i' =>
          simp only [attachTwoCyclesRel] at ha1 ha2
          have : i' = i := Fin.ext (by omega)
          exact hw (congrArg Sum.inr (congrArg Sum.inl this))
        | inr j' => simp [attachTwoCyclesRel] at ha1

private theorem no_common_nbr_right (H : FinSymGraph) (u₁ u₂ : H.V) {N : ℕ} (hN : 4 ≤ N)
    (j : Fin (2 * N + 2)) {w : H.V ⊕ Fin (2 * N) ⊕ Fin (2 * N + 2)}
    (hw : w ≠ .inr (.inr j))
    (hcommon : ∀ z, attachTwoCyclesRel H u₁ u₂ N (.inr (.inr j)) z →
      attachTwoCyclesRel H u₁ u₂ N w z) : False := by
  by_cases hj0 : j.1 = 0
  · have ha1 := hcommon (.inl u₂) (by simp [attachTwoCyclesRel, hj0])
    have ha2 := hcommon (.inr (.inr ⟨1, by omega⟩)) (by simp [attachTwoCyclesRel, hj0])
    cases w with
    | inl h =>
      have h2 := ha2.2
      simp only at h2
      omega
    | inr w' =>
      cases w' with
      | inl i' => simp [attachTwoCyclesRel] at ha2
      | inr j' =>
        simp only [attachTwoCyclesRel] at ha1 ha2
        dsimp at ha1 ha2
        have : j' = j := Fin.ext (by omega)
        exact hw (congrArg Sum.inr (congrArg Sum.inr this))
  · by_cases hjlast : j.1 + 1 = 2 * N + 2
    · have ha1 := hcommon (.inl u₂) (by simp [attachTwoCyclesRel, hjlast])
      have ha2 := hcommon (.inr (.inr ⟨2 * N, by omega⟩))
        (by simp only [attachTwoCyclesRel]; omega)
      cases w with
      | inl h =>
        have h2 := ha2.2
        dsimp at h2
        omega
      | inr w' =>
        cases w' with
        | inl i' => simp [attachTwoCyclesRel] at ha2
        | inr j' =>
          simp only [attachTwoCyclesRel] at ha1 ha2
          have : j' = j := Fin.ext (by omega)
          exact hw (congrArg Sum.inr (congrArg Sum.inr this))
    · have ha1 := hcommon (.inr (.inr ⟨j.1 - 1, by omega⟩))
        (by simp only [attachTwoCyclesRel]; omega)
      have ha2 := hcommon (.inr (.inr ⟨j.1 + 1, by omega⟩)) (Or.inl rfl)
      cases w with
      | inl h =>
        have h1 := ha1.2
        have h2 := ha2.2
        dsimp at h1 h2
        omega
      | inr w' =>
        cases w' with
        | inl i' => simp [attachTwoCyclesRel] at ha1
        | inr j' =>
          simp only [attachTwoCyclesRel] at ha1 ha2
          have : j' = j := Fin.ext (by omega)
          exact hw (congrArg Sum.inr (congrArg Sum.inr this))

/-- Predicate stating that `S` contains the rigid two-cycle core
`{Sum.inl u₁, Sum.inl u₂} ∪ range Sum.inr`. -/
@[expose] def IsRigidCoreSet (H : FinSymGraph) (u₁ u₂ : H.V) (N : ℕ)
    (S : Set (attachTwoCycles H u₁ u₂ N).V) : Prop :=
  (.inl u₁ ∈ S) ∧ (.inl u₂ ∈ S) ∧ (∀ y, .inr y ∈ S)

private theorem not_foldsTo_core_of_isRigidCoreSet {H : FinSymGraph} {u₁ u₂ : H.V}
    {N : ℕ} (hN : 4 ≤ N) {S : Set (attachTwoCycles H u₁ u₂ N).V} [Fintype S]
    (hS : IsRigidCoreSet H u₁ u₂ N S) {v v' : ((attachTwoCycles H u₁ u₂ N).induce S).V}
    (hf : ((attachTwoCycles H u₁ u₂ N).induce S).FoldsTo v v') :
    v.1 ≠ .inl u₁ ∧ v.1 ≠ .inl u₂ ∧ ∀ y, v.1 ≠ .inr y := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    let c0 : ((attachTwoCycles H u₁ u₂ N).induce S).V := ⟨.inr (.inl ⟨0, by omega⟩), hS.2.2 _⟩
    let c1 : ((attachTwoCycles H u₁ u₂ N).induce S).V :=
      ⟨.inr (.inl ⟨2 * N - 1, by omega⟩), hS.2.2 _⟩
    have ha0 : ((attachTwoCycles H u₁ u₂ N).induce S).Adj v c0 :=
      (induce_adj _ _ v c0).mpr (hv ▸ ⟨rfl, Or.inl rfl⟩)
    have ha1 : ((attachTwoCycles H u₁ u₂ N).induce S).Adj v c1 :=
      (induce_adj _ _ v c1).mpr (hv ▸ ⟨rfl, Or.inr (by dsimp; omega)⟩)
    have hb0 : attachTwoCyclesRel H u₁ u₂ N v'.1 (.inr (.inl ⟨0, by omega⟩)) :=
      (induce_adj _ _ _ _).mp (hf.2 ha0)
    have hb1 : attachTwoCyclesRel H u₁ u₂ N v'.1 (.inr (.inl ⟨2 * N - 1, by omega⟩)) :=
      (induce_adj _ _ _ _).mp (hf.2 ha1)
    cases hvv' : v'.1 with
    | inl h =>
      rw [hvv'] at hb0
      exact hf.1 (Subtype.ext (hv.trans (hvv'.trans (congrArg Sum.inl hb0.1)).symm))
    | inr y =>
      cases y with
      | inl i =>
        rw [hvv'] at hb0 hb1
        dsimp [attachTwoCyclesRel] at hb0 hb1
        omega
      | inr j =>
        rw [hvv'] at hb0
        exact False.elim hb0
  · intro hv
    let c0 : ((attachTwoCycles H u₁ u₂ N).induce S).V := ⟨.inr (.inr ⟨0, by omega⟩), hS.2.2 _⟩
    let c1 : ((attachTwoCycles H u₁ u₂ N).induce S).V :=
      ⟨.inr (.inr ⟨2 * N + 1, by omega⟩), hS.2.2 _⟩
    have ha0 : ((attachTwoCycles H u₁ u₂ N).induce S).Adj v c0 :=
      (induce_adj _ _ v c0).mpr (hv ▸ ⟨rfl, Or.inl rfl⟩)
    have ha1 : ((attachTwoCycles H u₁ u₂ N).induce S).Adj v c1 :=
      (induce_adj _ _ v c1).mpr (hv ▸ ⟨rfl, Or.inr rfl⟩)
    have hb0 : attachTwoCyclesRel H u₁ u₂ N v'.1 (.inr (.inr ⟨0, by omega⟩)) :=
      (induce_adj _ _ _ _).mp (hf.2 ha0)
    have hb1 : attachTwoCyclesRel H u₁ u₂ N v'.1 (.inr (.inr ⟨2 * N + 1, by omega⟩)) :=
      (induce_adj _ _ _ _).mp (hf.2 ha1)
    cases hvv' : v'.1 with
    | inl h =>
      rw [hvv'] at hb0
      exact hf.1 (Subtype.ext (hv.trans (hvv'.trans (congrArg Sum.inl hb0.1)).symm))
    | inr y =>
      cases y with
      | inl i =>
        rw [hvv'] at hb0
        exact False.elim hb0
      | inr j =>
        rw [hvv'] at hb0 hb1
        dsimp [attachTwoCyclesRel] at hb0 hb1
        omega
  · intro y hv
    cases y with
    | inl i =>
      refine no_common_nbr_left H u₁ u₂ hN i (fun h ↦ hf.1 (Subtype.ext (hv.trans h.symm))) ?_
      intro z hadj
      have hzS : z ∈ S := by
        cases z with
        | inl h => rcases hadj with ⟨rfl, _⟩; exact hS.1
        | inr y' => exact hS.2.2 y'
      have hadjS : ((attachTwoCycles H u₁ u₂ N).induce S).Adj v ⟨z, hzS⟩ :=
        (induce_adj _ _ v ⟨z, hzS⟩).mpr (hv ▸ hadj)
      exact (induce_adj _ _ v' ⟨z, hzS⟩).mp (hf.2 hadjS)
    | inr j =>
      refine no_common_nbr_right H u₁ u₂ hN j (fun h ↦ hf.1 (Subtype.ext (hv.trans h.symm))) ?_
      intro z hadj
      have hzS : z ∈ S := by
        cases z with
        | inl h => rcases hadj with ⟨rfl, _⟩; exact hS.2.1
        | inr y' => exact hS.2.2 y'
      have hadjS : ((attachTwoCycles H u₁ u₂ N).induce S).Adj v ⟨z, hzS⟩ :=
        (induce_adj _ _ v ⟨z, hzS⟩).mpr (hv ▸ hadj)
      exact (induce_adj _ _ v' ⟨z, hzS⟩).mp (hf.2 hadjS)

/-- Every `attachTwoCycles H u₁ u₂ N` (`4 ≤ N`) admits a stiff induced subgraph containing
`{Sum.inl u₁, Sum.inl u₂} ∪ range Sum.inr`. -/
theorem exists_stiffSubgraph_containing_core (H : FinSymGraph) (u₁ u₂ : H.V)
    {N : ℕ} (hN : 4 ≤ N) :
    ∃ (S : Set (attachTwoCycles H u₁ u₂ N).V) (_ : Fintype S),
      (attachTwoCycles H u₁ u₂ N).IsStiffSubgraph S ∧ IsRigidCoreSet H u₁ u₂ N S := by
  classical
  let G := attachTwoCycles H u₁ u₂ N
  suffices h : ∀ n : ℕ, ∀ (S : Set G.V) [Fintype S],
      Fintype.card S = n → IsRigidCoreSet H u₁ u₂ N S →
      ∃ (T : Set G.V) (_ : Fintype T),
        (G.induce T).IsStiff ∧ T ⊆ S ∧ FoldsDownToSubset (G.induce S) (Subtype.val ⁻¹' T) ∧
        IsRigidCoreSet H u₁ u₂ N T by
    have huniv : IsRigidCoreSet H u₁ u₂ N Set.univ := ⟨trivial, trivial, fun _ ↦ trivial⟩
    let eUniv : G ≅ G.induce Set.univ := digraphIsoToIso
      { toFun := fun v ↦ ⟨v, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj }
    obtain ⟨T, _, hTstiff, _, hTfolds, hTcore⟩ :=
      h (Fintype.card (Set.univ : Set G.V)) Set.univ rfl huniv
    exact ⟨T, inferInstance, ⟨hTstiff, FoldsDownToSubset.of_iso eUniv (fun _ ↦ Iff.rfl) hTfolds⟩,
      hTcore⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S _ hcard hcore
    by_cases hstiff : (G.induce S).IsStiff
    · refine ⟨S, inferInstance, hstiff, Set.Subset.rfl, .univ _ _ ?_, hcore⟩
      ext x
      exact iff_of_true x.2 trivial
    · rw [isStiff_iff] at hstiff
      push Not at hstiff
      obtain ⟨v, v', hfold⟩ := hstiff
      have hnotcore := not_foldsTo_core_of_isRigidCoreSet hN hcore hfold
      let S' : Set G.V := {x : G.V | x ∈ S ∧ x ≠ v.1}
      have hcore' : IsRigidCoreSet H u₁ u₂ N S' :=
        ⟨⟨hcore.1, fun h ↦ hnotcore.1 h.symm⟩,
         ⟨hcore.2.1, fun h ↦ hnotcore.2.1 h.symm⟩,
         fun y ↦ ⟨hcore.2.2 y, fun h ↦ hnotcore.2.2 y h.symm⟩⟩
      have hcard' : Fintype.card S' < n := by
        rw [← hcard]
        have hlt : (Finset.univ.filter fun x : G.V ↦ x ∈ S') ⊂
            (Finset.univ.filter fun x : G.V ↦ x ∈ S) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩,
            fun heq ↦ ?_⟩
          have hv : v.1 ∈ Finset.univ.filter fun x : G.V ↦ x ∈ S' := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
          exact (Finset.mem_filter.mp hv).2.2 rfl
        simpa only [Fintype.card_subtype] using Finset.card_lt_card hlt
      let edel : (G.induce S).deleteVertex v ≅ G.induce S' :=
        digraphIsoToIso
          { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl
            map_rel_iff' := fun {a b} ↦ by
              change (G.induce S').Adj _ _ ↔ ((G.induce S).deleteVertex v).Adj a b
              simp only [deleteVertex_adj]
              exact (induce_adj G S' _ _).trans (induce_adj G S a.1 b.1).symm }
      obtain ⟨T, _, hTstiff, hTsub, hTfolds, hTcore⟩ := ih _ hcard' S' rfl hcore'
      have hvT : v ∉ (Subtype.val ⁻¹' T : Set S) := fun hmem ↦ (hTsub hmem).2 rfl
      have hsubS : T ⊆ S := fun x hx ↦ (hTsub hx).1
      refine ⟨T, inferInstance, hTstiff, hsubS,
        .step hvT hfold (FoldsDownToSubset.of_iso edel (fun _ ↦ Iff.rfl) hTfolds), hTcore⟩

end FinSymGraph

end Papers.arxiv_2301_13587
