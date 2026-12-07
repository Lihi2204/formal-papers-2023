module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Doctrine
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Set.Image
public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Powerset Doctrines, Richness, and Consistency

This module formalizes part of Francesca Guffanti, *Rich doctrines and Henkin's Theorem*
(`arXiv:2310.08374v2`, 2023): it constructs the subsets doctrine, the non-empty subsets doctrine,
richness, $\varepsilon$-operators, consistency, and two-valuedness for Lawvere doctrines using
standard Lean axioms.

## Main declarations

- `NonemptySet`: the category $\mathrm{Set}_*$ of non-empty sets and functions, together with its
  finite product structure, product/terminal isomorphisms, and term-evaluation equivalence
  `homTerminalEquiv`.
- `powersetDoctrine`: the subsets doctrine $\mathscr{P} : \mathrm{Set}^{\mathrm{op}} \to
  \mathrm{Pos}$ together with all structural mixins (primary, bottom, bounded, finite joins,
  implicational, Heyting, Boolean, elementary, existential, universal) and fiber
  characterizations.
- `nonemptyPowersetDoctrine`: the non-empty subsets doctrine $\mathscr{P}_* :
  \mathrm{Set}_*^{\mathrm{op}} \to \mathrm{Pos}$ together with all structural mixins and
  exact fiber characterizations for every logical operation.
- `IsRich`, `IsRich.nonempty_hom_terminal`, `IsRich.exists_eq_reindex`,
  `not_isRich_powersetDoctrine`, `isRich_nonemptyPowersetDoctrine`: rich existential doctrines
  and the contrast between $\mathscr{P}$ and $\mathscr{P}_*$.
- `HasEpsilonOperator`, `HasEpsilonOperator.isRich`: existential doctrines equipped with an
  $\varepsilon$-operator and the implication that every such doctrine is rich.
- `IsConsistent`, `IsTwoValued`, `isConsistent_tfae`, `IsRich.nontrivial_fiber_of_isConsistent`,
  `IsConsistent.of_hom`: consistency, two-valuedness, their four-way equivalence for bounded
  doctrines, non-triviality of all fibers in consistent rich bounded doctrines, and reflection of
  consistency along bounded doctrine morphisms.

## Paper correspondence

- Section 2 (`ex:doctr` (a), primary and elementary examples): `powersetDoctrine` and its
  primary, elementary, existential, universal, Heyting, and Boolean structure.
- Section 3 (`def_rich`, Remarks 3.2, 3.3, 3.5, Example 3.4): `NonemptySet`,
  `nonemptyPowersetDoctrine`, `IsRich`, `IsRich.nonempty_hom_terminal`,
  `IsRich.exists_eq_reindex`, `not_isRich_powersetDoctrine`, `isRich_nonemptyPowersetDoctrine`,
  `HasEpsilonOperator`, `HasEpsilonOperator.isRich`.
- Section 3.4 (Definition 3.14, Lemma 3.15, Remark 3.16): `IsConsistent`, `IsTwoValued`,
  `isConsistent_tfae`, `IsRich.nontrivial_fiber_of_isConsistent`, `IsConsistent.of_hom`.
-/

public section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

/-! ### Category of non-empty sets -/

/-- A non-empty set (object of the category $\mathrm{Set}_*$). -/
structure NonemptySet : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  /-- Witness that the carrier is non-empty. -/
  [nonempty : Nonempty carrier]

/-- Coercion of a `NonemptySet` to its underlying type. -/
instance instCoeSortNonemptySet : CoeSort NonemptySet.{u} (Type u) :=
  ⟨NonemptySet.carrier⟩

/-- Every object of `NonemptySet` has a non-empty underlying type. -/
instance instNonemptyNonemptySet (A : NonemptySet.{u}) : Nonempty A :=
  A.nonempty

/-- Construct an object of `NonemptySet` from a non-empty type. -/
abbrev NonemptySet.of (α : Type u) [Nonempty α] : NonemptySet.{u} :=
  ⟨α⟩

/-- Category structure on `NonemptySet`, with arbitrary functions as morphisms. -/
instance instCategoryNonemptySet : Category.{u} NonemptySet.{u} where
  Hom A B := A → B
  id _ := _root_.id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Evaluation of the identity morphism in `NonemptySet`. -/
@[simp] theorem NonemptySet.id_apply (A : NonemptySet.{u}) (a : A) :
    (𝟙 A : A ⟶ A) a = a := rfl

/-- Evaluation of morphism composition in `NonemptySet`. -/
@[simp] theorem NonemptySet.comp_apply {A B C : NonemptySet.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl

/-- Extensionality for morphisms in `NonemptySet`. -/
theorem NonemptySet.hom_ext {A B : NonemptySet.{u}} {f g : A ⟶ B}
    (h : ∀ a : A, f a = g a) : f = g :=
  funext h

/-- Explicit binary product cone in `NonemptySet` with vertex `A × B`. -/
def NonemptySet.binaryProductCone (A B : NonemptySet.{u}) : BinaryFan A B :=
  BinaryFan.mk (P := ⟨A × B⟩) _root_.Prod.fst _root_.Prod.snd

/-- The explicit binary product cone in `NonemptySet` is a limit cone. -/
def NonemptySet.binaryProductIsLimit (A B : NonemptySet.{u}) :
    IsLimit (NonemptySet.binaryProductCone A B) :=
  BinaryFan.IsLimit.mk _
    (fun f g x ↦ (f x, g x))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ hm1 hm2 ↦ funext fun x ↦ Prod.ext (congrFun hm1 x) (congrFun hm2 x))

/-- `NonemptySet` has all binary products. -/
instance instHasBinaryProductsNonemptySet : HasBinaryProducts NonemptySet.{u} :=
  have : ∀ {A B : NonemptySet.{u}}, HasLimit (pair A B) := fun {A B} ↦
    HasLimit.mk ⟨NonemptySet.binaryProductCone A B, NonemptySet.binaryProductIsLimit A B⟩
  hasBinaryProducts_of_hasLimit_pair NonemptySet.{u}

/-- `⟨PUnit⟩` is a terminal object in `NonemptySet`. -/
def NonemptySet.isTerminalPUnit : IsTerminal (NonemptySet.mk PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ _ ↦ PUnit.unit) (fun _ _ ↦ rfl)

/-- `NonemptySet` has a terminal object. -/
instance instHasTerminalNonemptySet : HasTerminal NonemptySet.{u} :=
  NonemptySet.isTerminalPUnit.hasTerminal

/-- `NonemptySet` has all finite products. -/
instance instHasFiniteProductsNonemptySet : HasFiniteProducts NonemptySet.{u} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Canonical isomorphism between the categorical binary product `A ⨯ B` in `NonemptySet`
and the Cartesian product `⟨A × B⟩`. -/
noncomputable def nonemptySetProdIso (A B : NonemptySet.{u}) :
    (A ⨯ B) ≅ ⟨A × B⟩ :=
  limit.isoLimitCone ⟨NonemptySet.binaryProductCone A B, NonemptySet.binaryProductIsLimit A B⟩

/-- First coordinate of `(nonemptySetProdIso A B).hom`. -/
@[simp] theorem nonemptySetProdIso_hom_fst (A B : NonemptySet.{u})
    (p : (A ⨯ B : NonemptySet.{u})) :
    ((nonemptySetProdIso A B).hom p).1 = (prod.fst : A ⨯ B ⟶ A) p := by
  have h : (nonemptySetProdIso A B).hom ≫ (NonemptySet.binaryProductCone A B).fst = prod.fst :=
    limit.isoLimitCone_hom_π
      ⟨NonemptySet.binaryProductCone A B, NonemptySet.binaryProductIsLimit A B⟩
      ⟨WalkingPair.left⟩
  exact congrFun h p

/-- Second coordinate of `(nonemptySetProdIso A B).hom`. -/
@[simp] theorem nonemptySetProdIso_hom_snd (A B : NonemptySet.{u})
    (p : (A ⨯ B : NonemptySet.{u})) :
    ((nonemptySetProdIso A B).hom p).2 = (prod.snd : A ⨯ B ⟶ B) p := by
  have h : (nonemptySetProdIso A B).hom ≫ (NonemptySet.binaryProductCone A B).snd = prod.snd :=
    limit.isoLimitCone_hom_π
      ⟨NonemptySet.binaryProductCone A B, NonemptySet.binaryProductIsLimit A B⟩
      ⟨WalkingPair.right⟩
  exact congrFun h p

/-- First projection of `(nonemptySetProdIso A B).inv (a, b)`. -/
@[simp] theorem nonemptySetProdIso_inv_fst (A B : NonemptySet.{u}) (a : A) (b : B) :
    (prod.fst : A ⨯ B ⟶ A) ((nonemptySetProdIso A B).inv (a, b)) = a := by
  have h : (nonemptySetProdIso A B).inv ≫ prod.fst = (NonemptySet.binaryProductCone A B).fst :=
    limit.isoLimitCone_inv_π
      ⟨NonemptySet.binaryProductCone A B, NonemptySet.binaryProductIsLimit A B⟩
      ⟨WalkingPair.left⟩
  exact congrFun h (a, b)

/-- Second projection of `(nonemptySetProdIso A B).inv (a, b)`. -/
@[simp] theorem nonemptySetProdIso_inv_snd (A B : NonemptySet.{u}) (a : A) (b : B) :
    (prod.snd : A ⨯ B ⟶ B) ((nonemptySetProdIso A B).inv (a, b)) = b := by
  have h : (nonemptySetProdIso A B).inv ≫ prod.snd = (NonemptySet.binaryProductCone A B).snd :=
    limit.isoLimitCone_inv_π
      ⟨NonemptySet.binaryProductCone A B, NonemptySet.binaryProductIsLimit A B⟩
      ⟨WalkingPair.right⟩
  exact congrFun h (a, b)

/-- Pointwise extensionality in the categorical product `A ⨯ B` of `NonemptySet`. -/
theorem nonemptySet_prod_ext {A B : NonemptySet.{u}} {p q : (A ⨯ B : NonemptySet.{u})}
    (h1 : (prod.fst : A ⨯ B ⟶ A) p = (prod.fst : A ⨯ B ⟶ A) q)
    (h2 : (prod.snd : A ⨯ B ⟶ B) p = (prod.snd : A ⨯ B ⟶ B) q) : p = q := by
  have hhom : (nonemptySetProdIso A B).hom p = (nonemptySetProdIso A B).hom q :=
    Prod.ext (by simp [h1]) (by simp [h2])
  have hinv := congrArg (nonemptySetProdIso A B).inv hhom
  simpa [← NonemptySet.comp_apply] using hinv

/-- Every pair `(a, b)` arises as the projections of an element of `A ⨯ B` in `NonemptySet`. -/
theorem nonemptySet_exists_prod {A B : NonemptySet.{u}} (a : A) (b : B) :
    ∃ p : (A ⨯ B : NonemptySet.{u}),
      (prod.fst : A ⨯ B ⟶ A) p = a ∧ (prod.snd : A ⨯ B ⟶ B) p = b :=
  ⟨(nonemptySetProdIso A B).inv (a, b), by simp, by simp⟩

/-- First projection of `prod.lift f g` applied to a point in `NonemptySet`. -/
@[simp] theorem nonemptySet_prod_lift_fst {X A B : NonemptySet.{u}}
    (f : X ⟶ A) (g : X ⟶ B) (x : X) :
    (prod.fst : A ⨯ B ⟶ A) (prod.lift f g x) = f x :=
  congrFun (prod.lift_fst f g) x

/-- Second projection of `prod.lift f g` applied to a point in `NonemptySet`. -/
@[simp] theorem nonemptySet_prod_lift_snd {X A B : NonemptySet.{u}}
    (f : X ⟶ A) (g : X ⟶ B) (x : X) :
    (prod.snd : A ⨯ B ⟶ B) (prod.lift f g x) = g x :=
  congrFun (prod.lift_snd f g) x

/-- First projection of `prod.map f g` applied to a point in `NonemptySet`. -/
@[simp] theorem nonemptySet_prod_map_fst {A B C D : NonemptySet.{u}}
    (f : A ⟶ C) (g : B ⟶ D) (p : (A ⨯ B : NonemptySet.{u})) :
    (prod.fst : C ⨯ D ⟶ C) (prod.map f g p) = f ((prod.fst : A ⨯ B ⟶ A) p) :=
  congrFun (prod.map_fst f g) p

/-- Second projection of `prod.map f g` applied to a point in `NonemptySet`. -/
@[simp] theorem nonemptySet_prod_map_snd {A B C D : NonemptySet.{u}}
    (f : A ⟶ C) (g : B ⟶ D) (p : (A ⨯ B : NonemptySet.{u})) :
    (prod.snd : C ⨯ D ⟶ D) (prod.map f g p) = g ((prod.snd : A ⨯ B ⟶ B) p) :=
  congrFun (prod.map_snd f g) p

/-- Canonical isomorphism between `⊤_ NonemptySet` and `⟨PUnit⟩`. -/
noncomputable def nonemptySetTerminalIso : (⊤_ NonemptySet.{u}) ≅ ⟨PUnit.{u + 1}⟩ :=
  terminalIsTerminal.uniqueUpToIso NonemptySet.isTerminalPUnit

/-- The terminal object of `NonemptySet` has a unique element. -/
noncomputable instance instUniqueTerminalNonemptySet : Unique (⊤_ NonemptySet.{u}) where
  default := nonemptySetTerminalIso.inv PUnit.unit
  uniq x := by
    have h : nonemptySetTerminalIso.hom x = PUnit.unit := Subsingleton.elim _ _
    have hinv := congrArg nonemptySetTerminalIso.inv h
    simpa [← NonemptySet.comp_apply] using hinv

/-- Evaluate a closed term `⊤_ NonemptySet ⟶ A` at the unique element of `⊤_ NonemptySet`. -/
noncomputable def evalTerm {A : NonemptySet.{u}} (c : ⊤_ NonemptySet.{u} ⟶ A) : A :=
  c default

/-- Definitional unfolding of `evalTerm`. -/
theorem evalTerm_def {A : NonemptySet.{u}} (c : ⊤_ NonemptySet.{u} ⟶ A) :
    evalTerm c = c default := by rfl

/-- Constant closed term `⊤_ NonemptySet ⟶ A` picking an element `a : A`. -/
def fromTerm {A : NonemptySet.{u}} (a : A) : ⊤_ NonemptySet.{u} ⟶ A :=
  fun _ ↦ a

/-- Definitional unfolding of `fromTerm`. -/
theorem fromTerm_def {A : NonemptySet.{u}} (a : A) :
    fromTerm a = fun _ ↦ a := by rfl

/-- Pointwise evaluation of `fromTerm`. -/
@[simp] theorem fromTerm_apply {A : NonemptySet.{u}} (a : A) (t : ⊤_ NonemptySet.{u}) :
    fromTerm a t = a := by rfl

/-- Evaluating `fromTerm a` recovers `a`. -/
@[simp] theorem evalTerm_fromTerm {A : NonemptySet.{u}} (a : A) :
    evalTerm (fromTerm a) = a := by rfl

/-- Reconstructing a closed term from its evaluation recovers the morphism. -/
@[simp] theorem fromTerm_evalTerm {A : NonemptySet.{u}} (c : ⊤_ NonemptySet.{u} ⟶ A) :
    fromTerm (evalTerm c) = c := by
  funext t
  rw [fromTerm_apply, evalTerm_def, Subsingleton.elim t default]

/-- Evaluating a postcomposed closed term applies the morphism to the evaluated element. -/
@[simp] theorem evalTerm_comp {A B : NonemptySet.{u}}
    (c : ⊤_ NonemptySet.{u} ⟶ A) (f : A ⟶ B) :
    evalTerm (c ≫ f) = f (evalTerm c) := by rfl

/-- Equivalence between closed terms `⊤_ NonemptySet ⟶ A` and elements of `A`. -/
noncomputable def homTerminalEquiv (A : NonemptySet.{u}) :
    (⊤_ NonemptySet.{u} ⟶ A) ≃ A where
  toFun := evalTerm
  invFun := fromTerm
  left_inv := fromTerm_evalTerm
  right_inv := evalTerm_fromTerm

/-! ### Private set-order helpers -/

private lemma set_subset_compl_union_iff {α : Type u} {x a b : Set α} :
    x ⊆ aᶜ ∪ b ↔ x ∩ a ⊆ b := by
  constructor
  · intro h p ⟨hpx, hpa⟩
    rcases h hpx with hna | hb
    · exact absurd hpa hna
    · exact hb
  · intro h p hpx
    by_cases hpa : p ∈ a
    · exact Or.inr (h ⟨hpx, hpa⟩)
    · exact Or.inl hpa

private lemma set_preimage_inf_iff {α β : Type u} (f : α → β) {a b m : Set β}
    (hm : ∀ x : Set β, x ⊆ m ↔ x ⊆ a ∧ x ⊆ b) (x : Set α) :
    x ⊆ f ⁻¹' m ↔ x ⊆ f ⁻¹' a ∧ x ⊆ f ⁻¹' b := by
  have hm' : m = a ∩ b :=
    le_antisymm (Set.subset_inter_iff.mpr ((hm m).mp le_rfl))
      ((hm (a ∩ b)).mpr ⟨Set.inter_subset_left, Set.inter_subset_right⟩)
  subst hm'
  rw [Set.preimage_inter]
  exact Set.subset_inter_iff

private lemma set_preimage_sup_iff {α β : Type u} (f : α → β) {a b j : Set β}
    (hj : ∀ x : Set β, j ⊆ x ↔ a ⊆ x ∧ b ⊆ x) (x : Set α) :
    f ⁻¹' j ⊆ x ↔ f ⁻¹' a ⊆ x ∧ f ⁻¹' b ⊆ x := by
  have hj' : j = a ∪ b :=
    le_antisymm ((hj (a ∪ b)).mpr ⟨Set.subset_union_left, Set.subset_union_right⟩)
      (Set.union_subset_iff.mpr ((hj j).mp le_rfl))
  subst hj'
  rw [Set.preimage_union]
  exact Set.union_subset_iff

private lemma set_preimage_imp_iff {α β : Type u} (f : α → β) {a b c : Set β}
    (hc : ∀ x : Set β, x ⊆ c ↔ x ∩ a ⊆ b) (x : Set α) :
    x ⊆ f ⁻¹' c ↔ x ∩ f ⁻¹' a ⊆ f ⁻¹' b := by
  have hc' : c = aᶜ ∪ b :=
    le_antisymm (set_subset_compl_union_iff.mpr ((hc c).mp le_rfl))
      ((hc (aᶜ ∪ b)).mpr (set_subset_compl_union_iff.mp (subset_refl _)))
  subst hc'
  rw [Set.preimage_union, Set.preimage_compl]
  exact set_subset_compl_union_iff

/-! ### Subsets doctrine `powersetDoctrine` -/

private lemma types_prod_ext {A B : Type u} {p q : A ⨯ B}
    (h1 : (prod.fst : A ⨯ B ⟶ A) p = (prod.fst : A ⨯ B ⟶ A) q)
    (h2 : (prod.snd : A ⨯ B ⟶ B) p = (prod.snd : A ⨯ B ⟶ B) q) : p = q := by
  have h1' : ((Types.binaryProductIso A B).hom p).1 =
      ((Types.binaryProductIso A B).hom q).1 := by
    have hp := types_congr_hom (Types.binaryProductIso_hom_comp_fst A B) p
    have hq := types_congr_hom (Types.binaryProductIso_hom_comp_fst A B) q
    simp only [types_comp_apply, TypeCat.ofHom_apply] at hp hq
    rw [hp, hq, h1]
  have h2' : ((Types.binaryProductIso A B).hom p).2 =
      ((Types.binaryProductIso A B).hom q).2 := by
    have hp := types_congr_hom (Types.binaryProductIso_hom_comp_snd A B) p
    have hq := types_congr_hom (Types.binaryProductIso_hom_comp_snd A B) q
    simp only [types_comp_apply, TypeCat.ofHom_apply] at hp hq
    rw [hp, hq, h2]
  have hinv := congrArg (Types.binaryProductIso A B).inv (Prod.ext h1' h2')
  simpa [← types_comp_apply] using hinv

private lemma types_exists_prod {A B : Type u} (a : A) (b : B) :
    ∃ p : A ⨯ B, (prod.fst : A ⨯ B ⟶ A) p = a ∧ (prod.snd : A ⨯ B ⟶ B) p = b := by
  refine ⟨(Types.binaryProductIso A B).inv (a, b), ?_, ?_⟩
  · have h := types_congr_hom (Types.binaryProductIso_inv_comp_fst A B) (a, b)
    simp only [types_comp_apply, TypeCat.ofHom_apply] at h
    exact h
  · have h := types_congr_hom (Types.binaryProductIso_inv_comp_snd A B) (a, b)
    simp only [types_comp_apply, TypeCat.ofHom_apply] at h
    exact h

private lemma types_prod_lift_fst {X A B : Type u} (f : X ⟶ A) (g : X ⟶ B) (x : X) :
    (prod.fst : A ⨯ B ⟶ A) (prod.lift f g x) = f x := by
  rw [← types_comp_apply, prod.lift_fst]

private lemma types_prod_lift_snd {X A B : Type u} (f : X ⟶ A) (g : X ⟶ B) (x : X) :
    (prod.snd : A ⨯ B ⟶ B) (prod.lift f g x) = g x := by
  rw [← types_comp_apply, prod.lift_snd]

private lemma types_prod_map_fst {A B C D : Type u} (f : A ⟶ C) (g : B ⟶ D) (p : A ⨯ B) :
    (prod.fst : C ⨯ D ⟶ C) (prod.map f g p) = f ((prod.fst : A ⨯ B ⟶ A) p) := by
  rw [← types_comp_apply, prod.map_fst, types_comp_apply]

private lemma types_prod_map_snd {A B C D : Type u} (f : A ⟶ C) (g : B ⟶ D) (p : A ⨯ B) :
    (prod.snd : C ⨯ D ⟶ D) (prod.map f g p) = g ((prod.snd : A ⨯ B ⟶ B) p) := by
  rw [← types_comp_apply, prod.map_snd, types_comp_apply]

/-- The subsets doctrine $\mathscr{P} : \mathrm{Set}^{\mathrm{op}} \to \mathrm{Pos}$,
assigning to each set its poset of subsets ordered by inclusion and to each function its
preimage map. -/
abbrev powersetDoctrine : Doctrine.{u + 1, u, u} where
  C := Type u
  cat := inferInstance
  finProd := inferInstance
  P :=
    { obj := fun X ↦ PartOrd.of (Set (unop X))
      map := fun f ↦ PartOrd.ofHom ⟨Set.preimage f.unop, fun _ _ h _ hx ↦ h hx⟩
      map_id := fun _ ↦ by
        ext S x
        simp
      map_comp := fun _ _ ↦ by
        ext S x
        rfl }

/-- Reindexing in `powersetDoctrine` is preimage. -/
@[simp] theorem powersetDoctrine_reindex_apply {X Y : Type u} (f : X ⟶ Y) (S : Set Y) :
    powersetDoctrine.reindex f S = f ⁻¹' S := rfl

/-- `powersetDoctrine` is a primary doctrine with `Set.univ` as top and `∩` as meet. -/
instance instIsPrimaryPowersetDoctrine : powersetDoctrine.{u}.IsPrimary where
  exists_top _ := ⟨Set.univ, fun _ ↦ Set.subset_univ _⟩
  exists_inf _ a b := ⟨a ∩ b, fun _ ↦ Set.subset_inter_iff⟩
  reindex_top _ _ ht _ _ _ := ht Set.univ trivial
  reindex_inf f _ _ _ hm x := set_preimage_inf_iff f hm x

/-- `powersetDoctrine` has bottom elements given by `∅`. -/
instance instHasBotPowersetDoctrine : powersetDoctrine.{u}.HasBot where
  exists_bot _ := ⟨∅, fun _ ↦ Set.empty_subset _⟩
  reindex_bot _ _ hb _ _ hx := False.elim (hb ∅ hx)

/-- `powersetDoctrine` is bounded. -/
theorem powersetDoctrine_isBounded : powersetDoctrine.{u}.IsBounded := inferInstance

/-- `powersetDoctrine` has finite joins given by `∅` and `∪`. -/
instance instHasFiniteJoinsPowersetDoctrine : powersetDoctrine.{u}.HasFiniteJoins where
  exists_sup _ a b := ⟨a ∪ b, fun _ ↦ Set.union_subset_iff⟩
  reindex_sup f _ _ _ hj x := set_preimage_sup_iff f hj x

/-- Top element of a fiber of `powersetDoctrine`. -/
@[simp] theorem powersetDoctrine_top (X : Type u) :
    powersetDoctrine.top X = Set.univ :=
  (powersetDoctrine.eq_top_of_forall_le fun _ ↦ Set.subset_univ _).symm

/-- Bounded top element of a fiber of `powersetDoctrine`. -/
@[simp] theorem powersetDoctrine_boundedTop (X : Type u) :
    powersetDoctrine.boundedTop X = Set.univ := by
  rw [powersetDoctrine.boundedTop_eq_top, powersetDoctrine_top]

/-- Bottom element of a fiber of `powersetDoctrine`. -/
@[simp] theorem powersetDoctrine_bot (X : Type u) :
    powersetDoctrine.bot X = ∅ :=
  (powersetDoctrine.eq_bot_of_forall_le fun _ ↦ Set.empty_subset _).symm

/-- Binary meet in a fiber of `powersetDoctrine`. -/
@[simp] theorem powersetDoctrine_inf (X : Type u) (a b : Set X) :
    powersetDoctrine.inf X a b = a ∩ b :=
  (powersetDoctrine.eq_inf_of_iff fun _ ↦ Set.subset_inter_iff).symm

/-- Binary join in a fiber of `powersetDoctrine`. -/
@[simp] theorem powersetDoctrine_sup (X : Type u) (a b : Set X) :
    powersetDoctrine.sup X a b = a ∪ b :=
  (powersetDoctrine.eq_sup_of_iff fun _ ↦ Set.union_subset_iff).symm

/-- `powersetDoctrine` is implicational with relative pseudocomplement `aᶜ ∪ b`. -/
instance instIsImplicativePowersetDoctrine : powersetDoctrine.{u}.IsImplicative where
  exists_imp X a b := ⟨aᶜ ∪ b, fun x ↦ by
    rw [powersetDoctrine_inf]
    exact set_subset_compl_union_iff⟩
  reindex_imp f _ _ _ hc x := by
    rw [powersetDoctrine_inf]
    exact set_preimage_imp_iff f (fun y ↦ by simpa [powersetDoctrine_inf] using hc y) x

/-- Implication in a fiber of `powersetDoctrine`. -/
@[simp] theorem powersetDoctrine_imp (X : Type u) (a b : Set X) :
    powersetDoctrine.imp X a b = aᶜ ∪ b :=
  (powersetDoctrine.eq_imp_of_iff fun x ↦ by
    rw [powersetDoctrine_inf]
    exact set_subset_compl_union_iff).symm

/-- Membership characterization of implication in `powersetDoctrine`. -/
theorem mem_powersetDoctrine_imp_iff (X : Type u) (a b : Set X) (x : X) :
    x ∈ powersetDoctrine.imp X a b ↔ (x ∈ a → x ∈ b) := by
  rw [powersetDoctrine_imp]
  simp [imp_iff_not_or]

/-- Negation in a fiber of `powersetDoctrine` is set complement. -/
@[simp] theorem powersetDoctrine_neg (X : Type u) (a : Set X) :
    powersetDoctrine.neg X a = aᶜ := by
  rw [powersetDoctrine.neg_def, powersetDoctrine_imp, powersetDoctrine_bot, Set.union_empty]

/-- `powersetDoctrine` is a Heyting doctrine. -/
instance instIsHeytingPowersetDoctrine : powersetDoctrine.{u}.IsHeyting where

/-- `powersetDoctrine` is a Boolean doctrine. -/
instance instIsBooleanPowersetDoctrine : powersetDoctrine.{u}.IsBoolean where
  neg_neg X a := by simp

private def powersetDiag (A : Type u) : Set (A ⨯ A) :=
  {p : A ⨯ A | (prod.fst : A ⨯ A ⟶ A) p = (prod.snd : A ⨯ A ⟶ A) p}

private lemma powersetDiag_axioms :
    (∀ A : Type u, powersetDoctrine.{u}.top A ≤
        powersetDoctrine.{u}.reindex (prod.lift (𝟙 A) (𝟙 A)) (powersetDiag A)) ∧
    (∀ (A : Type u) (α : Set A),
        powersetDoctrine.{u}.inf (A ⨯ A)
            (powersetDoctrine.{u}.reindex prod.fst α) (powersetDiag A) ≤
          powersetDoctrine.{u}.reindex prod.snd α) ∧
    (∀ A B : Type u,
        powersetDoctrine.{u}.inf ((A ⨯ B) ⨯ (A ⨯ B))
          (powersetDoctrine.{u}.reindex
            (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A)) (powersetDiag A))
          (powersetDoctrine.{u}.reindex
            (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B)) (powersetDiag B)) ≤
            powersetDiag (A ⨯ B)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A x _
    change (prod.fst : A ⨯ A ⟶ A) (prod.lift (𝟙 A) (𝟙 A) x) =
      (prod.snd : A ⨯ A ⟶ A) (prod.lift (𝟙 A) (𝟙 A) x)
    rw [types_prod_lift_fst, types_prod_lift_snd]
  · intro A α p hp
    rw [powersetDoctrine_inf] at hp
    change (prod.snd : A ⨯ A ⟶ A) p ∈ α
    exact hp.2 ▸ hp.1
  · intro A B p hp
    rw [powersetDoctrine_inf] at hp
    obtain ⟨h1, h2⟩ := hp
    change (prod.fst : A ⨯ A ⟶ A)
        (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A) p) =
      (prod.snd : A ⨯ A ⟶ A)
        (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A) p) at h1
    change (prod.fst : B ⨯ B ⟶ B)
        (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B) p) =
      (prod.snd : B ⨯ B ⟶ B)
        (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B) p) at h2
    rw [types_prod_map_fst, types_prod_map_snd] at h1 h2
    exact types_prod_ext h1 h2

/-- `powersetDoctrine` is an elementary doctrine with diagonal fibered equality. -/
instance instIsElementaryPowersetDoctrine : powersetDoctrine.{u}.IsElementary where
  exists_eq := ⟨powersetDiag, powersetDiag_axioms⟩

/-- Characterization of fibered equality in `powersetDoctrine`. -/
theorem powersetDoctrine_eq (A : Type u) :
    Doctrine.IsElementary.eq powersetDoctrine A =
      {p : A ⨯ A | (prod.fst : A ⨯ A ⟶ A) p = (prod.snd : A ⨯ A ⟶ A) p} :=
  (Doctrine.IsElementary.eq_unique powersetDoctrine powersetDiag
    powersetDiag_axioms.1 powersetDiag_axioms.2.1 powersetDiag_axioms.2.2 A).symm

/-- Membership characterization of fibered equality in `powersetDoctrine`. -/
@[simp] theorem mem_powersetDoctrine_eq_iff (A : Type u) (p : A ⨯ A) :
    p ∈ Doctrine.IsElementary.eq powersetDoctrine A ↔
      (prod.fst : A ⨯ A ⟶ A) p = (prod.snd : A ⨯ A ⟶ A) p := by
  rw [powersetDoctrine_eq]
  rfl

/-- Under `Types.binaryProductIso A A`, fibered equality in `powersetDoctrine` is the
diagonal `{(a, a) | a ∈ A}`. -/
theorem powersetDoctrine_reindex_binaryProductIso_inv_eq (A : Type u) :
    powersetDoctrine.reindex (Types.binaryProductIso A A).inv
        (Doctrine.IsElementary.eq powersetDoctrine A) =
      {p : A × A | p.1 = p.2} := by
  ext ⟨a, b⟩
  change ((Types.binaryProductIso A A).inv (a, b)) ∈
      Doctrine.IsElementary.eq powersetDoctrine A ↔ a = b
  rw [mem_powersetDoctrine_eq_iff]
  have h1 := types_congr_hom (Types.binaryProductIso_inv_comp_fst A A) (a, b)
  have h2 := types_congr_hom (Types.binaryProductIso_inv_comp_snd A A) (a, b)
  simp only [types_comp_apply, TypeCat.ofHom_apply] at h1 h2
  rw [h1, h2]

/-- `powersetDoctrine` is an existential doctrine with existential quantification given by
direct image along the first projection. -/
instance instIsExistentialPowersetDoctrine : powersetDoctrine.{u}.IsExistential where
  exists_quant := by
    refine ⟨fun C B ↦ ⟨fun S ↦ (prod.fst : C ⨯ B ⟶ C) '' S, fun _ _ h ↦ Set.image_mono h⟩,
      ?_, ?_, ?_⟩
    · intro C B S T
      exact Set.image_subset_iff
    · intro C C' B f S
      ext c
      simp only [OrderHom.coe_mk, Set.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨prod.map f (𝟙 B) p, hp, types_prod_map_fst f (𝟙 B) p⟩
      · rintro ⟨q, hq, hfq⟩
        obtain ⟨p, hp1, hp2⟩ := types_exists_prod c ((prod.snd : C' ⨯ B ⟶ B) q)
        refine ⟨p, ?_, hp1⟩
        have hmap : prod.map f (𝟙 B) p = q := by
          apply types_prod_ext
          · rw [types_prod_map_fst, hp1]
            exact hfq.symm
          · rw [types_prod_map_snd, hp2, types_id_apply]
        change prod.map f (𝟙 B) p ∈ S
        rwa [hmap]
    · intro C B S T
      simp only [OrderHom.coe_mk, powersetDoctrine_inf]
      exact Set.image_inter_preimage _ _ _

/-- Direct-image characterization of `existsQuant` in `powersetDoctrine`. -/
theorem powersetDoctrine_existsQuant (C B : Type u) (S : Set (C ⨯ B)) :
    powersetDoctrine.existsQuant C B S = (prod.fst : C ⨯ B ⟶ C) '' S :=
  (powersetDoctrine.eq_existsQuant_of_adj fun _ ↦ Set.image_subset_iff).symm

/-- Membership characterization of `existsQuant` in `powersetDoctrine`. -/
@[simp] theorem mem_powersetDoctrine_existsQuant_iff (C B : Type u) (S : Set (C ⨯ B)) (c : C) :
    c ∈ powersetDoctrine.existsQuant C B S ↔
      ∃ p : C ⨯ B, (prod.fst : C ⨯ B ⟶ C) p = c ∧ p ∈ S := by
  rw [powersetDoctrine_existsQuant]
  exact ⟨fun ⟨p, hp, hpc⟩ ↦ ⟨p, hpc, hp⟩, fun ⟨p, hpc, hp⟩ ↦ ⟨p, hp, hpc⟩⟩

/-- `powersetDoctrine` is a universal doctrine. -/
theorem powersetDoctrine_isUniversal : powersetDoctrine.{u}.IsUniversal := inferInstance

/-- Characterization of `forallQuant` in `powersetDoctrine`. -/
theorem powersetDoctrine_forallQuant (C B : Type u) (S : Set (C ⨯ B)) :
    powersetDoctrine.forallQuant C B S =
      {c : C | ∀ p : C ⨯ B, (prod.fst : C ⨯ B ⟶ C) p = c → p ∈ S} := by
  symm
  apply powersetDoctrine.eq_forallQuant_of_adj
  intro T
  constructor
  · intro h p hp
    exact h hp p rfl
  · intro h c hc p hpc
    exact h (show (prod.fst : C ⨯ B ⟶ C) p ∈ T from hpc.symm ▸ hc)

/-- Membership characterization of `forallQuant` in `powersetDoctrine`. -/
@[simp] theorem mem_powersetDoctrine_forallQuant_iff (C B : Type u) (S : Set (C ⨯ B)) (c : C) :
    c ∈ powersetDoctrine.forallQuant C B S ↔
      ∀ p : C ⨯ B, (prod.fst : C ⨯ B ⟶ C) p = c → p ∈ S := by
  rw [powersetDoctrine_forallQuant]
  rfl

/-! ### Non-empty subsets doctrine `nonemptyPowersetDoctrine` -/

/-- The non-empty subsets doctrine
$\mathscr{P}_* : \mathrm{Set}_*^{\mathrm{op}} \to \mathrm{Pos}$, assigning to each non-empty
set its poset of subsets ordered by inclusion and to each function its preimage map. -/
abbrev nonemptyPowersetDoctrine : Doctrine.{u + 1, u, u} where
  C := NonemptySet.{u}
  cat := inferInstance
  finProd := inferInstance
  P :=
    { obj := fun X ↦ PartOrd.of (Set (unop X).carrier)
      map := fun f ↦ PartOrd.ofHom ⟨Set.preimage f.unop, fun _ _ h _ hx ↦ h hx⟩
      map_id := fun _ ↦ by
        ext S x
        rfl
      map_comp := fun _ _ ↦ by
        ext S x
        rfl }

/-- Reindexing in `nonemptyPowersetDoctrine` is preimage. -/
@[simp] theorem nonemptyPowersetDoctrine_reindex_apply {X Y : NonemptySet.{u}}
    (f : X ⟶ Y) (S : Set Y) :
    nonemptyPowersetDoctrine.reindex f S = f ⁻¹' S := rfl

/-- `nonemptyPowersetDoctrine` is a primary doctrine with `Set.univ` as top and `∩` as meet. -/
instance instIsPrimaryNonemptyPowersetDoctrine : nonemptyPowersetDoctrine.{u}.IsPrimary where
  exists_top _ := ⟨Set.univ, fun _ ↦ Set.subset_univ _⟩
  exists_inf _ a b := ⟨a ∩ b, fun _ ↦ Set.subset_inter_iff⟩
  reindex_top _ _ ht _ _ _ := ht Set.univ trivial
  reindex_inf f _ _ _ hm x := set_preimage_inf_iff f hm x

/-- `nonemptyPowersetDoctrine` has bottom elements given by `∅`. -/
instance instHasBotNonemptyPowersetDoctrine : nonemptyPowersetDoctrine.{u}.HasBot where
  exists_bot _ := ⟨∅, fun _ ↦ Set.empty_subset _⟩
  reindex_bot _ _ hb _ _ hx := False.elim (hb ∅ hx)

/-- `nonemptyPowersetDoctrine` is bounded. -/
theorem nonemptyPowersetDoctrine_isBounded : nonemptyPowersetDoctrine.{u}.IsBounded :=
  inferInstance

/-- `nonemptyPowersetDoctrine` has finite joins given by `∅` and `∪`. -/
instance instHasFiniteJoinsNonemptyPowersetDoctrine :
    nonemptyPowersetDoctrine.{u}.HasFiniteJoins where
  exists_sup _ a b := ⟨a ∪ b, fun _ ↦ Set.union_subset_iff⟩
  reindex_sup f _ _ _ hj x := set_preimage_sup_iff f hj x

/-- Top element of a fiber of `nonemptyPowersetDoctrine`. -/
@[simp] theorem nonemptyPowersetDoctrine_top (A : NonemptySet.{u}) :
    nonemptyPowersetDoctrine.top A = Set.univ :=
  (nonemptyPowersetDoctrine.eq_top_of_forall_le fun _ ↦ Set.subset_univ _).symm

/-- Bounded top element of a fiber of `nonemptyPowersetDoctrine`. -/
@[simp] theorem nonemptyPowersetDoctrine_boundedTop (A : NonemptySet.{u}) :
    nonemptyPowersetDoctrine.boundedTop A = Set.univ := by
  rw [nonemptyPowersetDoctrine.boundedTop_eq_top, nonemptyPowersetDoctrine_top]

/-- Bottom element of a fiber of `nonemptyPowersetDoctrine`. -/
@[simp] theorem nonemptyPowersetDoctrine_bot (A : NonemptySet.{u}) :
    nonemptyPowersetDoctrine.bot A = ∅ :=
  (nonemptyPowersetDoctrine.eq_bot_of_forall_le fun _ ↦ Set.empty_subset _).symm

/-- Binary meet in a fiber of `nonemptyPowersetDoctrine`. -/
@[simp] theorem nonemptyPowersetDoctrine_inf (A : NonemptySet.{u}) (S T : Set A) :
    nonemptyPowersetDoctrine.inf A S T = S ∩ T :=
  (nonemptyPowersetDoctrine.eq_inf_of_iff fun _ ↦ Set.subset_inter_iff).symm

/-- Binary join in a fiber of `nonemptyPowersetDoctrine`. -/
@[simp] theorem nonemptyPowersetDoctrine_sup (A : NonemptySet.{u}) (S T : Set A) :
    nonemptyPowersetDoctrine.sup A S T = S ∪ T :=
  (nonemptyPowersetDoctrine.eq_sup_of_iff fun _ ↦ Set.union_subset_iff).symm

/-- `nonemptyPowersetDoctrine` is implicational with relative pseudocomplement `Sᶜ ∪ T`. -/
instance instIsImplicativeNonemptyPowersetDoctrine :
    nonemptyPowersetDoctrine.{u}.IsImplicative where
  exists_imp A S T := ⟨Sᶜ ∪ T, fun X ↦ by
    rw [nonemptyPowersetDoctrine_inf]
    exact set_subset_compl_union_iff⟩
  reindex_imp f _ _ _ hU X := by
    rw [nonemptyPowersetDoctrine_inf]
    exact set_preimage_imp_iff f (fun Y ↦ by simpa [nonemptyPowersetDoctrine_inf] using hU Y) X

/-- Implication in a fiber of `nonemptyPowersetDoctrine`. -/
@[simp] theorem nonemptyPowersetDoctrine_imp (A : NonemptySet.{u}) (S T : Set A) :
    nonemptyPowersetDoctrine.imp A S T = Sᶜ ∪ T :=
  (nonemptyPowersetDoctrine.eq_imp_of_iff fun X ↦ by
    rw [nonemptyPowersetDoctrine_inf]
    exact set_subset_compl_union_iff).symm

/-- Membership characterization of implication in `nonemptyPowersetDoctrine`. -/
theorem mem_nonemptyPowersetDoctrine_imp_iff (A : NonemptySet.{u}) (S T : Set A) (a : A) :
    a ∈ nonemptyPowersetDoctrine.imp A S T ↔ (a ∈ S → a ∈ T) := by
  rw [nonemptyPowersetDoctrine_imp]
  simp [imp_iff_not_or]

/-- Negation in a fiber of `nonemptyPowersetDoctrine` is set complement. -/
@[simp] theorem nonemptyPowersetDoctrine_neg (A : NonemptySet.{u}) (S : Set A) :
    nonemptyPowersetDoctrine.neg A S = Sᶜ := by
  rw [nonemptyPowersetDoctrine.neg_def, nonemptyPowersetDoctrine_imp,
    nonemptyPowersetDoctrine_bot, Set.union_empty]

/-- `nonemptyPowersetDoctrine` is a Heyting doctrine. -/
instance instIsHeytingNonemptyPowersetDoctrine :
    nonemptyPowersetDoctrine.{u}.IsHeyting where

/-- `nonemptyPowersetDoctrine` is a Boolean doctrine. -/
instance instIsBooleanNonemptyPowersetDoctrine :
    nonemptyPowersetDoctrine.{u}.IsBoolean where
  neg_neg A S := by simp

private def nonemptyPowersetDiag (A : NonemptySet.{u}) : Set (A ⨯ A : NonemptySet.{u}) :=
  {p : (A ⨯ A : NonemptySet.{u}) | (prod.fst : A ⨯ A ⟶ A) p = (prod.snd : A ⨯ A ⟶ A) p}

private lemma nonemptyPowersetDiag_axioms :
    (∀ A : NonemptySet.{u}, nonemptyPowersetDoctrine.{u}.top A ≤
        nonemptyPowersetDoctrine.{u}.reindex (prod.lift (𝟙 A) (𝟙 A)) (nonemptyPowersetDiag A)) ∧
    (∀ (A : NonemptySet.{u}) (α : Set A),
        nonemptyPowersetDoctrine.{u}.inf (A ⨯ A)
            (nonemptyPowersetDoctrine.{u}.reindex prod.fst α) (nonemptyPowersetDiag A) ≤
          nonemptyPowersetDoctrine.{u}.reindex prod.snd α) ∧
    (∀ A B : NonemptySet.{u},
        nonemptyPowersetDoctrine.{u}.inf ((A ⨯ B) ⨯ (A ⨯ B))
          (nonemptyPowersetDoctrine.{u}.reindex
            (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A)) (nonemptyPowersetDiag A))
          (nonemptyPowersetDoctrine.{u}.reindex
            (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B)) (nonemptyPowersetDiag B))
            ≤ nonemptyPowersetDiag (A ⨯ B)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A x _
    change (prod.fst : A ⨯ A ⟶ A) (prod.lift (𝟙 A) (𝟙 A) x) =
      (prod.snd : A ⨯ A ⟶ A) (prod.lift (𝟙 A) (𝟙 A) x)
    simp
  · intro A α p hp
    rw [nonemptyPowersetDoctrine_inf] at hp
    change (prod.snd : A ⨯ A ⟶ A) p ∈ α
    exact hp.2 ▸ hp.1
  · intro A B p hp
    rw [nonemptyPowersetDoctrine_inf] at hp
    obtain ⟨h1, h2⟩ := hp
    change (prod.fst : A ⨯ A ⟶ A)
        (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A) p) =
      (prod.snd : A ⨯ A ⟶ A)
        (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A) p) at h1
    change (prod.fst : B ⨯ B ⟶ B)
        (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B) p) =
      (prod.snd : B ⨯ B ⟶ B)
        (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B) p) at h2
    simp only [nonemptySet_prod_map_fst, nonemptySet_prod_map_snd] at h1 h2
    exact nonemptySet_prod_ext h1 h2

/-- `nonemptyPowersetDoctrine` is an elementary doctrine with diagonal fibered equality. -/
instance instIsElementaryNonemptyPowersetDoctrine :
    nonemptyPowersetDoctrine.{u}.IsElementary where
  exists_eq := ⟨nonemptyPowersetDiag, nonemptyPowersetDiag_axioms⟩

/-- Characterization of fibered equality in `nonemptyPowersetDoctrine`. -/
theorem nonemptyPowersetDoctrine_eq (A : NonemptySet.{u}) :
    Doctrine.IsElementary.eq nonemptyPowersetDoctrine A =
      {p : (A ⨯ A : NonemptySet.{u}) | (prod.fst : A ⨯ A ⟶ A) p = (prod.snd : A ⨯ A ⟶ A) p} :=
  (Doctrine.IsElementary.eq_unique nonemptyPowersetDoctrine nonemptyPowersetDiag
    nonemptyPowersetDiag_axioms.1 nonemptyPowersetDiag_axioms.2.1
    nonemptyPowersetDiag_axioms.2.2 A).symm

/-- Membership characterization of fibered equality in `nonemptyPowersetDoctrine`. -/
@[simp] theorem mem_nonemptyPowersetDoctrine_eq_iff
    (A : NonemptySet.{u}) (p : (A ⨯ A : NonemptySet.{u})) :
    p ∈ Doctrine.IsElementary.eq nonemptyPowersetDoctrine A ↔
      (prod.fst : A ⨯ A ⟶ A) p = (prod.snd : A ⨯ A ⟶ A) p := by
  rw [nonemptyPowersetDoctrine_eq]
  rfl

/-- `nonemptyPowersetDoctrine` is an existential doctrine with existential quantification
given by direct image along the first projection. -/
instance instIsExistentialNonemptyPowersetDoctrine :
    nonemptyPowersetDoctrine.{u}.IsExistential where
  exists_quant := by
    refine ⟨fun C B ↦ ⟨fun S ↦ (prod.fst : C ⨯ B ⟶ C) '' S, fun _ _ h ↦ Set.image_mono h⟩,
      ?_, ?_, ?_⟩
    · intro C B S T
      exact Set.image_subset_iff
    · intro C C' B f S
      ext c
      simp only [OrderHom.coe_mk, Set.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨prod.map f (𝟙 B) p, hp, nonemptySet_prod_map_fst f (𝟙 B) p⟩
      · rintro ⟨q, hq, hfq⟩
        obtain ⟨p, hp1, hp2⟩ := nonemptySet_exists_prod c ((prod.snd : C' ⨯ B ⟶ B) q)
        refine ⟨p, ?_, hp1⟩
        have hmap : prod.map f (𝟙 B) p = q := by
          apply nonemptySet_prod_ext
          · rw [nonemptySet_prod_map_fst, hp1]
            exact hfq.symm
          · rw [nonemptySet_prod_map_snd, hp2, NonemptySet.id_apply]
        change prod.map f (𝟙 B) p ∈ S
        rwa [hmap]
    · intro C B S T
      simp only [OrderHom.coe_mk, nonemptyPowersetDoctrine_inf]
      exact Set.image_inter_preimage _ _ _

/-- Direct-image characterization of `existsQuant` in `nonemptyPowersetDoctrine`. -/
theorem nonemptyPowersetDoctrine_existsQuant
    (C B : NonemptySet.{u}) (S : Set (C ⨯ B : NonemptySet.{u})) :
    nonemptyPowersetDoctrine.existsQuant C B S = (prod.fst : C ⨯ B ⟶ C) '' S :=
  (nonemptyPowersetDoctrine.eq_existsQuant_of_adj fun _ ↦ Set.image_subset_iff).symm

/-- Membership characterization of `existsQuant` in `nonemptyPowersetDoctrine`. -/
@[simp] theorem mem_nonemptyPowersetDoctrine_existsQuant_iff
    (C B : NonemptySet.{u}) (S : Set (C ⨯ B : NonemptySet.{u})) (c : C) :
    c ∈ nonemptyPowersetDoctrine.existsQuant C B S ↔
      ∃ p : (C ⨯ B : NonemptySet.{u}), (prod.fst : C ⨯ B ⟶ C) p = c ∧ p ∈ S := by
  rw [nonemptyPowersetDoctrine_existsQuant]
  exact ⟨fun ⟨p, hp, hpc⟩ ↦ ⟨p, hpc, hp⟩, fun ⟨p, hpc, hp⟩ ↦ ⟨p, hp, hpc⟩⟩

/-- `nonemptyPowersetDoctrine` is a universal doctrine. -/
theorem nonemptyPowersetDoctrine_isUniversal : nonemptyPowersetDoctrine.{u}.IsUniversal :=
  inferInstance

/-- Characterization of `forallQuant` in `nonemptyPowersetDoctrine`. -/
theorem nonemptyPowersetDoctrine_forallQuant
    (C B : NonemptySet.{u}) (S : Set (C ⨯ B : NonemptySet.{u})) :
    nonemptyPowersetDoctrine.forallQuant C B S =
      {c : C | ∀ p : (C ⨯ B : NonemptySet.{u}), (prod.fst : C ⨯ B ⟶ C) p = c → p ∈ S} := by
  symm
  apply nonemptyPowersetDoctrine.eq_forallQuant_of_adj
  intro T
  constructor
  · intro h p hp
    exact h hp p rfl
  · intro h c hc p hpc
    exact h (show (prod.fst : C ⨯ B ⟶ C) p ∈ T from hpc.symm ▸ hc)

/-- Membership characterization of `forallQuant` in `nonemptyPowersetDoctrine`. -/
@[simp] theorem mem_nonemptyPowersetDoctrine_forallQuant_iff
    (C B : NonemptySet.{u}) (S : Set (C ⨯ B : NonemptySet.{u})) (c : C) :
    c ∈ nonemptyPowersetDoctrine.forallQuant C B S ↔
      ∀ p : (C ⨯ B : NonemptySet.{u}), (prod.fst : C ⨯ B ⟶ C) p = c → p ∈ S := by
  rw [nonemptyPowersetDoctrine_forallQuant]
  rfl

/-! ### Rich doctrines and $\varepsilon$-operators -/

/-- An existential doctrine `R` is *rich* if for every object `A` and every `σ ∈ R(A)` there
exists a closed term `d : ⊤ ⟶ A` witnessing `∃^A_⊤ σ ≤ R(d) σ`. -/
def IsRich (R : Doctrine.{u, v, w}) [R.IsExistential] : Prop :=
  ∀ (A : R.C) (σ : R.fiber A),
    ∃ d : ⊤_ R.C ⟶ A,
      R.existsQuant (⊤_ R.C) A (R.reindex prod.snd σ) ≤ R.reindex d σ

/-- Definitional unfolding of `IsRich`. -/
theorem isRich_iff (R : Doctrine.{u, v, w}) [R.IsExistential] :
    IsRich R ↔ ∀ (A : R.C) (σ : R.fiber A),
      ∃ d : ⊤_ R.C ⟶ A,
        R.existsQuant (⊤_ R.C) A (R.reindex prod.snd σ) ≤ R.reindex d σ :=
  Iff.rfl

/-- Equivalent formulation of `IsRich` using the canonical left unitor `⊤ ⨯ A ≅ A`. -/
theorem isRich_iff_leftUnitor (R : Doctrine.{u, v, w}) [R.IsExistential] :
    IsRich R ↔ ∀ (A : R.C) (σ : R.fiber A),
      ∃ d : ⊤_ R.C ⟶ A,
        R.existsQuant (⊤_ R.C) A (R.reindex (prod.leftUnitor A).hom σ) ≤ R.reindex d σ :=
  Iff.rfl

/-- Equivalent formulation of `IsRich` directly on elements of `R(⊤ ⨯ A)`. -/
theorem isRich_iff_terminal_prod (R : Doctrine.{u, v, w}) [R.IsExistential] :
    IsRich R ↔ ∀ (A : R.C) (α : R.fiber ((⊤_ R.C) ⨯ A)),
      ∃ d : ⊤_ R.C ⟶ A,
        R.existsQuant (⊤_ R.C) A α ≤ R.reindex (prod.lift (𝟙 (⊤_ R.C)) d) α := by
  constructor
  · intro hR A α
    let σ : R.fiber A := R.reindex (prod.leftUnitor A).inv α
    obtain ⟨d, hd⟩ := hR A σ
    refine ⟨d, ?_⟩
    have h1 : R.reindex (prod.snd : (⊤_ R.C) ⨯ A ⟶ A) σ = α := by
      simpa [σ] using R.reindex_inv_hom (prod.leftUnitor A) α
    have h2 : d ≫ (prod.leftUnitor A).inv = prod.lift (𝟙 (⊤_ R.C)) d := by
      apply prod.hom_ext
      · exact terminal.hom_ext _ _
      · simp
    rw [h1] at hd
    rwa [← R.reindex_comp, h2] at hd
  · intro hR A σ
    obtain ⟨d, hd⟩ := hR A (R.reindex prod.snd σ)
    refine ⟨d, ?_⟩
    rwa [← R.reindex_comp, prod.lift_snd] at hd

/-- Every object in the base category of a rich doctrine admits a closed term from the
terminal object. -/
theorem IsRich.nonempty_hom_terminal {R : Doctrine.{u, v, w}} [R.IsExistential]
    (hR : IsRich R) (A : R.C) : Nonempty (⊤_ R.C ⟶ A) := by
  obtain ⟨d, _⟩ := hR A (R.top A)
  exact ⟨d⟩

/-- For any closed term `d : ⊤ ⟶ A` and `σ ∈ R(A)` in an existential doctrine,
`R(d) σ ≤ ∃^A_⊤ σ`. -/
theorem reindex_le_existsQuant_terminal (R : Doctrine.{u, v, w}) [R.IsExistential]
    {A : R.C} (d : ⊤_ R.C ⟶ A) (σ : R.fiber A) :
    R.reindex d σ ≤ R.existsQuant (⊤_ R.C) A (R.reindex prod.snd σ) := by
  have hunit : R.reindex prod.snd σ ≤
      R.reindex prod.fst (R.existsQuant (⊤_ R.C) A (R.reindex prod.snd σ)) :=
    R.le_reindex_fst_existsQuant (R.reindex prod.snd σ)
  have h := R.reindex_mono (prod.lift (𝟙 (⊤_ R.C)) d) hunit
  rw [← R.reindex_comp, ← R.reindex_comp, prod.lift_snd, prod.lift_fst, R.reindex_id] at h
  exact h

/-- In a rich doctrine, every `σ ∈ R(A)` has a witnessing closed term `d : ⊤ ⟶ A` achieving
exact equality `∃^A_⊤ σ = R(d) σ`. -/
theorem IsRich.exists_eq_reindex {R : Doctrine.{u, v, w}} [R.IsExistential]
    (hR : IsRich R) (A : R.C) (σ : R.fiber A) :
    ∃ d : ⊤_ R.C ⟶ A,
      R.existsQuant (⊤_ R.C) A (R.reindex prod.snd σ) = R.reindex d σ := by
  obtain ⟨d, hd⟩ := hR A σ
  exact ⟨d, le_antisymm hd (reindex_le_existsQuant_terminal R d σ)⟩

/-- Equality characterization of `IsRich`. -/
theorem isRich_iff_exists_eq (R : Doctrine.{u, v, w}) [R.IsExistential] :
    IsRich R ↔ ∀ (A : R.C) (σ : R.fiber A),
      ∃ d : ⊤_ R.C ⟶ A,
        R.existsQuant (⊤_ R.C) A (R.reindex prod.snd σ) = R.reindex d σ :=
  ⟨fun hR ↦ hR.exists_eq_reindex, fun h A σ ↦ by
    obtain ⟨d, hd⟩ := h A σ
    exact ⟨d, le_of_eq hd⟩⟩

/-- The subsets doctrine `powersetDoctrine` is not rich because there is no morphism
`⊤_ (Type u) ⟶ PEmpty`. -/
theorem not_isRich_powersetDoctrine : ¬ IsRich powersetDoctrine.{u} := by
  intro hR
  obtain ⟨d⟩ := hR.nonempty_hom_terminal PEmpty.{u + 1}
  exact PEmpty.elim (d (default : ⊤_ (Type u)))

/-- The non-empty subsets doctrine `nonemptyPowersetDoctrine` is rich. -/
theorem isRich_nonemptyPowersetDoctrine : IsRich nonemptyPowersetDoctrine.{u} := by
  intro A σ
  classical
  by_cases hσ : σ.Nonempty
  · obtain ⟨a, ha⟩ := hσ
    refine ⟨fromTerm a, fun t _ ↦ ?_⟩
    rw [nonemptyPowersetDoctrine_reindex_apply]
    exact ha
  · obtain ⟨a⟩ := A.nonempty
    refine ⟨fromTerm a, fun t ht ↦ ?_⟩
    rw [mem_nonemptyPowersetDoctrine_existsQuant_iff] at ht
    obtain ⟨p, _, hp⟩ := ht
    exact absurd ⟨(prod.snd : (⊤_ NonemptySet.{u}) ⨯ A ⟶ A) p, hp⟩ hσ

/-- An existential doctrine `R` is *equipped with an $\varepsilon$-operator* if for every
pair of objects `B, A` and every `α ∈ R(B ⨯ A)` there exists `ε : B ⟶ A` such that
`∃^A_B α = R(⟨id_B, ε⟩) α`. -/
def HasEpsilonOperator (R : Doctrine.{u, v, w}) [R.IsExistential] : Prop :=
  ∀ (B A : R.C) (α : R.fiber (B ⨯ A)),
    ∃ ε : B ⟶ A,
      R.existsQuant B A α = R.reindex (prod.lift (𝟙 B) ε) α

/-- Definitional unfolding of `HasEpsilonOperator`. -/
theorem hasEpsilonOperator_iff (R : Doctrine.{u, v, w}) [R.IsExistential] :
    HasEpsilonOperator R ↔ ∀ (B A : R.C) (α : R.fiber (B ⨯ A)),
      ∃ ε : B ⟶ A,
        R.existsQuant B A α = R.reindex (prod.lift (𝟙 B) ε) α :=
  Iff.rfl

/-- Every existential doctrine equipped with an $\varepsilon$-operator is rich. -/
theorem HasEpsilonOperator.isRich {R : Doctrine.{u, v, w}} [R.IsExistential]
    (hR : HasEpsilonOperator R) : IsRich R := by
  intro A σ
  obtain ⟨ε, hε⟩ := hR (⊤_ R.C) A (R.reindex prod.snd σ)
  refine ⟨ε, ?_⟩
  rw [← R.reindex_comp, prod.lift_snd] at hε
  exact le_of_eq hε

/-- The non-empty subsets doctrine `nonemptyPowersetDoctrine` is equipped with an
$\varepsilon$-operator. -/
theorem hasEpsilonOperator_nonemptyPowersetDoctrine :
    HasEpsilonOperator nonemptyPowersetDoctrine.{u} := by
  intro B A α
  classical
  let ε : B ⟶ A := fun b ↦
    if h : ∃ p : (B ⨯ A : NonemptySet.{u}), (prod.fst : B ⨯ A ⟶ B) p = b ∧ p ∈ α then
      (prod.snd : B ⨯ A ⟶ A) h.choose
    else
      Classical.choice A.nonempty
  refine ⟨ε, ?_⟩
  ext b
  rw [mem_nonemptyPowersetDoctrine_existsQuant_iff, nonemptyPowersetDoctrine_reindex_apply,
    Set.mem_preimage]
  constructor
  · intro h
    have hεb : ε b = (prod.snd : B ⨯ A ⟶ A) h.choose := by
      simp [ε, h]
    have hpeq : prod.lift (𝟙 B) ε b = h.choose := by
      apply nonemptySet_prod_ext
      · rw [nonemptySet_prod_lift_fst, NonemptySet.id_apply, h.choose_spec.1]
      · rw [nonemptySet_prod_lift_snd, hεb]
    rw [hpeq]
    exact h.choose_spec.2
  · intro hb
    exact ⟨prod.lift (𝟙 B) ε b, by simp, hb⟩

/-! ### Consistency and two-valuedness -/

/-- A doctrine `R` is *consistent* if its terminal fiber `R(⊤)` admits a pair of elements
`a, b` with `¬ (a ≤ b)`. -/
def IsConsistent (R : Doctrine.{u, v, w}) : Prop :=
  ∃ a b : R.fiber (⊤_ R.C), ¬ (a ≤ b)

/-- Definitional unfolding of `IsConsistent`. -/
theorem isConsistent_iff (R : Doctrine.{u, v, w}) :
    IsConsistent R ↔ ∃ a b : R.fiber (⊤_ R.C), ¬ (a ≤ b) :=
  Iff.rfl

/-- A doctrine `R` is *two-valued* if it is consistent and there exist `a, b ∈ R(⊤)` with
`¬ (a ≤ b)` such that every `c ∈ R(⊤)` satisfies `a ≤ c ∨ b ≤ c`. -/
def IsTwoValued (R : Doctrine.{u, v, w}) : Prop :=
  IsConsistent R ∧
    ∃ a b : R.fiber (⊤_ R.C), ¬ (a ≤ b) ∧ ∀ c : R.fiber (⊤_ R.C), a ≤ c ∨ b ≤ c

/-- Definitional unfolding of `IsTwoValued`. -/
theorem isTwoValued_iff (R : Doctrine.{u, v, w}) :
    IsTwoValued R ↔ IsConsistent R ∧
      ∃ a b : R.fiber (⊤_ R.C), ¬ (a ≤ b) ∧ ∀ c : R.fiber (⊤_ R.C), a ≤ c ∨ b ≤ c :=
  Iff.rfl

/-- Four-way characterization of consistency for a bounded doctrine: non-triviality of `R(⊤)`,
`¬ (⊤_⊤ ≤ ⊥_⊤)`, consistency, and two-valuedness are all equivalent. -/
theorem isConsistent_tfae (R : Doctrine.{u, v, w}) [R.IsBounded] :
    List.TFAE
      [ Nontrivial (R.fiber (⊤_ R.C)),
        ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)),
        IsConsistent R,
        IsTwoValued R ] := by
  have h12 : Nontrivial (R.fiber (⊤_ R.C)) → ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) := by
    intro hnt hle
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (R.fiber (⊤_ R.C))
    have hx : x = R.bot (⊤_ R.C) := le_antisymm ((R.le_boundedTop x).trans hle) (R.bot_le x)
    have hy : y = R.bot (⊤_ R.C) := le_antisymm ((R.le_boundedTop y).trans hle) (R.bot_le y)
    exact hxy (hx.trans hy.symm)
  have h24 : ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) → IsTwoValued R := fun h ↦
    ⟨⟨R.boundedTop (⊤_ R.C), R.bot (⊤_ R.C), h⟩,
      R.boundedTop (⊤_ R.C), R.bot (⊤_ R.C), h, fun c ↦ Or.inr (R.bot_le c)⟩
  have h43 : IsTwoValued R → IsConsistent R := fun h ↦ h.1
  have h32 : IsConsistent R → ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) := by
    rintro ⟨a, b, hab⟩ hle
    exact hab ((R.le_boundedTop a).trans (hle.trans (R.bot_le b)))
  have h21 : ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) → Nontrivial (R.fiber (⊤_ R.C)) :=
    fun h ↦ ⟨⟨R.boundedTop (⊤_ R.C), R.bot (⊤_ R.C), fun heq ↦ h (le_of_eq heq)⟩⟩
  refine List.tfae_of_cycle ?_ (fun h ↦ h21 (h32 (h43 h)))
  refine List.IsChain.cons_cons h12 ?_
  refine List.IsChain.cons_cons (fun h ↦ h43 (h24 h)) ?_
  exact List.IsChain.cons_cons (fun h ↦ h24 (h32 h)) (List.IsChain.singleton _)

/-- In a bounded doctrine, `R(⊤)` is non-trivial iff `¬ (⊤_⊤ ≤ ⊥_⊤)`. -/
theorem nontrivial_terminal_iff_not_boundedTop_le_bot (R : Doctrine.{u, v, w}) [R.IsBounded] :
    Nontrivial (R.fiber (⊤_ R.C)) ↔ ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) :=
  (isConsistent_tfae R).out 1 2

/-- In a bounded doctrine, `¬ (⊤_⊤ ≤ ⊥_⊤)` iff `⊤_⊤ ≠ ⊥_⊤`. -/
theorem not_boundedTop_le_bot_iff_ne (R : Doctrine.{u, v, w}) [R.IsBounded] :
    ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) ↔ R.boundedTop (⊤_ R.C) ≠ R.bot (⊤_ R.C) :=
  ⟨fun h heq ↦ h (le_of_eq heq), fun hne hle ↦ hne (le_antisymm hle (R.bot_le _))⟩

/-- In a bounded doctrine, consistency is equivalent to `¬ (⊤_⊤ ≤ ⊥_⊤)`. -/
theorem isConsistent_iff_not_boundedTop_le_bot (R : Doctrine.{u, v, w}) [R.IsBounded] :
    IsConsistent R ↔ ¬ (R.boundedTop (⊤_ R.C) ≤ R.bot (⊤_ R.C)) :=
  (isConsistent_tfae R).out 3 2

/-- In a bounded doctrine, consistency is equivalent to `⊤_⊤ ≠ ⊥_⊤`. -/
theorem isConsistent_iff_boundedTop_ne_bot (R : Doctrine.{u, v, w}) [R.IsBounded] :
    IsConsistent R ↔ R.boundedTop (⊤_ R.C) ≠ R.bot (⊤_ R.C) :=
  (isConsistent_iff_not_boundedTop_le_bot R).trans (not_boundedTop_le_bot_iff_ne R)

/-- In a bounded doctrine, consistency is equivalent to non-triviality of `R(⊤)`. -/
theorem isConsistent_iff_nontrivial_terminal (R : Doctrine.{u, v, w}) [R.IsBounded] :
    IsConsistent R ↔ Nontrivial (R.fiber (⊤_ R.C)) :=
  (isConsistent_tfae R).out 3 1

/-- In a bounded doctrine, consistency is equivalent to two-valuedness. -/
theorem isConsistent_iff_isTwoValued (R : Doctrine.{u, v, w}) [R.IsBounded] :
    IsConsistent R ↔ IsTwoValued R :=
  (isConsistent_tfae R).out 3 4

/-- In a primary doctrine with bottom elements, consistency is equivalent to `¬ (⊤_⊤ ≤ ⊥_⊤)`. -/
theorem isConsistent_iff_not_top_le_bot (R : Doctrine.{u, v, w}) [R.IsPrimary] [R.HasBot] :
    IsConsistent R ↔ ¬ (R.top (⊤_ R.C) ≤ R.bot (⊤_ R.C)) := by
  rw [isConsistent_iff_not_boundedTop_le_bot, R.boundedTop_eq_top]

/-- In a primary doctrine with bottom elements, consistency is equivalent to `⊤_⊤ ≠ ⊥_⊤`. -/
theorem isConsistent_iff_top_ne_bot (R : Doctrine.{u, v, w}) [R.IsPrimary] [R.HasBot] :
    IsConsistent R ↔ R.top (⊤_ R.C) ≠ R.bot (⊤_ R.C) := by
  rw [isConsistent_iff_boundedTop_ne_bot, R.boundedTop_eq_top]

/-- Every fiber of a consistent rich bounded existential doctrine is non-trivial. -/
theorem IsRich.nontrivial_fiber_of_isConsistent {R : Doctrine.{u, v, w}}
    [R.IsExistential] [R.HasBot] (hR : IsRich R) (hcon : IsConsistent R) (D : R.C) :
    Nontrivial (R.fiber D) := by
  obtain ⟨d⟩ := hR.nonempty_hom_terminal D
  refine ⟨⟨R.top D, R.bot D, fun htb ↦ ?_⟩⟩
  have h1 : R.reindex d (R.top D) = R.reindex d (R.bot D) := congrArg (R.reindex d) htb
  rw [R.reindex_top, R.reindex_bot] at h1
  exact (isConsistent_iff_top_ne_bot R).mp hcon h1

/-- Bounded doctrine morphisms reflect consistency: if `φ : P → R` is a bounded doctrine
morphism and `R` is consistent, then `P` is consistent. -/
theorem IsConsistent.of_hom {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsBounded] [R.IsBounded] (φ : Doctrine.Hom P R) (hφ : φ.IsBounded)
    (hR : IsConsistent R) : IsConsistent P := by
  rw [isConsistent_iff_not_boundedTop_le_bot] at hR ⊢
  intro hle
  have h1 : φ.app (⊤_ P.C) (P.boundedTop (⊤_ P.C)) ≤ φ.app (⊤_ P.C) (P.bot (⊤_ P.C)) :=
    φ.app_mono (⊤_ P.C) hle
  rw [hφ.map_top, hφ.map_bot] at h1
  have h2 := R.reindex_mono (PreservesTerminal.iso φ.base).inv h1
  rw [R.reindex_boundedTop, R.reindex_bot] at h2
  exact hR h2

/-- The subsets doctrine is consistent. -/
theorem isConsistent_powersetDoctrine : IsConsistent powersetDoctrine.{u} := by
  rw [isConsistent_iff_not_top_le_bot]
  simp only [powersetDoctrine_top, powersetDoctrine_bot]
  intro h
  exact Set.notMem_empty (default : ⊤_ (Type u)) (h (Set.mem_univ _))

/-- The non-empty subsets doctrine is consistent. -/
theorem isConsistent_nonemptyPowersetDoctrine : IsConsistent nonemptyPowersetDoctrine.{u} := by
  rw [isConsistent_iff_not_top_le_bot]
  simp only [nonemptyPowersetDoctrine_top, nonemptyPowersetDoctrine_bot]
  intro h
  exact Set.notMem_empty (default : ⊤_ NonemptySet.{u}) (h (Set.mem_univ _))

end Papers.arxiv_2310_08374
