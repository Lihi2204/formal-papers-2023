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
public import PaperLib.Order.Semilattice.Implicative
public import Papers.arxiv_2310_08374.Powerset
public import Papers.arxiv_2310_08374.FilterQuotient

/-!
# Models of Rich Doctrines

This module formalizes the construction of set-theoretic models of a rich existential doctrine
`P` and its filter quotient `P/F` into the non-empty subsets doctrine `nonemptyPowersetDoctrine`,
corresponding to Section 4.2 (Propositions `prop:mod` and `prop:mod_eq`, and the accompanying
remarks on ultrafilters and Boolean doctrines) of Francesca Guffanti's *Rich doctrines and
Henkin's Theorem* (`arXiv:2310.08374v2`), under standard Lean axioms.

## Main declarations

- **Term model $(\Gamma, \mathfrak{g}) : P/\nabla \to \mathscr{P}_*$**:
  - `richModelFunctor`: the finite-product-preserving functor $\Gamma = \mathrm{Hom}(\top, -) :
    \mathcal{C} \to \mathrm{Set}_*$ defined whenever `P` is rich.
  - `richModelFromDoctrine`: the direct model $P \to \mathscr{P}_*$ sending $\varphi$ to
    $\{c : \top \to X \mid P(c)\varphi \in \nabla\}$.
  - `richModelHom`: the factored doctrine morphism $(\Gamma, \mathfrak{g}) : P/\nabla \to
    \mathscr{P}_*$ obtained via `filterQuotientDesc`, satisfying
    `(filterQuotientHom P F).comp (richModelHom P hrich F) = richModelFromDoctrine P hrich F`.
  - `richModelHom_isPrimary`, `richModelHom_hasBot`, `richModelHom_isBounded`,
    `richModelHom_isImplicative`, `richModelHom_isExistential`,
    `richModelHom_isBounded_isImplicative_isExistential`, `richModelHom_isBoolean`,
    `richModelHom_isUniversal`: preservation of bounded, implicational, existential, Boolean, and
    universal structure.
  - `exists_richModel`, `exists_richModel_boolean`: existence of bounded implicational existential
    (and Boolean universal) models from consistency via the ultrafilter lemma.
- **Elementary model $(\Omega, \mathfrak{h}) : P/\nabla \to \mathscr{P}_*$**:
  - `elemModelSetoid`: the equivalence relation $c \sim^X_\nabla d \iff P(\langle c, d \rangle)
    \delta_X \in \nabla$ on closed terms $\top \to X$ for an elementary doctrine `P`.
  - `elemModelFunctor`: the finite-product-preserving quotient functor
    $\Omega = \mathrm{Hom}(\top, -)/{\sim_\nabla} : \mathcal{C} \to \mathrm{Set}_*$.
  - `elemModelFromDoctrine` and `elemModelHom`: the direct elementary model $P \to \mathscr{P}_*$
    and its factorization $(\Omega, \mathfrak{h}) : P/\nabla \to \mathscr{P}_*$ sending $[\varphi]$
    to $\{[c] \mid P(c)\varphi \in \nabla\}$.
  - `elemModelHom_isPrimary`, `elemModelHom_hasBot`, `elemModelHom_isBounded`,
    `elemModelHom_isImplicative`, `elemModelHom_isExistential`, `elemModelHom_isElementary`,
    `elemModelHom_isBounded_isImplicative_isExistential_isElementary`,
    `elemModelHom_isBoolean`, `elemModelHom_isUniversal`: preservation of bounded, elementary,
    existential, implicational, Boolean, and universal structure.
  - `exists_elemModel`, `exists_elemModel_boolean`: existence of elementary models from
    consistency.
-/

public section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

/-! ### Private base-category and existential-richness helpers -/

private lemma reindex_existsQuant_mem_iff_exists_lift (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) {F : TerminalFilter P} {X Y : P.C} (φ : P.fiber (X ⨯ Y))
    (c : ⊤_ P.C ⟶ X) :
    P.reindex c (P.existsQuant X Y φ) ∈ F ↔
      ∃ d : ⊤_ P.C ⟶ Y, P.reindex (prod.lift c d) φ ∈ F := by
  constructor
  · intro hc
    rw [← P.existsQuant_reindex_map_id Y c φ] at hc
    obtain ⟨d, hd⟩ := (isRich_iff_terminal_prod P).mp hrich Y (P.reindex (prod.map c (𝟙 Y)) φ)
    refine ⟨d, terminalFilter_mem_of_le hc ?_⟩
    rw [← P.reindex_comp] at hd
    have hcomp : prod.lift (𝟙 (⊤_ P.C)) d ≫ prod.map c (𝟙 Y) = prod.lift c d := by
      apply prod.hom_ext <;> simp
    rwa [hcomp] at hd
  · rintro ⟨d, hd⟩
    have h1 := P.reindex_mono (prod.lift c d) (P.le_reindex_fst_existsQuant φ)
    rw [← P.reindex_comp, prod.lift_fst] at h1
    exact terminalFilter_mem_of_le hd h1

private lemma prod_lift_fst_snd_eq {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    {Z X Y : C} (p : Z ⟶ X ⨯ Y) :
    prod.lift (p ≫ prod.fst) (p ≫ prod.snd) = p := by
  apply prod.hom_ext <;> simp

/-! ### Part 1: Model $(\Gamma, \mathfrak{g}) : P/\nabla \to \mathscr{P}_*$ -/

/-- The base functor $\Gamma = \mathrm{Hom}_{\mathcal{C}}(\top, -) : \mathcal{C} \to
\mathrm{Set}_*$ associated to a rich existential doctrine `P`, sending each object `X` to the
non-empty set of closed terms `⊤ ⟶ X` and each morphism to post-composition. -/
@[expose] noncomputable def richModelFunctor (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) : P.C ⥤ NonemptySet.{v} where
  obj X := { carrier := ⊤_ P.C ⟶ X, nonempty := hrich.nonempty_hom_terminal X }
  map f := fun c ↦ c ≫ f
  map_id _ := funext fun c ↦ Category.comp_id c
  map_comp f g := funext fun c ↦ (Category.assoc c f g).symm

/-- Action of `richModelFunctor P hrich` on morphisms is post-composition. -/
@[simp] theorem richModelFunctor_map_apply (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) {X Y : P.C} (f : X ⟶ Y) (c : ⊤_ P.C ⟶ X) :
    (richModelFunctor P hrich).map f c = c ≫ f := rfl

private noncomputable def richModelProdInv (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (X Y : P.C) :
    ((richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y : NonemptySet.{v}) ⟶
      (richModelFunctor P hrich).obj (X ⨯ Y) :=
  fun p ↦
    prod.lift
      ((prod.fst : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj X) p)
      ((prod.snd : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj Y) p)

private lemma prodComparison_richModelFunctor_fst (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (X Y : P.C) (c : ⊤_ P.C ⟶ X ⨯ Y) :
    (prod.fst : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj X)
      (prodComparison (richModelFunctor P hrich) X Y c) = c ≫ prod.fst :=
  congrFun (prodComparison_fst (richModelFunctor P hrich) X Y) c

private lemma prodComparison_richModelFunctor_snd (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (X Y : P.C) (c : ⊤_ P.C ⟶ X ⨯ Y) :
    (prod.snd : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj Y)
      (prodComparison (richModelFunctor P hrich) X Y c) = c ≫ prod.snd :=
  congrFun (prodComparison_snd (richModelFunctor P hrich) X Y) c

private lemma prodComparison_richModelFunctor_comp_inv (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (X Y : P.C) :
    prodComparison (richModelFunctor P hrich) X Y ≫ richModelProdInv P hrich X Y =
      𝟙 ((richModelFunctor P hrich).obj (X ⨯ Y)) := by
  apply NonemptySet.hom_ext
  intro (c : ⊤_ P.C ⟶ X ⨯ Y)
  have h1 := prodComparison_richModelFunctor_fst P hrich X Y c
  have h2 := prodComparison_richModelFunctor_snd P hrich X Y c
  change prod.lift
      ((prod.fst : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj X)
        (prodComparison (richModelFunctor P hrich) X Y c))
      ((prod.snd : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj Y)
        (prodComparison (richModelFunctor P hrich) X Y c)) = c
  rw [h1, h2, prod_lift_fst_snd_eq]

private lemma richModelProdInv_comp_prodComparison (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (X Y : P.C) :
    richModelProdInv P hrich X Y ≫ prodComparison (richModelFunctor P hrich) X Y =
      𝟙 ((richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y) := by
  apply NonemptySet.hom_ext
  intro p
  apply nonemptySet_prod_ext
  · have h := prodComparison_richModelFunctor_fst P hrich X Y (richModelProdInv P hrich X Y p)
    exact h.trans (prod.lift_fst _ _)
  · have h := prodComparison_richModelFunctor_snd P hrich X Y (richModelProdInv P hrich X Y p)
    exact h.trans (prod.lift_snd _ _)

/-- The binary product comparison morphism for `richModelFunctor P hrich` is an isomorphism. -/
theorem isIso_prodComparison_richModelFunctor (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (X Y : P.C) :
    IsIso (prodComparison (richModelFunctor P hrich) X Y) :=
  ⟨⟨richModelProdInv P hrich X Y,
    prodComparison_richModelFunctor_comp_inv P hrich X Y,
    richModelProdInv_comp_prodComparison P hrich X Y⟩⟩

/-- The base functor `richModelFunctor P hrich : P.C ⥤ NonemptySet` preserves finite products. -/
instance instPreservesFiniteProductsRichModelFunctor (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) :
    PreservesFiniteProducts (richModelFunctor P hrich) := by
  have htermIso : (richModelFunctor P hrich).obj (⊤_ P.C) ≅ ⊤_ NonemptySet.{v} :=
    { hom := fun _ ↦ default
      inv := fun _ ↦ 𝟙 (⊤_ P.C)
      hom_inv_id := funext fun _ ↦ terminal.hom_ext _ _
      inv_hom_id := funext fun _ ↦ Subsingleton.elim _ _ }
  have _ : PreservesLimit (Functor.empty.{0} P.C) (richModelFunctor P hrich) :=
    preservesTerminal_of_iso (richModelFunctor P hrich) htermIso
  have _ : PreservesLimitsOfShape (Discrete PEmpty.{1}) (richModelFunctor P hrich) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (richModelFunctor P hrich)
  have _ : ∀ {X Y : P.C}, IsIso (prodComparison (richModelFunctor P hrich) X Y) :=
    fun {X Y} ↦ isIso_prodComparison_richModelFunctor P hrich X Y
  have _ : PreservesLimitsOfShape (Discrete WalkingPair) (richModelFunctor P hrich) :=
    preservesBinaryProducts_of_isIso_prodComparison (richModelFunctor P hrich)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal (richModelFunctor P hrich)

/-- Explicit formula for the inverse of the binary product comparison isomorphism of
`richModelFunctor P hrich`. -/
@[simp] theorem inv_prodComparison_richModelFunctor_apply (P : Doctrine.{u, v, w})
    [P.IsExistential] (hrich : IsRich P) (X Y : P.C)
    (p : ((richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y :
      NonemptySet.{v})) :
    inv (prodComparison (richModelFunctor P hrich) X Y) p =
      prod.lift
        ((prod.fst : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
          (richModelFunctor P hrich).obj X) p)
        ((prod.snd : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
          (richModelFunctor P hrich).obj Y) p) := by
  have hinv : inv (prodComparison (richModelFunctor P hrich) X Y) =
      richModelProdInv P hrich X Y :=
    IsIso.inv_eq_of_hom_inv_id (prodComparison_richModelFunctor_comp_inv P hrich X Y)
  exact congrFun hinv p

/-- The fiber map `P(X) →o 𝒫_*(Hom(⊤, X))` sending `φ` to `{c : ⊤ ⟶ X | P(c) φ ∈ F}`. -/
noncomputable def richModelFiberHom (P : Doctrine.{u, v, w}) [P.IsExistential] (hrich : IsRich P)
    (F : TerminalFilter P) (X : P.C) :
    P.fiber X →o nonemptyPowersetDoctrine.{v}.fiber ((richModelFunctor P hrich).obj X) where
  toFun φ := {c : ⊤_ P.C ⟶ X | P.reindex c φ ∈ F}
  monotone' _ _ h _ hc := terminalFilter_mem_of_le hc (P.reindex_mono _ h)

/-- The direct term model $P \to \mathscr{P}_*$ associated to a rich existential doctrine `P`
and a terminal filter `F`, sending `φ ∈ P(X)` to `{c : ⊤ ⟶ X | P(c) φ ∈ F}`. -/
@[expose] noncomputable def richModelFromDoctrine (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    Doctrine.Hom P nonemptyPowersetDoctrine.{v} where
  base := richModelFunctor P hrich
  preservesFiniteProducts := inferInstance
  app X := richModelFiberHom P hrich F X
  naturality f φ := by
    ext (c : ⊤_ P.C ⟶ _)
    change P.reindex c (P.reindex f φ) ∈ F ↔ P.reindex (c ≫ f) φ ∈ F
    rw [P.reindex_comp]

/-- The base functor of `richModelFromDoctrine P hrich F` is `richModelFunctor P hrich`. -/
theorem richModelFromDoctrine_base (P : Doctrine.{u, v, w}) [P.IsExistential] (hrich : IsRich P)
    (F : TerminalFilter P) :
    (richModelFromDoctrine P hrich F).base = richModelFunctor P hrich := rfl

/-- Membership characterization of `richModelFromDoctrine`:
`c ∈ (richModelFromDoctrine P hrich F).app X φ ↔ P(c) φ ∈ F`. -/
@[simp] theorem mem_richModelFromDoctrine_app (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) {X : P.C} (φ : P.fiber X) (c : ⊤_ P.C ⟶ X) :
    c ∈ (richModelFromDoctrine P hrich F).app X φ ↔ P.reindex c φ ∈ F := by
  rfl

/-- `richModelFromDoctrine P hrich F` is primary for any terminal filter `F`. -/
theorem richModelFromDoctrine_isPrimary (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (richModelFromDoctrine P hrich F).IsPrimary where
  map_top X := by
    rw [nonemptyPowersetDoctrine_top]
    change {c : ⊤_ P.C ⟶ X | P.reindex c (P.top X) ∈ F} = Set.univ
    ext c
    simp [P.reindex_top, terminalFilter_top_mem]
  map_inf X φ ψ := by
    rw [nonemptyPowersetDoctrine_inf]
    change {c : ⊤_ P.C ⟶ X | P.reindex c (P.inf X φ ψ) ∈ F} =
      {c : ⊤_ P.C ⟶ X | P.reindex c φ ∈ F} ∩ {c : ⊤_ P.C ⟶ X | P.reindex c ψ ∈ F}
    ext c
    simp [P.reindex_inf, terminalFilter_inf_mem_iff]

/-- `richModelFromDoctrine P hrich F` validates every sentence `θ ∈ F`. -/
theorem richModelFromDoctrine_valid (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) {θ : P.fiber (⊤_ P.C)} (hθ : θ ∈ F) :
    nonemptyPowersetDoctrine.{v}.top ((richModelFromDoctrine P hrich F).base.obj (⊤_ P.C)) ≤
      (richModelFromDoctrine P hrich F).app (⊤_ P.C) θ := by
  rw [nonemptyPowersetDoctrine_top]
  change (Set.univ : Set (⊤_ P.C ⟶ ⊤_ P.C)) ⊆ {c : ⊤_ P.C ⟶ ⊤_ P.C | P.reindex c θ ∈ F}
  intro c _
  change P.reindex c θ ∈ F
  have hc : c = 𝟙 (⊤_ P.C) := terminal.hom_ext _ _
  rwa [hc, P.reindex_id]

/-- `richModelFromDoctrine P hrich F` preserves bottom elements when `F` is proper. -/
theorem richModelFromDoctrine_hasBot (P : Doctrine.{u, v, w}) [P.IsExistential] [P.HasBot]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (richModelFromDoctrine P hrich F).HasBot where
  map_bot X := by
    rw [nonemptyPowersetDoctrine_bot]
    change {c : ⊤_ P.C ⟶ X | P.reindex c (P.bot X) ∈ F} = ∅
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, P.reindex_bot]
    exact (terminalFilter_isProper_iff_bot_not_mem P F).mp hF

/-- `richModelFromDoctrine P hrich F` is bounded when `F` is proper. -/
theorem richModelFromDoctrine_isBounded (P : Doctrine.{u, v, w}) [P.IsExistential] [P.HasBot]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (richModelFromDoctrine P hrich F).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (richModelFromDoctrine_isPrimary P hrich F) (richModelFromDoctrine_hasBot P hrich hF)

/-- `richModelFromDoctrine P hrich F` is implicational when `F` is an ultrafilter. -/
theorem richModelFromDoctrine_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (richModelFromDoctrine P hrich F).IsImplicative where
  toIsPrimary := richModelFromDoctrine_isPrimary P hrich F
  map_imp X φ ψ := by
    rw [nonemptyPowersetDoctrine_imp]
    change {c : ⊤_ P.C ⟶ X | P.reindex c (P.imp X φ ψ) ∈ F} =
      {c : ⊤_ P.C ⟶ X | P.reindex c φ ∈ F}ᶜ ∪ {c : ⊤_ P.C ⟶ X | P.reindex c ψ ∈ F}
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, P.reindex_imp, hF.imp_mem_iff,
      imp_iff_not_or]

/-- `richModelFromDoctrine P hrich F` is existential for any terminal filter `F`. -/
theorem richModelFromDoctrine_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (richModelFromDoctrine P hrich F).IsExistential where
  toIsPrimary := richModelFromDoctrine_isPrimary P hrich F
  map_exists X Y φ := by
    change richModelFiberHom P hrich F X (P.existsQuant X Y φ) =
      nonemptyPowersetDoctrine.existsQuant
        ((richModelFunctor P hrich).obj X) ((richModelFunctor P hrich).obj Y)
        (nonemptyPowersetDoctrine.reindex
          (inv (prodComparison (richModelFunctor P hrich) X Y))
          (richModelFiberHom P hrich F (X ⨯ Y) φ))
    ext c
    rw [mem_nonemptyPowersetDoctrine_existsQuant_iff]
    let c' : ⊤_ P.C ⟶ X := c
    change P.reindex c' (P.existsQuant X Y φ) ∈ F ↔ _
    rw [reindex_existsQuant_mem_iff_exists_lift P hrich]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨p, hp1, hp2⟩ := nonemptySet_exists_prod
        (A := (richModelFunctor P hrich).obj X) (B := (richModelFunctor P hrich).obj Y) c' d
      refine ⟨p, hp1, ?_⟩
      rw [nonemptyPowersetDoctrine_reindex_apply, Set.mem_preimage,
        inv_prodComparison_richModelFunctor_apply, hp1, hp2]
      exact hd
    · rintro ⟨p, hp1, hp2⟩
      rw [nonemptyPowersetDoctrine_reindex_apply, Set.mem_preimage,
        inv_prodComparison_richModelFunctor_apply] at hp2
      have hp1' : (prod.fst : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
          (richModelFunctor P hrich).obj X) p = c' := hp1
      rw [hp1'] at hp2
      exact ⟨(prod.snd : (richModelFunctor P hrich).obj X ⨯ (richModelFunctor P hrich).obj Y ⟶
        (richModelFunctor P hrich).obj Y) p, hp2⟩

/-- `richModelFromDoctrine P hrich F` is Boolean when `P` is Boolean and `F` is an
ultrafilter. -/
theorem richModelFromDoctrine_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsExistential]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) :
    (richModelFromDoctrine P hrich F).IsBoolean :=
  Doctrine.Hom.IsBoolean.of_isImplicative_hasBot
    (richModelFromDoctrine_isImplicative P hrich hF)
    (richModelFromDoctrine_hasBot P hrich hF.isProper)

/-- `richModelFromDoctrine P hrich F` is universal when `P` is Boolean and `F` is an
ultrafilter. -/
theorem richModelFromDoctrine_isUniversal (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsExistential]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) :
    (richModelFromDoctrine P hrich F).IsUniversal :=
  Doctrine.Hom.IsUniversal.of_isBoolean_isExistential
    (richModelFromDoctrine_isBoolean P hrich hF)
    (richModelFromDoctrine_isExistential P hrich F)

/-- The term-model doctrine morphism $(\Gamma, \mathfrak{g}) : P/\nabla \to \mathscr{P}_*$ for
a rich existential doctrine `P` and a terminal filter `F`, obtained by factoring
`richModelFromDoctrine P hrich F` through the filter quotient `P/F`. -/
@[expose] noncomputable def richModelHom (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    Doctrine.Hom (filterQuotient P F) nonemptyPowersetDoctrine.{v} :=
  filterQuotientDesc P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isPrimary P hrich F)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- The base functor of `richModelHom P hrich F` is `richModelFunctor P hrich`. -/
theorem richModelHom_base (P : Doctrine.{u, v, w}) [P.IsExistential] (hrich : IsRich P)
    (F : TerminalFilter P) :
    (richModelHom P hrich F).base = richModelFunctor P hrich := rfl

/-- Factorization identity: precomposing `richModelHom P hrich F` with the quotient morphism
`filterQuotientHom P F` recovers `richModelFromDoctrine P hrich F`. -/
theorem filterQuotientHom_comp_richModelHom (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (filterQuotientHom P F).comp (richModelHom P hrich F) =
      richModelFromDoctrine P hrich F :=
  filterQuotientHom_comp_desc P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isPrimary P hrich F)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- Membership characterization of `richModelHom` on equivalence classes in `P/F`:
`c ∈ g_X [φ] ↔ P(c) φ ∈ F`. -/
@[simp] theorem mem_richModelHom_app_mk (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) {X : P.C} (φ : P.fiber X) (c : ⊤_ P.C ⟶ X) :
    c ∈ (richModelHom P hrich F).app X (filterQuotientMk P F X φ) ↔
      P.reindex c φ ∈ F := by
  have h : ((richModelHom P hrich F).app X (filterQuotientMk P F X φ) : Set (⊤_ P.C ⟶ X)) =
      {d : ⊤_ P.C ⟶ X | P.reindex d φ ∈ F} :=
    filterQuotientDesc_app_mk P F (richModelFromDoctrine P hrich F)
      (richModelFromDoctrine_isPrimary P hrich F)
      (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ) X φ
  exact iff_of_eq (congrArg (c ∈ ·) h)

/-- Intrinsic characterization of `richModelHom` on any element of `(P/F)(X)`:
`c ∈ g_X a ↔ [⊤] ≤ (P/F)(c) a`. -/
theorem mem_richModelHom_app_iff_top_le (P : Doctrine.{u, v, w}) [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) {X : P.C}
    (a : (filterQuotient P F).fiber X) (c : ⊤_ P.C ⟶ X) :
    c ∈ (richModelHom P hrich F).app X a ↔
      (filterQuotient P F).top (⊤_ P.C) ≤ (filterQuotient P F).reindex c a := by
  refine filterQuotient_ind (fun φ ↦ ?_) a
  rw [mem_richModelHom_app_mk, filterQuotient_reindex_mk, top_le_filterQuotientMk_terminal_iff]

/-- `richModelHom P hrich F` is a primary doctrine morphism for any terminal filter `F`. -/
theorem richModelHom_isPrimary (P : Doctrine.{u, v, w}) [P.IsExistential] (hrich : IsRich P)
    (F : TerminalFilter P) :
    (richModelHom P hrich F).IsPrimary :=
  filterQuotientDesc_isPrimary P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isPrimary P hrich F)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- `richModelHom P hrich F` preserves bottom elements whenever `F` is a proper filter. -/
theorem richModelHom_hasBot (P : Doctrine.{u, v, w}) [P.IsExistential] [P.HasBot]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (richModelHom P hrich F).HasBot :=
  filterQuotientDesc_hasBot P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isPrimary P hrich F)
    (richModelFromDoctrine_hasBot P hrich hF)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- `richModelHom P hrich F` is a bounded doctrine morphism whenever `F` is a proper filter. -/
theorem richModelHom_isBounded (P : Doctrine.{u, v, w}) [P.IsExistential] [P.HasBot]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (richModelHom P hrich F).IsBounded :=
  filterQuotientDesc_isBounded P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isPrimary P hrich F)
    (richModelFromDoctrine_isBounded P hrich hF)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- `richModelHom P hrich F` is an implicational doctrine morphism whenever `F` is an
ultrafilter in `P(⊤)`. -/
theorem richModelHom_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (richModelHom P hrich F).IsImplicative :=
  filterQuotientDesc_isImplicative P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isImplicative P hrich hF)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- `richModelHom P hrich F` is an existential doctrine morphism for any terminal filter `F`. -/
theorem richModelHom_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential] (hrich : IsRich P)
    (F : TerminalFilter P) :
    (richModelHom P hrich F).IsExistential :=
  filterQuotientDesc_isExistential P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isExistential P hrich F)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- Bundled preservation result for the model $(\Gamma, \mathfrak{g}) : P/\nabla \to
\mathscr{P}_*$ over an ultrafilter `F`: it is bounded, implicational, and existential. -/
theorem richModelHom_isBounded_isImplicative_isExistential (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.HasBot] [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (richModelHom P hrich F).IsBounded ∧
      (richModelHom P hrich F).IsImplicative ∧
      (richModelHom P hrich F).IsExistential :=
  ⟨richModelHom_isBounded P hrich hF.isProper,
    richModelHom_isImplicative P hrich hF,
    richModelHom_isExistential P hrich F⟩

/-- If `P` is a Boolean rich existential doctrine and `F` is an ultrafilter, then
`richModelHom P hrich F` is a Boolean doctrine morphism. -/
theorem richModelHom_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsExistential]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) :
    (richModelHom P hrich F).IsBoolean :=
  filterQuotientDesc_isBoolean P F (richModelFromDoctrine P hrich F)
    (richModelFromDoctrine_isBoolean P hrich hF)
    (fun _ hθ ↦ richModelFromDoctrine_valid P hrich F hθ)

/-- If `P` is a Boolean rich existential doctrine and `F` is an ultrafilter, then
`richModelHom P hrich F` automatically preserves universal quantifiers as well. -/
theorem richModelHom_isUniversal (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsExistential]
    (hrich : IsRich P) {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) :
    (richModelHom P hrich F).IsUniversal :=
  Doctrine.Hom.IsUniversal.of_isBoolean_isExistential
    (richModelHom_isBoolean P hrich hF) (richModelHom_isExistential P hrich F)

/-- Every consistent bounded implicational existential rich doctrine admits a bounded
implicational existential model in `nonemptyPowersetDoctrine`. -/
theorem exists_richModel (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] [P.IsExistential]
    (hcons : IsConsistent P) (hrich : IsRich P) :
    ∃ φ : Doctrine.Hom P nonemptyPowersetDoctrine.{v},
      φ.IsBounded ∧ φ.IsImplicative ∧ φ.IsExistential := by
  have hne : P.bot (⊤_ P.C) ≠ P.top (⊤_ P.C) := ((isConsistent_iff_top_ne_bot P).mp hcons).symm
  obtain ⟨F, hF⟩ := exists_terminalUltrafilter_of_bot_ne_top P hne
  exact ⟨richModelFromDoctrine P hrich F,
    richModelFromDoctrine_isBounded P hrich hF.isProper,
    richModelFromDoctrine_isImplicative P hrich hF,
    richModelFromDoctrine_isExistential P hrich F⟩

/-- Every consistent Boolean existential rich doctrine admits a bounded Boolean existential
universal model in `nonemptyPowersetDoctrine`. -/
theorem exists_richModel_boolean (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsExistential]
    (hcons : IsConsistent P) (hrich : IsRich P) :
    ∃ φ : Doctrine.Hom P nonemptyPowersetDoctrine.{v},
      φ.IsBounded ∧ φ.IsBoolean ∧ φ.IsExistential ∧ φ.IsUniversal := by
  have hne : P.bot (⊤_ P.C) ≠ P.top (⊤_ P.C) := ((isConsistent_iff_top_ne_bot P).mp hcons).symm
  obtain ⟨F, hF⟩ := exists_terminalUltrafilter_of_bot_ne_top P hne
  exact ⟨richModelFromDoctrine P hrich F,
    richModelFromDoctrine_isBounded P hrich hF.isProper,
    richModelFromDoctrine_isBoolean P hrich hF,
    richModelFromDoctrine_isExistential P hrich F,
    richModelFromDoctrine_isUniversal P hrich hF⟩

/-! ### Part 2: Elementary Model $(\Omega, \mathfrak{h}) : P/\nabla \to \mathscr{P}_*$ -/

/-- The equivalence relation $\sim^X_\nabla$ on closed terms `⊤_ P.C ⟶ X` of an elementary
doctrine `P` with respect to a terminal filter `F`: `c ≈ d` iff `P(⟨c, d⟩)(δ_X) ∈ F`. -/
noncomputable def elemModelSetoid (P : Doctrine.{u, v, w}) [P.IsElementary] (F : TerminalFilter P)
    (X : P.C) : Setoid (⊤_ P.C ⟶ X) where
  r c d := P.reindex (prod.lift c d) (Doctrine.IsElementary.eq P X) ∈ F
  iseqv :=
    { refl := fun c ↦ by
        have hdiag : prod.lift c c = c ≫ prod.lift (𝟙 X) (𝟙 X) := by
          apply prod.hom_ext <;> simp
        rw [hdiag, P.reindex_comp, Doctrine.IsElementary.reindex_diag_eq, P.reindex_top]
        exact terminalFilter_top_mem P F
      symm := fun {c d} h ↦ by
        have hswap : prod.lift d c = prod.lift c d ≫ prod.lift prod.snd prod.fst := by
          apply prod.hom_ext <;> simp
        rw [hswap, P.reindex_comp, Doctrine.IsElementary.reindex_swap_eq]
        exact h
      trans := fun {c d e} hcd hde ↦
        terminalFilter_mem_of_le (terminalFilter_inf_mem P hcd hde)
          (Doctrine.IsElementary.reindex_eq_trans P c d e) }

/-- Relation characterization for `elemModelSetoid`. -/
@[simp] theorem elemModelSetoid_r_iff (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) {X : P.C} {c d : ⊤_ P.C ⟶ X} :
    (elemModelSetoid P F X).r c d ↔
      P.reindex (prod.lift c d) (Doctrine.IsElementary.eq P X) ∈ F := Iff.rfl

/-- Equality of quotient classes modulo `elemModelSetoid P F X`. -/
theorem elemModelQuotient_mk_eq_iff (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) {X : P.C} {c d : ⊤_ P.C ⟶ X} :
    Quotient.mk (elemModelSetoid P F X) c = Quotient.mk (elemModelSetoid P F X) d ↔
      P.reindex (prod.lift c d) (Doctrine.IsElementary.eq P X) ∈ F :=
  Quotient.eq'

/-- Post-composition respects the equivalence relation `elemModelSetoid`. -/
theorem elemModelSetoid_map_r (P : Doctrine.{u, v, w}) [P.IsElementary] {F : TerminalFilter P}
    {X Y : P.C} (f : X ⟶ Y) {c d : ⊤_ P.C ⟶ X} (h : (elemModelSetoid P F X).r c d) :
    (elemModelSetoid P F Y).r (c ≫ f) (d ≫ f) := by
  have h1 := P.reindex_mono (prod.lift c d) (Doctrine.IsElementary.eq_le_reindex_map_prod P f)
  rw [← P.reindex_comp] at h1
  have hm : prod.lift c d ≫ prod.map f f = prod.lift (c ≫ f) (d ≫ f) := by
    apply prod.hom_ext <;> simp
  rw [hm] at h1
  exact terminalFilter_mem_of_le h h1

/-- Product compatibility of `elemModelSetoid`: pairs of closed terms are equivalent in `X ⨯ Y`
iff their components are equivalent in `X` and `Y`. -/
theorem elemModelSetoid_prod_lift_iff (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) {X Y : P.C} (c₁ c₂ : ⊤_ P.C ⟶ X) (d₁ d₂ : ⊤_ P.C ⟶ Y) :
    (elemModelSetoid P F (X ⨯ Y)).r (prod.lift c₁ d₁) (prod.lift c₂ d₂) ↔
      (elemModelSetoid P F X).r c₁ c₂ ∧ (elemModelSetoid P F Y).r d₁ d₂ := by
  rw [elemModelSetoid_r_iff, elemModelSetoid_r_iff, elemModelSetoid_r_iff,
    Doctrine.IsElementary.eq_prod_eq, P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp]
  have h1 : prod.lift (prod.lift c₁ d₁) (prod.lift c₂ d₂) ≫
      prod.map (prod.fst : X ⨯ Y ⟶ X) (prod.fst : X ⨯ Y ⟶ X) = prod.lift c₁ c₂ := by
    apply prod.hom_ext <;> simp
  have h2 : prod.lift (prod.lift c₁ d₁) (prod.lift c₂ d₂) ≫
      prod.map (prod.snd : X ⨯ Y ⟶ Y) (prod.snd : X ⨯ Y ⟶ Y) = prod.lift d₁ d₂ := by
    apply prod.hom_ext <;> simp
  rw [h1, h2, terminalFilter_inf_mem_iff]

/-- Predicates evaluated along equivalent closed terms have the same truth value in `F`. -/
theorem reindex_mem_of_elemModelSetoid_r (P : Doctrine.{u, v, w}) [P.IsElementary]
    {F : TerminalFilter P} {X : P.C} {c d : ⊤_ P.C ⟶ X} (φ : P.fiber X)
    (hcd : (elemModelSetoid P F X).r c d) (hc : P.reindex c φ ∈ F) :
    P.reindex d φ ∈ F := by
  have h1 := P.reindex_mono (prod.lift c d) (Doctrine.IsElementary.reindex_fst_inf_eq_le P X φ)
  rw [P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp, prod.lift_fst, prod.lift_snd] at h1
  exact terminalFilter_mem_of_le (terminalFilter_inf_mem P hc hcd) h1

/-- Induced morphism map on equivalence classes of closed terms under `elemModelSetoid`. -/
noncomputable def elemModelMap (P : Doctrine.{u, v, w}) [P.IsElementary] (F : TerminalFilter P)
    {X Y : P.C} (f : X ⟶ Y) :
    Quotient (elemModelSetoid P F X) → Quotient (elemModelSetoid P F Y) :=
  Quotient.lift (fun c ↦ Quotient.mk (elemModelSetoid P F Y) (c ≫ f))
    fun _ _ h ↦ Quotient.sound (elemModelSetoid_map_r P f h)

/-- Action of `elemModelMap` on quotient representatives. -/
@[simp] theorem elemModelMap_mk (P : Doctrine.{u, v, w}) [P.IsElementary] (F : TerminalFilter P)
    {X Y : P.C} (f : X ⟶ Y) (c : ⊤_ P.C ⟶ X) :
    elemModelMap P F f (Quotient.mk (elemModelSetoid P F X) c) =
      Quotient.mk (elemModelSetoid P F Y) (c ≫ f) := by
  rfl

/-- Pairing map on quotient classes of closed terms induced by `prod.lift`. -/
noncomputable def elemModelProdLift (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (X Y : P.C) :
    Quotient (elemModelSetoid P F X) → Quotient (elemModelSetoid P F Y) →
      Quotient (elemModelSetoid P F (X ⨯ Y)) :=
  Quotient.lift₂ (fun c d ↦ Quotient.mk (elemModelSetoid P F (X ⨯ Y)) (prod.lift c d))
    fun _ _ _ _ h₁ h₂ ↦
      Quotient.sound ((elemModelSetoid_prod_lift_iff P F _ _ _ _).mpr ⟨h₁, h₂⟩)

/-- Action of `elemModelProdLift` on quotient representatives. -/
@[simp] theorem elemModelProdLift_mk (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (X Y : P.C) (c : ⊤_ P.C ⟶ X) (d : ⊤_ P.C ⟶ Y) :
    elemModelProdLift P F X Y
        (Quotient.mk (elemModelSetoid P F X) c) (Quotient.mk (elemModelSetoid P F Y) d) =
      Quotient.mk (elemModelSetoid P F (X ⨯ Y)) (prod.lift c d) := by
  rfl

/-- The quotient base functor $\Omega = \mathrm{Hom}_{\mathcal{C}}(\top, -)/{\sim_\nabla} :
\mathcal{C} \to \mathrm{Set}_*$ associated to an elementary rich existential doctrine `P` and
terminal filter `F`. -/
@[expose] noncomputable def elemModelFunctor (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    P.C ⥤ NonemptySet.{v} where
  obj X :=
    { carrier := Quotient (elemModelSetoid P F X)
      nonempty := (hrich.nonempty_hom_terminal X).map (Quotient.mk (elemModelSetoid P F X)) }
  map f := elemModelMap P F f
  map_id X := funext fun (q : Quotient (elemModelSetoid P F X)) ↦
    Quotient.inductionOn q fun c ↦ by
      change elemModelMap P F (𝟙 X) (Quotient.mk (elemModelSetoid P F X) c) =
        Quotient.mk (elemModelSetoid P F X) c
      rw [elemModelMap_mk, Category.comp_id]
  map_comp {X Y Z} f g := funext fun (q : Quotient (elemModelSetoid P F X)) ↦
    Quotient.inductionOn q fun c ↦ by
      change elemModelMap P F (f ≫ g) (Quotient.mk (elemModelSetoid P F X) c) =
        elemModelMap P F g (elemModelMap P F f (Quotient.mk (elemModelSetoid P F X) c))
      rw [elemModelMap_mk, elemModelMap_mk, elemModelMap_mk, Category.assoc]

/-- Action of `elemModelFunctor P hrich F` on quotient representatives. -/
@[simp] theorem elemModelFunctor_map_mk (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) {X Y : P.C} (f : X ⟶ Y)
    (c : ⊤_ P.C ⟶ X) :
    (elemModelFunctor P hrich F).map f (Quotient.mk (elemModelSetoid P F X) c) =
      Quotient.mk (elemModelSetoid P F Y) (c ≫ f) := by
  rfl

private noncomputable def elemModelProdInv (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C) :
    ((elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y :
        NonemptySet.{v}) ⟶
      (elemModelFunctor P hrich F).obj (X ⨯ Y) :=
  fun p ↦
    elemModelProdLift P F X Y
      ((prod.fst : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
        (elemModelFunctor P hrich F).obj X) p)
      ((prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
        (elemModelFunctor P hrich F).obj Y) p)

private lemma prodComparison_elemModelFunctor_fst (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C)
    (q : Quotient (elemModelSetoid P F (X ⨯ Y))) :
    (prod.fst : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
        (elemModelFunctor P hrich F).obj X)
      (prodComparison (elemModelFunctor P hrich F) X Y q) =
      (elemModelFunctor P hrich F).map prod.fst q :=
  congrFun (prodComparison_fst (elemModelFunctor P hrich F) X Y) q

private lemma prodComparison_elemModelFunctor_snd (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C)
    (q : Quotient (elemModelSetoid P F (X ⨯ Y))) :
    (prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
        (elemModelFunctor P hrich F).obj Y)
      (prodComparison (elemModelFunctor P hrich F) X Y q) =
      (elemModelFunctor P hrich F).map prod.snd q :=
  congrFun (prodComparison_snd (elemModelFunctor P hrich F) X Y) q

private lemma prodComparison_elemModelFunctor_comp_inv (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C) :
    prodComparison (elemModelFunctor P hrich F) X Y ≫ elemModelProdInv P hrich F X Y =
      𝟙 ((elemModelFunctor P hrich F).obj (X ⨯ Y)) := by
  exact funext fun (q : Quotient (elemModelSetoid P F (X ⨯ Y))) ↦
    Quotient.inductionOn q fun c ↦ by
      have h1 := prodComparison_elemModelFunctor_fst P hrich F X Y
        (Quotient.mk (elemModelSetoid P F (X ⨯ Y)) c)
      have h2 := prodComparison_elemModelFunctor_snd P hrich F X Y
        (Quotient.mk (elemModelSetoid P F (X ⨯ Y)) c)
      change elemModelProdLift P F X Y
          ((prod.fst : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
            (elemModelFunctor P hrich F).obj X)
            (prodComparison (elemModelFunctor P hrich F) X Y
              (Quotient.mk (elemModelSetoid P F (X ⨯ Y)) c)))
          ((prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
            (elemModelFunctor P hrich F).obj Y)
            (prodComparison (elemModelFunctor P hrich F) X Y
              (Quotient.mk (elemModelSetoid P F (X ⨯ Y)) c))) =
        Quotient.mk (elemModelSetoid P F (X ⨯ Y)) c
      rw [h1, h2, elemModelFunctor_map_mk, elemModelFunctor_map_mk, elemModelProdLift_mk,
        prod_lift_fst_snd_eq]

private lemma elemModelProdInv_comp_prodComparison (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C) :
    elemModelProdInv P hrich F X Y ≫ prodComparison (elemModelFunctor P hrich F) X Y =
      𝟙 ((elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y) := by
  apply NonemptySet.hom_ext
  intro p
  obtain ⟨c, hc⟩ := Quotient.exists_rep
    ((prod.fst : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
      (elemModelFunctor P hrich F).obj X) p)
  obtain ⟨d, hd⟩ := Quotient.exists_rep
    ((prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
      (elemModelFunctor P hrich F).obj Y) p)
  have hinv : elemModelProdInv P hrich F X Y p =
      Quotient.mk (elemModelSetoid P F (X ⨯ Y)) (prod.lift c d) := by
    change elemModelProdLift P F X Y _ _ = _
    rw [← hc, ← hd, elemModelProdLift_mk]
  apply nonemptySet_prod_ext
  · rw [NonemptySet.comp_apply, NonemptySet.id_apply, hinv,
      prodComparison_elemModelFunctor_fst, elemModelFunctor_map_mk, prod.lift_fst, hc]
  · rw [NonemptySet.comp_apply, NonemptySet.id_apply, hinv,
      prodComparison_elemModelFunctor_snd, elemModelFunctor_map_mk, prod.lift_snd, hd]

/-- The binary product comparison morphism for `elemModelFunctor P hrich F` is an isomorphism. -/
theorem isIso_prodComparison_elemModelFunctor (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C) :
    IsIso (prodComparison (elemModelFunctor P hrich F) X Y) :=
  ⟨⟨elemModelProdInv P hrich F X Y,
    prodComparison_elemModelFunctor_comp_inv P hrich F X Y,
    elemModelProdInv_comp_prodComparison P hrich F X Y⟩⟩

/-- The quotient base functor `elemModelFunctor P hrich F : P.C ⥤ NonemptySet` preserves finite
products. -/
instance instPreservesFiniteProductsElemModelFunctor (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    PreservesFiniteProducts (elemModelFunctor P hrich F) := by
  have htermIso : (elemModelFunctor P hrich F).obj (⊤_ P.C) ≅ ⊤_ NonemptySet.{v} :=
    { hom := fun _ ↦ default
      inv := fun _ ↦ Quotient.mk (elemModelSetoid P F (⊤_ P.C)) (𝟙 (⊤_ P.C))
      hom_inv_id := funext fun (q : Quotient (elemModelSetoid P F (⊤_ P.C))) ↦
        Quotient.inductionOn q fun _ ↦
          congrArg (Quotient.mk (elemModelSetoid P F (⊤_ P.C))) (terminal.hom_ext _ _)
      inv_hom_id := funext fun _ ↦ Subsingleton.elim _ _ }
  have _ : PreservesLimit (Functor.empty.{0} P.C) (elemModelFunctor P hrich F) :=
    preservesTerminal_of_iso (elemModelFunctor P hrich F) htermIso
  have _ : PreservesLimitsOfShape (Discrete PEmpty.{1}) (elemModelFunctor P hrich F) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (elemModelFunctor P hrich F)
  have _ : ∀ {X Y : P.C}, IsIso (prodComparison (elemModelFunctor P hrich F) X Y) :=
    fun {X Y} ↦ isIso_prodComparison_elemModelFunctor P hrich F X Y
  have _ : PreservesLimitsOfShape (Discrete WalkingPair) (elemModelFunctor P hrich F) :=
    preservesBinaryProducts_of_isIso_prodComparison (elemModelFunctor P hrich F)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal (elemModelFunctor P hrich F)

/-- Explicit formula for the inverse of the binary product comparison isomorphism of
`elemModelFunctor P hrich F`. -/
@[simp] theorem inv_prodComparison_elemModelFunctor_apply (P : Doctrine.{u, v, w})
    [P.IsElementary] [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) (X Y : P.C)
    (p : ((elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y :
      NonemptySet.{v})) :
    inv (prodComparison (elemModelFunctor P hrich F) X Y) p =
      elemModelProdLift P F X Y
        ((prod.fst : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
          (elemModelFunctor P hrich F).obj X) p)
        ((prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
          (elemModelFunctor P hrich F).obj Y) p) := by
  have hinv : inv (prodComparison (elemModelFunctor P hrich F) X Y) =
      elemModelProdInv P hrich F X Y :=
    IsIso.inv_eq_of_hom_inv_id (prodComparison_elemModelFunctor_comp_inv P hrich F X Y)
  exact congrFun hinv p

private noncomputable def elemModelSet (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (X : P.C) (φ : P.fiber X) :
    Set (Quotient (elemModelSetoid P F X)) :=
  {q | Quotient.liftOn q (fun c ↦ P.reindex c φ ∈ F) fun _ _ h ↦
    propext ⟨reindex_mem_of_elemModelSetoid_r P φ h,
      reindex_mem_of_elemModelSetoid_r P φ ((elemModelSetoid P F X).symm h)⟩}

/-- The fiber map `P(X) →o 𝒫_*(Hom(⊤, X)/~_F)` sending `φ` to `{[c] | P(c) φ ∈ F}`. -/
noncomputable def elemModelFiberHom (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) (X : P.C) :
    P.fiber X →o nonemptyPowersetDoctrine.{v}.fiber ((elemModelFunctor P hrich F).obj X) where
  toFun := elemModelSet P F X
  monotone' _ _ h q :=
    Quotient.inductionOn q fun _ hc ↦ terminalFilter_mem_of_le hc (P.reindex_mono _ h)

/-- The direct elementary model $P \to \mathscr{P}_*$ associated to an elementary rich
existential doctrine `P` and a terminal filter `F`. -/
@[expose] noncomputable def elemModelFromDoctrine (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    Doctrine.Hom P nonemptyPowersetDoctrine.{v} where
  base := elemModelFunctor P hrich F
  preservesFiniteProducts := inferInstance
  app X := elemModelFiberHom P hrich F X
  naturality f φ := by
    change elemModelSet P F _ (P.reindex f φ) =
      (elemModelMap P F f) ⁻¹' (elemModelSet P F _ φ)
    ext q
    exact Quotient.inductionOn q fun c ↦ by
      change P.reindex c (P.reindex f φ) ∈ F ↔ P.reindex (c ≫ f) φ ∈ F
      rw [P.reindex_comp]

/-- The base functor of `elemModelFromDoctrine P hrich F` is `elemModelFunctor P hrich F`. -/
theorem elemModelFromDoctrine_base (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelFromDoctrine P hrich F).base = elemModelFunctor P hrich F := rfl

/-- Membership characterization of `elemModelFromDoctrine`:
`[c] ∈ (elemModelFromDoctrine P hrich F).app X φ ↔ P(c) φ ∈ F`. -/
@[simp] theorem mem_elemModelFromDoctrine_app (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) {X : P.C} (φ : P.fiber X)
    (c : ⊤_ P.C ⟶ X) :
    Quotient.mk (elemModelSetoid P F X) c ∈ (elemModelFromDoctrine P hrich F).app X φ ↔
      P.reindex c φ ∈ F := by
  rfl

/-- `elemModelFromDoctrine P hrich F` is primary for any terminal filter `F`. -/
theorem elemModelFromDoctrine_isPrimary (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelFromDoctrine P hrich F).IsPrimary where
  map_top X := by
    rw [nonemptyPowersetDoctrine_top]
    change elemModelSet P F X (P.top X) = Set.univ
    ext q
    exact Quotient.inductionOn q fun c ↦ by
      change P.reindex c (P.top X) ∈ F ↔ True
      simp [P.reindex_top, terminalFilter_top_mem]
  map_inf X φ ψ := by
    rw [nonemptyPowersetDoctrine_inf]
    change elemModelSet P F X (P.inf X φ ψ) =
      elemModelSet P F X φ ∩ elemModelSet P F X ψ
    ext q
    exact Quotient.inductionOn q fun c ↦ by
      change P.reindex c (P.inf X φ ψ) ∈ F ↔ P.reindex c φ ∈ F ∧ P.reindex c ψ ∈ F
      rw [P.reindex_inf, terminalFilter_inf_mem_iff]

/-- `elemModelFromDoctrine P hrich F` validates every sentence `θ ∈ F`. -/
theorem elemModelFromDoctrine_valid (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) {θ : P.fiber (⊤_ P.C)} (hθ : θ ∈ F) :
    nonemptyPowersetDoctrine.{v}.top ((elemModelFromDoctrine P hrich F).base.obj (⊤_ P.C)) ≤
      (elemModelFromDoctrine P hrich F).app (⊤_ P.C) θ := by
  rw [nonemptyPowersetDoctrine_top]
  change (Set.univ : Set (Quotient (elemModelSetoid P F (⊤_ P.C)))) ⊆
    elemModelSet P F (⊤_ P.C) θ
  intro q _
  exact Quotient.inductionOn q fun c ↦ by
    change P.reindex c θ ∈ F
    have hc : c = 𝟙 (⊤_ P.C) := terminal.hom_ext _ _
    rwa [hc, P.reindex_id]

/-- `elemModelFromDoctrine P hrich F` preserves bottom elements when `F` is proper. -/
theorem elemModelFromDoctrine_hasBot (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    [P.HasBot] (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (elemModelFromDoctrine P hrich F).HasBot where
  map_bot X := by
    rw [nonemptyPowersetDoctrine_bot]
    change elemModelSet P F X (P.bot X) = ∅
    ext q
    exact Quotient.inductionOn q fun c ↦ by
      change P.reindex c (P.bot X) ∈ F ↔ False
      rw [P.reindex_bot, iff_false]
      exact (terminalFilter_isProper_iff_bot_not_mem P F).mp hF

/-- `elemModelFromDoctrine P hrich F` is bounded when `F` is proper. -/
theorem elemModelFromDoctrine_isBounded (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] [P.HasBot] (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (elemModelFromDoctrine P hrich F).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (elemModelFromDoctrine_isPrimary P hrich F) (elemModelFromDoctrine_hasBot P hrich hF)

/-- `elemModelFromDoctrine P hrich F` is implicational when `F` is an ultrafilter. -/
theorem elemModelFromDoctrine_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsElementary] [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (elemModelFromDoctrine P hrich F).IsImplicative where
  toIsPrimary := elemModelFromDoctrine_isPrimary P hrich F
  map_imp X φ ψ := by
    rw [nonemptyPowersetDoctrine_imp]
    change elemModelSet P F X (P.imp X φ ψ) =
      (elemModelSet P F X φ)ᶜ ∪ elemModelSet P F X ψ
    ext q
    exact Quotient.inductionOn q fun c ↦ by
      change P.reindex c (P.imp X φ ψ) ∈ F ↔ (¬ P.reindex c φ ∈ F) ∨ P.reindex c ψ ∈ F
      rw [P.reindex_imp, hF.imp_mem_iff, imp_iff_not_or]

/-- `elemModelFromDoctrine P hrich F` is existential for any terminal filter `F`. -/
theorem elemModelFromDoctrine_isExistential (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelFromDoctrine P hrich F).IsExistential where
  toIsPrimary := elemModelFromDoctrine_isPrimary P hrich F
  map_exists X Y φ := by
    change elemModelFiberHom P hrich F X (P.existsQuant X Y φ) =
      nonemptyPowersetDoctrine.existsQuant
        ((elemModelFunctor P hrich F).obj X) ((elemModelFunctor P hrich F).obj Y)
        (nonemptyPowersetDoctrine.reindex
          (inv (prodComparison (elemModelFunctor P hrich F) X Y))
          (elemModelFiberHom P hrich F (X ⨯ Y) φ))
    ext q
    rw [mem_nonemptyPowersetDoctrine_existsQuant_iff]
    obtain ⟨c, hc⟩ := Quotient.exists_rep (s := elemModelSetoid P F X) q
    have hq : (q : ((elemModelFunctor P hrich F).obj X).carrier) =
        Quotient.mk (elemModelSetoid P F X) c := hc.symm
    rw [hq]
    change P.reindex c (P.existsQuant X Y φ) ∈ F ↔ _
    rw [reindex_existsQuant_mem_iff_exists_lift P hrich]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨p, hp1, hp2⟩ := nonemptySet_exists_prod
        (A := (elemModelFunctor P hrich F).obj X) (B := (elemModelFunctor P hrich F).obj Y)
        (Quotient.mk (elemModelSetoid P F X) c) (Quotient.mk (elemModelSetoid P F Y) d)
      refine ⟨p, hp1, ?_⟩
      rw [nonemptyPowersetDoctrine_reindex_apply, Set.mem_preimage,
        inv_prodComparison_elemModelFunctor_apply, hp1, hp2]
      exact hd
    · rintro ⟨p, hp1, hp2⟩
      obtain ⟨d, hd⟩ := Quotient.exists_rep (s := elemModelSetoid P F Y)
        ((prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
          (elemModelFunctor P hrich F).obj Y) p)
      rw [nonemptyPowersetDoctrine_reindex_apply, Set.mem_preimage,
        inv_prodComparison_elemModelFunctor_apply] at hp2
      have hlift : elemModelProdLift P F X Y
          ((prod.fst : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
            (elemModelFunctor P hrich F).obj X) p)
          ((prod.snd : (elemModelFunctor P hrich F).obj X ⨯ (elemModelFunctor P hrich F).obj Y ⟶
            (elemModelFunctor P hrich F).obj Y) p) =
          Quotient.mk (elemModelSetoid P F (X ⨯ Y)) (prod.lift c d) := by
        rw [hp1, ← hd, elemModelProdLift_mk]
      rw [hlift] at hp2
      exact ⟨d, hp2⟩

/-- `elemModelFromDoctrine P hrich F` is elementary, preserving fibered equality. -/
theorem elemModelFromDoctrine_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelFromDoctrine P hrich F).IsElementary where
  toIsPrimary := elemModelFromDoctrine_isPrimary P hrich F
  map_eq A := by
    change elemModelFiberHom P hrich F (A ⨯ A) (Doctrine.IsElementary.eq P A) =
      nonemptyPowersetDoctrine.reindex
        (prodComparison (elemModelFunctor P hrich F) A A)
        (Doctrine.IsElementary.eq nonemptyPowersetDoctrine ((elemModelFunctor P hrich F).obj A))
    ext q
    rw [nonemptyPowersetDoctrine_reindex_apply, Set.mem_preimage,
      mem_nonemptyPowersetDoctrine_eq_iff]
    obtain ⟨p, hp⟩ := Quotient.exists_rep (s := elemModelSetoid P F (A ⨯ A)) q
    have hq : (q : ((elemModelFunctor P hrich F).obj (A ⨯ A)).carrier) =
        Quotient.mk (elemModelSetoid P F (A ⨯ A)) p := hp.symm
    rw [hq, prodComparison_elemModelFunctor_fst, prodComparison_elemModelFunctor_snd,
      elemModelFunctor_map_mk, elemModelFunctor_map_mk]
    change P.reindex p (Doctrine.IsElementary.eq P A) ∈ F ↔
      Quotient.mk (elemModelSetoid P F A) (p ≫ prod.fst) =
        Quotient.mk (elemModelSetoid P F A) (p ≫ prod.snd)
    rw [elemModelQuotient_mk_eq_iff, prod_lift_fst_snd_eq]

/-- `elemModelFromDoctrine P hrich F` is Boolean when `P` is Boolean and `F` is an
ultrafilter. -/
theorem elemModelFromDoctrine_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (elemModelFromDoctrine P hrich F).IsBoolean :=
  Doctrine.Hom.IsBoolean.of_isImplicative_hasBot
    (elemModelFromDoctrine_isImplicative P hrich hF)
    (elemModelFromDoctrine_hasBot P hrich hF.isProper)

/-- `elemModelFromDoctrine P hrich F` is universal when `P` is Boolean and `F` is an
ultrafilter. -/
theorem elemModelFromDoctrine_isUniversal (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (elemModelFromDoctrine P hrich F).IsUniversal :=
  Doctrine.Hom.IsUniversal.of_isBoolean_isExistential
    (elemModelFromDoctrine_isBoolean P hrich hF)
    (elemModelFromDoctrine_isExistential P hrich F)

/-- The elementary model doctrine morphism $(\Omega, \mathfrak{h}) : P/\nabla \to \mathscr{P}_*$
for an elementary rich existential doctrine `P` and terminal filter `F`, obtained by factoring
`elemModelFromDoctrine P hrich F` through the filter quotient `P/F`. -/
@[expose] noncomputable def elemModelHom (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    Doctrine.Hom (filterQuotient P F) nonemptyPowersetDoctrine.{v} :=
  filterQuotientDesc P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isPrimary P hrich F)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- The base functor of `elemModelHom P hrich F` is `elemModelFunctor P hrich F`. -/
theorem elemModelHom_base (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelHom P hrich F).base = elemModelFunctor P hrich F := rfl

/-- Factorization identity: precomposing `elemModelHom P hrich F` with the quotient morphism
`filterQuotientHom P F` recovers `elemModelFromDoctrine P hrich F`. -/
theorem filterQuotientHom_comp_elemModelHom (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) :
    (filterQuotientHom P F).comp (elemModelHom P hrich F) =
      elemModelFromDoctrine P hrich F :=
  filterQuotientHom_comp_desc P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isPrimary P hrich F)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- Membership characterization of `elemModelHom` on quotient representatives:
`[c] ∈ h_X [φ] ↔ P(c) φ ∈ F`. -/
@[simp] theorem mem_elemModelHom_app_mk (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) {X : P.C} (φ : P.fiber X)
    (c : ⊤_ P.C ⟶ X) :
    Quotient.mk (elemModelSetoid P F X) c ∈
        (elemModelHom P hrich F).app X (filterQuotientMk P F X φ) ↔
      P.reindex c φ ∈ F := by
  have h : ((elemModelHom P hrich F).app X (filterQuotientMk P F X φ) :
        Set (Quotient (elemModelSetoid P F X))) =
      elemModelSet P F X φ :=
    filterQuotientDesc_app_mk P F (elemModelFromDoctrine P hrich F)
      (elemModelFromDoctrine_isPrimary P hrich F)
      (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ) X φ
  exact iff_of_eq (congrArg (Quotient.mk (elemModelSetoid P F X) c ∈ ·) h)

/-- Intrinsic characterization of `elemModelHom` on any element of `(P/F)(X)`:
`[c] ∈ h_X a ↔ [⊤] ≤ (P/F)(c) a`. -/
theorem mem_elemModelHom_app_iff_top_le (P : Doctrine.{u, v, w}) [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) (F : TerminalFilter P) {X : P.C}
    (a : (filterQuotient P F).fiber X) (c : ⊤_ P.C ⟶ X) :
    Quotient.mk (elemModelSetoid P F X) c ∈ (elemModelHom P hrich F).app X a ↔
      (filterQuotient P F).top (⊤_ P.C) ≤ (filterQuotient P F).reindex c a := by
  refine filterQuotient_ind (fun φ ↦ ?_) a
  rw [mem_elemModelHom_app_mk, filterQuotient_reindex_mk, top_le_filterQuotientMk_terminal_iff]

/-- `elemModelHom P hrich F` is a primary doctrine morphism for any terminal filter `F`. -/
theorem elemModelHom_isPrimary (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelHom P hrich F).IsPrimary :=
  filterQuotientDesc_isPrimary P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isPrimary P hrich F)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- `elemModelHom P hrich F` preserves bottom elements whenever `F` is a proper filter. -/
theorem elemModelHom_hasBot (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    [P.HasBot] (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (elemModelHom P hrich F).HasBot :=
  filterQuotientDesc_hasBot P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isPrimary P hrich F)
    (elemModelFromDoctrine_hasBot P hrich hF)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- `elemModelHom P hrich F` is a bounded doctrine morphism whenever `F` is a proper filter. -/
theorem elemModelHom_isBounded (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    [P.HasBot] (hrich : IsRich P) {F : TerminalFilter P} (hF : F.IsProper) :
    (elemModelHom P hrich F).IsBounded :=
  filterQuotientDesc_isBounded P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isPrimary P hrich F)
    (elemModelFromDoctrine_isBounded P hrich hF)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- `elemModelHom P hrich F` is an implicational doctrine morphism whenever `F` is an
ultrafilter in `P(⊤)`. -/
theorem elemModelHom_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsElementary] [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (elemModelHom P hrich F).IsImplicative :=
  filterQuotientDesc_isImplicative P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isImplicative P hrich hF)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- `elemModelHom P hrich F` is an existential doctrine morphism for any terminal filter `F`. -/
theorem elemModelHom_isExistential (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelHom P hrich F).IsExistential :=
  filterQuotientDesc_isExistential P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isExistential P hrich F)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- `elemModelHom P hrich F` is an elementary doctrine morphism, preserving fibered equality
$\mathfrak{h}_{A \times A}([\delta_A]) = \Delta_{\Omega A}$. -/
theorem elemModelHom_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary] [P.IsExistential]
    (hrich : IsRich P) (F : TerminalFilter P) :
    (elemModelHom P hrich F).IsElementary :=
  filterQuotientDesc_isElementary P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isElementary P hrich F)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- Bundled preservation result for the elementary model $(\Omega, \mathfrak{h}) : P/\nabla \to
\mathscr{P}_*$ over an ultrafilter `F`: it is bounded, implicational, existential, and
elementary. -/
theorem elemModelHom_isBounded_isImplicative_isExistential_isElementary (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.HasBot] [P.IsElementary] [P.IsExistential] (hrich : IsRich P)
    {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) :
    (elemModelHom P hrich F).IsBounded ∧
      (elemModelHom P hrich F).IsImplicative ∧
      (elemModelHom P hrich F).IsExistential ∧
      (elemModelHom P hrich F).IsElementary :=
  ⟨elemModelHom_isBounded P hrich hF.isProper,
    elemModelHom_isImplicative P hrich hF,
    elemModelHom_isExistential P hrich F,
    elemModelHom_isElementary P hrich F⟩

/-- If `P` is a Boolean elementary rich existential doctrine and `F` is an ultrafilter, then
`elemModelHom P hrich F` is a Boolean doctrine morphism. -/
theorem elemModelHom_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (elemModelHom P hrich F).IsBoolean :=
  filterQuotientDesc_isBoolean P F (elemModelFromDoctrine P hrich F)
    (elemModelFromDoctrine_isBoolean P hrich hF)
    (fun _ hθ ↦ elemModelFromDoctrine_valid P hrich F hθ)

/-- If `P` is a Boolean elementary rich existential doctrine and `F` is an ultrafilter, then
`elemModelHom P hrich F` automatically preserves universal quantifiers as well. -/
theorem elemModelHom_isUniversal (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsElementary]
    [P.IsExistential] (hrich : IsRich P) {F : TerminalFilter P}
    (hF : IsTerminalUltrafilter P F) :
    (elemModelHom P hrich F).IsUniversal :=
  Doctrine.Hom.IsUniversal.of_isBoolean_isExistential
    (elemModelHom_isBoolean P hrich hF) (elemModelHom_isExistential P hrich F)

/-- Every consistent bounded implicational elementary existential rich doctrine admits a bounded
implicational existential elementary model in `nonemptyPowersetDoctrine`. -/
theorem exists_elemModel (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] [P.IsElementary]
    [P.IsExistential] (hcons : IsConsistent P) (hrich : IsRich P) :
    ∃ φ : Doctrine.Hom P nonemptyPowersetDoctrine.{v},
      φ.IsBounded ∧ φ.IsImplicative ∧ φ.IsExistential ∧ φ.IsElementary := by
  have hne : P.bot (⊤_ P.C) ≠ P.top (⊤_ P.C) := ((isConsistent_iff_top_ne_bot P).mp hcons).symm
  obtain ⟨F, hF⟩ := exists_terminalUltrafilter_of_bot_ne_top P hne
  exact ⟨elemModelFromDoctrine P hrich F,
    elemModelFromDoctrine_isBounded P hrich hF.isProper,
    elemModelFromDoctrine_isImplicative P hrich hF,
    elemModelFromDoctrine_isExistential P hrich F,
    elemModelFromDoctrine_isElementary P hrich F⟩

/-- Every consistent Boolean elementary existential rich doctrine admits a bounded Boolean
existential elementary universal model in `nonemptyPowersetDoctrine`. -/
theorem exists_elemModel_boolean (P : Doctrine.{u, v, w}) [P.IsBoolean] [P.IsElementary]
    [P.IsExistential] (hcons : IsConsistent P) (hrich : IsRich P) :
    ∃ φ : Doctrine.Hom P nonemptyPowersetDoctrine.{v},
      φ.IsBounded ∧ φ.IsBoolean ∧ φ.IsExistential ∧ φ.IsElementary ∧ φ.IsUniversal := by
  have hne : P.bot (⊤_ P.C) ≠ P.top (⊤_ P.C) := ((isConsistent_iff_top_ne_bot P).mp hcons).symm
  obtain ⟨F, hF⟩ := exists_terminalUltrafilter_of_bot_ne_top P hne
  exact ⟨elemModelFromDoctrine P hrich F,
    elemModelFromDoctrine_isBounded P hrich hF.isProper,
    elemModelFromDoctrine_isBoolean P hrich hF,
    elemModelFromDoctrine_isExistential P hrich F,
    elemModelFromDoctrine_isElementary P hrich F,
    elemModelFromDoctrine_isUniversal P hrich hF⟩

end Papers.arxiv_2310_08374
