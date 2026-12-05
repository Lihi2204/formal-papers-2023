module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.Logic.Small.Defs

import Mathlib.Logic.Small.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Categories of Variety Algebras and Oriented Term Rewriting Systems

This module formalizes the categorical universal-algebraic framework and first-order term rewriting
foundations from Section 2 of Guram Samsonadze and Dali Zangurashvili, *Descent in the dual
category of ternary rings* (`arXiv:2308.04747v1`), under standard Lean axioms: categories
`VarietyAlg K` of algebras in an equational variety `K` over an algebraic language `L`
(`[L.IsAlgebraic]`) with equalizers, wide amalgamated free products, pushouts, and monomorphism /
isomorphism characterizations; and oriented term rewriting systems `(L, R)` over `ℕ` satisfying
conditions `(*)`, `(**)`, `(***)`, Birkhoff conversion completeness, termination, and confluence
transfer from `ℕ` to arbitrary variable alphabets.

## Main declarations

- `Papers.«arxiv-2308.04747».IsVariety`, `Papers.«arxiv-2308.04747».VarietyAlg`,
  `Papers.«arxiv-2308.04747».amalgFreeProd`, `Papers.«arxiv-2308.04747».mono_iff_injective`,
  `Papers.«arxiv-2308.04747».isIso_iff_bijective`.
- `Papers.«arxiv-2308.04747».termSize`, `Papers.«arxiv-2308.04747».varCount`,
  `Papers.«arxiv-2308.04747».IsSubterm`, `Papers.«arxiv-2308.04747».TermPos`,
  `Papers.«arxiv-2308.04747».SatisfiesCondStar`,
  `Papers.«arxiv-2308.04747».SatisfiesCondDoubleStar`,
  `Papers.«arxiv-2308.04747».SatisfiesCondTripleStar`, `Papers.«arxiv-2308.04747».TrsStep`,
  `Papers.«arxiv-2308.04747».trsVariety`,
  `Papers.«arxiv-2308.04747».eqvGen_trsStep_iff_equationalCongruence`,
  `Papers.«arxiv-2308.04747».isConfluent_trsStep_of_nat`.

## Source correspondence

- `main.tex`, lines 122–144.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u w

/-! ### Categories of Algebras in an Equational Variety -/

section VarietyCategory

variable {L : FirstOrder.Language.{u, 0}}

/-- Typeclass asserting that `K` is an equational variety (`L.IsEquationalVariety K`). -/
class IsVariety (K : Set (Bundled.{max u w} L.Structure)) : Prop where
  /-- Proof that `K` is cut out by a set of finitary `L`-equations. -/
  isEquationalVariety : L.IsEquationalVariety K
/-- `IsVariety K` holds iff `L.IsEquationalVariety K`. -/
@[simp, grind =] theorem isVariety_iff {K : Set (Bundled.{max u w} L.Structure)} :
    IsVariety K ↔ L.IsEquationalVariety K := ⟨fun h ↦ h.isEquationalVariety, fun h ↦ ⟨h⟩⟩
/-- Every equational model class `L.modelsFinEquations E` is an `IsVariety`. -/
instance instIsVarietyModelsFinEquations (E : Set L.FinEquation) :
    IsVariety (L.modelsFinEquations.{u, 0, max u w} E) :=
  ⟨L.isEquationalVariety_modelsFinEquations E⟩
/-- The full class `Set.univ` of all bundled `L`-structures is an `IsVariety`. -/
instance instIsVarietyUniv : IsVariety (Set.univ : Set (Bundled.{max u w} L.Structure)) :=
  ⟨L.isEquationalVariety_univ⟩
/-- Over an algebraic language `L`, `L.classHSP K` is an `IsVariety`. -/
instance instIsVarietyClassHSP [L.IsAlgebraic] (K : Set (Bundled.{max u w} L.Structure)) :
    IsVariety (L.classHSP K) := ⟨L.isEquationalVariety_classHSP K⟩
/-- The class `Language.ringClass` of associative unital rings is an `IsVariety`. -/
instance instIsVarietyRingClass : IsVariety Language.ringClass.{max 0 w} :=
  ⟨Language.ringFinEquations, Language.ringClass_def⟩
/-- The class `Language.commRingClass` of commutative unital rings is an `IsVariety`. -/
instance instIsVarietyCommRingClass : IsVariety Language.commRingClass.{max 0 w} :=
  ⟨Language.commRingFinEquations, Language.commRingClass_def⟩

/-- Bundled object in the category of `L`-structures belonging to `K` in universe `max u w`. -/
structure VarietyAlg (K : Set (Bundled.{max u w} L.Structure)) : Type (max u w + 1) where
  /-- Underlying bundled `L`-structure. -/
  toBundled : Bundled.{max u w} L.Structure
  /-- Membership witness in `K`. -/
  mem : toBundled ∈ K

namespace VarietyAlg

variable {K : Set (Bundled.{max u w} L.Structure)}

/-- Coercion from an algebra in `VarietyAlg K` to its underlying carrier type. -/
instance instCoeSort : CoeSort (VarietyAlg K) (Type (max u w)) := ⟨fun A ↦ A.toBundled⟩
/-- Canonical `L`-structure instance on the carrier of `A : VarietyAlg K`. -/
instance instStructure (A : VarietyAlg K) : L.Structure A := A.toBundled.str
/-- Construct an object of `VarietyAlg K` from an unbundled `L`-structure `M` with `hM`. -/
def of (M : Type (max u w)) [L.Structure M] (hM : Bundled.of (c := L.Structure) M ∈ K) :
    VarietyAlg K := ⟨Bundled.of M, hM⟩
/-- Definitional expansion of `VarietyAlg.of`. -/
theorem of_def (M : Type (max u w)) [L.Structure M] (hM : Bundled.of (c := L.Structure) M ∈ K) :
    of M hM = ⟨Bundled.of M, hM⟩ := rfl
/-- The carrier of `VarietyAlg.of M hM` is `M`. -/
@[simp] theorem coe_of (M : Type (max u w)) [L.Structure M]
    (hM : Bundled.of (c := L.Structure) M ∈ K) : (of M hM : Type (max u w)) = M := rfl
/-- Every `A : VarietyAlg K` satisfies `Bundled.of A ∈ K`. -/
theorem bundled_mem (A : VarietyAlg K) : Bundled.of (c := L.Structure) A ∈ K := A.mem
/-- Category structure on `VarietyAlg K` with `L`-homomorphisms `A →[L] B` as morphisms. -/
instance instCategory : LargeCategory (VarietyAlg K) where
  Hom A B := A →[L] B
  id A := Language.Hom.id L A
  comp f g := g.comp f
  id_comp _ := Language.Hom.ext fun _ ↦ rfl
  comp_id _ := Language.Hom.ext fun _ ↦ rfl
  assoc _ _ _ := Language.Hom.ext fun _ ↦ rfl
/-- `FunLike` instance on categorical morphisms `A ⟶ B` in `VarietyAlg K`. -/
instance instFunLikeHom {A B : VarietyAlg K} : FunLike (A ⟶ B) A B :=
  inferInstanceAs (FunLike (A →[L] B) A B)
/-- `HomClass` instance on categorical morphisms `A ⟶ B` in `VarietyAlg K`. -/
instance instHomClassHom {A B : VarietyAlg K} : HomClass L (A ⟶ B) A B :=
  inferInstanceAs (HomClass L (A →[L] B) A B)
/-- Extensionality for morphisms in `VarietyAlg K`. -/
@[ext] theorem hom_ext {A B : VarietyAlg K} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  Language.Hom.ext h
/-- Pointwise action of `𝟙 A` in `VarietyAlg K`. -/
@[simp, grind =] theorem id_apply (A : VarietyAlg K) (x : A) : (𝟙 A : A ⟶ A) x = x := rfl
/-- Pointwise action of `f ≫ g` in `VarietyAlg K`. -/
@[simp, grind =] theorem comp_apply {A B C : VarietyAlg K} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) := rfl

end VarietyAlg

section BasicConstructions

variable {K : Set (Bundled.{max u w} L.Structure)}

/-- Equalizer `L`-substructure `{x : A | f x = g x}` of parallel morphisms in `VarietyAlg K`. -/
def eqSubstructure {A B : VarietyAlg K} (f g : A ⟶ B) : L.Substructure A where
  carrier := {x : A | f x = g x}
  fun_mem {_} fn xs hxs := by
    change f (Structure.funMap fn xs) = g (Structure.funMap fn xs)
    rw [HomClass.map_fun, HomClass.map_fun]; exact congrArg (Structure.funMap fn) (funext hxs)
/-- Definitional expansion of `eqSubstructure`. -/
theorem eqSubstructure_def {A B : VarietyAlg K} (f g : A ⟶ B) :
    (eqSubstructure f g : Set A) = {x : A | f x = g x} := rfl
/-- Membership characterization for `eqSubstructure f g`. -/
@[simp, grind =] theorem mem_eqSubstructure_iff {A B : VarietyAlg K} {f g : A ⟶ B} {x : A} :
    x ∈ eqSubstructure f g ↔ f x = g x := Iff.rfl

/-- `Bool`-indexed factor family for binary pushouts in `VarietyAlg K`. -/
def boolSpanFam {B A₁ A₂ : VarietyAlg K} (_ : B ⟶ A₁) (_ : B ⟶ A₂) : Bool → VarietyAlg K
  | false => A₁ | true => A₂
/-- `Bool`-indexed morphism family for binary pushouts in `VarietyAlg K`. -/
def boolSpanMor {B A₁ A₂ : VarietyAlg K} (f : B ⟶ A₁) (g : B ⟶ A₂) :
    ∀ b : Bool, B ⟶ boolSpanFam f g b
  | false => f | true => g
/-- Cocone leg family induced by a `PushoutCocone f g`. -/
def boolCoconeLegs {B A₁ A₂ : VarietyAlg K} {f : B ⟶ A₁} {g : B ⟶ A₂}
    (s : PushoutCocone f g) : ∀ b : Bool, boolSpanFam f g b ⟶ s.pt
  | false => s.inl | true => s.inr
/-- Pairwise cocone condition for `boolSpanMor`. -/
theorem boolSpan_cocone_cond {B A₁ A₂ : VarietyAlg K} (f : B ⟶ A₁) (g : B ⟶ A₂)
    (s : PushoutCocone f g) (b₁ b₂ : Bool) :
    boolSpanMor f g b₁ ≫ boolCoconeLegs s b₁ = boolSpanMor f g b₂ ≫ boolCoconeLegs s b₂ := by
  cases b₁ <;> cases b₂; exacts [rfl, s.condition, s.condition.symm, rfl]

variable {I : Type*} [Small.{max u w} I] {B : VarietyAlg K} {A : I → VarietyAlg K}

/-- Shrunk generator type in `Type (max u w)` presenting the amalgamated free product of `m`. -/
noncomputable abbrev AmalgGen (_ : ∀ i, B ⟶ A i) : Type (max u w) :=
  Shrink.{max u w} (B ⊕ Σ i : I, A i)

/-- Defining generator relations on `FreeAlgebra K (AmalgGen m)` for `amalgFreeProd m`. -/
inductive AmalgPresentationRel (m : ∀ i, B ⟶ A i) :
    L.FreeAlgebra K (AmalgGen m) → L.FreeAlgebra K (AmalgGen m) → Prop
  /-- Compatibility with operations of the base algebra `B`. -/
  | baseOp {n : ℕ} (fn : L.Functions n) (bs : Fin n → B) :
      AmalgPresentationRel m
        (Structure.funMap fn fun k ↦ FreeAlgebra.iot K _ (equivShrink _ (.inl (bs k))))
        (FreeAlgebra.iot K _ (equivShrink _ (.inl (Structure.funMap fn bs))))
  /-- Compatibility with operations of the `i`-th factor algebra `A i`. -/
  | factorOp (i : I) {n : ℕ} (fn : L.Functions n) (as : Fin n → A i) :
      AmalgPresentationRel m
        (Structure.funMap fn fun k ↦ FreeAlgebra.iot K _ (equivShrink _ (.inr ⟨i, as k⟩)))
        (FreeAlgebra.iot K _ (equivShrink _ (.inr ⟨i, Structure.funMap fn as⟩)))
  /-- Amalgamation identification along `m i : B ⟶ A i`. -/
  | glue (i : I) (b : B) :
      AmalgPresentationRel m (FreeAlgebra.iot K _ (equivShrink _ (.inl b)))
        (FreeAlgebra.iot K _ (equivShrink _ (.inr ⟨i, m i b⟩)))

/-- Presentation congruence on `FreeAlgebra K (AmalgGen m)` cutting out `amalgFreeProd m`. -/
noncomputable abbrev amalgPresentationCong (m : ∀ i, B ⟶ A i) :
    L.Congruence (L.FreeAlgebra K (AmalgGen m)) := Congruence.conGen (AmalgPresentationRel m)

/-- Kernel inclusion proof for lifting cocone morphisms out of `amalgPresentationCong m`. -/
theorem amalgDesc_le (m : ∀ i, B ⟶ A i) {D : VarietyAlg K} (bMap : B ⟶ D)
    (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i, m i ≫ aMap i = bMap) :
    amalgPresentationCong m ≤ Congruence.ker (FreeAlgebra.liftOfMem D.mem fun g ↦
      match (equivShrink (B ⊕ Σ i : I, A i)).symm g with
      | .inl b => bMap b | .inr p => aMap p.1 p.2) := by
  refine Congruence.conGen_le_iff.mpr fun _ _ hxy ↦ ?_
  cases hxy with
  | baseOp fn bs =>
    change FreeAlgebra.liftOfMem D.mem _ _ = FreeAlgebra.liftOfMem D.mem _ _
    rw [(FreeAlgebra.liftOfMem D.mem _).map_fun]
    simp only [FreeAlgebra.liftOfMem_iot, Equiv.symm_apply_apply, HomClass.map_fun]
    congr 1; ext k; simp
  | factorOp i fn as =>
    change FreeAlgebra.liftOfMem D.mem _ _ = FreeAlgebra.liftOfMem D.mem _ _
    rw [(FreeAlgebra.liftOfMem D.mem _).map_fun]
    simp only [FreeAlgebra.liftOfMem_iot, Equiv.symm_apply_apply, HomClass.map_fun]
    congr 1; ext k; simp
  | glue i b =>
    change FreeAlgebra.liftOfMem D.mem _ _ = FreeAlgebra.liftOfMem D.mem _ _
    simp only [FreeAlgebra.liftOfMem_iot, Equiv.symm_apply_apply]
    exact (DFunLike.congr_fun (hcomp i) b).symm

end BasicConstructions

section LimitsAndColimits

variable [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]

/-- Closure of an `IsVariety K` under `H`, `S`, and `P`. -/
theorem variety_closed : L.classH K ⊆ K ∧ L.classS K ⊆ K ∧ L.classP K ⊆ K :=
  L.isEquationalVariety_iff_closed.mp IsVariety.isEquationalVariety
/-- Any `L`-structure embedding into `A : VarietyAlg K` belongs to `K`. -/
theorem mem_of_embedding {M : Type (max u w)} [L.Structure M] {A : VarietyAlg K}
    (e : M ↪[L] A) : Bundled.of (c := L.Structure) M ∈ K :=
  variety_closed.2.1 ⟨A.toBundled, A.mem, ⟨e⟩⟩
/-- Any surjective `L`-homomorphic image of `A : VarietyAlg K` belongs to `K`. -/
theorem mem_of_surjective {M : Type (max u w)} [L.Structure M] {A : VarietyAlg K}
    (f : A →[L] M) (hf : Function.Surjective f) : Bundled.of (c := L.Structure) M ∈ K :=
  variety_closed.1 ⟨A.toBundled, A.mem, f, hf⟩
/-- Every free algebra `L.FreeAlgebra K G` in universe `max u w` belongs to `K`. -/
theorem freeAlgebra_mem (G : Type (max u w)) :
    Bundled.of (c := L.Structure) (L.FreeAlgebra K G) ∈ K := by
  let P : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure)
    (∀ j : FreeAlgebra.SeparatingIdx K G, FreeAlgebra.separatingStruct K G j)
  exact variety_closed.2.1 ⟨P,
    variety_closed.2.2 (L.pi_mem_classP (FreeAlgebra.separatingStruct_mem K G)),
    ⟨FreeAlgebra.residualEmbedding K G⟩⟩

/-- Equalizer object in `VarietyAlg K` cut out by `eqSubstructure f g`. -/
def equalizerObj {A B : VarietyAlg K} (f g : A ⟶ B) : VarietyAlg K :=
  VarietyAlg.of (eqSubstructure f g) (mem_of_embedding (eqSubstructure f g).subtype)
/-- Canonical inclusion morphism `equalizerObj f g ⟶ A` in `VarietyAlg K`. -/
def equalizerHom {A B : VarietyAlg K} (f g : A ⟶ B) : equalizerObj f g ⟶ A :=
  (eqSubstructure f g).subtype.toHom
/-- Pointwise evaluation of `equalizerHom f g`. -/
@[simp, grind =] theorem equalizerHom_apply {A B : VarietyAlg K} (f g : A ⟶ B)
    (x : equalizerObj f g) : equalizerHom f g x = x.1 := rfl
/-- `equalizerHom f g` equalizes `f` and `g`. -/
theorem equalizerHom_condition {A B : VarietyAlg K} (f g : A ⟶ B) :
    equalizerHom f g ≫ f = equalizerHom f g ≫ g := VarietyAlg.hom_ext fun x ↦ x.2
/-- The fork `Fork.ofι (equalizerHom f g)` is a limit cone in `VarietyAlg K`. -/
noncomputable def equalizerForkIsLimit {A B : VarietyAlg K} (f g : A ⟶ B) :
    IsLimit (Fork.ofι (equalizerHom f g) (equalizerHom_condition f g)) :=
  Fork.IsLimit.mk _
    (fun s ↦ (s.ι : s.pt →[L] A).codRestrict (eqSubstructure f g) fun w ↦
      DFunLike.congr_fun s.condition w)
    (fun _ ↦ VarietyAlg.hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ VarietyAlg.hom_ext fun w ↦ Subtype.ext (DFunLike.congr_fun hm w))
/-- Existence of equalizers for every parallel pair in `VarietyAlg K`. -/
instance instHasLimitParallelPairVarietyAlg {A B : VarietyAlg K} (f g : A ⟶ B) :
    HasLimit (parallelPair f g) := HasLimit.mk ⟨_, equalizerForkIsLimit f g⟩
/-- Every equational variety category `VarietyAlg K` over an algebraic language has equalizers. -/
instance instHasEqualizersVarietyAlg : HasEqualizers (VarietyAlg K) :=
  hasEqualizers_of_hasLimit_parallelPair (VarietyAlg K)

section AmalgFreeProd

variable {I : Type*} [Small.{max u w} I] {B : VarietyAlg K} {A : I → VarietyAlg K}

/-- Indexed amalgamated free product (wide pushout) in `VarietyAlg K` of `m : ∀ i, B ⟶ A i`. -/
noncomputable def amalgFreeProd (m : ∀ i, B ⟶ A i) : VarietyAlg K :=
  let F : VarietyAlg K := VarietyAlg.of (L.FreeAlgebra K (AmalgGen m)) (freeAlgebra_mem _)
  VarietyAlg.of (amalgPresentationCong m).Quotient
    (mem_of_surjective (A := F) (amalgPresentationCong m).quotMk
      (amalgPresentationCong m).quotMk_surjective)

/-- Canonical base morphism `B ⟶ amalgFreeProd m`. -/
noncomputable def amalgBase (m : ∀ i, B ⟶ A i) : B ⟶ amalgFreeProd m where
  toFun b := (amalgPresentationCong m).quotMk (FreeAlgebra.iot K _ (equivShrink _ (.inl b)))
  map_fun' fn bs := by
    symm; change Structure.funMap fn (fun k ↦ (amalgPresentationCong m).quotMk _) = _
    rw [(amalgPresentationCong m).funMap_quotMk]
    exact (amalgPresentationCong m).quotMk_eq_iff.mpr (Congruence.le_conGen_of_rel (.baseOp fn bs))
  map_rel' r _ _ := IsEmpty.elim inferInstance r

/-- Canonical `i`-th factor coprojection `A i ⟶ amalgFreeProd m`. -/
noncomputable def amalgCoproj (m : ∀ i, B ⟶ A i) (i : I) : A i ⟶ amalgFreeProd m where
  toFun a := (amalgPresentationCong m).quotMk (FreeAlgebra.iot K _ (equivShrink _ (.inr ⟨i, a⟩)))
  map_fun' fn as := by
    symm; change Structure.funMap fn (fun k ↦ (amalgPresentationCong m).quotMk _) = _
    rw [(amalgPresentationCong m).funMap_quotMk]
    exact (amalgPresentationCong m).quotMk_eq_iff.mpr
      (Congruence.le_conGen_of_rel (.factorOp i fn as))
  map_rel' r _ _ := IsEmpty.elim inferInstance r

/-- Every factor morphism `m i : B ⟶ A i` commutes with `amalgCoproj m i` and `amalgBase m`. -/
@[simp] theorem amalgCoproj_comp (m : ∀ i, B ⟶ A i) (i : I) :
    m i ≫ amalgCoproj m i = amalgBase m :=
  VarietyAlg.hom_ext fun b ↦
    ((amalgPresentationCong m).quotMk_eq_iff.mpr (Congruence.le_conGen_of_rel (.glue i b))).symm
/-- Pointwise form of `amalgCoproj_comp`. -/
@[simp, grind =] theorem amalgCoproj_apply_m (m : ∀ i, B ⟶ A i) (i : I) (b : B) :
    amalgCoproj m i (m i b) = amalgBase m b := DFunLike.congr_fun (amalgCoproj_comp m i) b

/-- Universal cocone lift out of `amalgFreeProd m`. -/
noncomputable def amalgDesc (m : ∀ i, B ⟶ A i) {D : VarietyAlg K} (bMap : B ⟶ D)
    (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i, m i ≫ aMap i = bMap) : amalgFreeProd m ⟶ D :=
  (amalgPresentationCong m).lift
    (FreeAlgebra.liftOfMem D.mem fun g ↦
      match (equivShrink (B ⊕ Σ i : I, A i)).symm g with
      | .inl b => bMap b | .inr p => aMap p.1 p.2)
    (amalgDesc_le m bMap aMap hcomp)

/-- `amalgDesc` composed with `amalgBase m` recovers `bMap`. -/
@[simp] theorem amalgBase_desc (m : ∀ i, B ⟶ A i) {D : VarietyAlg K} (bMap : B ⟶ D)
    (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i, m i ≫ aMap i = bMap) :
    amalgBase m ≫ amalgDesc m bMap aMap hcomp = bMap := by
  ext b; simp only [VarietyAlg.comp_apply]
  change (amalgPresentationCong m).lift _ _ ((amalgPresentationCong m).quotMk _) = bMap b
  rw [Congruence.lift_quotMk, FreeAlgebra.liftOfMem_iot, Equiv.symm_apply_apply]

/-- `amalgDesc` composed with `amalgCoproj m i` recovers `aMap i`. -/
@[simp] theorem amalgCoproj_desc (m : ∀ i, B ⟶ A i) {D : VarietyAlg K} (bMap : B ⟶ D)
    (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i, m i ≫ aMap i = bMap) (i : I) :
    amalgCoproj m i ≫ amalgDesc m bMap aMap hcomp = aMap i := by
  ext a; simp only [VarietyAlg.comp_apply]
  change (amalgPresentationCong m).lift _ _ ((amalgPresentationCong m).quotMk _) = aMap i a
  rw [Congruence.lift_quotMk, FreeAlgebra.liftOfMem_iot, Equiv.symm_apply_apply]

/-- Pointwise evaluation of `amalgDesc` on `amalgBase m b`. -/
@[simp, grind =] theorem amalgDesc_amalgBase (m : ∀ i, B ⟶ A i) {D : VarietyAlg K}
    (bMap : B ⟶ D) (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i, m i ≫ aMap i = bMap) (b : B) :
    amalgDesc m bMap aMap hcomp (amalgBase m b) = bMap b :=
  DFunLike.congr_fun (amalgBase_desc m bMap aMap hcomp) b
/-- Pointwise evaluation of `amalgDesc` on `amalgCoproj m i a`. -/
@[simp, grind =] theorem amalgDesc_amalgCoproj (m : ∀ i, B ⟶ A i) {D : VarietyAlg K}
    (bMap : B ⟶ D) (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i, m i ≫ aMap i = bMap) (i : I) (a : A i) :
    amalgDesc m bMap aMap hcomp (amalgCoproj m i a) = aMap i a :=
  DFunLike.congr_fun (amalgCoproj_desc m bMap aMap hcomp i) a

/-- Morphisms out of `amalgFreeProd m` are uniquely determined by `amalgBase` and `amalgCoproj`. -/
theorem amalg_hom_ext {m : ∀ i, B ⟶ A i} {D : VarietyAlg K} {ψ₁ ψ₂ : amalgFreeProd m ⟶ D}
    (hbase : amalgBase m ≫ ψ₁ = amalgBase m ≫ ψ₂)
    (hcoproj : ∀ i, amalgCoproj m i ≫ ψ₁ = amalgCoproj m i ≫ ψ₂) : ψ₁ = ψ₂ := by
  refine Congruence.hom_ext (c := amalgPresentationCong m) (FreeAlgebra.hom_ext fun g ↦ ?_)
  obtain ⟨s, rfl⟩ := (equivShrink (B ⊕ Σ i : I, A i)).surjective g
  rcases s with b | ⟨i, a⟩
  exacts [DFunLike.congr_fun hbase b, DFunLike.congr_fun (hcoproj i) a]

/-- Over nonempty `I`, morphisms out of `amalgFreeProd m` are determined by `amalgCoproj` alone. -/
theorem amalg_hom_ext_nonempty [Nonempty I] {m : ∀ i, B ⟶ A i} {D : VarietyAlg K}
    {ψ₁ ψ₂ : amalgFreeProd m ⟶ D}
    (hcoproj : ∀ i, amalgCoproj m i ≫ ψ₁ = amalgCoproj m i ≫ ψ₂) : ψ₁ = ψ₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; refine amalg_hom_ext ?_ hcoproj
  rw [← amalgCoproj_comp m i₀, Category.assoc, hcoproj i₀, ← Category.assoc]

/-- Universal cocone lift out of `amalgFreeProd m` over nonempty `I`. -/
noncomputable def amalgDescNonempty [Nonempty I] (m : ∀ i, B ⟶ A i) {D : VarietyAlg K}
    (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i j, m i ≫ aMap i = m j ≫ aMap j) : amalgFreeProd m ⟶ D :=
  amalgDesc m (m (Classical.arbitrary I) ≫ aMap (Classical.arbitrary I))
    aMap fun i ↦ hcomp i (Classical.arbitrary I)
/-- `amalgDescNonempty` composed with `amalgCoproj m i` recovers `aMap i`. -/
@[simp] theorem amalgCoproj_descNonempty [Nonempty I] (m : ∀ i, B ⟶ A i) {D : VarietyAlg K}
    (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i j, m i ≫ aMap i = m j ≫ aMap j) (i : I) :
    amalgCoproj m i ≫ amalgDescNonempty m aMap hcomp = aMap i :=
  amalgCoproj_desc m _ aMap _ i
/-- Pointwise evaluation of `amalgDescNonempty` on `amalgCoproj m i a`. -/
@[simp, grind =] theorem amalgDescNonempty_amalgCoproj [Nonempty I] (m : ∀ i, B ⟶ A i)
    {D : VarietyAlg K} (aMap : ∀ i, A i ⟶ D) (hcomp : ∀ i j, m i ≫ aMap i = m j ≫ aMap j)
    (i : I) (a : A i) : amalgDescNonempty m aMap hcomp (amalgCoproj m i a) = aMap i a :=
  DFunLike.congr_fun (amalgCoproj_descNonempty m aMap hcomp i) a

end AmalgFreeProd

/-- Pushout cocone in `VarietyAlg K` constructed as the `Bool`-indexed amalgamated free product. -/
noncomputable def amalgPushoutCocone {B A₁ A₂ : VarietyAlg K} (f : B ⟶ A₁) (g : B ⟶ A₂) :
    PushoutCocone f g :=
  PushoutCocone.mk (amalgCoproj (boolSpanMor f g) false) (amalgCoproj (boolSpanMor f g) true)
    ((amalgCoproj_comp (boolSpanMor f g) false).trans
      (amalgCoproj_comp (boolSpanMor f g) true).symm)

/-- `amalgPushoutCocone f g` is a colimit cocone in `VarietyAlg K`. -/
noncomputable def amalgPushoutIsColimit {B A₁ A₂ : VarietyAlg K} (f : B ⟶ A₁) (g : B ⟶ A₂) :
    IsColimit (amalgPushoutCocone f g) :=
  PushoutCocone.IsColimit.mk _
    (fun s ↦ amalgDescNonempty (boolSpanMor f g) (boolCoconeLegs s) (boolSpan_cocone_cond f g s))
    (fun s ↦ amalgCoproj_descNonempty (boolSpanMor f g) (boolCoconeLegs s)
      (boolSpan_cocone_cond f g s) false)
    (fun s ↦ amalgCoproj_descNonempty (boolSpanMor f g) (boolCoconeLegs s)
      (boolSpan_cocone_cond f g s) true)
    (fun s _ hm₁ hm₂ ↦ amalg_hom_ext_nonempty fun b ↦ by
      cases b
      · exact hm₁.trans (amalgCoproj_descNonempty (boolSpanMor f g) (boolCoconeLegs s)
          (boolSpan_cocone_cond f g s) false).symm
      · exact hm₂.trans (amalgCoproj_descNonempty (boolSpanMor f g) (boolCoconeLegs s)
          (boolSpan_cocone_cond f g s) true).symm)

/-- Existence of pushouts for every span in `VarietyAlg K`. -/
instance instHasColimitSpanVarietyAlg {B A₁ A₂ : VarietyAlg K} (f : B ⟶ A₁) (g : B ⟶ A₂) :
    HasColimit (span f g) := HasColimit.mk ⟨_, amalgPushoutIsColimit f g⟩
/-- Every equational variety category `VarietyAlg K` over an algebraic language has pushouts. -/
instance instHasPushoutsVarietyAlg : HasPushouts (VarietyAlg K) :=
  hasPushouts_of_hasColimit_span (VarietyAlg K)

end LimitsAndColimits

section MonosAndIsos

variable [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)}

/-- A morphism in `VarietyAlg K` is a monomorphism iff its underlying map is injective. -/
theorem mono_iff_injective [IsVariety K] {A B : VarietyAlg K} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hinj ↦ ⟨fun _ _ hgh ↦
    VarietyAlg.hom_ext fun x ↦ hinj (DFunLike.congr_fun hgh x)⟩⟩
  let F₁ : VarietyAlg K := VarietyAlg.of (L.FreeAlgebra K PUnit.{max u w + 1}) (freeAlgebra_mem _)
  let g₁ : F₁ ⟶ A := FreeAlgebra.liftOfMem A.mem fun _ ↦ x₁
  let g₂ : F₁ ⟶ A := FreeAlgebra.liftOfMem A.mem fun _ ↦ x₂
  have hcomp : g₁ ≫ f = g₂ ≫ f := FreeAlgebra.hom_ext fun u ↦ by
    change f (FreeAlgebra.liftOfMem A.mem (fun _ ↦ x₁) (FreeAlgebra.iot K _ u)) =
      f (FreeAlgebra.liftOfMem A.mem (fun _ ↦ x₂) (FreeAlgebra.iot K _ u))
    simpa only [FreeAlgebra.liftOfMem_iot] using hx
  exact DFunLike.congr_fun ((cancel_mono f).mp hcomp)
    (FreeAlgebra.iot K PUnit.{max u w + 1} PUnit.unit)

/-- Construct a categorical isomorphism in `VarietyAlg K` from a bijective morphism. -/
noncomputable def isoOfBijective {A B : VarietyAlg K} (f : A ⟶ B) (hf : Function.Bijective f) :
    A ≅ B := by
  let e := Equiv.ofBijective f hf
  have hfe : ∀ y : B, f (e.symm y) = y := e.apply_symm_apply
  refine ⟨f, ⟨e.symm, fun fn bs ↦ hf.1 ?_, fun r _ _ ↦ IsEmpty.elim inferInstance r⟩,
    VarietyAlg.hom_ext e.symm_apply_apply, VarietyAlg.hom_ext hfe⟩
  change f (e.symm (Structure.funMap fn bs)) = f (Structure.funMap fn (e.symm ∘ bs))
  rw [hfe, HomClass.map_fun]
  exact congrArg (Structure.funMap fn) (funext fun i ↦ (hfe (bs i)).symm)

/-- A morphism in `VarietyAlg K` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : VarietyAlg K} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ⟨inv f y, DFunLike.congr_fun (IsIso.inv_hom_id f) y⟩⟩,
    fun hbij ↦ ?_⟩
  · have h1 := DFunLike.congr_fun (IsIso.hom_inv_id f) x₁
    have h2 := DFunLike.congr_fun (IsIso.hom_inv_id f) x₂
    simp only [VarietyAlg.comp_apply, VarietyAlg.id_apply] at h1 h2; rw [← h1, ← h2, hx]
  · change IsIso (isoOfBijective f hbij).hom; infer_instance

/-- Every regular monomorphism in `VarietyAlg K` is injective. -/
theorem injective_of_isRegularMono [IsVariety K] {A B : VarietyAlg K} (f : A ⟶ B)
    [IsRegularMono f] : Function.Injective f :=
  (mono_iff_injective f).mp (IsRegularMono.getStruct f).mono

end MonosAndIsos

end VarietyCategory

/-! ### Term Rewriting Systems and Conditions `(*)`, `(**)`, `(***)` -/

section TermRewriting

variable {L : FirstOrder.Language.{u, 0}}

/-- Symbol-count size of a first-order term (`1` on variables and nullary constants). -/
def termSize {α : Type*} : L.Term α → ℕ
  | .var _ => 1 | .func _ ts => 1 + ∑ i, termSize (ts i)
/-- Definitional expansion of `termSize`. -/
theorem termSize_def {α : Type*} (t : L.Term α) :
    termSize t = match t with | .var _ => 1 | .func _ ts => 1 + ∑ i, termSize (ts i) := by
  cases t <;> rfl
/-- Variables have `termSize` equal to `1`. -/
@[simp, grind =] theorem termSize_var {α : Type*} (x : α) : termSize (.var x : L.Term α) = 1 := rfl
/-- Function applications have `termSize` equal to `1 + ∑ i, termSize (ts i)`. -/
@[simp, grind =] theorem termSize_func {α : Type*} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) : termSize (.func f ts) = 1 + ∑ i, termSize (ts i) := rfl
/-- Syntactic constant terms `c.term` have `termSize` equal to `1`. -/
@[simp] theorem termSize_constants {α : Type*} (c : L.Constants) :
    termSize (c.term : L.Term α) = 1 := by simp [Constants.term]
/-- Every first-order term has strictly positive `termSize`. -/
theorem termSize_pos {α : Type*} : ∀ t : L.Term α, 0 < termSize t
  | .var _ => Nat.zero_lt_one | .func _ _ => by simp only [termSize_func]; omega
/-- Relabelling variables preserves `termSize`. -/
@[simp] theorem termSize_relabel {α β : Type*} (g : α → β) (t : L.Term α) :
    termSize (t.relabel g) = termSize t := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.relabel, ih]

/-- Number of occurrences of a variable `x : α` in a term `t : L.Term α`. -/
def varCount {α : Type*} [DecidableEq α] (x : α) : L.Term α → ℕ
  | .var y => if y = x then 1 else 0 | .func _ ts => ∑ i, varCount x (ts i)
/-- Definitional expansion of `varCount`. -/
theorem varCount_def {α : Type*} [DecidableEq α] (x : α) (t : L.Term α) :
    varCount x t =
      match t with | .var y => if y = x then 1 else 0 | .func _ ts => ∑ i, varCount x (ts i) := by
  cases t <;> rfl
/-- Occurrence count of `x` in `Term.var y`. -/
@[simp, grind =] theorem varCount_var {α : Type*} [DecidableEq α] (x y : α) :
    varCount x (.var y : L.Term α) = if y = x then 1 else 0 := rfl
/-- Occurrence count of `x` in `Term.func f ts`. -/
@[simp, grind =] theorem varCount_func {α : Type*} [DecidableEq α] (x : α) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    varCount x (.func f ts) = ∑ i, varCount x (ts i) := rfl
/-- Occurrence count of `x` in `t` is `0` iff `x ∉ t.varFinset`. -/
theorem varCount_eq_zero_iff {α : Type*} [DecidableEq α] {x : α} {t : L.Term α} :
    varCount x t = 0 ↔ x ∉ t.varFinset := by
  induction t with
  | var y =>
    simp only [varCount_var, Term.varFinset, Finset.mem_singleton]
    split_ifs with h <;> [ (subst h; simp); exact ⟨fun _ hxy ↦ h hxy.symm, fun _ ↦ rfl⟩ ]
  | func _ ts ih =>
    simp only [varCount_func, Term.varFinset, Finset.sum_eq_zero_iff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, not_exists, forall_const, ih]
/-- Occurrence count of `x` in `t` is positive iff `x ∈ t.varFinset`. -/
theorem pos_varCount_iff {α : Type*} [DecidableEq α] {x : α} {t : L.Term α} :
    0 < varCount x t ↔ x ∈ t.varFinset := by
  rw [Nat.pos_iff_ne_zero, ne_eq, varCount_eq_zero_iff, not_not]
/-- Relabelling along an injective map preserves variable occurrence counts. -/
theorem varCount_relabel_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (x : α) (t : L.Term α) :
    varCount (g x) (t.relabel g) = varCount x t := by
  induction t with
  | var _ => simp [Term.relabel, hg.eq_iff] | func _ _ ih => simp [Term.relabel, ih]

/-- Reflexive-transitive subterm relation on `L.Term α`. -/
def IsSubterm {α : Type*} : L.Term α → L.Term α → Prop
  | s, .var x => s = .var x | s, .func f ts => s = .func f ts ∨ ∃ i, IsSubterm s (ts i)
/-- Definitional expansion of `IsSubterm`. -/
theorem isSubterm_def {α : Type*} (s t : L.Term α) :
    IsSubterm s t = match t with
      | .var x => s = .var x | .func f ts => s = .func f ts ∨ ∃ i, IsSubterm s (ts i) := by
  cases t <;> rfl
/-- Subterms of `Term.var x`. -/
@[simp, grind =] theorem isSubterm_var_iff {α : Type*} {s : L.Term α} {x : α} :
    IsSubterm s (.var x) ↔ s = .var x := Iff.rfl
/-- Subterms of `Term.func f ts`. -/
@[simp, grind =] theorem isSubterm_func_iff {α : Type*} {n : ℕ} {s : L.Term α}
    {f : L.Functions n} {ts : Fin n → L.Term α} :
    IsSubterm s (.func f ts) ↔ s = .func f ts ∨ ∃ i, IsSubterm s (ts i) := Iff.rfl
/-- Every term is a subterm of itself. -/
theorem IsSubterm.refl {α : Type*} (t : L.Term α) : IsSubterm t t := by cases t <;> simp
/-- Transitivity of `IsSubterm`. -/
theorem IsSubterm.trans {α : Type*} {s₁ s₂ s₃ : L.Term α}
    (h₁₂ : IsSubterm s₁ s₂) (h₂₃ : IsSubterm s₂ s₃) : IsSubterm s₁ s₃ := by
  induction s₃ with
  | var _ => simp only [isSubterm_var_iff] at h₂₃; subst h₂₃; exact h₁₂
  | func _ _ ih => rcases h₂₃ with rfl | ⟨i, hi⟩; exacts [h₁₂, Or.inr ⟨i, ih i hi⟩]
/-- Subterms have `varFinset` contained in the ambient term's `varFinset`. -/
theorem varFinset_subset_of_isSubterm {α : Type*} [DecidableEq α] {s t : L.Term α}
    (h : IsSubterm s t) : s.varFinset ⊆ t.varFinset := by
  induction t with
  | var _ => simp only [isSubterm_var_iff] at h; subst h; exact Finset.Subset.rfl
  | func _ ts ih =>
    rcases h with rfl | ⟨i, hi⟩
    exacts [Finset.Subset.rfl,
      (ih i hi).trans (Finset.subset_biUnion_of_mem (fun j ↦ (ts j).varFinset) (Finset.mem_univ i))]
/-- Relabelling reflects and preserves `IsSubterm`. -/
theorem isSubterm_relabel_iff {α β : Type*} (g : α → β) {s : L.Term β} {t : L.Term α} :
    IsSubterm s (t.relabel g) ↔ ∃ s₀ : L.Term α, s = s₀.relabel g ∧ IsSubterm s₀ t := by
  induction t with
  | var x =>
    simp only [Term.relabel, isSubterm_var_iff]
    exact ⟨fun hs ↦ ⟨.var x, hs, rfl⟩, fun ⟨s₀, hs, hs₀⟩ ↦ by subst hs₀; exact hs⟩
  | func f ts ih =>
    simp only [Term.relabel, isSubterm_func_iff]; refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨.func f ts, rfl, Or.inl rfl⟩
      · obtain ⟨s₀, rfl, hs₀⟩ := (ih i).mp hi; exact ⟨s₀, rfl, Or.inr ⟨i, hs₀⟩⟩
    · rintro ⟨s₀, rfl, rfl | ⟨i, hi⟩⟩
      exacts [Or.inl rfl, Or.inr ⟨i, (ih i).mpr ⟨s₀, rfl, hi⟩⟩]

/-- Valid syntactic position tree inside a term `t : L.Term α`. -/
inductive TermPos {α : Type*} : L.Term α → Type _
  /-- Root position of `t`. -/
  | root {t : L.Term α} : TermPos t
  /-- Position inside the `k`-th argument of `Term.func f ts`. -/
  | arg {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term α} (k : Fin n)
      (p : TermPos (ts k)) : TermPos (.func f ts)
/-- Subterm `t|_p` of `t` at position `p : TermPos t`. -/
def subtermAt {α : Type*} : (t : L.Term α) → TermPos t → L.Term α
  | t, .root => t | .func _ ts, .arg k p => subtermAt (ts k) p
/-- Term `t[s]_p` obtained by replacing the subterm at position `p : TermPos t` with `s`. -/
def replaceAt {α : Type*} : (t : L.Term α) → TermPos t → L.Term α → L.Term α
  | _, .root, s => s
  | .func f ts, .arg k p, s => .func f (Function.update ts k (replaceAt (ts k) p s))
/-- The subterm of `t` at `TermPos.root` is `t`. -/
@[simp, grind =] theorem subtermAt_root {α : Type*} (t : L.Term α) : subtermAt t .root = t := rfl

/-- `IsSubterm s t` holds iff `s = subtermAt t p` for some position `p : TermPos t`. -/
theorem isSubterm_iff_exists_termPos {α : Type*} {s t : L.Term α} :
    IsSubterm s t ↔ ∃ p : TermPos t, subtermAt t p = s := by
  induction t with
  | var _ => refine ⟨fun hs ↦ ⟨.root, hs.symm⟩, fun ⟨p, hp⟩ ↦ ?_⟩; cases p; exact hp.symm
  | func _ _ ih =>
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, hk⟩)
      · exact ⟨.root, rfl⟩
      · obtain ⟨p, hp⟩ := (ih k).mp hk; exact ⟨.arg k p, hp⟩
    · rintro ⟨p, hp⟩; cases p with
      | root => exact Or.inl hp.symm | arg k q => exact Or.inr ⟨k, (ih k).mpr ⟨q, hp⟩⟩

/-- Convert a finitary rule `(l, r)` over `Fin n` into an oriented `ℕ`-variable rule. -/
def finRuleToNat {n : ℕ} (l r : L.Term (Fin n)) : L.Term ℕ × L.Term ℕ :=
  (l.relabel Fin.val, r.relabel Fin.val)
/-- Definitional expansion of `finRuleToNat`. -/
theorem finRuleToNat_def {n : ℕ} (l r : L.Term (Fin n)) :
    finRuleToNat l r = (l.relabel Fin.val, r.relabel Fin.val) := rfl

private theorem nonempty_of_varFinset_eq_empty {M : Type*} [L.Structure M] {α : Type*}
    [DecidableEq α] (t : L.Term α) (ht : t.varFinset = ∅) : Nonempty M := by
  induction t with
  | var _ => simp [Term.varFinset] at ht
  | @func n f ts ih =>
    by_cases hn : n = 0
    · subst hn; exact ⟨Structure.funMap f finZeroElim⟩
    · refine ih ⟨0, Nat.pos_of_ne_zero hn⟩ (Finset.subset_empty.mp (ht ▸ ?_))
      exact Finset.subset_biUnion_of_mem (fun j ↦ (ts j).varFinset) (Finset.mem_univ _)

/-- An `L`-structure `M` satisfies `finRuleToNat l r` iff `M` satisfies `(l, r)`. -/
theorem satisfiesEquation_finRuleToNat_iff {M : Type*} [L.Structure M] {n : ℕ}
    (l r : L.Term (Fin n)) :
    L.SatisfiesEquation M (finRuleToNat l r).1 (finRuleToNat l r).2 ↔
      L.SatisfiesEquation M l r := by
  refine ⟨fun h v ↦ ?_, fun h ↦ h.relabel Fin.val⟩
  by_cases hM : Nonempty M
  · obtain ⟨m₀⟩ := hM
    let w : ℕ → M := fun k ↦ if hk : k < n then v ⟨k, hk⟩ else m₀
    have hw : w ∘ Fin.val = v := funext fun i ↦ by simp [w, i.2]
    simpa only [finRuleToNat, Term.realize_relabel, hw] using h w
  · rw [not_nonempty_iff] at hM
    by_cases hn : n = 0
    · subst hn; exact False.elim (hM.false
        (nonempty_of_varFinset_eq_empty l (Finset.eq_empty_of_isEmpty _)).some)
    · exact IsEmpty.elim hM (v ⟨0, Nat.pos_of_ne_zero hn⟩)

/-- Samsonadze–Zangurashvili condition `(*)` on an oriented TRS `R`. -/
def SatisfiesCondStar (R : Set (L.Term ℕ × L.Term ℕ)) : Prop :=
  ∀ lr ∈ R, (∀ x : ℕ, varCount x lr.2 ≤ varCount x lr.1) ∧ termSize lr.2 < termSize lr.1
/-- Definitional expansion of `SatisfiesCondStar`. -/
theorem satisfiesCondStar_def (R : Set (L.Term ℕ × L.Term ℕ)) :
    SatisfiesCondStar R = (∀ lr ∈ R, (∀ x : ℕ, varCount x lr.2 ≤ varCount x lr.1) ∧
      termSize lr.2 < termSize lr.1) := rfl
/-- Characterization of `SatisfiesCondStar`. -/
@[simp, grind =] theorem satisfiesCondStar_iff {R : Set (L.Term ℕ × L.Term ℕ)} :
    SatisfiesCondStar R ↔ ∀ lr ∈ R, (∀ x : ℕ, varCount x lr.2 ≤ varCount x lr.1) ∧
      termSize lr.2 < termSize lr.1 := Iff.rfl

/-- Samsonadze–Zangurashvili condition `(**)` on a variety `K`. -/
def SatisfiesCondDoubleStar (K : Set (Bundled.{max u w} L.Structure)) : Prop :=
  Nonempty L.Constants → ∀ A ∈ K, Nontrivial A → Function.Injective (fun c : L.Constants ↦ (c : A))
/-- Definitional expansion of `SatisfiesCondDoubleStar`. -/
theorem satisfiesCondDoubleStar_def (K : Set (Bundled.{max u w} L.Structure)) :
    SatisfiesCondDoubleStar K = (Nonempty L.Constants → ∀ A ∈ K, Nontrivial A →
      Function.Injective (fun c : L.Constants ↦ (c : A))) := rfl
/-- Characterization of `SatisfiesCondDoubleStar`. -/
@[simp, grind =] theorem satisfiesCondDoubleStar_iff {K : Set (Bundled.{max u w} L.Structure)} :
    SatisfiesCondDoubleStar K ↔ (Nonempty L.Constants → ∀ A ∈ K, Nontrivial A →
      Function.Injective (fun c : L.Constants ↦ (c : A))) := Iff.rfl

/-- Samsonadze–Zangurashvili condition `(***)` on an oriented TRS `R`. -/
def SatisfiesCondTripleStar (R : Set (L.Term ℕ × L.Term ℕ)) : Prop :=
  ∀ lr ∈ R, ∀ l' : L.Term ℕ, IsSubterm l' lr.1 →
    (∀ x : ℕ, l' ≠ .var x) → (∀ c : L.Constants, l' ≠ c.term) → l'.varFinset = lr.1.varFinset
/-- Definitional expansion of `SatisfiesCondTripleStar`. -/
theorem satisfiesCondTripleStar_def (R : Set (L.Term ℕ × L.Term ℕ)) :
    SatisfiesCondTripleStar R = (∀ lr ∈ R, ∀ l' : L.Term ℕ, IsSubterm l' lr.1 →
      (∀ x : ℕ, l' ≠ .var x) → (∀ c : L.Constants, l' ≠ c.term) →
        l'.varFinset = lr.1.varFinset) := rfl
/-- Characterization of `SatisfiesCondTripleStar`. -/
@[simp, grind =] theorem satisfiesCondTripleStar_iff {R : Set (L.Term ℕ × L.Term ℕ)} :
    SatisfiesCondTripleStar R ↔ (∀ lr ∈ R, ∀ l' : L.Term ℕ, IsSubterm l' lr.1 →
      (∀ x : ℕ, l' ≠ .var x) → (∀ c : L.Constants, l' ≠ c.term) →
        l'.varFinset = lr.1.varFinset) := Iff.rfl

/-- Single-step term rewriting relation `TrsStep R` over an arbitrary variable type `α`. -/
inductive TrsStep (R : Set (L.Term ℕ × L.Term ℕ)) {α : Type*} : L.Term α → L.Term α → Prop
  /-- Root application of `(l, r) ∈ R` under substitution `σ`. -/
  | root {l r : L.Term ℕ} (hlr : (l, r) ∈ R) (σ : ℕ → L.Term α) : TrsStep R (l.subst σ) (r.subst σ)
  /-- Context compatibility in the `k`-th argument of `Term.func f`. -/
  | cong {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (k : Fin n) {s' : L.Term α} :
      TrsStep R (ts k) s' → TrsStep R (.func f ts) (.func f (Function.update ts k s'))

/-- Subterm-position characterization of `TrsStep R`. -/
theorem trsStep_iff_exists_termPos {R : Set (L.Term ℕ × L.Term ℕ)} {α : Type*}
    {t t' : L.Term α} :
    TrsStep R t t' ↔ ∃ (p : TermPos t) (lr : L.Term ℕ × L.Term ℕ) (σ : ℕ → L.Term α),
      lr ∈ R ∧ subtermAt t p = lr.1.subst σ ∧ t' = replaceAt t p (lr.2.subst σ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | @root l r hlr σ => exact ⟨.root, (l, r), σ, hlr, rfl, rfl⟩
    | cong _ _ k _ ih =>
      obtain ⟨p, lr, σ, hlr, hsub, rfl⟩ := ih; exact ⟨.arg k p, lr, σ, hlr, hsub, rfl⟩
  · rintro ⟨p, ⟨l, r⟩, σ, hlr, hsub, rfl⟩; induction p with
    | @root s => change s = l.subst σ at hsub; subst hsub; exact .root hlr σ
    | @arg _ f ts k _ ih => exact .cong f ts k (ih hsub)

/-- `TrsStep R` is preserved under variable relabelling. -/
theorem TrsStep.relabel {R : Set (L.Term ℕ × L.Term ℕ)} {α β : Type*} (g : α → β)
    {t₁ t₂ : L.Term α} (h : TrsStep R t₁ t₂) : TrsStep R (t₁.relabel g) (t₂.relabel g) := by
  induction h with
  | root hlr σ =>
    rw [Term.relabel_subst, Term.relabel_subst]; exact .root hlr fun n ↦ (σ n).relabel g
  | @cong _ f ts k s' _ ih =>
    simp only [Term.relabel]
    have hupd : (fun i ↦ (Function.update ts k s' i).relabel g) =
        Function.update (fun i ↦ (ts i).relabel g) k (s'.relabel g) := by
      ext i; by_cases hik : i = k <;> simp [hik]
    rw [hupd]; exact .cong f (fun i ↦ (ts i).relabel g) k ih

private theorem func_congr_of_refl_trans {α : Type*} {Q : L.Term α → L.Term α → Prop}
    (hrefl : ∀ t, Q t t) (htrans : ∀ {a b c}, Q a b → Q b c → Q a c)
    (hupd : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (k : Fin n) {s₁ s₂ : L.Term α},
      Q s₁ s₂ → Q (.func f (Function.update ts k s₁)) (.func f (Function.update ts k s₂)))
    {n : ℕ} (f : L.Functions n) {xs ys : Fin n → L.Term α} (h : ∀ k, Q (xs k) (ys k)) :
    Q (.func f xs) (.func f ys) := by
  have hprefix : ∀ m : ℕ, m ≤ n →
      Q (.func f xs) (.func f fun j : Fin n ↦ if j.1 < m then ys j else xs j) := by
    intro m hm; induction m with
    | zero => exact hrefl _
    | succ m ih =>
      let pfx : Fin n → L.Term α := fun j ↦ if j.1 < m then ys j else xs j
      let k : Fin n := ⟨m, hm⟩
      have h1 : Function.update pfx k (xs k) = pfx := by
        ext j; by_cases hjk : j = k <;> [ (subst hjk; simp [pfx, k]); simp [hjk] ]
      have h2 : Function.update pfx k (ys k) =
          fun j : Fin n ↦ if j.1 < m + 1 then ys j else xs j := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp [k]
        · have hjne : j.1 ≠ m := fun hv ↦ hjk (Fin.ext hv)
          simp only [pfx, Function.update_of_ne hjk]
          by_cases hjm : j.1 < m <;>
            [ simp [hjm, Nat.lt_succ_of_lt hjm]; simp [hjm, show ¬ j.1 < m + 1 by omega] ]
      have hstep := hupd f pfx k (h k); rw [h1, h2] at hstep
      exact htrans (ih (Nat.le_of_succ_le hm)) hstep
  simpa only [Fin.is_lt, ite_true] using hprefix n le_rfl

/-- Coordinatewise `ReflTransGen` compatibility for `Term.func`. -/
theorem reflTransGen_func_congr {α : Type*} {Rel : L.Term α → L.Term α → Prop}
    (hcong : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (k : Fin n) {s' : L.Term α},
      Rel (ts k) s' → Rel (.func f ts) (.func f (Function.update ts k s')))
    {n : ℕ} (f : L.Functions n) {xs ys : Fin n → L.Term α}
    (h : ∀ k, Relation.ReflTransGen Rel (xs k) (ys k)) :
    Relation.ReflTransGen Rel (.func f xs) (.func f ys) :=
  func_congr_of_refl_trans (fun _ ↦ .refl) (fun h₁ h₂ ↦ h₁.trans h₂)
    (fun {_} fn ts k {_ _} hs ↦ by
      induction hs with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        exact ih.trans (.single
          (by simpa using hcong fn (Function.update ts k b) k (s' := c) (by simpa using hbc))))
    f h

/-- Coordinatewise `EqvGen` compatibility for `Term.func`. -/
theorem eqvGen_func_congr {α : Type*} {Rel : L.Term α → L.Term α → Prop}
    (hcong : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (k : Fin n) {s' : L.Term α},
      Rel (ts k) s' → Rel (.func f ts) (.func f (Function.update ts k s')))
    {n : ℕ} (f : L.Functions n) {xs ys : Fin n → L.Term α}
    (h : ∀ k, Relation.EqvGen Rel (xs k) (ys k)) :
    Relation.EqvGen Rel (.func f xs) (.func f ys) :=
  func_congr_of_refl_trans (fun _ ↦ .refl _) (fun h₁ h₂ ↦ .trans _ _ _ h₁ h₂)
    (fun {_} fn ts k {_ _} hs ↦ by
      induction hs with
      | rel a b hab =>
        simpa using Relation.EqvGen.rel _ _
          (hcong fn (Function.update ts k a) k (s' := b) (by simpa using hab))
      | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂)
    f h

/-- The equational variety `trsVariety R` in universe `max u w` cut out by an oriented TRS `R`. -/
def trsVariety (R : Set (L.Term ℕ × L.Term ℕ)) : Set (Bundled.{max u w} L.Structure) :=
  {A : Bundled.{max u w} L.Structure | ∀ lr ∈ R, L.SatisfiesEquation A lr.1 lr.2}
/-- Definitional expansion of `trsVariety`. -/
theorem trsVariety_def (R : Set (L.Term ℕ × L.Term ℕ)) :
    trsVariety.{u, w} R =
      {A : Bundled.{max u w} L.Structure | ∀ lr ∈ R, L.SatisfiesEquation A lr.1 lr.2} := rfl
/-- Membership characterization for `trsVariety R`. -/
@[simp, grind =] theorem mem_trsVariety_iff {R : Set (L.Term ℕ × L.Term ℕ)}
    {A : Bundled.{max u w} L.Structure} :
    A ∈ trsVariety.{u, w} R ↔ ∀ lr ∈ R, L.SatisfiesEquation A lr.1 lr.2 := Iff.rfl

private noncomputable def ruleToFinEquation (lr : L.Term ℕ × L.Term ℕ) : L.FinEquation :=
  ⟨(lr.1.varFinset ∪ lr.2.varFinset).card,
    lr.1.restrictVar fun x ↦
      (lr.1.varFinset ∪ lr.2.varFinset).equivFin ⟨x.1, Finset.mem_union_left _ x.2⟩,
    lr.2.restrictVar fun x ↦
      (lr.1.varFinset ∪ lr.2.varFinset).equivFin ⟨x.1, Finset.mem_union_right _ x.2⟩⟩

private theorem satisfiesEquation_ruleToFinEquation_iff {M : Type*} [L.Structure M]
    (lr : L.Term ℕ × L.Term ℕ) :
    L.SatisfiesEquation M (ruleToFinEquation lr).2.1 (ruleToFinEquation lr).2.2 ↔
      L.SatisfiesEquation M lr.1 lr.2 := by
  let F : Finset ℕ := lr.1.varFinset ∪ lr.2.varFinset
  let β : F ≃ Fin F.card := F.equivFin
  refine ⟨fun h v ↦ ?_, fun h u ↦ ?_⟩
  · let u : Fin F.card → M := fun i ↦ v (β.symm i).1
    have h1 : (ruleToFinEquation lr).2.1.realize u = lr.1.realize v :=
      Term.realize_restrictVar v fun _ ↦ by dsimp only [u, β, F]; simp
    have h2 : (ruleToFinEquation lr).2.2.realize u = lr.2.realize v :=
      Term.realize_restrictVar v fun _ ↦ by dsimp only [u, β, F]; simp
    rw [← h1, ← h2]; exact h u
  · by_cases hM : Nonempty M
    · obtain ⟨m₀⟩ := hM
      let v : ℕ → M := fun x ↦ if hx : x ∈ F then u (β ⟨x, hx⟩) else m₀
      have h1 : (ruleToFinEquation lr).2.1.realize u = lr.1.realize v :=
        Term.realize_restrictVar v fun a ↦ by
          dsimp only [v]; split_ifs with hx
          exacts [rfl, absurd (Finset.mem_union_left _ a.2) hx]
      have h2 : (ruleToFinEquation lr).2.2.realize u = lr.2.realize v :=
        Term.realize_restrictVar v fun a ↦ by
          dsimp only [v]; split_ifs with hx
          exacts [rfl, absurd (Finset.mem_union_right _ a.2) hx]
      rw [h1, h2]; exact h v
    · rw [not_nonempty_iff] at hM
      by_cases hcard : F.card = 0
      · have hl : lr.1.varFinset = ∅ :=
          Finset.subset_empty.mp ((Finset.card_eq_zero.mp hcard) ▸ Finset.subset_union_left)
        exact False.elim (hM.false (nonempty_of_varFinset_eq_empty lr.1 hl).some)
      · exact IsEmpty.elim hM (u ⟨0, Nat.pos_of_ne_zero hcard⟩)

/-- Every `trsVariety R` is an equational variety (`L.IsEquationalVariety`). -/
theorem isEquationalVariety_trsVariety (R : Set (L.Term ℕ × L.Term ℕ)) :
    L.IsEquationalVariety (trsVariety.{u, w} R) := by
  refine ⟨ruleToFinEquation '' R, ?_⟩; ext A
  simp only [mem_trsVariety_iff, L.mem_modelsFinEquations_iff, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, satisfiesEquation_ruleToFinEquation_iff]
/-- `IsVariety` instance for `trsVariety R`. -/
instance instIsVarietyTrsVariety (R : Set (L.Term ℕ × L.Term ℕ)) :
    IsVariety (trsVariety.{u, w} R) := ⟨isEquationalVariety_trsVariety R⟩

/-- Congruence on `L.Term α` given by `Relation.EqvGen (TrsStep R)`. -/
def trsStepCongruence (R : Set (L.Term ℕ × L.Term ℕ)) (α : Type*) : L.Congruence (L.Term α) where
  toSetoid := ⟨Relation.EqvGen (TrsStep R), Relation.EqvGen.is_equivalence _⟩
  fun_equiv' {_} f {_ _} h := eqvGen_func_congr TrsStep.cong f h
/-- Relation characterization of `trsStepCongruence R α`. -/
@[simp, grind =] theorem trsStepCongruence_rel {R : Set (L.Term ℕ × L.Term ℕ)} {α : Type*}
    {t₁ t₂ : L.Term α} :
    trsStepCongruence R α t₁ t₂ ↔ Relation.EqvGen (TrsStep R) t₁ t₂ := Iff.rfl

private theorem quotient_trsStepCongruence_satisfies (R : Set (L.Term ℕ × L.Term ℕ)) (α : Type*)
    {lr : L.Term ℕ × L.Term ℕ} (hlr : lr ∈ R) :
    L.SatisfiesEquation (trsStepCongruence R α).Quotient lr.1 lr.2 := by
  intro u
  choose σ hσ using fun n ↦ (trsStepCongruence R α).quotMk_surjective (u n)
  have hu : (trsStepCongruence R α).quotMk ∘ σ = u := funext hσ
  rw [← hu, (trsStepCongruence R α).realize_term_quotMk,
    (trsStepCongruence R α).realize_term_quotMk, Term.realize_term_eq_subst,
    Term.realize_term_eq_subst, (trsStepCongruence R α).quotMk_eq_iff]
  exact .rel _ _ (.root hlr σ)

private theorem restrictVar_relabel_eq {α β : Type*} [DecidableEq α] (u : L.Term α)
    (f : u.varFinset → β) (g : β → α) (hfg : ∀ x, g (f x) = x.1) :
    (u.restrictVar f).relabel g = u := by
  induction u with
  | var x =>
    simp only [Term.restrictVar, Term.relabel]
    exact congrArg Term.var (hfg ⟨x, by simp [Term.varFinset]⟩)
  | func _ _ ih =>
    simp only [Term.restrictVar, Term.relabel]; congr 1; ext k
    exact ih k _ fun x ↦ hfg ⟨x.1, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, x.2⟩⟩

/-- **Birkhoff completeness for `TrsStep`**: conversion `Relation.EqvGen (TrsStep R)` over any
variable type `α` coincides with `L.equationalCongruence (trsVariety R) α`. -/
theorem eqvGen_trsStep_iff_equationalCongruence (R : Set (L.Term ℕ × L.Term ℕ))
    {α : Type*} {t₁ t₂ : L.Term α} :
    Relation.EqvGen (TrsStep R (α := α)) t₁ t₂ ↔
      L.equationalCongruence (trsVariety.{u, w} R) α t₁ t₂ := by
  refine ⟨fun h A hA ↦ ?_, fun heq ↦ ?_⟩
  · induction h with
    | rel _ _ hstep =>
      induction hstep with
      | root hlr σ => exact (hA _ hlr).subst σ
      | cong _ ts k _ ih =>
        intro v; simp only [Term.realize_func]; congr 1; ext j
        by_cases hjk : j = k <;> [ (subst hjk; simpa using ih v); simp [hjk] ]
    | refl x => exact SatisfiesEquation.refl A x
    | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · classical
    let F : Finset α := t₁.varFinset ∪ t₂.varFinset
    let β : F ≃ Fin F.card := F.equivFin
    let V : Type w := ULift.{w} (Fin F.card)
    let s₁ : L.Term V :=
      (t₁.restrictVar fun x ↦ β ⟨x.1, Finset.mem_union_left _ x.2⟩).relabel ULift.up
    let s₂ : L.Term V :=
      (t₂.restrictVar fun x ↦ β ⟨x.1, Finset.mem_union_right _ x.2⟩).relabel ULift.up
    let cV := trsStepCongruence R V
    have hsatQ : L.SatisfiesEquation cV.Quotient t₁ t₂ :=
      heq (Bundled.of (c := L.Structure) cV.Quotient)
        fun _ hlr ↦ quotient_trsStepCongruence_satisfies R V hlr
    let v : α → cV.Quotient := fun x ↦
      if hx : x ∈ F then cV.quotMk (.var (ULift.up (β ⟨x, hx⟩))) else cV.quotMk s₁
    have hv₁ : s₁.realize (cV.quotMk ∘ Term.var) = t₁.realize v := by
      simp only [s₁, Term.realize_relabel]; refine Term.realize_restrictVar v fun a ↦ ?_
      dsimp only [v, Function.comp_apply]; split_ifs with hx
      exacts [rfl, absurd (Finset.mem_union_left _ a.2) hx]
    have hv₂ : s₂.realize (cV.quotMk ∘ Term.var) = t₂.realize v := by
      simp only [s₂, Term.realize_relabel]; refine Term.realize_restrictVar v fun a ↦ ?_
      dsimp only [v, Function.comp_apply]; split_ifs with hx
      exacts [rfl, absurd (Finset.mem_union_right _ a.2) hx]
    have heval := hsatQ v
    rw [← hv₁, ← hv₂, cV.realize_term_quotMk, cV.realize_term_quotMk, Term.realize_var_id,
      Term.realize_var_id] at heval
    let back : V → α := fun i ↦ (β.symm i.down).1
    have hrel_eqv : ∀ {u₁ u₂ : L.Term V}, Relation.EqvGen (TrsStep R) u₁ u₂ →
        Relation.EqvGen (TrsStep R) (u₁.relabel back) (u₂.relabel back) := fun hu ↦ by
      induction hu with
      | rel _ _ hst => exact .rel _ _ (hst.relabel back) | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hb₁ : s₁.relabel back = t₁ := by
      rw [Term.relabel_relabel]; exact restrictVar_relabel_eq t₁ _ _ fun x ↦ by simp [back]
    have hb₂ : s₂.relabel back = t₂ := by
      rw [Term.relabel_relabel]; exact restrictVar_relabel_eq t₂ _ _ fun x ↦ by simp [back]
    simpa only [hb₁, hb₂] using hrel_eqv (cV.quotMk_eq_iff.mp heval)

private def substExtra {α β : Type*} (σ : α → L.Term β) : L.Term α → ℕ
  | .var x => termSize (σ x) - 1 | .func _ ts => ∑ i, substExtra σ (ts i)

private theorem termSize_subst_eq_add_substExtra {α β : Type*} (σ : α → L.Term β)
    (t : L.Term α) : termSize (t.subst σ) = termSize t + substExtra σ t := by
  induction t with
  | var x => have := termSize_pos (σ x); simp only [Term.subst, termSize_var, substExtra]; omega
  | func _ _ ih =>
    simp only [Term.subst, termSize_func, substExtra, ih, Finset.sum_add_distrib]; omega

private theorem substExtra_eq_sum {α β : Type*} [DecidableEq α] (σ : α → L.Term β)
    (t : L.Term α) (S : Finset α) (hS : t.varFinset ⊆ S) :
    substExtra σ t = ∑ x ∈ S, varCount x t * (termSize (σ x) - 1) := by
  induction t with
  | var y =>
    have hy : y ∈ S := hS (by simp [Term.varFinset])
    have hsum : (∑ x ∈ S, (if y = x then 1 else 0) * (termSize (σ x) - 1)) =
        ∑ x ∈ S, if y = x then termSize (σ x) - 1 else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp only [substExtra, varCount_var, hsum, Finset.sum_ite_eq, hy, ↓reduceIte]
  | func _ ts ih =>
    simp only [substExtra, varCount_func, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ ih i
      ((Finset.subset_biUnion_of_mem (fun j ↦ (ts j).varFinset) (Finset.mem_univ i)).trans hS)

/-- Every term satisfies `termSize t ≤ termSize (t.subst σ)`. -/
theorem termSize_le_termSize_subst {α β : Type*} (σ : α → L.Term β) (t : L.Term α) :
    termSize t ≤ termSize (t.subst σ) := by rw [termSize_subst_eq_add_substExtra]; omega

section CondStarProps

variable {R : Set (L.Term ℕ × L.Term ℕ)}

/-- Under `SatisfiesCondStar R`, every `(l, r) ∈ R` has `2 ≤ termSize l`. -/
theorem two_le_termSize_lhs_of_satisfiesCondStar (hstar : SatisfiesCondStar R)
    {lr : L.Term ℕ × L.Term ℕ} (hlr : lr ∈ R) : 2 ≤ termSize lr.1 := by
  have := (hstar lr hlr).2; have := termSize_pos lr.2; omega
/-- Under `SatisfiesCondStar R`, every `(l, r) ∈ R` satisfies `r.varFinset ⊆ l.varFinset`. -/
theorem varFinset_subset_of_satisfiesCondStar (hstar : SatisfiesCondStar R)
    {lr : L.Term ℕ × L.Term ℕ} (hlr : lr ∈ R) : lr.2.varFinset ⊆ lr.1.varFinset := fun x hx ↦
  pos_varCount_iff.mp (lt_of_lt_of_le (pos_varCount_iff.mpr hx) ((hstar lr hlr).1 x))

/-- Under `SatisfiesCondStar R`, substituting into `(l, r) ∈ R` strictly decreases `termSize`. -/
theorem termSize_subst_lt_of_satisfiesCondStar (hstar : SatisfiesCondStar R)
    {lr : L.Term ℕ × L.Term ℕ} (hlr : lr ∈ R) {α : Type*} (σ : ℕ → L.Term α) :
    termSize (lr.2.subst σ) < termSize (lr.1.subst σ) := by
  let S : Finset ℕ := lr.1.varFinset ∪ lr.2.varFinset
  have hextra : substExtra σ lr.2 ≤ substExtra σ lr.1 := by
    rw [substExtra_eq_sum σ lr.2 S Finset.subset_union_right,
      substExtra_eq_sum σ lr.1 S Finset.subset_union_left]
    exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ ((hstar lr hlr).1 x)
  have := (hstar lr hlr).2
  rw [termSize_subst_eq_add_substExtra, termSize_subst_eq_add_substExtra]; omega

/-- Under `SatisfiesCondStar R`, every `TrsStep R` step strictly decreases `termSize`. -/
theorem termSize_lt_of_trsStep (hstar : SatisfiesCondStar R) {α : Type*} {t₁ t₂ : L.Term α}
    (h : TrsStep R t₁ t₂) : termSize t₂ < termSize t₁ := by
  induction h with
  | root hlr σ => exact termSize_subst_lt_of_satisfiesCondStar hstar hlr σ
  | @cong _ _ ts k s' _ ih =>
    simp only [termSize_func]
    have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ termSize (ts i)) (Finset.mem_univ k)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun i ↦ termSize (Function.update ts k s' i)) (Finset.mem_univ k)
    have her : (Finset.univ.erase k).sum (fun i ↦ termSize (Function.update ts k s' i)) =
        (Finset.univ.erase k).sum (fun i ↦ termSize (ts i)) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    simp only [Function.update_self, her] at h2; omega

/-- Under `SatisfiesCondStar R`, `TrsStep R` is terminating over every variable type `α`. -/
theorem isTerminating_trsStep (hstar : SatisfiesCondStar R) {α : Type*} :
    Relation.IsTerminating (TrsStep R (α := α)) :=
  Subrelation.wf (fun {_ _} h ↦ termSize_lt_of_trsStep hstar h)
    (InvImage.wf termSize wellFounded_lt)

private theorem varFinset_subst_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun a ↦ (σ a).varFinset := by
  induction t with
  | var _ => simp [Term.subst, Term.varFinset]
  | func _ _ ih => simp only [Term.subst, Term.varFinset, ih, Finset.biUnion_biUnion]

/-- Under `SatisfiesCondStar R`, every `TrsStep R` step shrinks or preserves `varFinset`. -/
theorem varFinset_subset_of_trsStep (hstar : SatisfiesCondStar R) {α : Type*} [DecidableEq α]
    {t₁ t₂ : L.Term α} (h : TrsStep R t₁ t₂) : t₂.varFinset ⊆ t₁.varFinset := by
  induction h with
  | @root l r hlr σ =>
    rw [varFinset_subst_eq, varFinset_subst_eq]
    exact Finset.biUnion_subset.mpr fun a ha ↦
      Finset.subset_biUnion_of_mem (fun b ↦ (σ b).varFinset)
        (varFinset_subset_of_satisfiesCondStar hstar hlr ha)
  | @cong _ _ ts k s' _ ih =>
    intro x hx
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self] at hj; exact ⟨j, ih hj⟩
    · simp only [Function.update_of_ne hjk] at hj; exact ⟨j, hj⟩

/-- Variable relabeling along an injective map is injective on first-order terms. -/
theorem relabel_injective {α β : Type*} {g : α → β} (hg : Function.Injective g) :
    Function.Injective (Term.relabel (L := L) g) := by
  intro s t h; induction s generalizing t with
  | var _ => cases t with
    | var _ => exact congrArg Term.var (hg (Term.var.inj h)) | func _ _ => cases h
  | func f ts ih => cases t with
    | var _ => cases h
    | func _ ts' =>
      simp only [Term.relabel, Term.func.injEq] at h; rcases h with ⟨rfl, rfl, hts⟩
      have hts' : (fun i ↦ (ts i).relabel g) = fun i ↦ (ts' i).relabel g := eq_of_heq hts
      exact congrArg (Term.func f) (funext fun i ↦ ih i (congrFun hts' i))

/-- Any term whose variables lie in `Set.range g` lifts along `Term.relabel g`. -/
theorem exists_relabel_of_varFinset_subset {α β : Type*} [DecidableEq β]
    {g : α → β} {t : L.Term β} (ht : ∀ x ∈ t.varFinset, x ∈ Set.range g) :
    ∃ s : L.Term α, s.relabel g = t := by
  induction t with
  | var x => obtain ⟨a, rfl⟩ := ht x (by simp [Term.varFinset]); exact ⟨.var a, rfl⟩
  | func f _ ih =>
    choose ss hss using fun i ↦
      ih i fun x hx ↦ ht x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    exact ⟨.func f ss, by simp [Term.relabel, hss]⟩

private theorem subst_congr_varFinset {α β : Type*} [DecidableEq α] {v₁ v₂ : α → L.Term β}
    (w : L.Term α) (hw : ∀ z ∈ w.varFinset, v₁ z = v₂ z) : w.subst v₁ = w.subst v₂ := by
  induction w with
  | var z => exact hw z (by simp [Term.varFinset])
  | func _ _ ih =>
    simp only [Term.subst]; congr 1; ext j
    exact ih j fun z hz ↦ hw z (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hz⟩)

/-- Under `SatisfiesCondStar R`, `TrsStep R` reflects and preserves steps along injective
variable relabelings. -/
theorem trsStep_relabel_iff_of_injective (hstar : SatisfiesCondStar R) {α β : Type*}
    {g : α → β} (hg : Function.Injective g) {s : L.Term α} {t' : L.Term β} :
    TrsStep R (s.relabel g) t' ↔ ∃ s' : L.Term α, t' = s'.relabel g ∧ TrsStep R s s' := by
  refine ⟨fun h ↦ ?_, fun ⟨s', ht', hs'⟩ ↦ ht' ▸ hs'.relabel g⟩
  classical
  have hvr : ∀ u : L.Term α, (u.relabel g).varFinset = u.varFinset.image g := fun u ↦ by
    induction u with
    | var _ => simp [Term.relabel, Term.varFinset]
    | func _ _ ihu => simp [Term.relabel, Term.varFinset, ihu, Finset.biUnion_image]
  induction s generalizing t' with
  | var x =>
    exfalso; obtain ⟨p, lr, σ, hlr, hsub, _⟩ := trsStep_iff_exists_termPos.mp h
    cases p; change Term.var (g x) = lr.1.subst σ at hsub
    have h1 : termSize (lr.1.subst σ) = 1 := by rw [← hsub]; rfl
    have h2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
      (termSize_le_termSize_subst σ lr.1)
    omega
  | func f ts ih =>
    let s₀ : L.Term α := .func f ts
    generalize heq : s₀.relabel g = sg at h
    cases h with
    | @root l r hlr σ =>
      have hin : ∀ n ∈ l.varFinset, ∃ u : L.Term α, u.relabel g = σ n := fun n hn ↦
        exists_relabel_of_varFinset_subset fun y hy ↦ by
          have hm : y ∈ (l.subst σ).varFinset := by
            rw [varFinset_subst_eq]; exact Finset.mem_biUnion.mpr ⟨n, hn, hy⟩
          rw [← heq, hvr] at hm
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm; exact ⟨a, rfl⟩
      let σ₀ : ℕ → L.Term α := fun n ↦ if hn : n ∈ l.varFinset then (hin n hn).choose else s₀
      have hσ_eq : ∀ u : L.Term ℕ, u.varFinset ⊆ l.varFinset →
          (u.subst σ₀).relabel g = u.subst σ := fun u hu ↦ by
        rw [Term.relabel_subst]; refine subst_congr_varFinset u fun z hz ↦ ?_
        dsimp only [σ₀]; split_ifs with hzl
        exacts [(hin z hzl).choose_spec, absurd (hu hz) hzl]
      have hl_eq : s₀ = l.subst σ₀ :=
        relabel_injective hg ((hσ_eq l Finset.Subset.rfl).trans heq.symm).symm
      refine ⟨r.subst σ₀, (hσ_eq r (varFinset_subset_of_satisfiesCondStar hstar hlr)).symm, ?_⟩
      change TrsStep R s₀ (r.subst σ₀); rw [hl_eq]; exact .root hlr σ₀
    | @cong _ _ ts' k u' hstep =>
      simp only [s₀, Term.relabel, Term.func.injEq] at heq
      rcases heq with ⟨rfl, rfl, hts⟩
      have hts' : (fun i ↦ (ts i).relabel g) = ts' := eq_of_heq hts; subst hts'
      obtain ⟨u₀, rfl, hu₀⟩ := ih k hstep
      refine ⟨.func f (Function.update ts k u₀), ?_, .cong f ts k hu₀⟩
      simp only [Term.relabel]; congr 1; ext j; by_cases hjk : j = k <;> simp [hjk]

private theorem reflTransGen_trsStep_relabel {α β : Type*} (g : α → β) {s s' : L.Term α}
    (h : Relation.ReflTransGen (TrsStep R) s s') :
    Relation.ReflTransGen (TrsStep R) (s.relabel g) (s'.relabel g) := by
  induction h with | refl => exact .refl | tail _ hst ih => exact ih.tail (hst.relabel g)

private theorem reflTransGen_trsStep_relabel_iff_of_injective (hstar : SatisfiesCondStar R)
    {α β : Type*} {g : α → β} (hg : Function.Injective g) {s : L.Term α} {t' : L.Term β} :
    Relation.ReflTransGen (TrsStep R) (s.relabel g) t' ↔
      ∃ s' : L.Term α, t' = s'.relabel g ∧ Relation.ReflTransGen (TrsStep R) s s' := by
  refine ⟨fun h ↦ ?_, fun ⟨s', ht', hs'⟩ ↦ ht' ▸ reflTransGen_trsStep_relabel g hs'⟩
  generalize heq : s.relabel g = sg at h
  induction h generalizing s with
  | refl => exact ⟨s, heq.symm, .refl⟩
  | tail _ hbc ih =>
    obtain ⟨s₁, rfl, hs₁⟩ := ih (s := s) heq
    obtain ⟨s₂, rfl, hs₂⟩ := (trsStep_relabel_iff_of_injective hstar hg).mp hbc
    exact ⟨s₂, rfl, hs₁.tail hs₂⟩

/-- Under `SatisfiesCondStar R`, confluence of `TrsStep R` over `ℕ` transfers to every variable
type `α`. -/
theorem isConfluent_trsStep_of_nat (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R) (α : Type*) : Relation.IsConfluent (TrsStep R (α := α)) := by
  classical
  intro a b c hab hac
  let F : Finset α := a.varFinset
  obtain ⟨a₀, ha₀⟩ := exists_relabel_of_varFinset_subset (g := (Subtype.val : F → α))
    fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  rw [← ha₀] at hab hac
  obtain ⟨b₀, rfl, hab₀⟩ :=
    (reflTransGen_trsStep_relabel_iff_of_injective hstar Subtype.val_injective).mp hab
  obtain ⟨c₀, rfl, hac₀⟩ :=
    (reflTransGen_trsStep_relabel_iff_of_injective hstar Subtype.val_injective).mp hac
  let e : F → ℕ := Fin.val ∘ F.equivFin
  have he : Function.Injective e := Fin.val_injective.comp F.equivFin.injective
  obtain ⟨dn, hbdn, hcdn⟩ := hconf (a₀.relabel e) (b₀.relabel e) (c₀.relabel e)
    ((reflTransGen_trsStep_relabel_iff_of_injective hstar he).mpr ⟨b₀, rfl, hab₀⟩)
    ((reflTransGen_trsStep_relabel_iff_of_injective hstar he).mpr ⟨c₀, rfl, hac₀⟩)
  obtain ⟨d₁, hd₁, hbd₁⟩ := (reflTransGen_trsStep_relabel_iff_of_injective hstar he).mp hbdn
  obtain ⟨d₂, hd₂, hcd₂⟩ := (reflTransGen_trsStep_relabel_iff_of_injective hstar he).mp hcdn
  obtain rfl : d₁ = d₂ := relabel_injective he (hd₁.symm.trans hd₂)
  exact ⟨d₁.relabel Subtype.val, reflTransGen_trsStep_relabel Subtype.val hbd₁,
    reflTransGen_trsStep_relabel Subtype.val hcd₂⟩

end CondStarProps

end TermRewriting

end Papers.arxiv_2308_04747
