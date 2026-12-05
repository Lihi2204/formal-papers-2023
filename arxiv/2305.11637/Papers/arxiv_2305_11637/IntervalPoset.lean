module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Sarti, Jamie Vicary, "Posetal
   Diagrams for Logically-Structured Semistrict Higher Categories", arXiv:2305.11637,
   https://arxiv.org/abs/2305.11637, DOI: https://doi.org/10.4204/EPTCS.397.15. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.FiniteBirkhoffDuality
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Order.Category.FinPartOrd

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Interval Posets and the Interval Endofunctor

This module formalizes Section 2.1 (first half) of Chiara Sarti and Jamie Vicary, *"Posetal
Diagrams for Logically-Structured Semistrict Higher Categories"* (`arXiv:2305.11637v4`):
the interval poset `[P]` ordered by the precision relation `⊇`, degenerate vs. non-degenerate
intervals, the endofunctor `intervalFunctor : FinPartOrd.{w} ⥤ FinPartOrd.{w}`, preservation of
finite products, and the concrete finite examples.

## Main declarations

- `Papers.arxiv_2305_11637.Interval`: intervals `[a, a']` (`a ≤ a'`) ordered by precision
  `[a, a'] ≤ [b, b'] ↔ a ≤ b ∧ b' ≤ a'` (`[a, a'] ⊇ [b, b']`).
- `Papers.arxiv_2305_11637.Interval.IsDegenerate`,
  `Papers.arxiv_2305_11637.Interval.IsNonDegenerate`: degenerate (`a = a'`) and non-degenerate
  (`a < a'`) intervals.
- `Papers.arxiv_2305_11637.intervalPoset`,
  `Papers.arxiv_2305_11637.Interval.map`,
  `Papers.arxiv_2305_11637.intervalFunctor`: the interval poset `[P]` in `FinPartOrd.{w}` and
  the endofunctor `[-]` on `FinPartOrd.{w}`.
- `Papers.arxiv_2305_11637.Interval.prodOrderIso`,
  `Papers.arxiv_2305_11637.intervalFunctor_preservesBinaryProducts`,
  `Papers.arxiv_2305_11637.intervalFunctor_preservesFiniteProducts`: preservation of finite
  products by `intervalFunctor`.
- `Papers.arxiv_2305_11637.ExDiagEl`, `Papers.arxiv_2305_11637.ExDiagEl.card_interval_exDiagEl`:
  the 5-element poset `{a < (b | c) < d < e}` and its 14-element interval poset.
- `Papers.arxiv_2305_11637.DiscreteTwo`,
  `Papers.arxiv_2305_11637.DiscreteTwo.interval_discreteTwo_iso`:
  the disconnected two-element poset `1 + 1` satisfying `[1 + 1] ≅ 1 + 1`.

## Source correspondence

- `posetal.tex` (`arXiv:2305.11637v4`, Section 2.1):
  - `defn:interval` (`posetal.tex:370-378`): `Interval`
  - Unlabelled `nprop` (`posetal.tex:380-392`): `Interval.instPartialOrder`, `intervalPoset`
  - `eg:diagreprcond` (`posetal.tex:394-408`): `ExDiagEl`, `ExDiagEl.card_interval_exDiagEl`
  - Unlabelled `ndef` (`posetal.tex:411-413`): `Interval.IsDegenerate`, `Interval.IsNonDegenerate`
  - Unlabelled `ndef` (`posetal.tex:419-422`): `Interval.map`
  - Unlabelled `nprop` (`posetal.tex:424-434`): `intervalFunctor`
  - `lemma:prodintintprod` (`posetal.tex:436-450`): `Interval.prodOrderIso`,
    `intervalFunctor_preservesBinaryProducts`, `intervalFunctor_preservesFiniteProducts`
  - `eg:labelledintdisconnected` (`posetal.tex:502-507`): `DiscreteTwo`,
    `DiscreteTwo.interval_discreteTwo_iso`
-/

public section

namespace Papers.arxiv_2305_11637

open CategoryTheory CategoryTheory.Limits

universe w

section IntervalDefinition

/-- An interval `[fst, snd]` in a preordered type `P`, witnessing `fst ≤ snd`.
The partial order on `Interval P` is the precision relation `[a, a'] ⊇ [b, b']`, i.e.,
`x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd`. -/
@[ext]
structure Interval (P : Type w) [Preorder P] : Type w where
  /-- Left (lower) endpoint of the interval. -/
  fst : P
  /-- Right (upper) endpoint of the interval. -/
  snd : P
  /-- Ordering invariant `fst ≤ snd`. -/
  le : fst ≤ snd

namespace Interval

/-- Equivalence between `Interval P` and `{ p : P × P // p.1 ≤ p.2 }`. -/
@[expose] def equivSubtype (P : Type w) [Preorder P] :
    Interval P ≃ { p : P × P // p.1 ≤ p.2 } where
  toFun x := ⟨(x.fst, x.snd), x.le⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Preorder

variable {P : Type w} [Preorder P]

instance instLE : LE (Interval P) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd

lemma le_iff {x y : Interval P} : x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd := Iff.rfl

@[simp] lemma le_fst {x y : Interval P} (h : x ≤ y) : x.fst ≤ y.fst := h.1

@[simp] lemma le_snd {x y : Interval P} (h : x ≤ y) : y.snd ≤ x.snd := h.2

instance instPreorder : Preorder (Interval P) where
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

noncomputable instance instFintype [Fintype P] : Fintype (Interval P) := by
  classical
  exact Fintype.ofEquiv _ (equivSubtype P).symm

/-- An interval `[a, a']` is degenerate when `a = a'`. -/
def IsDegenerate (x : Interval P) : Prop := x.fst = x.snd

/-- An interval `[a, a']` is non-degenerate when `a < a'`. -/
def IsNonDegenerate (x : Interval P) : Prop := x.fst < x.snd

@[simp] lemma isDegenerate_iff (x : Interval P) : x.IsDegenerate ↔ x.fst = x.snd := Iff.rfl

@[simp] lemma isNonDegenerate_iff (x : Interval P) : x.IsNonDegenerate ↔ x.fst < x.snd := Iff.rfl

lemma isNonDegenerate_iff_ne {P' : Type w} [PartialOrder P'] (x : Interval P') :
    x.IsNonDegenerate ↔ x.fst ≠ x.snd :=
  ⟨fun h ↦ h.ne, fun h ↦ lt_of_le_of_ne x.le h⟩

lemma isDegenerate_or_isNonDegenerate {P' : Type w} [PartialOrder P'] (x : Interval P') :
    x.IsDegenerate ∨ x.IsNonDegenerate :=
  eq_or_lt_of_le x.le

lemma not_isDegenerate_iff_isNonDegenerate {P' : Type w} [PartialOrder P'] (x : Interval P') :
    ¬ x.IsDegenerate ↔ x.IsNonDegenerate := by
  rw [isDegenerate_iff, ← ne_eq, ← isNonDegenerate_iff_ne]

end Preorder

instance instPartialOrder {P : Type w} [PartialOrder P] : PartialOrder (Interval P) where
  le_antisymm _ _ h₁ h₂ := Interval.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)

/-- Functorial action `[f] : Interval P →o Interval Q` of a monotone map `f : P →o Q`. -/
@[expose] def map {P Q : Type w} [Preorder P] [Preorder Q] (f : P →o Q) :
    Interval P →o Interval Q where
  toFun x := ⟨f x.fst, f x.snd, f.monotone x.le⟩
  monotone' _ _ h := ⟨f.monotone h.1, f.monotone h.2⟩

@[simp] lemma map_fst {P Q : Type w} [Preorder P] [Preorder Q] (f : P →o Q) (x : Interval P) :
    (map f x).fst = f x.fst := rfl

@[simp] lemma map_snd {P Q : Type w} [Preorder P] [Preorder Q] (f : P →o Q) (x : Interval P) :
    (map f x).snd = f x.snd := rfl

@[simp] lemma map_id {P : Type w} [Preorder P] :
    map (OrderHom.id : P →o P) = OrderHom.id := by
  ext x
  · rfl
  · rfl

lemma map_comp {P Q R : Type w} [Preorder P] [Preorder Q] [Preorder R]
    (g : Q →o R) (f : P →o Q) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x
  · rfl
  · rfl

/-- Canonical order isomorphism `[P × Q] ≃o [P] × [Q]`. -/
@[expose] def prodOrderIso (P Q : Type w) [Preorder P] [Preorder Q] :
    Interval (P × Q) ≃o Interval P × Interval Q where
  toFun x := (⟨x.fst.1, x.snd.1, x.le.1⟩, ⟨x.fst.2, x.snd.2, x.le.2⟩)
  invFun p := ⟨(p.1.fst, p.2.fst), (p.1.snd, p.2.snd), ⟨p.1.le, p.2.le⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Prod.le_def, le_iff]
    tauto

@[simp] lemma prodOrderIso_apply_fst_fst {P Q : Type w} [Preorder P] [Preorder Q]
    (x : Interval (P × Q)) : (prodOrderIso P Q x).1.fst = x.fst.1 := rfl

@[simp] lemma prodOrderIso_apply_fst_snd {P Q : Type w} [Preorder P] [Preorder Q]
    (x : Interval (P × Q)) : (prodOrderIso P Q x).1.snd = x.snd.1 := rfl

@[simp] lemma prodOrderIso_apply_snd_fst {P Q : Type w} [Preorder P] [Preorder Q]
    (x : Interval (P × Q)) : (prodOrderIso P Q x).2.fst = x.fst.2 := rfl

@[simp] lemma prodOrderIso_apply_snd_snd {P Q : Type w} [Preorder P] [Preorder Q]
    (x : Interval (P × Q)) : (prodOrderIso P Q x).2.snd = x.snd.2 := rfl

/-- Canonical order isomorphism `[PUnit] ≃o PUnit`. -/
@[expose] def punitOrderIso : Interval PUnit.{w + 1} ≃o PUnit.{w + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨PUnit.unit, PUnit.unit, le_rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ le_rfl⟩

end Interval

end IntervalDefinition

section IntervalFunctor

/-- The interval poset `[P]` as an object of `FinPartOrd.{w}`. -/
@[expose] noncomputable def intervalPoset (P : FinPartOrd.{w}) : FinPartOrd.{w} :=
  FinPartOrd.of (Interval P)

/-- Order isomorphism exposing the carrier of `intervalPoset P` as `Interval P`. -/
@[expose] noncomputable def intervalPosetOrderIso (P : FinPartOrd.{w}) :
    (intervalPoset P : Type w) ≃o Interval P :=
  OrderIso.refl _

/-- The endofunctor `[-]` on `FinPartOrd.{w}` sending `P` to `[P]` and `f` to `[f]`. -/
@[expose] noncomputable def intervalFunctor : FinPartOrd.{w} ⥤ FinPartOrd.{w} where
  obj P := intervalPoset P
  map f := ConcreteCategory.ofHom (C := FinPartOrd) (Interval.map f.hom.hom)
  map_id _ := by
    apply FinPartOrd.hom_ext
    ext x
    rfl
  map_comp _ _ := by
    apply FinPartOrd.hom_ext
    ext x
    rfl

lemma intervalFunctor_obj (P : FinPartOrd.{w}) :
    intervalFunctor.obj P = intervalPoset P := rfl

lemma intervalFunctor_map_apply {P Q : FinPartOrd.{w}} (f : P ⟶ Q)
    (x : intervalPoset P) :
    intervalPosetOrderIso Q (intervalFunctor.map f x) =
      Interval.map f.hom.hom (intervalPosetOrderIso P x) := rfl

private noncomputable def finPartOrdProdCone (P Q : FinPartOrd.{w}) :
    LimitCone (pair P Q) :=
  let prodObj : FinPartOrd.{w} := FinPartOrd.of (P × Q)
  let fst : prodObj ⟶ P := FinPartOrd.ofHom OrderHom.fst
  let snd : prodObj ⟶ Q := FinPartOrd.ofHom OrderHom.snd
  { cone := BinaryFan.mk fst snd
    isLimit := BinaryFan.isLimitMk
      (fun s ↦ FinPartOrd.ofHom
        { toFun := fun x ↦ (s.fst x, s.snd x)
          monotone' := fun _ _ h ↦ ⟨s.fst.hom.hom.monotone h, s.snd.hom.hom.monotone h⟩ })
      (fun s ↦ by apply FinPartOrd.hom_ext; ext x; rfl)
      (fun s ↦ by apply FinPartOrd.hom_ext; ext x; rfl)
      (fun s m hfst hsnd ↦ by
        apply FinPartOrd.hom_ext
        ext x
        · exact ConcreteCategory.congr_hom hfst x
        · exact ConcreteCategory.congr_hom hsnd x) }

private noncomputable def finPartOrdTerminalCone : LimitCone (Functor.empty FinPartOrd.{w}) :=
  let termObj : FinPartOrd.{w} := FinPartOrd.of PUnit.{w + 1}
  { cone := asEmptyCone termObj
    isLimit :=
      { lift := fun _ ↦ FinPartOrd.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩
        fac := fun _ j ↦ PEmpty.elim j.as
        uniq := fun _ m _ ↦ by apply FinPartOrd.hom_ext; ext x; rfl } }

/-- Explicit natural-type product comparison isomorphism `[FinPartOrd.of (P × Q)] ≅
FinPartOrd.of (intervalPoset P × intervalPoset Q)` in `FinPartOrd.{w}`. -/
noncomputable def intervalProdIso (P Q : FinPartOrd.{w}) :
    intervalFunctor.obj (FinPartOrd.of (P × Q)) ≅
      FinPartOrd.of (intervalFunctor.obj P × intervalFunctor.obj Q) :=
  FinPartOrd.Iso.mk (Interval.prodOrderIso P Q)

/-- The interval endofunctor `intervalFunctor : FinPartOrd.{w} ⥤ FinPartOrd.{w}` preserves binary
products. -/
theorem intervalFunctor_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair) intervalFunctor.{w} := by
  have : HasLimitsOfShape (Discrete WalkingPair) FinPartOrd.{w} :=
    Order.hasLimitsOfShape_finPartOrd (Discrete WalkingPair)
  refine ⟨fun {K} ↦ ?_⟩
  suffices h : PreservesLimit (pair (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩))
      intervalFunctor.{w} from
    Limits.preservesLimit_of_iso_diagram intervalFunctor.{w} (diagramIsoPair K).symm
  let P := K.obj ⟨WalkingPair.left⟩
  let Q := K.obj ⟨WalkingPair.right⟩
  let c := (finPartOrdProdCone P Q).cone
  have hc : IsLimit c := (finPartOrdProdCone P Q).isLimit
  refine Limits.preservesLimit_of_preserves_limit_cone hc ?_
  refine
    { lift := fun s ↦
        let π₁ := s.π.app ⟨WalkingPair.left⟩
        let π₂ := s.π.app ⟨WalkingPair.right⟩
        FinPartOrd.ofHom
          { toFun := fun x ↦ ⟨((π₁ x).fst, (π₂ x).fst), ((π₁ x).snd, (π₂ x).snd),
              ⟨(π₁ x).le, (π₂ x).le⟩⟩
            monotone' := fun _ _ h ↦
              ⟨⟨(π₁.hom.hom.monotone h).1, (π₂.hom.hom.monotone h).1⟩,
               ⟨(π₁.hom.hom.monotone h).2, (π₂.hom.hom.monotone h).2⟩⟩ }
      fac := fun s j ↦ by
        rcases j with ⟨_ | _⟩ <;>
          · apply FinPartOrd.hom_ext
            ext x
            rfl
      uniq := fun s m hm ↦ by
        apply FinPartOrd.hom_ext
        ext x
        apply Interval.ext
        · apply Prod.ext
          · exact congrArg Interval.fst (ConcreteCategory.congr_hom (hm ⟨WalkingPair.left⟩) x)
          · exact congrArg Interval.fst (ConcreteCategory.congr_hom (hm ⟨WalkingPair.right⟩) x)
        · apply Prod.ext
          · exact congrArg Interval.snd (ConcreteCategory.congr_hom (hm ⟨WalkingPair.left⟩) x)
          · exact congrArg Interval.snd (ConcreteCategory.congr_hom (hm ⟨WalkingPair.right⟩) x) }

/-- The interval endofunctor `intervalFunctor : FinPartOrd.{w} ⥤ FinPartOrd.{w}` preserves terminal
objects. -/
theorem intervalFunctor_preservesTerminal :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) intervalFunctor.{w} := by
  have : HasLimitsOfShape (Discrete PEmpty.{1}) FinPartOrd.{w} :=
    Order.hasLimitsOfShape_finPartOrd (Discrete PEmpty.{1})
  refine ⟨fun {K} ↦ ?_⟩
  suffices h : PreservesLimit (Functor.empty FinPartOrd.{w}) intervalFunctor.{w} from
    Limits.preservesLimit_of_iso_diagram intervalFunctor.{w}
      (Functor.emptyExt (Functor.empty FinPartOrd.{w}) K)
  refine Limits.preservesLimit_of_preserves_limit_cone finPartOrdTerminalCone.isLimit ?_
  refine
    { lift := fun _ ↦
        FinPartOrd.ofHom ⟨fun _ ↦ ⟨PUnit.unit, PUnit.unit, le_rfl⟩,
          fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
      fac := fun _ j ↦ PEmpty.elim j.as
      uniq := fun _ m _ ↦ by
        apply FinPartOrd.hom_ext
        ext x
        rfl }

/-- The interval endofunctor `intervalFunctor : FinPartOrd.{w} ⥤ FinPartOrd.{w}` preserves all
finite products. -/
theorem intervalFunctor_preservesFiniteProducts :
    PreservesFiniteProducts intervalFunctor.{w} :=
  have : HasFiniteLimits FinPartOrd.{w} := Order.hasFiniteLimits_finPartOrd
  have : HasFiniteProducts FinPartOrd.{w} := hasFiniteProducts_of_hasFiniteLimits _
  have : PreservesLimitsOfShape (Discrete WalkingPair) intervalFunctor.{w} :=
    intervalFunctor_preservesBinaryProducts
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) intervalFunctor.{w} :=
    intervalFunctor_preservesTerminal
  PreservesFiniteProducts.of_preserves_binary_and_terminal intervalFunctor.{w}

end IntervalFunctor

section ConcreteExamples

/-- The 5-element finite poset `{a < b, c < d < e}` with `a` below `b, c` and `b, c` below
`d < e`. -/
inductive ExDiagEl : Type
  | a | b | c | d | e
  deriving DecidableEq

namespace ExDiagEl

instance instFintype : Fintype ExDiagEl :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | 0 => a
        | 1 => b
        | 2 => c
        | 3 => d
        | 4 => e
      invFun := fun
        | a => 0
        | b => 1
        | c => 2
        | d => 3
        | e => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Explicit order relation `x ≤ y` on `{a < b, c < d < e}`:
`a ≤ b`, `a ≤ c`, `b ≤ d`, `c ≤ d`, `d ≤ e`, and their reflexive-transitive closure. -/
@[expose] def leRel (x y : ExDiagEl) : Bool :=
  match x, y with
  | a, _ => true
  | b, b | b, d | b, e => true
  | c, c | c, d | c, e => true
  | d, d | d, e => true
  | e, e => true
  | _, _ => false

instance instLE : LE ExDiagEl where
  le x y := leRel x y = true

instance instDecidableLE : DecidableRel (α := ExDiagEl) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

instance instPartialOrder : PartialOrder ExDiagEl where
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> revert hxy hyz <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> revert hxy hyx <;> decide

/-- Explicit enumeration of the 14 intervals in `[ExDiagEl]`. -/
def intervalFin14 : Fin 14 → Interval ExDiagEl
  | 0 => ⟨a, a, by decide⟩
  | 1 => ⟨b, b, by decide⟩
  | 2 => ⟨c, c, by decide⟩
  | 3 => ⟨d, d, by decide⟩
  | 4 => ⟨e, e, by decide⟩
  | 5 => ⟨a, b, by decide⟩
  | 6 => ⟨a, c, by decide⟩
  | 7 => ⟨b, d, by decide⟩
  | 8 => ⟨c, d, by decide⟩
  | 9 => ⟨d, e, by decide⟩
  | 10 => ⟨a, d, by decide⟩
  | 11 => ⟨b, e, by decide⟩
  | 12 => ⟨c, e, by decide⟩
  | 13 => ⟨a, e, by decide⟩

private def toFin14 (x : Interval ExDiagEl) : Fin 14 :=
  match x with
  | ⟨a, a, _⟩ => 0
  | ⟨b, b, _⟩ => 1
  | ⟨c, c, _⟩ => 2
  | ⟨d, d, _⟩ => 3
  | ⟨e, e, _⟩ => 4
  | ⟨a, b, _⟩ => 5
  | ⟨a, c, _⟩ => 6
  | ⟨b, d, _⟩ => 7
  | ⟨c, d, _⟩ => 8
  | ⟨d, e, _⟩ => 9
  | ⟨a, d, _⟩ => 10
  | ⟨b, e, _⟩ => 11
  | ⟨c, e, _⟩ => 12
  | ⟨a, e, _⟩ => 13
  | ⟨b, a, h⟩ | ⟨b, c, h⟩ | ⟨c, a, h⟩ | ⟨c, b, h⟩ | ⟨d, a, h⟩ | ⟨d, b, h⟩ |
    ⟨d, c, h⟩ | ⟨e, a, h⟩ | ⟨e, b, h⟩ | ⟨e, c, h⟩ | ⟨e, d, h⟩ => absurd h (by decide)

/-- Explicit bijection `Interval ExDiagEl ≃ Fin 14`. -/
def intervalEquivFin14 : Interval ExDiagEl ≃ Fin 14 where
  toFun := toFin14
  invFun := intervalFin14
  left_inv x := by
    rcases x with ⟨x₁, x₂, h⟩
    cases x₁ <;> cases x₂ <;> first | rfl | exact absurd h (by decide)
  right_inv i := by
    fin_cases i <;> rfl

/-- The interval poset `[ExDiagEl]` of `{a < b, c < d < e}` has cardinality 14. -/
theorem card_interval_exDiagEl : Fintype.card (Interval ExDiagEl) = 14 := by
  classical
  rw [Fintype.card_congr intervalEquivFin14, Fintype.card_fin]

end ExDiagEl

/-- The discrete two-element poset `1 + 1` on `Bool`. -/
@[ext]
structure DiscreteTwo : Type where
  /-- Boolean underlying value. -/
  val : Bool
  deriving DecidableEq

namespace DiscreteTwo

instance instFintype : Fintype DiscreteTwo :=
  Fintype.ofEquiv Bool ⟨fun b ↦ ⟨b⟩, DiscreteTwo.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instPartialOrder : PartialOrder DiscreteTwo where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Order isomorphism `[DiscreteTwo] ≃o DiscreteTwo` showing `[1 + 1] ≅ 1 + 1`. -/
def intervalOrderIso : Interval DiscreteTwo ≃o DiscreteTwo where
  toFun x := x.fst
  invFun x := ⟨x, x, le_rfl⟩
  left_inv x := by
    apply Interval.ext
    · rfl
    · exact x.le
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    constructor
    · intro h
      have hx : x.fst = x.snd := x.le
      have hy : y.fst = y.snd := y.le
      change x.fst ≤ y.fst ∧ y.snd ≤ x.snd
      change x.fst = y.fst at h
      exact ⟨h, hy.symm.trans (h.symm.trans hx)⟩
    · intro h
      exact h.1

/-- The interval poset of `1 + 1` is isomorphic in `FinPartOrd` to `1 + 1`. -/
theorem interval_discreteTwo_iso :
    Nonempty (intervalPoset (FinPartOrd.of DiscreteTwo) ≅ FinPartOrd.of DiscreteTwo) :=
  ⟨FinPartOrd.Iso.mk DiscreteTwo.intervalOrderIso⟩

end DiscreteTwo

end ConcreteExamples

end Papers.arxiv_2305_11637
