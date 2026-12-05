module

/- Source paper attribution (adapted work):
   Adapted from: Tim Stokes, "Ehresmann-Schein-Nambooripad theorems for classes of biunary
   semigroups", arXiv:2305.08064 (v1), https://arxiv.org/abs/2305.08064.
   Copyright (c) 2023 Tim Stokes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Papers.arxiv_2305_08064.BiactionCategory

/-!
# Pseudoproducts, Left/Right Extensions, and the General ESN Theorem

Left and right match-up conditions `(LMU)` and `(RMU)` on categories with biaction, left and right
pseudoproducts $\otimes_l$ and $\otimes_r$, left and right extension algebras ${\mathcal S}(C)$,
conditions `(TC4L)` and `(TC4R)` and their equivalence with `(TC4)`, algebraic laws of the left and
right extensions, the three-element non-associative counterexample, the general
Ehresmann–Schein–Nambooripad category isomorphism between cat-semigroups satisfying the left
match-up condition and categories with biaction satisfying `(LMU)`, `(TC4L)`, and associativity of
$\otimes_l$, and a generic full-subcategory ESN restriction constructor following Tim Stokes
(`arXiv:2305.08064v1`, Section 4 intro and Subsection 4.1).

## Main declarations

- **Match-up axioms, pseudoproducts & extensions**:
  `Papers.arxiv_2305_08064.BiactionCategory.IsLMU`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsRMU`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionCategory.rightPseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsLeftPseudoproductAssoc`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsRightPseudoproductAssoc`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftExtensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.rightExtensionBiunary`.
- **`(TC4L)`, `(TC4R)` & `(TC4)` equivalence**:
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4bPrime`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4aPrime`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4L`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4R`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLMU_ofCatSemigroup_of_isLeftMatchUp`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC4L_ofCatSemigroup_of_isLeftMatchUp`,
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_leftPseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_leftExtensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4a.domOp_leftAct_eq`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4b.ranOp_rightAct_eq`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC4_iff_isTC4L_and_isTC4R`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4.isLMU`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4.isRMU`.
- **Extension laws, round-trip & functoriality**:
  `Papers.arxiv_2305_08064.BiactionCategory.rightAct_rightAct_self_of_isLMU_isTC4L`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftAct_leftAct_self_of_isRMU_isTC4R`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_left_id`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_right_id`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_eq_comp`,
  `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_laws_of_isLMU_isTC4L`,
  `Papers.arxiv_2305_08064.BiactionCategory.rightPseudoproduct_laws_of_isRMU_isTC4R`,
  `Papers.arxiv_2305_08064.BiactionCategory.isCatSemigroup_leftExtensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftMatchUp_leftExtensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_leftExtensionBiunary_eq`,
  `Papers.arxiv_2305_08064.BiactionFunctor.map_leftPseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionFunctor.toLeftExtensionBiunaryHom`.
- **Non-associative counterexample**: `Papers.arxiv_2305_08064.NotAssocBiactionElem`,
  `Papers.arxiv_2305_08064.notAssocBiactionCategory`,
  `Papers.arxiv_2305_08064.isTC4_notAssocBiactionCategory`,
  `Papers.arxiv_2305_08064.not_isLeftPseudoproductAssoc_notAssocBiactionCategory`.
- **General ESN category isomorphism & full-subcategory restriction**:
  `Papers.arxiv_2305_08064.CatSemigroupLeftMatchUpObj`,
  `Papers.arxiv_2305_08064.BiactionCatLMUTC4LAssocObj`,
  `Papers.arxiv_2305_08064.toBiactionCatFunctor`,
  `Papers.arxiv_2305_08064.toCatSemigroupFunctor`,
  `Papers.arxiv_2305_08064.catSemigroupLeftMatchUpCatIso`,
  `Papers.arxiv_2305_08064.BundledBiunarySubcat`,
  `Papers.arxiv_2305_08064.BundledBiactionSubcat`,
  `Papers.arxiv_2305_08064.restrictToBiactionSubcatFunctor`,
  `Papers.arxiv_2305_08064.restrictToBiunarySubcatFunctor`,
  `Papers.arxiv_2305_08064.restrictESNCatIso`.

## Source correspondence

- `main.tex` (`arXiv:2305.08064v1`):
  - Section 4 intro (`\label{sec:general}`, Definition 4.1, lines 522–553):
    `Papers.arxiv_2305_08064.BiactionCategory.IsLMU`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsRMU`,
    `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct`,
    `Papers.arxiv_2305_08064.BiactionCategory.rightPseudoproduct`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsLeftPseudoproductAssoc`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsRightPseudoproductAssoc`,
    `Papers.arxiv_2305_08064.BiactionCategory.leftExtensionBiunary`,
    `Papers.arxiv_2305_08064.BiactionCategory.rightExtensionBiunary`.
  - Subsection 4.1 (`\label{subsec:leftext}`, Definition `\label{leftextensible}`,
    Propositions `\label{catle}` and `\label{extensible}`, Lemmas `\label{leftcongcat}` and
    `\label{TC7}`, Proposition `\label{pp}`, Corollary `\label{ppcor}`, Example `\label{notfully}`,
    and Theorem `\label{big}`, lines 555–719):
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC4bPrime`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC4aPrime`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC4L`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC4R`,
    `Papers.arxiv_2305_08064.BiactionCategory.isTC4L_ofCatSemigroup_of_isLeftMatchUp`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC4a.domOp_leftAct_eq`,
    `Papers.arxiv_2305_08064.BiactionCategory.isTC4_iff_isTC4L_and_isTC4R`,
    `Papers.arxiv_2305_08064.BiactionCategory.rightAct_rightAct_self_of_isLMU_isTC4L`,
    `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_laws_of_isLMU_isTC4L`,
    `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_leftExtensionBiunary_eq`,
    `Papers.arxiv_2305_08064.notAssocBiactionCategory`,
    `Papers.arxiv_2305_08064.catSemigroupLeftMatchUpCatIso`,
    `Papers.arxiv_2305_08064.restrictESNCatIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08064
open CategoryTheory
universe u v w

/-! ### 1. `(LMU)`, `(RMU)`, Pseudoproducts, and Left/Right Extensions -/

namespace BiactionCategory
section Pseudoproducts
variable {C : Type u} (B : BiactionCategory C)
/-- Condition `(LMU)`: $R(s \mid D(t)) = D(R(s \mid D(t)) \mid t)$ for all $s, t \in C$. -/
def IsLMU : Prop := ∀ s t : C, B.ranOp (B.rightAct s (B.domId t)) =
  B.domOp (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t)
theorem isLMU_def : B.IsLMU = ∀ s t : C, B.ranOp (B.rightAct s (B.domId t)) =
    B.domOp (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t) := rfl
variable {B} in
@[grind =] theorem isLMU_iff : B.IsLMU ↔ ∀ s t : C, B.ranOp (B.rightAct s (B.domId t)) =
    B.domOp (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t) := Iff.rfl
/-- Condition `(RMU)`: $D(R(s) \mid t) = R(s \mid D(R(s) \mid t))$ for all $s, t \in C$. -/
def IsRMU : Prop := ∀ s t : C, B.domOp (B.leftAct (B.ranId s) t) =
  B.ranOp (B.rightAct s (B.domId (B.leftAct (B.ranId s) t)))
theorem isRMU_def : B.IsRMU = ∀ s t : C, B.domOp (B.leftAct (B.ranId s) t) =
    B.ranOp (B.rightAct s (B.domId (B.leftAct (B.ranId s) t))) := rfl
variable {B} in
@[grind =] theorem isRMU_iff : B.IsRMU ↔ ∀ s t : C, B.domOp (B.leftAct (B.ranId s) t) =
    B.ranOp (B.rightAct s (B.domId (B.leftAct (B.ranId s) t))) := Iff.rfl
/-- Left pseudoproduct $s \otimes_l t = (s \mid D(t)) \circ (R(s \mid D(t)) \mid t)$ under `(LMU)`.
-/
def leftPseudoproduct (hLMU : B.IsLMU) (s t : C) : C :=
  B.comp (B.rightAct s (B.domId t)) (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t) (hLMU s t)
theorem leftPseudoproduct_def (hLMU : B.IsLMU) (s t : C) : B.leftPseudoproduct hLMU s t =
    B.comp (B.rightAct s (B.domId t)) (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t)
      (hLMU s t) := rfl
/-- Partial composite characterization of `B.leftPseudoproduct`. -/
theorem comp?_eq_some_leftPseudoproduct (hLMU : B.IsLMU) (s t : C) :
    B.comp? (B.rightAct s (B.domId t)) (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t) =
      some (B.leftPseudoproduct hLMU s t) := B.comp?_eq_some _ _ (hLMU s t)
@[simp, grind =] theorem domOp_leftPseudoproduct (hLMU : B.IsLMU) (s t : C) :
    B.domOp (B.leftPseudoproduct hLMU s t) = B.domOp (B.rightAct s (B.domId t)) :=
  B.domOp_comp _ _ (hLMU s t)
@[simp, grind =] theorem ranOp_leftPseudoproduct (hLMU : B.IsLMU) (s t : C) :
    B.ranOp (B.leftPseudoproduct hLMU s t) =
      B.ranOp (B.leftAct (B.ranId (B.rightAct s (B.domId t))) t) := B.ranOp_comp _ _ (hLMU s t)
/-- Raw multiplication `(C, ⊗_l)` induced by `B.leftPseudoproduct hLMU` prior to associativity. -/
@[instance_reducible] def leftExtensionMul (hLMU : B.IsLMU) : Mul C := ⟨B.leftPseudoproduct hLMU⟩
theorem leftExtensionMul_mul (hLMU : B.IsLMU) :
    (B.leftExtensionMul hLMU).mul = B.leftPseudoproduct hLMU := rfl
/-- Right pseudoproduct $s \otimes_r t = (s \mid D(R(s) \mid t)) \circ (R(s) \mid t)$ under
`(RMU)`. -/
def rightPseudoproduct (hRMU : B.IsRMU) (s t : C) : C :=
  B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) t))) (B.leftAct (B.ranId s) t)
    (hRMU s t).symm
theorem rightPseudoproduct_def (hRMU : B.IsRMU) (s t : C) : B.rightPseudoproduct hRMU s t =
    B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) t))) (B.leftAct (B.ranId s) t)
      (hRMU s t).symm := rfl
/-- Partial composite characterization of `B.rightPseudoproduct`. -/
theorem comp?_eq_some_rightPseudoproduct (hRMU : B.IsRMU) (s t : C) :
    B.comp? (B.rightAct s (B.domId (B.leftAct (B.ranId s) t))) (B.leftAct (B.ranId s) t) =
      some (B.rightPseudoproduct hRMU s t) := B.comp?_eq_some _ _ (hRMU s t).symm
@[simp, grind =] theorem domOp_rightPseudoproduct (hRMU : B.IsRMU) (s t : C) :
    B.domOp (B.rightPseudoproduct hRMU s t) =
      B.domOp (B.rightAct s (B.domId (B.leftAct (B.ranId s) t))) := B.domOp_comp _ _ (hRMU s t).symm
@[simp, grind =] theorem ranOp_rightPseudoproduct (hRMU : B.IsRMU) (s t : C) :
    B.ranOp (B.rightPseudoproduct hRMU s t) = B.ranOp (B.leftAct (B.ranId s) t) :=
  B.ranOp_comp _ _ (hRMU s t).symm
/-- Raw multiplication `(C, ⊗_r)` induced by `B.rightPseudoproduct hRMU` prior to associativity. -/
@[instance_reducible] def rightExtensionMul (hRMU : B.IsRMU) : Mul C := ⟨B.rightPseudoproduct hRMU⟩
theorem rightExtensionMul_mul (hRMU : B.IsRMU) :
    (B.rightExtensionMul hRMU).mul = B.rightPseudoproduct hRMU := rfl
/-- Associativity of the left pseudoproduct $\otimes_l$ on `B`. -/
def IsLeftPseudoproductAssoc (hLMU : B.IsLMU) : Prop := ∀ s t u : C,
  B.leftPseudoproduct hLMU (B.leftPseudoproduct hLMU s t) u =
    B.leftPseudoproduct hLMU s (B.leftPseudoproduct hLMU t u)
theorem isLeftPseudoproductAssoc_def (hLMU : B.IsLMU) : B.IsLeftPseudoproductAssoc hLMU =
    ∀ s t u : C, B.leftPseudoproduct hLMU (B.leftPseudoproduct hLMU s t) u =
      B.leftPseudoproduct hLMU s (B.leftPseudoproduct hLMU t u) := rfl
variable {B} in
@[grind =] theorem isLeftPseudoproductAssoc_iff {hLMU : B.IsLMU} :
    B.IsLeftPseudoproductAssoc hLMU ↔ ∀ s t u : C,
      B.leftPseudoproduct hLMU (B.leftPseudoproduct hLMU s t) u =
        B.leftPseudoproduct hLMU s (B.leftPseudoproduct hLMU t u) := Iff.rfl
/-- Associativity of the right pseudoproduct $\otimes_r$ on `B`. -/
def IsRightPseudoproductAssoc (hRMU : B.IsRMU) : Prop := ∀ s t u : C,
  B.rightPseudoproduct hRMU (B.rightPseudoproduct hRMU s t) u =
    B.rightPseudoproduct hRMU s (B.rightPseudoproduct hRMU t u)
theorem isRightPseudoproductAssoc_def (hRMU : B.IsRMU) : B.IsRightPseudoproductAssoc hRMU =
    ∀ s t u : C, B.rightPseudoproduct hRMU (B.rightPseudoproduct hRMU s t) u =
      B.rightPseudoproduct hRMU s (B.rightPseudoproduct hRMU t u) := rfl
variable {B} in
@[grind =] theorem isRightPseudoproductAssoc_iff {hRMU : B.IsRMU} :
    B.IsRightPseudoproductAssoc hRMU ↔ ∀ s t u : C,
      B.rightPseudoproduct hRMU (B.rightPseudoproduct hRMU s t) u =
        B.rightPseudoproduct hRMU s (B.rightPseudoproduct hRMU t u) := Iff.rfl
/-- The *left extension* ${\mathcal S}(C) = (C, \otimes_l, D, R)$ when $\otimes_l$ is associative.
-/
@[instance_reducible] def leftExtensionBiunary (hLMU : B.IsLMU)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) : BiunarySemigroup C :=
  { mul := B.leftPseudoproduct hLMU, mul_assoc := hAssoc, domOp := B.domOp, ranOp := B.ranOp }
@[simp] theorem leftExtensionBiunary_mul (hLMU : B.IsLMU)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    (B.leftExtensionBiunary hLMU hAssoc).mul = B.leftPseudoproduct hLMU := rfl
@[simp] theorem leftExtensionBiunary_domOp (hLMU : B.IsLMU)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    (B.leftExtensionBiunary hLMU hAssoc).domOp = B.domOp := rfl
@[simp] theorem leftExtensionBiunary_ranOp (hLMU : B.IsLMU)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    (B.leftExtensionBiunary hLMU hAssoc).ranOp = B.ranOp := rfl
/-- The *right extension* $(C, \otimes_r, D, R)$ when $\otimes_r$ is associative. -/
@[instance_reducible] def rightExtensionBiunary (hRMU : B.IsRMU)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) : BiunarySemigroup C :=
  { mul := B.rightPseudoproduct hRMU, mul_assoc := hAssoc, domOp := B.domOp, ranOp := B.ranOp }
@[simp] theorem rightExtensionBiunary_mul (hRMU : B.IsRMU)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    (B.rightExtensionBiunary hRMU hAssoc).mul = B.rightPseudoproduct hRMU := rfl
@[simp] theorem rightExtensionBiunary_domOp (hRMU : B.IsRMU)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    (B.rightExtensionBiunary hRMU hAssoc).domOp = B.domOp := rfl
@[simp] theorem rightExtensionBiunary_ranOp (hRMU : B.IsRMU)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    (B.rightExtensionBiunary hRMU hAssoc).ranOp = B.ranOp := rfl
end Pseudoproducts

/-! ### 2. `(TC4L)`, `(TC4R)`, Cat-Semigroup Match-Up Categories, and `(TC4)` Equivalence -/

section TC4Variants
variable {C : Type u} (B : BiactionCategory C)
/-- Condition `(TC4b')`: $a \circ b = ab$ implies
$(a \mid D(b \mid e)) \circ (R(a \mid D(b \mid e)) \mid (b \mid e)) = ab \mid e$. -/
def IsTC4bPrime : Prop := ∀ {a b ab : C}, B.comp? a b = some ab → ∀ e : B.identities,
  B.comp? (B.rightAct a (B.domId (B.rightAct b e)))
    (B.leftAct (B.ranId (B.rightAct a (B.domId (B.rightAct b e)))) (B.rightAct b e)) =
    some (B.rightAct ab e)
theorem isTC4bPrime_def : B.IsTC4bPrime = ∀ {a b ab : C}, B.comp? a b = some ab →
    ∀ e : B.identities, B.comp? (B.rightAct a (B.domId (B.rightAct b e)))
      (B.leftAct (B.ranId (B.rightAct a (B.domId (B.rightAct b e)))) (B.rightAct b e)) =
      some (B.rightAct ab e) := rfl
variable {B} in
@[simp, grind =] theorem isTC4bPrime_iff : B.IsTC4bPrime ↔ ∀ {a b ab : C}, B.comp? a b = some ab →
    ∀ e : B.identities, B.comp? (B.rightAct a (B.domId (B.rightAct b e)))
      (B.leftAct (B.ranId (B.rightAct a (B.domId (B.rightAct b e)))) (B.rightAct b e)) =
      some (B.rightAct ab e) := Iff.rfl
/-- Condition `(TC4a')`: dual to `(TC4b')`; $a \circ b = ab$ implies
$((e \mid a) \mid D(R(e \mid a) \mid b)) \circ (R(e \mid a) \mid b) = e \mid ab$. -/
def IsTC4aPrime : Prop := ∀ {a b ab : C}, B.comp? a b = some ab → ∀ e : B.identities,
  B.comp? (B.rightAct (B.leftAct e a) (B.domId (B.leftAct (B.ranId (B.leftAct e a)) b)))
    (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab)
theorem isTC4aPrime_def : B.IsTC4aPrime = ∀ {a b ab : C}, B.comp? a b = some ab →
    ∀ e : B.identities,
      B.comp? (B.rightAct (B.leftAct e a) (B.domId (B.leftAct (B.ranId (B.leftAct e a)) b)))
        (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab) := rfl
variable {B} in
@[simp, grind =] theorem isTC4aPrime_iff : B.IsTC4aPrime ↔ ∀ {a b ab : C}, B.comp? a b = some ab →
    ∀ e : B.identities,
      B.comp? (B.rightAct (B.leftAct e a) (B.domId (B.leftAct (B.ranId (B.leftAct e a)) b)))
        (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab) := Iff.rfl
/-- Condition `(TC4L)`: conjunction of `(TC4a)` and `(TC4b')`. -/
def IsTC4L : Prop := B.IsTC4a ∧ B.IsTC4bPrime
theorem isTC4L_def : B.IsTC4L = (B.IsTC4a ∧ B.IsTC4bPrime) := rfl
variable {B} in
@[simp, grind =] theorem isTC4L_iff : B.IsTC4L ↔ B.IsTC4a ∧ B.IsTC4bPrime := Iff.rfl
/-- Condition `(TC4R)`: conjunction of `(TC4a')` and `(TC4b)`. -/
def IsTC4R : Prop := B.IsTC4aPrime ∧ B.IsTC4b
theorem isTC4R_def : B.IsTC4R = (B.IsTC4aPrime ∧ B.IsTC4b) := rfl
variable {B} in
@[simp, grind =] theorem isTC4R_iff : B.IsTC4R ↔ B.IsTC4aPrime ∧ B.IsTC4b := Iff.rfl
end TC4Variants

section OfCatSemigroupMatchUp
variable (S : Type u) [BiunarySemigroup S] [IsCatSemigroup S]
variable {S} in
/-- On `ofCatSemigroup S`, `leftPseudoproduct` coincides with semigroup multiplication. -/
@[simp, grind =] theorem ofCatSemigroup_leftPseudoproduct
    (hLMU : (ofCatSemigroup S).IsLMU) (s t : S) :
    (ofCatSemigroup S).leftPseudoproduct hLMU s t = s * t :=
  (ObjectFreeCategory.ofCatSemigroup_comp _ _ _).trans
    (mul_domOp_mul_ranOp_mul_domOp s t)
variable {S} in
/-- On `ofCatSemigroup S`, `leftPseudoproduct` is associative whenever `(LMU)` holds. -/
theorem isLeftPseudoproductAssoc_ofCatSemigroup (hLMU : (ofCatSemigroup S).IsLMU) :
    (ofCatSemigroup S).IsLeftPseudoproductAssoc hLMU := fun s t u ↦ by simp [mul_assoc]
variable {S} in
/-- The left extension of `ofCatSemigroup S` recovers `‹BiunarySemigroup S›`. -/
theorem ofCatSemigroup_leftExtensionBiunary (hLMU : (ofCatSemigroup S).IsLMU)
    (hAssoc : (ofCatSemigroup S).IsLeftPseudoproductAssoc hLMU) :
    (ofCatSemigroup S).leftExtensionBiunary hLMU hAssoc = ‹BiunarySemigroup S› :=
  BiunarySemigroup.ext (ofCatSemigroup_leftPseudoproduct hLMU) rfl rfl
/-- For a cat-semigroup `S` satisfying `IsLeftMatchUp`, `ofCatSemigroup S` satisfies `(LMU)`. -/
theorem isLMU_ofCatSemigroup_of_isLeftMatchUp [IsLeftMatchUp S] :
    (ofCatSemigroup S).IsLMU := fun s t ↦ ranOp_mul_domOp_eq_domOp s t
/-- For a cat-semigroup `S` satisfying `IsLeftMatchUp`, `ofCatSemigroup S` satisfies `(TC4b')`. -/
theorem isTC4bPrime_ofCatSemigroup_of_isLeftMatchUp [IsLeftMatchUp S] :
    (ofCatSemigroup S).IsTC4bPrime := fun {a b _} hab e ↦ by
  obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
  refine (restrictedComp?_of_eq
    (ranOp_mul_domOp_eq_domOp a (b * e.1))).trans (congrArg some ?_)
  rw [ofCatSemigroup_rightAct, mul_domOp_mul_ranOp_mul_domOp a (b * e.1), mul_assoc]
/-- For a cat-semigroup `S` satisfying `IsLeftMatchUp`, `ofCatSemigroup S` satisfies `(TC4L)`. -/
theorem isTC4L_ofCatSemigroup_of_isLeftMatchUp [IsLeftMatchUp S] :
    (ofCatSemigroup S).IsTC4L :=
  ⟨isTC4a_ofCatSemigroup_of_isLeftMatchUp S, isTC4bPrime_ofCatSemigroup_of_isLeftMatchUp S⟩
variable {S} in
/-- On `ofCatSemigroup S`, `rightPseudoproduct` coincides with semigroup multiplication. -/
@[simp, grind =] theorem ofCatSemigroup_rightPseudoproduct
    (hRMU : (ofCatSemigroup S).IsRMU) (s t : S) :
    (ofCatSemigroup S).rightPseudoproduct hRMU s t = s * t :=
  (ObjectFreeCategory.ofCatSemigroup_comp _ _ _).trans
    (mul_domOp_ranOp_mul_mul_ranOp_mul s t)
variable {S} in
/-- On `ofCatSemigroup S`, `rightPseudoproduct` is associative whenever `(RMU)` holds. -/
theorem isRightPseudoproductAssoc_ofCatSemigroup (hRMU : (ofCatSemigroup S).IsRMU) :
    (ofCatSemigroup S).IsRightPseudoproductAssoc hRMU := fun s t u ↦ by simp [mul_assoc]
variable {S} in
/-- The right extension of `ofCatSemigroup S` recovers `‹BiunarySemigroup S›`. -/
theorem ofCatSemigroup_rightExtensionBiunary (hRMU : (ofCatSemigroup S).IsRMU)
    (hAssoc : (ofCatSemigroup S).IsRightPseudoproductAssoc hRMU) :
    (ofCatSemigroup S).rightExtensionBiunary hRMU hAssoc = ‹BiunarySemigroup S› :=
  BiunarySemigroup.ext (ofCatSemigroup_rightPseudoproduct hRMU) rfl rfl
/-- For a cat-semigroup `S` satisfying `IsRightMatchUp`, `ofCatSemigroup S` satisfies `(RMU)`. -/
theorem isRMU_ofCatSemigroup_of_isRightMatchUp [IsRightMatchUp S] :
    (ofCatSemigroup S).IsRMU := fun s t ↦ domOp_ranOp_mul_eq_ranOp s t
/-- For a cat-semigroup `S` satisfying `IsRightMatchUp`, `ofCatSemigroup S` satisfies `(TC4a')`. -/
theorem isTC4aPrime_ofCatSemigroup_of_isRightMatchUp [IsRightMatchUp S] :
    (ofCatSemigroup S).IsTC4aPrime := fun {a b _} hab e ↦ by
  obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
  refine (restrictedComp?_of_eq
    (domOp_ranOp_mul_eq_ranOp (e.1 * a) b).symm).trans (congrArg some ?_)
  rw [ofCatSemigroup_leftAct, mul_domOp_ranOp_mul_mul_ranOp_mul (e.1 * a) b, mul_assoc]
/-- For a cat-semigroup `S` satisfying `IsRightMatchUp`, `ofCatSemigroup S` satisfies `(TC4R)`. -/
theorem isTC4R_ofCatSemigroup_of_isRightMatchUp [IsRightMatchUp S] :
    (ofCatSemigroup S).IsTC4R :=
  ⟨isTC4aPrime_ofCatSemigroup_of_isRightMatchUp S, isTC4b_ofCatSemigroup_of_isRightMatchUp S⟩
end OfCatSemigroupMatchUp

section Extensible
variable {C : Type u} {B : BiactionCategory C}
/-- Under `(TC4a)`, $D(e \mid s) = D(e \mid D(s))$ for all $e \in C^0$ and $s \in C$. -/
theorem IsTC4a.domOp_leftAct_eq (h4a : B.IsTC4a) (e : B.identities) (s : C) :
    B.domOp (B.leftAct e s) = B.domOp (B.leftAct e (B.domOp s)) :=
  B.domOp_of_comp?_eq_some (B.isTC4a_iff.mp h4a (B.comp?_domOp_self s) e)
/-- Dual to `IsTC4a.domOp_leftAct_eq`: under `(TC4b)`, $R(s \mid e) = R(R(s) \mid e)$. -/
theorem IsTC4b.ranOp_rightAct_eq (h4b : B.IsTC4b) (s : C) (e : B.identities) :
    B.ranOp (B.rightAct s e) = B.ranOp (B.rightAct (B.ranOp s) e) :=
  B.ranOp_of_comp?_eq_some (B.isTC4b_iff.mp h4b (B.comp?_self_ranOp s) e)
/-- Every category with biaction satisfying `(TC4)` also satisfies `(LMU)`. -/
theorem IsTC4.isLMU (h4 : B.IsTC4) : B.IsLMU := fun s t ↦ by
  obtain ⟨h4a, h4b⟩ := B.isTC4_iff.mp h4
  have heq := B.ranOp_eq_domOp_of_comp?_eq_some
    (B.isTC4a_iff.mp h4a (B.comp?_domOp_self t) (B.ranId s))
  have htc1 : B.leftAct (B.ranId s) (B.domOp t) = B.rightAct (B.ranOp s) (B.domId t) :=
    B.tc1 (B.ranId s) (B.domId t)
  have hran : B.ranOp (B.rightAct s (B.domId t)) = B.ranOp (B.leftAct (B.ranId s) (B.domOp t)) := by
    rw [htc1]; exact h4b.ranOp_rightAct_eq s (B.domId t)
  have hranId : B.ranId (B.rightAct s (B.domId t)) =
      B.ranId (B.leftAct (B.ranId s) (B.domOp t)) := Subtype.ext hran
  rw [hran, hranId, heq]
/-- Every category with biaction satisfying `(TC4)` also satisfies `(RMU)`. -/
theorem IsTC4.isRMU (h4 : B.IsTC4) : B.IsRMU := fun s t ↦ by
  obtain ⟨h4a, h4b⟩ := B.isTC4_iff.mp h4
  have heq := B.ranOp_eq_domOp_of_comp?_eq_some
    (B.isTC4b_iff.mp h4b (B.comp?_self_ranOp s) (B.domId t))
  have htc1 : B.rightAct (B.ranOp s) (B.domId t) = B.leftAct (B.ranId s) (B.domOp t) :=
    (B.tc1 (B.ranId s) (B.domId t)).symm
  have hdom : B.domOp (B.leftAct (B.ranId s) t) = B.domOp (B.rightAct (B.ranOp s) (B.domId t)) := by
    rw [htc1]; exact h4a.domOp_leftAct_eq (B.ranId s) t
  have hdomId : B.domId (B.leftAct (B.ranId s) t) =
      B.domId (B.rightAct (B.ranOp s) (B.domId t)) := Subtype.ext hdom
  rw [hdom, hdomId, ← heq]
/-- Every category with biaction satisfying `(TC4)` satisfies `(TC4b')`. -/
theorem IsTC4.isTC4bPrime (h4 : B.IsTC4) : B.IsTC4bPrime := fun {a b _} hab e ↦ by
  have hrab : B.ranId a = B.domId b := Subtype.ext (B.ranOp_eq_domOp_of_comp?_eq_some hab)
  have hlbe : B.leftAct (B.ranId a) (B.rightAct b e) = B.rightAct b e := by
    rw [hrab, ← B.tc6, B.leftAct_domId]
  have hrmu := h4.isRMU a (B.rightAct b e); rw [hlbe] at hrmu
  have hrid : B.ranId (B.rightAct a (B.domId (B.rightAct b e))) = B.domId (B.rightAct b e) :=
    Subtype.ext hrmu.symm
  rw [hrid, B.leftAct_domId]; exact B.isTC4b_iff.mp (B.isTC4_iff.mp h4).2 hab e
/-- Every category with biaction satisfying `(TC4)` satisfies `(TC4a')`. -/
theorem IsTC4.isTC4aPrime (h4 : B.IsTC4) : B.IsTC4aPrime := fun {a b _} hab e ↦ by
  have hrab : B.domId b = B.ranId a := Subtype.ext (B.ranOp_eq_domOp_of_comp?_eq_some hab).symm
  have hrea : B.rightAct (B.leftAct e a) (B.domId b) = B.leftAct e a := by
    rw [hrab, B.tc6, B.rightAct_ranId]
  have hlmu := h4.isLMU (B.leftAct e a) b; rw [hrea] at hlmu
  have hdid : B.domId (B.leftAct (B.ranId (B.leftAct e a)) b) = B.ranId (B.leftAct e a) :=
    Subtype.ext hlmu.symm
  rw [hdid, B.rightAct_ranId]; exact B.isTC4a_iff.mp (B.isTC4_iff.mp h4).1 hab e
/-- Every category with biaction satisfying `(TC4)` satisfies `(TC4L)`. -/
theorem IsTC4.isTC4L (h4 : B.IsTC4) : B.IsTC4L := ⟨(B.isTC4_iff.mp h4).1, h4.isTC4bPrime⟩
/-- Every category with biaction satisfying `(TC4)` satisfies `(TC4R)`. -/
theorem IsTC4.isTC4R (h4 : B.IsTC4) : B.IsTC4R := ⟨h4.isTC4aPrime, (B.isTC4_iff.mp h4).2⟩
/-- A category with biaction satisfies `(TC4)` if and only if it satisfies `(TC4L)` and `(TC4R)`. -/
theorem isTC4_iff_isTC4L_and_isTC4R : B.IsTC4 ↔ B.IsTC4L ∧ B.IsTC4R :=
  ⟨fun h4 ↦ ⟨h4.isTC4L, h4.isTC4R⟩,
    fun ⟨hL, hR⟩ ↦ B.isTC4_iff.mpr ⟨(B.isTC4L_iff.mp hL).1, (B.isTC4R_iff.mp hR).2⟩⟩
end Extensible

/-! ### 3. Idempotence of Identity Actions, Pseudoproduct Laws, and Extension Round-Trips -/

section ExtensionLaws
variable {C : Type u} (B : BiactionCategory C)
private theorem rightAct_rightAct_self_of_id (f e : B.identities) :
    B.rightAct (B.rightAct f.1 e) e = B.rightAct f.1 e := by
  rw [← B.tc1 f e, B.tc6, B.rightAct_self]
private theorem leftAct_leftAct_self_of_id (e f : B.identities) :
    B.leftAct e (B.leftAct e f.1) = B.leftAct e f.1 := by
  rw [B.tc1 e f, ← B.tc6, B.leftAct_self]
private theorem comp?_rightAct_ranOp_rightAct_of_isLMU_isTC4bPrime
    (hLMU : B.IsLMU) (h4b' : B.IsTC4bPrime) (y : C) (e : B.identities) :
    B.comp? (B.rightAct y e) (B.rightAct (B.ranOp (B.rightAct y e)) e) =
      some (B.rightAct (B.rightAct y e) e) := by
  let u := B.rightAct y e
  have hlmu : B.ranOp u = B.domOp (B.rightAct (B.ranOp u) e) := by
    have h0 := hLMU y e.1; rwa [B.domId_coe e, B.tc1 (B.ranId u) e] at h0
  have hdid : B.domId (B.rightAct (B.ranOp u) e) = B.ranId u := Subtype.ext hlmu.symm
  have hcomp := B.isTC4bPrime_iff.mp h4b' (B.comp?_self_ranOp u) e
  have hfst : B.rightAct u (B.domId (B.rightAct (B.ranOp u) e)) = u := by
    rw [hdid, B.rightAct_ranId]
  have hsnd : B.leftAct (B.ranId u) (B.ranOp u) = B.ranOp u := B.leftAct_self (B.ranId u)
  rwa [hfst, ← B.tc6, hsnd] at hcomp
private theorem comp?_leftAct_domOp_leftAct_of_isRMU_isTC4aPrime
    (hRMU : B.IsRMU) (h4a' : B.IsTC4aPrime) (e : B.identities) (y : C) :
    B.comp? (B.leftAct e (B.domOp (B.leftAct e y))) (B.leftAct e y) =
      some (B.leftAct e (B.leftAct e y)) := by
  let u := B.leftAct e y
  have hrmu : B.domOp u = B.ranOp (B.leftAct e (B.domOp u)) := by
    have h0 := hRMU e.1 y; rwa [B.ranId_coe e, ← B.tc1 e (B.domId u)] at h0
  have hrid : B.ranId (B.leftAct e (B.domOp u)) = B.domId u := Subtype.ext hrmu.symm
  have hcomp := B.isTC4aPrime_iff.mp h4a' (B.comp?_domOp_self u) e
  have hsnd : B.leftAct (B.ranId (B.leftAct e (B.domOp u))) u = u := by
    rw [hrid, B.leftAct_domId]
  have hfst : B.rightAct (B.domOp u) (B.domId u) = B.domOp u := B.rightAct_self (B.domId u)
  rwa [hsnd, B.tc6, hfst] at hcomp
/-- Under `(LMU)` and `(TC4L)`, $(x \mid e) \mid e = x \mid e$ for all $x \in C$ and $e \in C^0$. -/
theorem rightAct_rightAct_self_of_isLMU_isTC4L
    (hLMU : B.IsLMU) (hTC4L : B.IsTC4L) (x : C) (e : B.identities) :
    B.rightAct (B.rightAct x e) e = B.rightAct x e := by
  obtain ⟨_, h4b'⟩ := B.isTC4L_iff.mp hTC4L
  let s := B.rightAct x (B.domId (B.rightAct (B.ranOp x) e))
  let A := B.leftAct (B.ranId s) (B.ranOp x)
  have h1 : B.comp? s (B.rightAct A e) = some (B.rightAct x e) := by
    have hc := B.isTC4bPrime_iff.mp h4b' (B.comp?_self_ranOp x) e; rwa [← B.tc6] at hc
  have h3 : B.rightAct (B.rightAct A e) e = B.rightAct A e := by
    calc B.rightAct (B.rightAct (B.leftAct (B.ranId s) (B.ranId x).1) e) e
        = B.leftAct (B.ranId s) (B.rightAct (B.ranId x).1 e) := by
            rw [B.tc6, B.tc6, B.rightAct_rightAct_self_of_id]
      _ = B.rightAct A e := (B.tc6 (B.ranId s) e (B.ranOp x)).symm
  have h5x := B.comp?_rightAct_ranOp_rightAct_of_isLMU_isTC4bPrime hLMU h4b' x e
  have h5A := B.comp?_rightAct_ranOp_rightAct_of_isLMU_isTC4bPrime hLMU h4b' A e
  rw [B.ranOp_of_comp?_eq_some h1] at h5x; rw [h3] at h5A
  exact (B.comp?_assoc h5A h1 h1 h5x).symm
/-- Dual to `rightAct_rightAct_self_of_isLMU_isTC4L`: under `(RMU)` and `(TC4R)`,
$e \mid (e \mid x) = e \mid x$ for all $e \in C^0$ and $x \in C$. -/
theorem leftAct_leftAct_self_of_isRMU_isTC4R
    (hRMU : B.IsRMU) (hTC4R : B.IsTC4R) (e : B.identities) (x : C) :
    B.leftAct e (B.leftAct e x) = B.leftAct e x := by
  obtain ⟨h4a', _⟩ := B.isTC4R_iff.mp hTC4R
  let s := B.leftAct (B.ranId (B.leftAct e (B.domOp x))) x
  let A := B.rightAct (B.domOp x) (B.domId s)
  have h1 : B.comp? (B.leftAct e A) s = some (B.leftAct e x) := by
    have hc := B.isTC4aPrime_iff.mp h4a' (B.comp?_domOp_self x) e; rwa [B.tc6] at hc
  have h3 : B.leftAct e (B.leftAct e A) = B.leftAct e A := by
    calc B.leftAct e (B.leftAct e (B.rightAct (B.domId x).1 (B.domId s)))
        = B.rightAct (B.leftAct e (B.domId x).1) (B.domId s) := by
            rw [← B.tc6, ← B.tc6, B.leftAct_leftAct_self_of_id]
      _ = B.leftAct e A := B.tc6 e (B.domId s) (B.domOp x)
  have h5x := B.comp?_leftAct_domOp_leftAct_of_isRMU_isTC4aPrime hRMU h4a' e x
  have h5A := B.comp?_leftAct_domOp_leftAct_of_isRMU_isTC4aPrime hRMU h4a' e A
  rw [B.domOp_of_comp?_eq_some h1] at h5x; rw [h3] at h5A
  exact B.comp?_assoc h1 h5x h5A h1
/-- Under `(LMU)` and `(TC4L)`, $e \otimes_l x = e \mid x$ for all $e \in C^0$ and $x \in C$. -/
theorem leftPseudoproduct_left_id (hLMU : B.IsLMU) (hTC4L : B.IsTC4L)
    (e : B.identities) (x : C) : B.leftPseudoproduct hLMU e.1 x = B.leftAct e x := by
  have hc := B.isTC4a_iff.mp (B.isTC4L_iff.mp hTC4L).1 (B.comp?_domOp_self x) e
  have htc1 : B.leftAct e (B.domOp x) = B.rightAct e.1 (B.domId x) := B.tc1 e (B.domId x)
  rw [htc1] at hc
  exact Option.some.inj ((B.comp?_eq_some_leftPseudoproduct hLMU e.1 x).symm.trans hc)
/-- Under `(LMU)` and `(TC4L)`, $x \otimes_l e = x \mid e$ for all $x \in C$ and $e \in C^0$. -/
theorem leftPseudoproduct_right_id (hLMU : B.IsLMU) (hTC4L : B.IsTC4L)
    (x : C) (e : B.identities) : B.leftPseudoproduct hLMU x e.1 = B.rightAct x e := by
  have hc := B.comp?_rightAct_ranOp_rightAct_of_isLMU_isTC4bPrime hLMU
    (B.isTC4L_iff.mp hTC4L).2 x e
  rw [B.rightAct_rightAct_self_of_isLMU_isTC4L hLMU hTC4L x e] at hc
  have hpp := B.comp?_eq_some_leftPseudoproduct hLMU x e.1
  rw [B.domId_coe e, B.tc1 (B.ranId (B.rightAct x e)) e] at hpp
  exact Option.some.inj (hpp.symm.trans hc)
/-- Under `(LMU)`, $x \otimes_l y = x \circ y$ whenever $R(x) = D(y)$. -/
theorem leftPseudoproduct_eq_comp (hLMU : B.IsLMU) {x y : C} (h : B.ranOp x = B.domOp y) :
    B.leftPseudoproduct hLMU x y = B.comp x y h := by
  have hpp := B.comp?_eq_some_leftPseudoproduct hLMU x y
  have hdid : B.domId y = B.ranId x := Subtype.ext h.symm
  rw [hdid, B.rightAct_ranId, ← hdid, B.leftAct_domId] at hpp
  exact Option.some.inj (hpp.symm.trans (B.comp?_eq_some x y h))
/-- Under `(LMU)`, `B.comp? x y = some z` implies `B.leftPseudoproduct hLMU x y = z`. -/
theorem leftPseudoproduct_of_comp?_eq_some (hLMU : B.IsLMU) {x y z : C}
    (h : B.comp? x y = some z) : B.leftPseudoproduct hLMU x y = z := by
  obtain ⟨hrd, rfl⟩ := B.comp?_eq_some_iff.mp h; exact B.leftPseudoproduct_eq_comp hLMU hrd
/-- Precat law $D(x) \otimes_l x = x$ under `(LMU)`. -/
theorem leftPseudoproduct_domOp_self (hLMU : B.IsLMU) (x : C) :
    B.leftPseudoproduct hLMU (B.domOp x) x = x :=
  (B.leftPseudoproduct_eq_comp hLMU (B.ranOp_domOp x)).trans (B.comp_domOp_self x)
/-- Precat law $x \otimes_l R(x) = x$ under `(LMU)`. -/
theorem leftPseudoproduct_self_ranOp (hLMU : B.IsLMU) (x : C) :
    B.leftPseudoproduct hLMU x (B.ranOp x) = x :=
  (B.leftPseudoproduct_eq_comp hLMU (B.domOp_ranOp x).symm).trans (B.comp_self_ranOp x)
/-- Identity idempotence $e \otimes_l e = e$ for $e \in C^0$ under `(LMU)`. -/
theorem leftPseudoproduct_coe_identities_self (hLMU : B.IsLMU) (e : B.identities) :
    B.leftPseudoproduct hLMU e.1 e.1 = e.1 :=
  B.leftPseudoproduct_of_comp?_eq_some hLMU (B.comp?_coe_identities_self e)
/-- Precat law $D(x) \otimes_l D(x) = D(x)$ under `(LMU)`. -/
theorem leftPseudoproduct_domOp_domOp (hLMU : B.IsLMU) (x : C) :
    B.leftPseudoproduct hLMU (B.domOp x) (B.domOp x) = B.domOp x :=
  B.leftPseudoproduct_coe_identities_self hLMU (B.domId x)
/-- Cat-semigroup law `(CS6)` for $\otimes_l$ when $R(x) = D(y)$. -/
theorem domOp_ranOp_leftPseudoproduct_of_ranOp_eq_domOp (hLMU : B.IsLMU) {x y : C}
    (h : B.ranOp x = B.domOp y) : B.domOp (B.leftPseudoproduct hLMU x y) = B.domOp x ∧
      B.ranOp (B.leftPseudoproduct hLMU x y) = B.ranOp y := by
  rw [B.leftPseudoproduct_eq_comp hLMU h]; exact ⟨B.domOp_comp x y h, B.ranOp_comp x y h⟩
/-- Under `(LMU)` and `(TC4L)`, $\otimes_l$ satisfies the left match-up law prior to associativity.
-/
theorem ranOp_leftPseudoproduct_domOp_eq_domOp (hLMU : B.IsLMU) (hTC4L : B.IsTC4L) (s t : C) :
    B.ranOp (B.leftPseudoproduct hLMU s (B.domOp t)) =
      B.domOp (B.leftPseudoproduct hLMU (B.ranOp (B.leftPseudoproduct hLMU s (B.domOp t))) t) := by
  have h1 : B.leftPseudoproduct hLMU s (B.domOp t) = B.rightAct s (B.domId t) :=
    B.leftPseudoproduct_right_id hLMU hTC4L s (B.domId t)
  have h2 : B.leftPseudoproduct hLMU (B.ranOp (B.rightAct s (B.domId t))) t =
      B.leftAct (B.ranId (B.rightAct s (B.domId t))) t :=
    B.leftPseudoproduct_left_id hLMU hTC4L (B.ranId (B.rightAct s (B.domId t))) t
  rw [h1, h2]; exact hLMU s t
/-- Combined algebraic laws of $(C, \otimes_l, D, R)$ under `(LMU)` and `(TC4L)` without assuming
associativity of $\otimes_l$. -/
theorem leftPseudoproduct_laws_of_isLMU_isTC4L (hLMU : B.IsLMU) (hTC4L : B.IsTC4L) :
    (∀ (e : B.identities) (x : C), B.leftPseudoproduct hLMU e.1 x = B.leftAct e x) ∧
    (∀ (x : C) (e : B.identities), B.leftPseudoproduct hLMU x e.1 = B.rightAct x e) ∧
    (∀ {x y : C} (h : B.ranOp x = B.domOp y), B.leftPseudoproduct hLMU x y = B.comp x y h) ∧
    (∀ x : C, B.leftPseudoproduct hLMU (B.domOp x) x = x) ∧
    (∀ x : C, B.leftPseudoproduct hLMU x (B.ranOp x) = x) ∧
    (∀ x : C, B.leftPseudoproduct hLMU (B.domOp x) (B.domOp x) = B.domOp x) ∧
    (∀ x : C, B.domOp (B.ranOp x) = B.ranOp x) ∧ (∀ x : C, B.ranOp (B.domOp x) = B.domOp x) ∧
    (∀ {x y : C}, B.ranOp x = B.domOp y → B.domOp (B.leftPseudoproduct hLMU x y) = B.domOp x ∧
      B.ranOp (B.leftPseudoproduct hLMU x y) = B.ranOp y) ∧
    (∀ s t : C, B.ranOp (B.leftPseudoproduct hLMU s (B.domOp t)) =
      B.domOp (B.leftPseudoproduct hLMU (B.ranOp (B.leftPseudoproduct hLMU s (B.domOp t))) t)) :=
  ⟨B.leftPseudoproduct_left_id hLMU hTC4L, B.leftPseudoproduct_right_id hLMU hTC4L,
    B.leftPseudoproduct_eq_comp hLMU, B.leftPseudoproduct_domOp_self hLMU,
    B.leftPseudoproduct_self_ranOp hLMU, B.leftPseudoproduct_domOp_domOp hLMU, B.domOp_ranOp,
    B.ranOp_domOp, B.domOp_ranOp_leftPseudoproduct_of_ranOp_eq_domOp hLMU,
    B.ranOp_leftPseudoproduct_domOp_eq_domOp hLMU hTC4L⟩
/-- Dual to `leftPseudoproduct_left_id`: under `(RMU)` and `(TC4R)`, $e \otimes_r x = e \mid x$. -/
theorem rightPseudoproduct_left_id (hRMU : B.IsRMU) (hTC4R : B.IsTC4R)
    (e : B.identities) (x : C) : B.rightPseudoproduct hRMU e.1 x = B.leftAct e x := by
  have hc := B.comp?_leftAct_domOp_leftAct_of_isRMU_isTC4aPrime hRMU
    (B.isTC4R_iff.mp hTC4R).1 e x
  rw [B.leftAct_leftAct_self_of_isRMU_isTC4R hRMU hTC4R e x] at hc
  have hpp := B.comp?_eq_some_rightPseudoproduct hRMU e.1 x
  rw [B.ranId_coe e, ← B.tc1 e (B.domId (B.leftAct e x))] at hpp
  exact Option.some.inj (hpp.symm.trans hc)
/-- Dual to `leftPseudoproduct_right_id`: under `(RMU)` and `(TC4R)`, $x \otimes_r e = x \mid e$. -/
theorem rightPseudoproduct_right_id (hRMU : B.IsRMU) (hTC4R : B.IsTC4R)
    (x : C) (e : B.identities) : B.rightPseudoproduct hRMU x e.1 = B.rightAct x e := by
  have hc := B.isTC4b_iff.mp (B.isTC4R_iff.mp hTC4R).2 (B.comp?_self_ranOp x) e
  have htc1 : B.rightAct (B.ranOp x) e = B.leftAct (B.ranId x) e.1 := (B.tc1 (B.ranId x) e).symm
  rw [htc1] at hc
  exact Option.some.inj ((B.comp?_eq_some_rightPseudoproduct hRMU x e.1).symm.trans hc)
/-- Under `(RMU)`, $x \otimes_r y = x \circ y$ whenever $R(x) = D(y)$. -/
theorem rightPseudoproduct_eq_comp (hRMU : B.IsRMU) {x y : C} (h : B.ranOp x = B.domOp y) :
    B.rightPseudoproduct hRMU x y = B.comp x y h := by
  have hpp := B.comp?_eq_some_rightPseudoproduct hRMU x y
  have hrid : B.ranId x = B.domId y := Subtype.ext h
  rw [hrid, B.leftAct_domId, ← hrid, B.rightAct_ranId] at hpp
  exact Option.some.inj (hpp.symm.trans (B.comp?_eq_some x y h))
/-- Under `(RMU)`, `B.comp? x y = some z` implies `B.rightPseudoproduct hRMU x y = z`. -/
theorem rightPseudoproduct_of_comp?_eq_some (hRMU : B.IsRMU) {x y z : C}
    (h : B.comp? x y = some z) : B.rightPseudoproduct hRMU x y = z := by
  obtain ⟨hrd, rfl⟩ := B.comp?_eq_some_iff.mp h; exact B.rightPseudoproduct_eq_comp hRMU hrd
/-- Precat law $D(x) \otimes_r x = x$ under `(RMU)`. -/
theorem rightPseudoproduct_domOp_self (hRMU : B.IsRMU) (x : C) :
    B.rightPseudoproduct hRMU (B.domOp x) x = x :=
  (B.rightPseudoproduct_eq_comp hRMU (B.ranOp_domOp x)).trans (B.comp_domOp_self x)
/-- Precat law $x \otimes_r R(x) = x$ under `(RMU)`. -/
theorem rightPseudoproduct_self_ranOp (hRMU : B.IsRMU) (x : C) :
    B.rightPseudoproduct hRMU x (B.ranOp x) = x :=
  (B.rightPseudoproduct_eq_comp hRMU (B.domOp_ranOp x).symm).trans (B.comp_self_ranOp x)
/-- Identity idempotence $e \otimes_r e = e$ for $e \in C^0$ under `(RMU)`. -/
theorem rightPseudoproduct_coe_identities_self (hRMU : B.IsRMU) (e : B.identities) :
    B.rightPseudoproduct hRMU e.1 e.1 = e.1 :=
  B.rightPseudoproduct_of_comp?_eq_some hRMU (B.comp?_coe_identities_self e)
/-- Precat law $D(x) \otimes_r D(x) = D(x)$ under `(RMU)`. -/
theorem rightPseudoproduct_domOp_domOp (hRMU : B.IsRMU) (x : C) :
    B.rightPseudoproduct hRMU (B.domOp x) (B.domOp x) = B.domOp x :=
  B.rightPseudoproduct_coe_identities_self hRMU (B.domId x)
/-- Cat-semigroup law `(CS6)` for $\otimes_r$ when $R(x) = D(y)$. -/
theorem domOp_ranOp_rightPseudoproduct_of_ranOp_eq_domOp (hRMU : B.IsRMU) {x y : C}
    (h : B.ranOp x = B.domOp y) : B.domOp (B.rightPseudoproduct hRMU x y) = B.domOp x ∧
      B.ranOp (B.rightPseudoproduct hRMU x y) = B.ranOp y := by
  rw [B.rightPseudoproduct_eq_comp hRMU h]; exact ⟨B.domOp_comp x y h, B.ranOp_comp x y h⟩
/-- Under `(RMU)` and `(TC4R)`, $\otimes_r$ satisfies the right match-up law prior to
associativity. -/
theorem domOp_rightPseudoproduct_ranOp_eq_ranOp (hRMU : B.IsRMU) (hTC4R : B.IsTC4R) (s t : C) :
    B.domOp (B.rightPseudoproduct hRMU (B.ranOp s) t) =
      B.ranOp (B.rightPseudoproduct hRMU s (B.domOp (B.rightPseudoproduct hRMU (B.ranOp s) t))) :=
  by
  have h1 : B.rightPseudoproduct hRMU (B.ranOp s) t = B.leftAct (B.ranId s) t :=
    B.rightPseudoproduct_left_id hRMU hTC4R (B.ranId s) t
  have h2 : B.rightPseudoproduct hRMU s (B.domOp (B.leftAct (B.ranId s) t)) =
      B.rightAct s (B.domId (B.leftAct (B.ranId s) t)) :=
    B.rightPseudoproduct_right_id hRMU hTC4R s (B.domId (B.leftAct (B.ranId s) t))
  rw [h1, h2]; exact hRMU s t
/-- Dual combined algebraic laws of $(C, \otimes_r, D, R)$ under `(RMU)` and `(TC4R)` without
assuming associativity of $\otimes_r$. -/
theorem rightPseudoproduct_laws_of_isRMU_isTC4R (hRMU : B.IsRMU) (hTC4R : B.IsTC4R) :
    (∀ (e : B.identities) (x : C), B.rightPseudoproduct hRMU e.1 x = B.leftAct e x) ∧
    (∀ (x : C) (e : B.identities), B.rightPseudoproduct hRMU x e.1 = B.rightAct x e) ∧
    (∀ {x y : C} (h : B.ranOp x = B.domOp y), B.rightPseudoproduct hRMU x y = B.comp x y h) ∧
    (∀ x : C, B.rightPseudoproduct hRMU (B.domOp x) x = x) ∧
    (∀ x : C, B.rightPseudoproduct hRMU x (B.ranOp x) = x) ∧
    (∀ x : C, B.rightPseudoproduct hRMU (B.domOp x) (B.domOp x) = B.domOp x) ∧
    (∀ x : C, B.domOp (B.ranOp x) = B.ranOp x) ∧ (∀ x : C, B.ranOp (B.domOp x) = B.domOp x) ∧
    (∀ {x y : C}, B.ranOp x = B.domOp y → B.domOp (B.rightPseudoproduct hRMU x y) = B.domOp x ∧
      B.ranOp (B.rightPseudoproduct hRMU x y) = B.ranOp y) ∧
    (∀ s t : C, B.domOp (B.rightPseudoproduct hRMU (B.ranOp s) t) =
      B.ranOp
        (B.rightPseudoproduct hRMU s (B.domOp (B.rightPseudoproduct hRMU (B.ranOp s) t)))) :=
  ⟨B.rightPseudoproduct_left_id hRMU hTC4R, B.rightPseudoproduct_right_id hRMU hTC4R,
    B.rightPseudoproduct_eq_comp hRMU, B.rightPseudoproduct_domOp_self hRMU,
    B.rightPseudoproduct_self_ranOp hRMU, B.rightPseudoproduct_domOp_domOp hRMU, B.domOp_ranOp,
    B.ranOp_domOp, B.domOp_ranOp_rightPseudoproduct_of_ranOp_eq_domOp hRMU,
    B.domOp_rightPseudoproduct_ranOp_eq_ranOp hRMU hTC4R⟩
/-- Under `(LMU)` and associativity of $\otimes_l$, `B.leftExtensionBiunary` is a precat-semigroup.
-/
theorem isPrecatSemigroup_leftExtensionBiunary (hLMU : B.IsLMU)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    @IsPrecatSemigroup C (B.leftExtensionBiunary hLMU hAssoc) :=
  let _inst := B.leftExtensionBiunary hLMU hAssoc
  { domOp_mul_self := B.leftPseudoproduct_domOp_self hLMU
    mul_ranOp_self := B.leftPseudoproduct_self_ranOp hLMU
    domOp_mul_domOp_self := B.leftPseudoproduct_domOp_domOp hLMU
    domOp_ranOp := B.domOp_ranOp, ranOp_domOp := B.ranOp_domOp }
/-- Under `(LMU)` and associativity of $\otimes_l$, `B.leftExtensionBiunary` is a cat-semigroup. -/
theorem isCatSemigroup_leftExtensionBiunary (hLMU : B.IsLMU)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    @IsCatSemigroup C (B.leftExtensionBiunary hLMU hAssoc) :=
  let _inst := B.leftExtensionBiunary hLMU hAssoc
  { toIsPrecatSemigroup := B.isPrecatSemigroup_leftExtensionBiunary hLMU hAssoc
    domOp_ranOp_mul := fun h ↦ B.domOp_ranOp_leftPseudoproduct_of_ranOp_eq_domOp hLMU h }
/-- Under `(LMU)`, `(TC4L)`, and associativity of $\otimes_l$, `B.leftExtensionBiunary` satisfies
`IsLeftMatchUp`. -/
theorem isLeftMatchUp_leftExtensionBiunary (hLMU : B.IsLMU) (hTC4L : B.IsTC4L)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    @IsLeftMatchUp C (B.leftExtensionBiunary hLMU hAssoc) :=
  let _inst := B.leftExtensionBiunary hLMU hAssoc
  { toIsPrecatSemigroup := B.isPrecatSemigroup_leftExtensionBiunary hLMU hAssoc
    ranOp_mul_domOp_eq_domOp := B.ranOp_leftPseudoproduct_domOp_eq_domOp hLMU hTC4L }
/-- Round-trip identity ${\mathcal C}({\mathcal S}(B)) = B$ under `(LMU)`, `(TC4L)`, and
associativity of $\otimes_l$. -/
theorem ofCatSemigroup_leftExtensionBiunary_eq (hLMU : B.IsLMU) (hTC4L : B.IsTC4L)
    (hAssoc : B.IsLeftPseudoproductAssoc hLMU) :
    @BiactionCategory.ofCatSemigroup C (B.leftExtensionBiunary hLMU hAssoc)
      (B.isCatSemigroup_leftExtensionBiunary hLMU hAssoc) = B := by
  let inst := B.leftExtensionBiunary hLMU hAssoc
  refine BiactionCategory.ext (funext fun x ↦ funext fun y ↦ ?_) rfl rfl
    (fun e _ he₂ a ↦ B.leftPseudoproduct_left_id hLMU hTC4L ⟨e, he₂⟩ a)
    (fun a e _ he₂ ↦ B.leftPseudoproduct_right_id hLMU hTC4L a ⟨e, he₂⟩)
  by_cases h : B.ranOp x = B.domOp y
  · exact (@restrictedComp?_of_eq C inst x y h).trans
      ((congrArg some (B.leftPseudoproduct_eq_comp hLMU h)).trans (B.comp?_eq_some x y h).symm)
  · exact (@restrictedComp?_of_ne C inst x y h).trans (B.comp?_eq_none_iff.mpr h).symm
/-- Under `(RMU)` and associativity of $\otimes_r$, `B.rightExtensionBiunary` is a precat-semigroup.
-/
theorem isPrecatSemigroup_rightExtensionBiunary (hRMU : B.IsRMU)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    @IsPrecatSemigroup C (B.rightExtensionBiunary hRMU hAssoc) :=
  let _inst := B.rightExtensionBiunary hRMU hAssoc
  { domOp_mul_self := B.rightPseudoproduct_domOp_self hRMU
    mul_ranOp_self := B.rightPseudoproduct_self_ranOp hRMU
    domOp_mul_domOp_self := B.rightPseudoproduct_domOp_domOp hRMU
    domOp_ranOp := B.domOp_ranOp, ranOp_domOp := B.ranOp_domOp }
/-- Under `(RMU)` and associativity of $\otimes_r$, `B.rightExtensionBiunary` is a cat-semigroup. -/
theorem isCatSemigroup_rightExtensionBiunary (hRMU : B.IsRMU)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    @IsCatSemigroup C (B.rightExtensionBiunary hRMU hAssoc) :=
  let _inst := B.rightExtensionBiunary hRMU hAssoc
  { toIsPrecatSemigroup := B.isPrecatSemigroup_rightExtensionBiunary hRMU hAssoc
    domOp_ranOp_mul := fun h ↦ B.domOp_ranOp_rightPseudoproduct_of_ranOp_eq_domOp hRMU h }
/-- Under `(RMU)`, `(TC4R)`, and associativity of $\otimes_r$, `B.rightExtensionBiunary` satisfies
`IsRightMatchUp`. -/
theorem isRightMatchUp_rightExtensionBiunary (hRMU : B.IsRMU) (hTC4R : B.IsTC4R)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    @IsRightMatchUp C (B.rightExtensionBiunary hRMU hAssoc) :=
  let _inst := B.rightExtensionBiunary hRMU hAssoc
  { toIsPrecatSemigroup := B.isPrecatSemigroup_rightExtensionBiunary hRMU hAssoc
    domOp_ranOp_mul_eq_ranOp := B.domOp_rightPseudoproduct_ranOp_eq_ranOp hRMU hTC4R }
/-- Dual round-trip identity for `B.rightExtensionBiunary` under `(RMU)`, `(TC4R)`, and
associativity of $\otimes_r$. -/
theorem ofCatSemigroup_rightExtensionBiunary_eq (hRMU : B.IsRMU) (hTC4R : B.IsTC4R)
    (hAssoc : B.IsRightPseudoproductAssoc hRMU) :
    @BiactionCategory.ofCatSemigroup C (B.rightExtensionBiunary hRMU hAssoc)
      (B.isCatSemigroup_rightExtensionBiunary hRMU hAssoc) = B := by
  let inst := B.rightExtensionBiunary hRMU hAssoc
  refine BiactionCategory.ext (funext fun x ↦ funext fun y ↦ ?_) rfl rfl
    (fun e _ he₂ a ↦ B.rightPseudoproduct_left_id hRMU hTC4R ⟨e, he₂⟩ a)
    (fun a e _ he₂ ↦ B.rightPseudoproduct_right_id hRMU hTC4R a ⟨e, he₂⟩)
  by_cases h : B.ranOp x = B.domOp y
  · exact (@restrictedComp?_of_eq C inst x y h).trans
      ((congrArg some (B.rightPseudoproduct_eq_comp hRMU h)).trans (B.comp?_eq_some x y h).symm)
  · exact (@restrictedComp?_of_ne C inst x y h).trans (B.comp?_eq_none_iff.mpr h).symm
end ExtensionLaws
end BiactionCategory

namespace BiactionFunctor
section PseudoproductPreservation
variable {α : Type u} {β : Type v} {γ : Type w}
  {B₁ : BiactionCategory α} {B₂ : BiactionCategory β} {B₃ : BiactionCategory γ}
/-- Every `BiactionFunctor` between `(LMU)` categories with biaction preserves `leftPseudoproduct`.
-/
theorem map_leftPseudoproduct (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsLMU) (h₂ : B₂.IsLMU) (s t : α) :
    F (B₁.leftPseudoproduct h₁ s t) = B₂.leftPseudoproduct h₂ (F s) (F t) := by
  have hc := F.map_comp? (B₁.comp?_eq_some_leftPseudoproduct h₁ s t)
  rw [F.map_rightAct, F.map_leftAct, F.mapId_ranId, F.map_rightAct, F.mapId_domId] at hc
  exact Option.some.inj (hc.symm.trans (B₂.comp?_eq_some_leftPseudoproduct h₂ (F s) (F t)))
/-- Induced `BiunaryHom` between left extensions from a `BiactionFunctor`. -/
def toLeftExtensionBiunaryHom (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsLMU) (ha₁ : B₁.IsLeftPseudoproductAssoc h₁)
    (h₂ : B₂.IsLMU) (ha₂ : B₂.IsLeftPseudoproductAssoc h₂) :
    @BiunaryHom α β (B₁.leftExtensionBiunary h₁ ha₁)
      (B₂.leftExtensionBiunary h₂ ha₂) :=
  let _i₁ := B₁.leftExtensionBiunary h₁ ha₁; let _i₂ := B₂.leftExtensionBiunary h₂ ha₂
  { toFun := F, map_mul' := F.map_leftPseudoproduct h₁ h₂
    map_domOp' := F.map_domOp, map_ranOp' := F.map_ranOp }
@[simp, grind =] theorem toLeftExtensionBiunaryHom_apply (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsLMU) (ha₁ : B₁.IsLeftPseudoproductAssoc h₁)
    (h₂ : B₂.IsLMU) (ha₂ : B₂.IsLeftPseudoproductAssoc h₂) (x : α) :
    F.toLeftExtensionBiunaryHom h₁ ha₁ h₂ ha₂ x = F x := rfl
@[simp, grind =] theorem toLeftExtensionBiunaryHom_id
    (h₁ : B₁.IsLMU) (ha₁ : B₁.IsLeftPseudoproductAssoc h₁) :
    (BiactionFunctor.id B₁).toLeftExtensionBiunaryHom h₁ ha₁ h₁ ha₁ =
      @BiunaryHom.id α (B₁.leftExtensionBiunary h₁ ha₁) :=
  let _i₁ := B₁.leftExtensionBiunary h₁ ha₁; BiunaryHom.ext fun _ ↦ rfl
@[grind =] theorem toLeftExtensionBiunaryHom_comp
    (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsLMU) (ha₁ : B₁.IsLeftPseudoproductAssoc h₁)
    (h₂ : B₂.IsLMU) (ha₂ : B₂.IsLeftPseudoproductAssoc h₂)
    (h₃ : B₃.IsLMU) (ha₃ : B₃.IsLeftPseudoproductAssoc h₃) :
    (G.comp F).toLeftExtensionBiunaryHom h₁ ha₁ h₃ ha₃ =
      @BiunaryHom.comp α β γ
        (B₁.leftExtensionBiunary h₁ ha₁) (B₂.leftExtensionBiunary h₂ ha₂)
        (B₃.leftExtensionBiunary h₃ ha₃)
        (G.toLeftExtensionBiunaryHom h₂ ha₂ h₃ ha₃)
        (F.toLeftExtensionBiunaryHom h₁ ha₁ h₂ ha₂) :=
  let _i₁ := B₁.leftExtensionBiunary h₁ ha₁; let _i₂ := B₂.leftExtensionBiunary h₂ ha₂
  let _i₃ := B₃.leftExtensionBiunary h₃ ha₃; BiunaryHom.ext fun _ ↦ rfl
/-- Dual to `map_leftPseudoproduct`: every `BiactionFunctor` preserves `rightPseudoproduct`. -/
theorem map_rightPseudoproduct (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsRMU) (h₂ : B₂.IsRMU) (s t : α) :
    F (B₁.rightPseudoproduct h₁ s t) = B₂.rightPseudoproduct h₂ (F s) (F t) := by
  have hc := F.map_comp? (B₁.comp?_eq_some_rightPseudoproduct h₁ s t)
  rw [F.map_rightAct, F.map_leftAct, F.mapId_domId, F.map_leftAct, F.mapId_ranId] at hc
  exact Option.some.inj (hc.symm.trans (B₂.comp?_eq_some_rightPseudoproduct h₂ (F s) (F t)))
/-- Induced `Papers.arxiv_2305_08064.BiunaryHom` between right extensions from a
`BiactionFunctor`. -/
def toRightExtensionBiunaryHom (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsRMU) (ha₁ : B₁.IsRightPseudoproductAssoc h₁)
    (h₂ : B₂.IsRMU) (ha₂ : B₂.IsRightPseudoproductAssoc h₂) :
    @BiunaryHom α β (B₁.rightExtensionBiunary h₁ ha₁)
      (B₂.rightExtensionBiunary h₂ ha₂) :=
  let _i₁ := B₁.rightExtensionBiunary h₁ ha₁; let _i₂ := B₂.rightExtensionBiunary h₂ ha₂
  { toFun := F, map_mul' := F.map_rightPseudoproduct h₁ h₂
    map_domOp' := F.map_domOp, map_ranOp' := F.map_ranOp }
@[simp, grind =] theorem toRightExtensionBiunaryHom_apply (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsRMU) (ha₁ : B₁.IsRightPseudoproductAssoc h₁)
    (h₂ : B₂.IsRMU) (ha₂ : B₂.IsRightPseudoproductAssoc h₂) (x : α) :
    F.toRightExtensionBiunaryHom h₁ ha₁ h₂ ha₂ x = F x := rfl
end PseudoproductPreservation
end BiactionFunctor

/-! ### 4. Three-Element Category with Biaction Having Non-Associative Pseudoproducts -/

/-- Three-element carrier `{s, e, f}` of a category with biaction satisfying `(TC4)` (and hence
`(LMU)`, `(RMU)`, `(TC4L)`, and `(TC4R)`) in which $\otimes_l$ and $\otimes_r$ are not associative.
-/
inductive NotAssocBiactionElem : Type
  /-- Non-identity endomorphism `s` at `f` satisfying `D(s) = R(s) = f` and `s ∘ s = f`. -/
  | s
  /-- Isolated identity `e` with `D(e) = R(e) = e`. -/
  | e
  /-- Identity `f` with `D(f) = R(f) = f`. -/
  | f
  deriving DecidableEq

section NotAssocCounterexample
/-- Domain/range map on `NotAssocBiactionElem`: `e ↦ e`, `f ↦ f`, `s ↦ f`. -/
def NotAssocBiactionElem.domRan : NotAssocBiactionElem → NotAssocBiactionElem
  | .e => .e | _ => .f
/-- Partial composition on `NotAssocBiactionElem` (`e ∘ e = e`, `f ∘ f = f`, `f ∘ s = s ∘ f = s`,
`s ∘ s = f`). -/
def NotAssocBiactionElem.comp? :
    NotAssocBiactionElem → NotAssocBiactionElem → Option NotAssocBiactionElem
  | .e, .e => some .e | .f, .f => some .f | .f, .s => some .s
  | .s, .f => some .s | .s, .s => some .f | _, _ => none
/-- Left action table on `NotAssocBiactionElem`: `e | x = e`, `f | s = s`, `f | e = f | f = f`. -/
def NotAssocBiactionElem.leftActAux :
    NotAssocBiactionElem → NotAssocBiactionElem → NotAssocBiactionElem
  | .e, _ => .e | _, .s => .s | _, _ => .f
/-- Object-free category structure on `NotAssocBiactionElem`. -/
def notAssocObjectFreeCategory : ObjectFreeCategory NotAssocBiactionElem where
  comp? := NotAssocBiactionElem.comp?
  domOp := NotAssocBiactionElem.domRan
  ranOp := NotAssocBiactionElem.domRan
  comp?_domOp_self := by rintro ⟨⟩ <;> rfl
  comp?_self_ranOp := by rintro ⟨⟩ <;> rfl
  ranOp_domOp := by rintro ⟨⟩ <;> rfl
  domOp_ranOp := by rintro ⟨⟩ <;> rfl
  isSome_comp?_iff := by rintro ⟨⟩ ⟨⟩ <;> decide
  domOp_ranOp_of_comp?_eq_some := by rintro ⟨⟩ ⟨⟩ ⟨⟩ h <;> cases h <;> exact ⟨rfl, rfl⟩
  comp?_assoc := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ _ _ _ _ hyz hxyz₁ hxy hxyz₂ <;>
      cases hyz <;> cases hxyz₁ <;> cases hxy <;> cases hxyz₂ <;> rfl
/-- Three-element category with biaction `{s, e, f}` witnessing that `(TC4)` (and hence `(LMU)` and
`(TC4L)`) does not imply associativity of $\otimes_l$ or $\otimes_r$. -/
def notAssocBiactionCategory : BiactionCategory NotAssocBiactionElem where
  toObjectFreeCategory := notAssocObjectFreeCategory
  leftAct u x := u.1.leftActAux x
  rightAct x _ := x
  tc1 := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩; change u.domRan = u at hu; change v.domRan = v at hv
    cases u <;> cases v <;> cases hu <;> cases hv <;> rfl
  tc2_left := by rintro ⟨⟩ <;> rfl
  tc2_right _ := rfl
  tc6 _ _ _ := rfl
/-- `notAssocBiactionCategory` satisfies `(TC4)`. -/
theorem isTC4_notAssocBiactionCategory : notAssocBiactionCategory.IsTC4 :=
  notAssocBiactionCategory.isTC4_iff.mpr
    ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ hab ⟨⟨⟩, _⟩ <;> cases hab <;> rfl,
     by rintro ⟨⟩ ⟨⟩ ⟨⟩ hab ⟨⟨⟩, _⟩ <;> cases hab <;> rfl⟩
/-- `notAssocBiactionCategory` satisfies `(LMU)`. -/
theorem isLMU_notAssocBiactionCategory : notAssocBiactionCategory.IsLMU :=
  isTC4_notAssocBiactionCategory.isLMU
/-- `notAssocBiactionCategory` satisfies `(RMU)`. -/
theorem isRMU_notAssocBiactionCategory : notAssocBiactionCategory.IsRMU :=
  isTC4_notAssocBiactionCategory.isRMU
/-- `notAssocBiactionCategory` satisfies `(TC4L)`. -/
theorem isTC4L_notAssocBiactionCategory : notAssocBiactionCategory.IsTC4L :=
  isTC4_notAssocBiactionCategory.isTC4L
/-- `notAssocBiactionCategory` satisfies `(TC4R)`. -/
theorem isTC4R_notAssocBiactionCategory : notAssocBiactionCategory.IsTC4R :=
  isTC4_notAssocBiactionCategory.isTC4R
/-- In `notAssocBiactionCategory`, $(s \otimes_l e) \otimes_l s = f$. -/
theorem notAssocBiactionCategory_leftPseudoproduct_left :
    notAssocBiactionCategory.leftPseudoproduct isLMU_notAssocBiactionCategory
      (notAssocBiactionCategory.leftPseudoproduct isLMU_notAssocBiactionCategory .s .e) .s = .f :=
  rfl
/-- In `notAssocBiactionCategory`, $s \otimes_l (e \otimes_l s) = s$. -/
theorem notAssocBiactionCategory_leftPseudoproduct_right :
    notAssocBiactionCategory.leftPseudoproduct isLMU_notAssocBiactionCategory
      .s (notAssocBiactionCategory.leftPseudoproduct isLMU_notAssocBiactionCategory .e .s) = .s :=
  rfl
/-- The left pseudoproduct on `notAssocBiactionCategory` is not associative. -/
theorem not_isLeftPseudoproductAssoc_notAssocBiactionCategory :
    ¬ notAssocBiactionCategory.IsLeftPseudoproductAssoc isLMU_notAssocBiactionCategory :=
  fun h ↦ by cases h .s .e .s
/-- The right pseudoproduct on `notAssocBiactionCategory` is not associative. -/
theorem not_isRightPseudoproductAssoc_notAssocBiactionCategory :
    ¬ notAssocBiactionCategory.IsRightPseudoproductAssoc isRMU_notAssocBiactionCategory :=
  fun h ↦ by cases h .s .e .s
end NotAssocCounterexample

/-! ### 5. General ESN Category Isomorphism and Full-Subcategory Restriction -/

/-- Bundled object of the category of cat-semigroups satisfying the left match-up condition. -/
structure CatSemigroupLeftMatchUpObj : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Biunary semigroup structure on `carrier`. -/
  [biunary : BiunarySemigroup carrier]
  /-- Cat-semigroup axioms on `carrier`. -/
  [isCat : IsCatSemigroup carrier]
  /-- Left match-up condition on `carrier`. -/
  [isLeftMatchUp : IsLeftMatchUp carrier]

namespace CatSemigroupLeftMatchUpObj
instance instBiunarySemigroupCarrier {X : CatSemigroupLeftMatchUpObj.{u}} :
    BiunarySemigroup X.carrier := X.biunary
instance instIsCatSemigroupCarrier {X : CatSemigroupLeftMatchUpObj.{u}} :
    IsCatSemigroup X.carrier := X.isCat
instance instIsLeftMatchUpCarrier {X : CatSemigroupLeftMatchUpObj.{u}} :
    IsLeftMatchUp X.carrier := X.isLeftMatchUp
/-- Equality of `CatSemigroupLeftMatchUpObj` objects over `S` from equality of `BiunarySemigroup`.
-/
theorem mk_eq_of_biunary_eq {S : Type u} {b₁ b₂ : BiunarySemigroup S}
    {c₁ : @IsCatSemigroup S b₁} {c₂ : @IsCatSemigroup S b₂}
    {m₁ : @IsLeftMatchUp S b₁} {m₂ : @IsLeftMatchUp S b₂} (hb : b₁ = b₂) :
    CatSemigroupLeftMatchUpObj.mk (carrier := S) (biunary := b₁) (isCat := c₁) (isLeftMatchUp := m₁)
      = CatSemigroupLeftMatchUpObj.mk (carrier := S) (biunary := b₂) (isCat := c₂)
          (isLeftMatchUp := m₂) := by subst hb; rfl
/-- `LargeCategory` instance on `CatSemigroupLeftMatchUpObj` with
`Papers.arxiv_2305_08064.BiunaryHom` morphisms.
-/
instance instLargeCategory : LargeCategory.{u} CatSemigroupLeftMatchUpObj.{u} where
  Hom X Y := BiunaryHom X.carrier Y.carrier
  id X := BiunaryHom.id X.carrier
  comp f g := g.comp f
  id_comp f := f.comp_id
  comp_id f := f.id_comp
  assoc _ _ _ := rfl
/-- `FunLike` coercion on morphisms in `CatSemigroupLeftMatchUpObj`. -/
instance instFunLikeHom (X Y : CatSemigroupLeftMatchUpObj.{u}) :
    FunLike (X ⟶ Y) X.carrier Y.carrier := BiunaryHom.instFunLike
@[simp, grind =] theorem id_apply (X : CatSemigroupLeftMatchUpObj.{u}) (x : X.carrier) :
    (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] theorem comp_apply {X Y Z : CatSemigroupLeftMatchUpObj.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) : (f ≫ g) x = g (f x) := rfl
private theorem apply_eqToHom_of_biunary_eq {S : Type u} {b₁ b₂ : BiunarySemigroup S}
    {c₁ : @IsCatSemigroup S b₁} {c₂ : @IsCatSemigroup S b₂}
    {m₁ : @IsLeftMatchUp S b₁} {m₂ : @IsLeftMatchUp S b₂} (hb : b₁ = b₂)
    (h : @CatSemigroupLeftMatchUpObj.mk S b₁ c₁ m₁ = @CatSemigroupLeftMatchUpObj.mk S b₂ c₂ m₂)
    (x : S) : (eqToHom h) x = x := by subst hb; cases h; rfl
/-- Non-degenerate concrete inhabitant $PT(\mathrm{Bool})$ of `CatSemigroupLeftMatchUpObj`. -/
noncomputable def ofPartialFnBool : CatSemigroupLeftMatchUpObj.{0} :=
  { carrier := PartialFnBiunary Bool }
end CatSemigroupLeftMatchUpObj

/-- Bundled object of the category of categories with biaction satisfying `(LMU)`, `(TC4L)`, and
associativity of the left pseudoproduct $\otimes_l$. -/
structure BiactionCatLMUTC4LAssocObj : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Category with biaction structure on `carrier`. -/
  str : BiactionCategory carrier
  /-- Satisfaction of `(LMU)`. -/
  isLMU : str.IsLMU
  /-- Satisfaction of `(TC4L)`. -/
  isTC4L : str.IsTC4L
  /-- Associativity of the left pseudoproduct $\otimes_l$. -/
  isAssoc : str.IsLeftPseudoproductAssoc isLMU

namespace BiactionCatLMUTC4LAssocObj
/-- Equality of `BiactionCatLMUTC4LAssocObj` objects over `C` from equality of `BiactionCategory`.
-/
theorem mk_eq_of_str_eq {C : Type u} {B₁ B₂ : BiactionCategory C}
    {l₁ : B₁.IsLMU} {l₂ : B₂.IsLMU} {t₁ : B₁.IsTC4L} {t₂ : B₂.IsTC4L}
    {a₁ : B₁.IsLeftPseudoproductAssoc l₁} {a₂ : B₂.IsLeftPseudoproductAssoc l₂} (hB : B₁ = B₂) :
    BiactionCatLMUTC4LAssocObj.mk C B₁ l₁ t₁ a₁ =
      BiactionCatLMUTC4LAssocObj.mk C B₂ l₂ t₂ a₂ := by subst hB; rfl
/-- `LargeCategory` instance on `BiactionCatLMUTC4LAssocObj` with `BiactionFunctor`s as morphisms.
-/
instance instLargeCategory : LargeCategory.{u} BiactionCatLMUTC4LAssocObj.{u} where
  Hom X Y := BiactionFunctor X.str Y.str
  id X := BiactionFunctor.id X.str
  comp f g := g.comp f
  id_comp f := f.comp_id
  comp_id f := f.id_comp
  assoc _ _ _ := rfl
/-- `FunLike` coercion on morphisms in `BiactionCatLMUTC4LAssocObj`. -/
instance instFunLikeHom (X Y : BiactionCatLMUTC4LAssocObj.{u}) :
    FunLike (X ⟶ Y) X.carrier Y.carrier := BiactionFunctor.instFunLike
@[simp, grind =] theorem id_apply (X : BiactionCatLMUTC4LAssocObj.{u}) (x : X.carrier) :
    (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] theorem comp_apply {X Y Z : BiactionCatLMUTC4LAssocObj.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) : (f ≫ g) x = g (f x) := rfl
private theorem apply_eqToHom_of_str_eq {C : Type u} {B₁ B₂ : BiactionCategory C}
    {l₁ : B₁.IsLMU} {l₂ : B₂.IsLMU} {t₁ : B₁.IsTC4L} {t₂ : B₂.IsTC4L}
    {a₁ : B₁.IsLeftPseudoproductAssoc l₁} {a₂ : B₂.IsLeftPseudoproductAssoc l₂} (hB : B₁ = B₂)
    (h : BiactionCatLMUTC4LAssocObj.mk C B₁ l₁ t₁ a₁ =
      BiactionCatLMUTC4LAssocObj.mk C B₂ l₂ t₂ a₂) (x : C) : (eqToHom h) x = x := by
  subst hB; cases h; rfl
/-- Non-degenerate concrete inhabitant ${\mathcal C}(PT(\mathrm{Bool}))$ of
`BiactionCatLMUTC4LAssocObj`. -/
noncomputable def ofPartialFnBool : BiactionCatLMUTC4LAssocObj.{0} :=
  { carrier := PartialFnBiunary Bool
    str := BiactionCategory.ofCatSemigroup (PartialFnBiunary Bool)
    isLMU := BiactionCategory.isLMU_ofCatSemigroup_of_isLeftMatchUp _
    isTC4L := BiactionCategory.isTC4L_ofCatSemigroup_of_isLeftMatchUp _
    isAssoc := BiactionCategory.isLeftPseudoproductAssoc_ofCatSemigroup _ }
end BiactionCatLMUTC4LAssocObj

section BaseESNIso
/-- The functor ${\mathcal C} : \mathrm{CatSemigroupLeftMatchUpObj} \to
\mathrm{BiactionCatLMUTC4LAssocObj}$ sending `S` to `BiactionCategory.ofCatSemigroup S`. -/
noncomputable def toBiactionCatFunctor :
    CatSemigroupLeftMatchUpObj.{u} ⥤ BiactionCatLMUTC4LAssocObj.{u} where
  obj X := { carrier := X.carrier, str := BiactionCategory.ofCatSemigroup X.carrier
             isLMU := BiactionCategory.isLMU_ofCatSemigroup_of_isLeftMatchUp X.carrier
             isTC4L := BiactionCategory.isTC4L_ofCatSemigroup_of_isLeftMatchUp X.carrier
             isAssoc := BiactionCategory.isLeftPseudoproductAssoc_ofCatSemigroup _ }
  map f := BiactionFunctor.ofBiunaryHom f
  map_id X := BiactionFunctor.ofBiunaryHom_id X.carrier
  map_comp f g := BiactionFunctor.ofBiunaryHom_comp g f
@[grind =] theorem toBiactionCatFunctor_obj_carrier (X : CatSemigroupLeftMatchUpObj.{u}) :
    (toBiactionCatFunctor.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem toBiactionCatFunctor_obj_str (X : CatSemigroupLeftMatchUpObj.{u}) :
    (toBiactionCatFunctor.obj X).str = BiactionCategory.ofCatSemigroup X.carrier := rfl
@[simp, grind =] theorem toBiactionCatFunctor_map_apply {X Y : CatSemigroupLeftMatchUpObj.{u}}
    (f : X ⟶ Y) (x : X.carrier) : (toBiactionCatFunctor.map f) x = f x := rfl
/-- The left-extension functor ${\mathcal S} : \mathrm{BiactionCatLMUTC4LAssocObj} \to
\mathrm{CatSemigroupLeftMatchUpObj}$ sending `B` to `B.leftExtensionBiunary`. -/
def toCatSemigroupFunctor :
    BiactionCatLMUTC4LAssocObj.{u} ⥤ CatSemigroupLeftMatchUpObj.{u} where
  obj X := { carrier := X.carrier, biunary := X.str.leftExtensionBiunary X.isLMU X.isAssoc
             isCat := X.str.isCatSemigroup_leftExtensionBiunary X.isLMU X.isAssoc
             isLeftMatchUp := X.str.isLeftMatchUp_leftExtensionBiunary X.isLMU X.isTC4L X.isAssoc }
  map {X Y} F := F.toLeftExtensionBiunaryHom X.isLMU X.isAssoc Y.isLMU Y.isAssoc
  map_id X := BiactionFunctor.toLeftExtensionBiunaryHom_id X.isLMU X.isAssoc
  map_comp {X Y Z} F G := BiactionFunctor.toLeftExtensionBiunaryHom_comp G F
    X.isLMU X.isAssoc Y.isLMU Y.isAssoc Z.isLMU Z.isAssoc
@[grind =] theorem toCatSemigroupFunctor_obj_carrier (X : BiactionCatLMUTC4LAssocObj.{u}) :
    (toCatSemigroupFunctor.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem toCatSemigroupFunctor_obj_biunary (X : BiactionCatLMUTC4LAssocObj.{u}) :
    (toCatSemigroupFunctor.obj X).biunary = X.str.leftExtensionBiunary X.isLMU X.isAssoc := rfl
@[simp, grind =] theorem toCatSemigroupFunctor_map_apply {X Y : BiactionCatLMUTC4LAssocObj.{u}}
    (F : X ⟶ Y) (x : X.carrier) : (toCatSemigroupFunctor.map F) x = F x := rfl
/-- Strict functor composition identity ${\mathcal S} \circ {\mathcal C} = \mathrm{id}$ on
`CatSemigroupLeftMatchUpObj`. -/
theorem toBiactionCatFunctor_comp_toCatSemigroupFunctor :
    toBiactionCatFunctor.{u} ⋙ toCatSemigroupFunctor.{u} = 𝟭 CatSemigroupLeftMatchUpObj.{u} := by
  have h_obj : ∀ X : CatSemigroupLeftMatchUpObj.{u},
      (toBiactionCatFunctor.{u} ⋙ toCatSemigroupFunctor.{u}).obj X = X := fun X ↦ by
    cases X with | @mk S b c m =>
    exact CatSemigroupLeftMatchUpObj.mk_eq_of_biunary_eq
      (@BiactionCategory.ofCatSemigroup_leftExtensionBiunary S b c _ _)
  refine CategoryTheory.Functor.ext h_obj fun X Y f ↦ BiunaryHom.ext fun x ↦ ?_
  cases X with | @mk S₁ b₁ c₁ m₁ =>
  cases Y with | @mk S₂ b₂ c₂ m₂ =>
  have hx := CatSemigroupLeftMatchUpObj.apply_eqToHom_of_biunary_eq
    (@BiactionCategory.ofCatSemigroup_leftExtensionBiunary S₁ b₁ c₁ _ _)
    (h_obj (@CatSemigroupLeftMatchUpObj.mk S₁ b₁ c₁ m₁)) x
  have hy := CatSemigroupLeftMatchUpObj.apply_eqToHom_of_biunary_eq
    (@BiactionCategory.ofCatSemigroup_leftExtensionBiunary S₂ b₂ c₂ _ _).symm
    (h_obj (@CatSemigroupLeftMatchUpObj.mk S₂ b₂ c₂ m₂)).symm (f x)
  exact ((congrArg (eqToHom (h_obj (@CatSemigroupLeftMatchUpObj.mk S₂ b₂ c₂ m₂)).symm)
    (congrArg f hx)).trans hy).symm
/-- Strict functor composition identity ${\mathcal C} \circ {\mathcal S} = \mathrm{id}$ on
`BiactionCatLMUTC4LAssocObj`. -/
theorem toCatSemigroupFunctor_comp_toBiactionCatFunctor :
    toCatSemigroupFunctor.{u} ⋙ toBiactionCatFunctor.{u} = 𝟭 BiactionCatLMUTC4LAssocObj.{u} := by
  have h_obj : ∀ X : BiactionCatLMUTC4LAssocObj.{u},
      (toCatSemigroupFunctor.{u} ⋙ toBiactionCatFunctor.{u}).obj X = X := fun X ↦ by
    rcases X with ⟨C, B, l, t, a⟩
    exact BiactionCatLMUTC4LAssocObj.mk_eq_of_str_eq
      (B.ofCatSemigroup_leftExtensionBiunary_eq l t a)
  refine CategoryTheory.Functor.ext h_obj fun X Y F ↦ BiactionFunctor.ext fun x ↦ ?_
  rcases X with ⟨C₁, B₁, l₁, t₁, a₁⟩; rcases Y with ⟨C₂, B₂, l₂, t₂, a₂⟩
  have hx := BiactionCatLMUTC4LAssocObj.apply_eqToHom_of_str_eq
    (B₁.ofCatSemigroup_leftExtensionBiunary_eq l₁ t₁ a₁) (h_obj ⟨C₁, B₁, l₁, t₁, a₁⟩) x
  have hy := BiactionCatLMUTC4LAssocObj.apply_eqToHom_of_str_eq
    (B₂.ofCatSemigroup_leftExtensionBiunary_eq l₂ t₂ a₂).symm
    (h_obj ⟨C₂, B₂, l₂, t₂, a₂⟩).symm (F x)
  exact ((congrArg (eqToHom (h_obj ⟨C₂, B₂, l₂, t₂, a₂⟩).symm) (congrArg F hx)).trans hy).symm
/-- The general Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between the category
of cat-semigroups satisfying the left match-up condition and the category of categories with
biaction satisfying `(LMU)`, `(TC4L)`, and associativity of $\otimes_l$. -/
noncomputable def catSemigroupLeftMatchUpCatIso :
    Cat.of CatSemigroupLeftMatchUpObj.{u} ≅ Cat.of BiactionCatLMUTC4LAssocObj.{u} where
  hom := toBiactionCatFunctor.{u}.toCatHom
  inv := toCatSemigroupFunctor.{u}.toCatHom
  hom_inv_id := Cat.ext toBiactionCatFunctor_comp_toCatSemigroupFunctor
  inv_hom_id := Cat.ext toCatSemigroupFunctor_comp_toBiactionCatFunctor
@[simp] theorem catSemigroupLeftMatchUpCatIso_hom_toFunctor :
    catSemigroupLeftMatchUpCatIso.{u}.hom.toFunctor = toBiactionCatFunctor.{u} := rfl
@[simp] theorem catSemigroupLeftMatchUpCatIso_inv_toFunctor :
    catSemigroupLeftMatchUpCatIso.{u}.inv.toFunctor = toCatSemigroupFunctor.{u} := rfl
end BaseESNIso

section SubcategoryRestriction
/-- Bundled object of the full subcategory of biunary semigroups satisfying `PSem`. -/
structure BundledBiunarySubcat
    (PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop) : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Biunary semigroup structure on `carrier`. -/
  [biunary : BiunarySemigroup carrier]
  /-- Satisfaction of the defining property `PSem`. -/
  prop : PSem carrier

namespace BundledBiunarySubcat
variable {PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop}
instance instBiunarySemigroupCarrier {X : BundledBiunarySubcat.{u} PSem} :
    BiunarySemigroup X.carrier := X.biunary
/-- Equality of `BundledBiunarySubcat PSem` objects over `S` from equality of `BiunarySemigroup`. -/
theorem mk_eq_of_biunary_eq {S : Type u} {b₁ b₂ : BiunarySemigroup S}
    {p₁ : @PSem S b₁} {p₂ : @PSem S b₂} (hb : b₁ = b₂) :
    BundledBiunarySubcat.mk (PSem := PSem) (carrier := S) (biunary := b₁) p₁ =
      BundledBiunarySubcat.mk (PSem := PSem) (carrier := S) (biunary := b₂) p₂ := by subst hb; rfl
/-- `LargeCategory` instance on `BundledBiunarySubcat PSem` with
`Papers.arxiv_2305_08064.BiunaryHom` morphisms.
-/
instance instLargeCategory : LargeCategory.{u} (BundledBiunarySubcat.{u} PSem) where
  Hom X Y := BiunaryHom X.carrier Y.carrier
  id X := BiunaryHom.id X.carrier
  comp f g := g.comp f
  id_comp f := f.comp_id
  comp_id f := f.id_comp
  assoc _ _ _ := rfl
/-- `FunLike` coercion on morphisms in `BundledBiunarySubcat PSem`. -/
instance instFunLikeHom (X Y : BundledBiunarySubcat.{u} PSem) :
    FunLike (X ⟶ Y) X.carrier Y.carrier := BiunaryHom.instFunLike
@[simp, grind =] theorem id_apply (X : BundledBiunarySubcat.{u} PSem) (x : X.carrier) :
    (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] theorem comp_apply {X Y Z : BundledBiunarySubcat.{u} PSem}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) : (f ≫ g) x = g (f x) := rfl
private theorem apply_eqToHom_of_biunary_eq {S : Type u} {b₁ b₂ : BiunarySemigroup S}
    {p₁ : @PSem S b₁} {p₂ : @PSem S b₂} (hb : b₁ = b₂)
    (h : @BundledBiunarySubcat.mk PSem S b₁ p₁ = @BundledBiunarySubcat.mk PSem S b₂ p₂)
    (x : S) : (eqToHom h) x = x := by subst hb; cases h; rfl
end BundledBiunarySubcat

/-- Bundled object of the full subcategory of categories with biaction satisfying `PCat`. -/
structure BundledBiactionSubcat
    (PCat : ∀ {C : Type u}, BiactionCategory C → Prop) : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Category with biaction structure on `carrier`. -/
  str : BiactionCategory carrier
  /-- Satisfaction of the defining property `PCat`. -/
  prop : PCat str

namespace BundledBiactionSubcat
variable {PCat : ∀ {C : Type u}, BiactionCategory C → Prop}
/-- Equality of `BundledBiactionSubcat PCat` objects over `C` from equality of `BiactionCategory`.
-/
theorem mk_eq_of_str_eq {C : Type u} {B₁ B₂ : BiactionCategory C}
    {p₁ : PCat B₁} {p₂ : PCat B₂} (hB : B₁ = B₂) :
    BundledBiactionSubcat.mk (PCat := PCat) C B₁ p₁ =
      BundledBiactionSubcat.mk (PCat := PCat) C B₂ p₂ := by subst hB; rfl
/-- `LargeCategory` instance on `BundledBiactionSubcat PCat` with `BiactionFunctor` morphisms. -/
instance instLargeCategory : LargeCategory.{u} (BundledBiactionSubcat.{u} PCat) where
  Hom X Y := BiactionFunctor X.str Y.str
  id X := BiactionFunctor.id X.str
  comp f g := g.comp f
  id_comp f := f.comp_id
  comp_id f := f.id_comp
  assoc _ _ _ := rfl
/-- `FunLike` coercion on morphisms in `BundledBiactionSubcat PCat`. -/
instance instFunLikeHom (X Y : BundledBiactionSubcat.{u} PCat) :
    FunLike (X ⟶ Y) X.carrier Y.carrier := BiactionFunctor.instFunLike
@[simp, grind =] theorem id_apply (X : BundledBiactionSubcat.{u} PCat) (x : X.carrier) :
    (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] theorem comp_apply {X Y Z : BundledBiactionSubcat.{u} PCat}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) : (f ≫ g) x = g (f x) := rfl
private theorem apply_eqToHom_of_str_eq {C : Type u} {B₁ B₂ : BiactionCategory C}
    {p₁ : PCat B₁} {p₂ : PCat B₂} (hB : B₁ = B₂)
    (h : BundledBiactionSubcat.mk (PCat := PCat) C B₁ p₁ =
      BundledBiactionSubcat.mk (PCat := PCat) C B₂ p₂) (x : C) : (eqToHom h) x = x := by
  subst hB; cases h; rfl
end BundledBiactionSubcat

/-- Full-subcategory inclusion functor from `BundledBiunarySubcat PSem` into
`CatSemigroupLeftMatchUpObj` when `PSem` implies `IsCatSemigroup ∧ IsLeftMatchUp`. -/
def biunarySubcatInclusion
    (PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop)
    (hImp : ∀ (S : Type u) [BiunarySemigroup S],
      PSem S → IsCatSemigroup S ∧ IsLeftMatchUp S) :
    BundledBiunarySubcat.{u} PSem ⥤ CatSemigroupLeftMatchUpObj.{u} where
  obj X := { carrier := X.carrier, biunary := X.biunary
             isCat := (hImp X.carrier X.prop).1, isLeftMatchUp := (hImp X.carrier X.prop).2 }
  map f := f
/-- Full-subcategory inclusion functor from `BundledBiactionSubcat PCat` into
`BiactionCatLMUTC4LAssocObj`. -/
def biactionSubcatInclusion
    (PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop)
    (PCat : ∀ {C : Type u}, BiactionCategory C → Prop)
    (hToSem : ∀ {C : Type u} (B : BiactionCategory C), PCat B →
      ∃ (hLMU : B.IsLMU) (_ : B.IsTC4L) (hAssoc : B.IsLeftPseudoproductAssoc hLMU),
        @PSem C (B.leftExtensionBiunary hLMU hAssoc)) :
    BundledBiactionSubcat.{u} PCat ⥤ BiactionCatLMUTC4LAssocObj.{u} where
  obj X :=
    have h₁ : X.str.IsLMU := let ⟨h, _, _, _⟩ := hToSem X.str X.prop; h
    { carrier := X.carrier, str := X.str, isLMU := h₁
      isTC4L := let ⟨_, h, _, _⟩ := hToSem X.str X.prop; h
      isAssoc := let ⟨_, _, h, _⟩ := hToSem X.str X.prop; h }
  map F := F
/-- Forward functor ${\mathcal C} : \mathrm{BundledBiunarySubcat}\ \mathrm{PSem} \to
\mathrm{BundledBiactionSubcat}\ \mathrm{PCat}$ obtained by restricting `toBiactionCatFunctor`. -/
noncomputable def restrictToBiactionSubcatFunctor
    (PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop)
    (PCat : ∀ {C : Type u}, BiactionCategory C → Prop)
    (hImp : ∀ (S : Type u) [BiunarySemigroup S],
      PSem S → IsCatSemigroup S ∧ IsLeftMatchUp S)
    (hToCat : ∀ (S : Type u) [BiunarySemigroup S] (hS : PSem S),
      PCat (@BiactionCategory.ofCatSemigroup S _ (hImp S hS).1)) :
    BundledBiunarySubcat.{u} PSem ⥤ BundledBiactionSubcat.{u} PCat where
  obj X :=
    let _hCat : IsCatSemigroup X.carrier := (hImp X.carrier X.prop).1
    { carrier := X.carrier, str := BiactionCategory.ofCatSemigroup X.carrier
      prop := hToCat X.carrier X.prop }
  map {X Y} f :=
    let _hCatX : IsCatSemigroup X.carrier := (hImp X.carrier X.prop).1
    let _hCatY : IsCatSemigroup Y.carrier := (hImp Y.carrier Y.prop).1
    BiactionFunctor.ofBiunaryHom f
  map_id X :=
    let _hCatX : IsCatSemigroup X.carrier := (hImp X.carrier X.prop).1
    BiactionFunctor.ofBiunaryHom_id X.carrier
  map_comp {X Y Z} f g :=
    let _hCatX : IsCatSemigroup X.carrier := (hImp X.carrier X.prop).1
    let _hCatY : IsCatSemigroup Y.carrier := (hImp Y.carrier Y.prop).1
    let _hCatZ : IsCatSemigroup Z.carrier := (hImp Z.carrier Z.prop).1
    BiactionFunctor.ofBiunaryHom_comp g f
/-- Inverse functor ${\mathcal S} : \mathrm{BundledBiactionSubcat}\ \mathrm{PCat} \to
\mathrm{BundledBiunarySubcat}\ \mathrm{PSem}$ obtained by restricting `toCatSemigroupFunctor`. -/
def restrictToBiunarySubcatFunctor
    (PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop)
    (PCat : ∀ {C : Type u}, BiactionCategory C → Prop)
    (hToSem : ∀ {C : Type u} (B : BiactionCategory C), PCat B →
      ∃ (hLMU : B.IsLMU) (_ : B.IsTC4L) (hAssoc : B.IsLeftPseudoproductAssoc hLMU),
        @PSem C (B.leftExtensionBiunary hLMU hAssoc)) :
    BundledBiactionSubcat.{u} PCat ⥤ BundledBiunarySubcat.{u} PSem where
  obj X :=
    have h₁ : X.str.IsLMU := let ⟨h, _, _, _⟩ := hToSem X.str X.prop; h
    have h₃ : X.str.IsLeftPseudoproductAssoc h₁ := let ⟨_, _, h, _⟩ := hToSem X.str X.prop; h
    { carrier := X.carrier, biunary := X.str.leftExtensionBiunary h₁ h₃
      prop := let ⟨_, _, _, h⟩ := hToSem X.str X.prop; h }
  map {X Y} F := F.toLeftExtensionBiunaryHom
    (let ⟨h, _, _, _⟩ := hToSem X.str X.prop; h) (let ⟨_, _, h, _⟩ := hToSem X.str X.prop; h)
    (let ⟨h, _, _, _⟩ := hToSem Y.str Y.prop; h) (let ⟨_, _, h, _⟩ := hToSem Y.str Y.prop; h)
  map_id _ := BiactionFunctor.toLeftExtensionBiunaryHom_id _ _
  map_comp F G := BiactionFunctor.toLeftExtensionBiunaryHom_comp G F _ _ _ _ _ _

section RestrictedESNIso
variable (PSem : ∀ (S : Type u) [BiunarySemigroup S], Prop)
  (PCat : ∀ {C : Type u}, BiactionCategory C → Prop)
  (hImp : ∀ (S : Type u) [BiunarySemigroup S],
    PSem S → IsCatSemigroup S ∧ IsLeftMatchUp S)
  (hToCat : ∀ (S : Type u) [BiunarySemigroup S] (hS : PSem S),
    PCat (@BiactionCategory.ofCatSemigroup S _ (hImp S hS).1))
  (hToSem : ∀ {C : Type u} (B : BiactionCategory C), PCat B →
    ∃ (hLMU : B.IsLMU) (_ : B.IsTC4L) (hAssoc : B.IsLeftPseudoproductAssoc hLMU),
      @PSem C (B.leftExtensionBiunary hLMU hAssoc))
@[grind =] theorem restrictToBiactionSubcatFunctor_obj_carrier
    (X : BundledBiunarySubcat.{u} PSem) :
    ((restrictToBiactionSubcatFunctor PSem PCat hImp hToCat).obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem restrictToBiactionSubcatFunctor_obj_str
    (X : BundledBiunarySubcat.{u} PSem) :
    ((restrictToBiactionSubcatFunctor PSem PCat hImp hToCat).obj X).str =
      @BiactionCategory.ofCatSemigroup X.carrier X.biunary (hImp X.carrier X.prop).1 := rfl
@[simp, grind =] theorem restrictToBiactionSubcatFunctor_map_apply
    {X Y : BundledBiunarySubcat.{u} PSem} (f : X ⟶ Y) (x : X.carrier) :
    ((restrictToBiactionSubcatFunctor PSem PCat hImp hToCat).map f) x = f x := rfl
@[grind =] theorem restrictToBiunarySubcatFunctor_obj_carrier
    (X : BundledBiactionSubcat.{u} PCat) :
    ((restrictToBiunarySubcatFunctor PSem PCat hToSem).obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem restrictToBiunarySubcatFunctor_map_apply
    {X Y : BundledBiactionSubcat.{u} PCat} (F : X ⟶ Y) (x : X.carrier) :
    ((restrictToBiunarySubcatFunctor PSem PCat hToSem).map F) x = F x := rfl
/-- `restrictToBiactionSubcatFunctor` commutes strictly with full-subcategory inclusions. -/
theorem restrictToBiactionSubcatFunctor_comp_inclusion :
    restrictToBiactionSubcatFunctor PSem PCat hImp hToCat ⋙
      biactionSubcatInclusion PSem PCat hToSem =
      biunarySubcatInclusion PSem hImp ⋙ toBiactionCatFunctor.{u} := rfl
/-- `restrictToBiunarySubcatFunctor` commutes strictly with full-subcategory inclusions. -/
theorem restrictToBiunarySubcatFunctor_comp_inclusion :
    restrictToBiunarySubcatFunctor PSem PCat hToSem ⋙ biunarySubcatInclusion PSem hImp =
      biactionSubcatInclusion PSem PCat hToSem ⋙ toCatSemigroupFunctor.{u} := rfl
/-- Strict functor composition identity ${\mathcal S} \circ {\mathcal C} = \mathrm{id}$ on
`BundledBiunarySubcat PSem`. -/
theorem restrictToBiaction_comp_restrictToBiunary :
    restrictToBiactionSubcatFunctor PSem PCat hImp hToCat ⋙
      restrictToBiunarySubcatFunctor PSem PCat hToSem = 𝟭 (BundledBiunarySubcat.{u} PSem) := by
  have h_obj : ∀ X : BundledBiunarySubcat.{u} PSem,
      (restrictToBiactionSubcatFunctor PSem PCat hImp hToCat ⋙
        restrictToBiunarySubcatFunctor PSem PCat hToSem).obj X = X := fun X ↦ by
    cases X with | @mk S b p =>
    exact BundledBiunarySubcat.mk_eq_of_biunary_eq
      (@BiactionCategory.ofCatSemigroup_leftExtensionBiunary S b (hImp S p).1 _ _)
  refine CategoryTheory.Functor.ext h_obj fun X Y f ↦ BiunaryHom.ext fun x ↦ ?_
  cases X with | @mk S₁ b₁ p₁ =>
  cases Y with | @mk S₂ b₂ p₂ =>
  have hx := BundledBiunarySubcat.apply_eqToHom_of_biunary_eq
    (@BiactionCategory.ofCatSemigroup_leftExtensionBiunary S₁ b₁ (hImp S₁ p₁).1 _ _)
    (h_obj (@BundledBiunarySubcat.mk PSem S₁ b₁ p₁)) x
  have hy := BundledBiunarySubcat.apply_eqToHom_of_biunary_eq
    (@BiactionCategory.ofCatSemigroup_leftExtensionBiunary S₂ b₂ (hImp S₂ p₂).1 _ _).symm
    (h_obj (@BundledBiunarySubcat.mk PSem S₂ b₂ p₂)).symm (f x)
  exact ((congrArg (eqToHom (h_obj (@BundledBiunarySubcat.mk PSem S₂ b₂ p₂)).symm)
    (congrArg f hx)).trans hy).symm
/-- Strict functor composition identity ${\mathcal C} \circ {\mathcal S} = \mathrm{id}$ on
`BundledBiactionSubcat PCat`. -/
theorem restrictToBiunary_comp_restrictToBiaction :
    restrictToBiunarySubcatFunctor PSem PCat hToSem ⋙
      restrictToBiactionSubcatFunctor PSem PCat hImp hToCat =
      𝟭 (BundledBiactionSubcat.{u} PCat) := by
  have h_obj : ∀ X : BundledBiactionSubcat.{u} PCat,
      (restrictToBiunarySubcatFunctor PSem PCat hToSem ⋙
        restrictToBiactionSubcatFunctor PSem PCat hImp hToCat).obj X = X := fun X ↦ by
    rcases X with ⟨C, B, p⟩; obtain ⟨hLMU, hTC4L, hAssoc, _⟩ := hToSem B p
    exact BundledBiactionSubcat.mk_eq_of_str_eq
      (B.ofCatSemigroup_leftExtensionBiunary_eq hLMU hTC4L hAssoc)
  refine CategoryTheory.Functor.ext h_obj fun X Y F ↦ BiactionFunctor.ext fun x ↦ ?_
  rcases X with ⟨C₁, B₁, p₁⟩; rcases Y with ⟨C₂, B₂, p₂⟩
  obtain ⟨l₁, t₁, a₁, _⟩ := hToSem B₁ p₁; obtain ⟨l₂, t₂, a₂, _⟩ := hToSem B₂ p₂
  have hx := BundledBiactionSubcat.apply_eqToHom_of_str_eq
    (B₁.ofCatSemigroup_leftExtensionBiunary_eq l₁ t₁ a₁) (h_obj ⟨C₁, B₁, p₁⟩) x
  have hy := BundledBiactionSubcat.apply_eqToHom_of_str_eq
    (B₂.ofCatSemigroup_leftExtensionBiunary_eq l₂ t₂ a₂).symm (h_obj ⟨C₂, B₂, p₂⟩).symm (F x)
  exact ((congrArg (eqToHom (h_obj ⟨C₂, B₂, p₂⟩).symm) (congrArg F hx)).trans hy).symm
/-- Generic full-subcategory ESN 1-isomorphism in `Cat.{u, u + 1}` restricting
`catSemigroupLeftMatchUpCatIso` to any corresponding pair of full subcategories `PSem` (of
left-match-up cat-semigroups) and `PCat` (of categories with biaction). -/
noncomputable def restrictESNCatIso :
    Cat.of (BundledBiunarySubcat.{u} PSem) ≅ Cat.of (BundledBiactionSubcat.{u} PCat) where
  hom := (restrictToBiactionSubcatFunctor PSem PCat hImp hToCat).toCatHom
  inv := (restrictToBiunarySubcatFunctor PSem PCat hToSem).toCatHom
  hom_inv_id := Cat.ext (restrictToBiaction_comp_restrictToBiunary PSem PCat hImp hToCat hToSem)
  inv_hom_id := Cat.ext (restrictToBiunary_comp_restrictToBiaction PSem PCat hImp hToCat hToSem)
@[simp] theorem restrictESNCatIso_hom_toFunctor :
    (restrictESNCatIso PSem PCat hImp hToCat hToSem).hom.toFunctor =
      restrictToBiactionSubcatFunctor PSem PCat hImp hToCat := rfl
@[simp] theorem restrictESNCatIso_inv_toFunctor :
    (restrictESNCatIso PSem PCat hImp hToCat hToSem).inv.toFunctor =
      restrictToBiunarySubcatFunctor PSem PCat hToSem := rfl
end RestrictedESNIso

/-- Non-degenerate concrete instantiation of `BundledBiunarySubcat` and `BundledBiactionSubcat` on
$PT(\mathrm{Bool})$, witnessing nontriviality on both sides of `restrictESNCatIso`. -/
theorem exists_nontrivial_bundledSubcat_partialFnBool :
    ∃ (X : BundledBiunarySubcat.{0}
        (fun S _ ↦ IsCatSemigroup S ∧ IsLeftMatchUp S))
      (Y : BundledBiactionSubcat.{0}
        (fun B ↦ ∃ hLMU : B.IsLMU, B.IsTC4L ∧ B.IsLeftPseudoproductAssoc hLMU)),
      Nontrivial X.carrier ∧ Nontrivial Y.str.identities :=
  ⟨{ carrier := PartialFnBiunary Bool, prop := ⟨inferInstance, inferInstance⟩ },
   { carrier := PartialFnBiunary Bool
     str := BiactionCategory.ofCatSemigroup (PartialFnBiunary Bool)
     prop := ⟨BiactionCategory.isLMU_ofCatSemigroup_of_isLeftMatchUp _,
       BiactionCategory.isTC4L_ofCatSemigroup_of_isLeftMatchUp _,
       BiactionCategory.isLeftPseudoproductAssoc_ofCatSemigroup _⟩ },
   inferInstance, inferInstance⟩
end SubcategoryRestriction

end Papers.arxiv_2305_08064
