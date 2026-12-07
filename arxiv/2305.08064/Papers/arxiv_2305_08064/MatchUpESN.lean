module

/- Source paper attribution (adapted work):
   Adapted from: Tim Stokes, "Ehresmann-Schein-Nambooripad theorems for classes of biunary
   semigroups", arXiv:2305.08064 (v2), https://arxiv.org/abs/2305.08064.
   Copyright (c) 2023 Tim Stokes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_08064.LeftExtension
public import Papers.arxiv_2305_08064.VarietiesAndExamples

/-!
# Symmetric Pseudoproducts and ESN Theorems for Match-Up and Strong Match-Up

Symmetric pseudoproducts $\otimes$ on `(TC4)` categories with biaction, characterizations of
associativity of $\otimes$ via `(TC7)` and `(TC7')`, and Ehresmann–Schein–Nambooripad category
isomorphisms for cat-semigroups satisfying the match-up conditions, DRC-semigroups, and
cat-semigroups satisfying the strong match-up conditions via `(SMU)`, following Tim Stokes
(`arXiv:2305.08064v2`, Subsections 4.3 and 4.4).

## Main declarations

- **Symmetric pseudoproduct & two-sided extension**:
  `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_eq_rightPseudoproduct_of_isTC4`,
  `Papers.arxiv_2305_08064.BiactionCategory.pseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionCategory.pseudoproduct_eq_tripleComp_left`,
  `Papers.arxiv_2305_08064.BiactionCategory.pseudoproduct_eq_tripleComp_right`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsPseudoproductAssoc`,
  `Papers.arxiv_2305_08064.BiactionCategory.extensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionFunctor.map_pseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionFunctor.toExtensionBiunaryHom`,
  `Papers.arxiv_2305_08064.not_isPseudoproductAssoc_notAssocBiactionCategory`.
- **Match-up ESN theorem, `(TC7)`, `(TC7')` & DRC specialization**:
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_pseudoproduct`,
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_extensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.isCatSemigroup_extensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.isMatchUp_extensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_extensionBiunary_eq`,
  `Papers.arxiv_2305_08064.matchUpESNCatIso`, `Papers.arxiv_2305_08064.BiactionCategory.IsTC7`,
  `Papers.arxiv_2305_08064.BiactionCategory.isPseudoproductAssoc_iff_isTC7`,
  `Papers.arxiv_2305_08064.not_isTC7_notAssocBiactionCategory`,
  `Papers.arxiv_2305_08064.matchUpTC7ESNCatIso`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC7Prime`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC4_and_isPseudoproductAssoc_iff_isTC7Prime`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC4_and_isTC7_iff_isTC7Prime`,
  `Papers.arxiv_2305_08064.matchUpTC7PrimeESNCatIso`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsDRCBiaction`,
  `Papers.arxiv_2305_08064.BiactionCategory.isDRCBiaction_ofCatSemigroup`,
  `Papers.arxiv_2305_08064.BiactionCategory.isDRCSemigroup_extensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.isDRCBiaction_ofCatSemigroup_iff`,
  `Papers.arxiv_2305_08064.drcESNCatIso`,
  `Papers.arxiv_2305_08064.exists_nontrivial_drcESN_relBool`,
  `Papers.arxiv_2305_08064.exists_nontrivial_drcESN_rectBandDRC`.
- **Strong match-up `(SMU)` & ESN theorem**:
  `Papers.arxiv_2305_08064.BiactionCategory.IsSMU1`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsSMU2`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsSMU`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsSMU1.ranOp_leftAct_eq_domOp`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsSMU1.isSome_comp?_leftAct_self`,
  `Papers.arxiv_2305_08064.BiactionCategory.comp?_eq_some_pseudoproduct_of_isSMU`,
  `Papers.arxiv_2305_08064.BiactionCategory.pseudoproduct_eq_comp_of_isSMU`,
  `Papers.arxiv_2305_08064.isSMU_notAssocBiactionCategory`,
  `Papers.arxiv_2305_08064.BiactionCategory.isSMU_ofCatSemigroup_of_isStrongMatchUp`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTranscription.leftAct_domId_leftAct_ranId_eq`,
  `Papers.arxiv_2305_08064.exists_leftAct_ranId_ne_domId_strongNotLoc`,
  `Papers.arxiv_2305_08064.BiactionCategory.isStrongMatchUp_extensionBiunary`,
  `Papers.arxiv_2305_08064.strongMatchUpESNCatIso`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC7_iff_smu_form`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC7_iff_smu_comp`,
  `Papers.arxiv_2305_08064.exists_nontrivial_strongMatchUpESN_strongNotLoc`.

## Source correspondence

- `main.tex` (`arXiv:2305.08064v2`):
  - Subsection 4.3 (`\label{lrequal}`, `(TC7')`, and DRC specialization, lines 812–908):
    `Papers.arxiv_2305_08064.BiactionCategory.leftPseudoproduct_eq_rightPseudoproduct_of_isTC4`,
    `Papers.arxiv_2305_08064.BiactionCategory.pseudoproduct`,
    `Papers.arxiv_2305_08064.matchUpESNCatIso`,
    `Papers.arxiv_2305_08064.BiactionCategory.isPseudoproductAssoc_iff_isTC7`,
    `Papers.arxiv_2305_08064.matchUpTC7ESNCatIso`,
    `Papers.arxiv_2305_08064.BiactionCategory.isTC4_and_isPseudoproductAssoc_iff_isTC7Prime`,
    `Papers.arxiv_2305_08064.matchUpTC7PrimeESNCatIso`, `Papers.arxiv_2305_08064.drcESNCatIso`.
  - Subsection 4.4 (`\label{strongextensible}`, and simplified `(TC7)`, lines 910–977):
    `Papers.arxiv_2305_08064.BiactionCategory.IsSMU`,
    `Papers.arxiv_2305_08064.BiactionCategory.pseudoproduct_eq_comp_of_isSMU`,
    `Papers.arxiv_2305_08064.isSMU_notAssocBiactionCategory`,
    `Papers.arxiv_2305_08064.BiactionCategory.isSMU_ofCatSemigroup_of_isStrongMatchUp`,
    `Papers.arxiv_2305_08064.exists_leftAct_ranId_ne_domId_strongNotLoc`,
    `Papers.arxiv_2305_08064.BiactionCategory.isStrongMatchUp_extensionBiunary`,
    `Papers.arxiv_2305_08064.strongMatchUpESNCatIso`,
    `Papers.arxiv_2305_08064.BiactionCategory.isTC7_iff_smu_form`,
    `Papers.arxiv_2305_08064.exists_nontrivial_strongMatchUpESN_strongNotLoc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08064
open CategoryTheory
universe u v w

/-! ### 1. Symmetric Pseudoproduct, Triple Composite, and Two-Sided Extension -/

namespace BiactionCategory
section SymmetricPseudoproduct
variable {C : Type u} (B : BiactionCategory C)
variable {B} in
/-- Under `(TC4)`, $(s \mid D(R(s) \mid D(t))) \circ (R(s) \mid D(t)) = s \mid D(t)$. -/
theorem comp?_tripleComp_fst_snd_of_isTC4 (hTC4 : B.IsTC4) (s t : C) :
    B.comp? (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
      (B.leftAct (B.ranId s) (B.domOp t)) = some (B.rightAct s (B.domId t)) := by
  have hc := B.isTC4b_iff.mp (B.isTC4_iff.mp hTC4).2 (B.comp?_self_ranOp s) (B.domId t)
  have htc1 : B.rightAct (B.ranOp s) (B.domId t) = B.leftAct (B.ranId s) (B.domOp t) :=
    (B.tc1 (B.ranId s) (B.domId t)).symm
  rwa [htc1] at hc
variable {B} in
/-- Under `(TC4)`, $(R(s) \mid D(t)) \circ (R(R(s) \mid D(t)) \mid t) = R(s) \mid t$. -/
theorem comp?_tripleComp_snd_thd_of_isTC4 (hTC4 : B.IsTC4) (s t : C) :
    B.comp? (B.leftAct (B.ranId s) (B.domOp t))
      (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t) =
      some (B.leftAct (B.ranId s) t) :=
  B.isTC4a_iff.mp (B.isTC4_iff.mp hTC4).1 (B.comp?_domOp_self t) (B.ranId s)
variable {B} in
/-- Composability of $s \mid D(R(s) \mid D(t))$ and $R(s) \mid D(t)$ under `(TC4)`. -/
theorem IsTC4.tripleComp_fst_snd_composable (hTC4 : B.IsTC4) (s t : C) :
    B.ranOp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t)))) =
      B.domOp (B.leftAct (B.ranId s) (B.domOp t)) :=
  B.ranOp_eq_domOp_of_comp?_eq_some (B.comp?_tripleComp_fst_snd_of_isTC4 hTC4 s t)
variable {B} in
/-- Composability of $R(s) \mid D(t)$ and $R(R(s) \mid D(t)) \mid t$ under `(TC4)`. -/
theorem IsTC4.tripleComp_snd_thd_composable (hTC4 : B.IsTC4) (s t : C) :
    B.ranOp (B.leftAct (B.ranId s) (B.domOp t)) =
      B.domOp (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t) :=
  B.ranOp_eq_domOp_of_comp?_eq_some (B.comp?_tripleComp_snd_thd_of_isTC4 hTC4 s t)
/-- Under `(TC4)`, the left- and right-associated parenthesizations of
$(s \mid D(R(s) \mid D(t))) \circ (R(s) \mid D(t)) \circ (R(R(s) \mid D(t)) \mid t)$ agree. -/
theorem tripleComp_left_eq_right_of_isTC4 (hTC4 : B.IsTC4) (s t : C) :
    B.comp (B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
        (B.leftAct (B.ranId s) (B.domOp t)) (hTC4.tripleComp_fst_snd_composable s t))
      (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
      (by rw [B.ranOp_comp]; exact hTC4.tripleComp_snd_thd_composable s t) =
    B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
      (B.comp (B.leftAct (B.ranId s) (B.domOp t))
        (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
        (hTC4.tripleComp_snd_thd_composable s t))
      (by rw [B.domOp_comp]; exact hTC4.tripleComp_fst_snd_composable s t) :=
  B.comp_assoc _ _ _ (hTC4.tripleComp_fst_snd_composable s t)
    (hTC4.tripleComp_snd_thd_composable s t)
/-- Under `(TC4)`, $s \otimes_l t$ equals the left-associated symmetric triple composite. -/
theorem leftPseudoproduct_eq_tripleComp_left (hTC4 : B.IsTC4) (s t : C) :
    B.leftPseudoproduct hTC4.isLMU s t =
      B.comp (B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
          (B.leftAct (B.ranId s) (B.domOp t)) (hTC4.tripleComp_fst_snd_composable s t))
        (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
        (by rw [B.ranOp_comp]; exact hTC4.tripleComp_snd_thd_composable s t) := by
  have h₁₂ := B.comp?_tripleComp_fst_snd_of_isTC4 hTC4 s t
  have hc₁₂ : B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
      (B.leftAct (B.ranId s) (B.domOp t)) (hTC4.tripleComp_fst_snd_composable s t) =
      B.rightAct s (B.domId t) := (B.comp_eq_iff _).mpr h₁₂
  have hrid : B.ranId (B.rightAct s (B.domId t)) = B.ranId (B.leftAct (B.ranId s) (B.domOp t)) :=
    Subtype.ext (B.ranOp_of_comp?_eq_some h₁₂)
  exact Option.some.inj <| by
    rw [← B.comp?_eq_some_leftPseudoproduct hTC4.isLMU s t, ← B.comp?_eq_some, hc₁₂, hrid]
/-- Under `(TC4)`, $s \otimes_r t$ equals the right-associated symmetric triple composite. -/
theorem rightPseudoproduct_eq_tripleComp_right (hTC4 : B.IsTC4) (s t : C) :
    B.rightPseudoproduct hTC4.isRMU s t =
      B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
        (B.comp (B.leftAct (B.ranId s) (B.domOp t))
          (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
          (hTC4.tripleComp_snd_thd_composable s t))
        (by rw [B.domOp_comp]; exact hTC4.tripleComp_fst_snd_composable s t) := by
  have h₂₃ := B.comp?_tripleComp_snd_thd_of_isTC4 hTC4 s t
  have hc₂₃ : B.comp (B.leftAct (B.ranId s) (B.domOp t))
      (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
      (hTC4.tripleComp_snd_thd_composable s t) = B.leftAct (B.ranId s) t :=
    (B.comp_eq_iff _).mpr h₂₃
  have hdid : B.domId (B.leftAct (B.ranId s) t) = B.domId (B.leftAct (B.ranId s) (B.domOp t)) :=
    Subtype.ext (B.domOp_of_comp?_eq_some h₂₃)
  exact Option.some.inj <| by
    rw [← B.comp?_eq_some_rightPseudoproduct hTC4.isRMU s t, ← B.comp?_eq_some, hc₂₃, hdid]
/-- In a `(TC4)` category with biaction, $s \otimes_l t = s \otimes_r t$ for all $s, t \in C$. -/
theorem leftPseudoproduct_eq_rightPseudoproduct_of_isTC4 (hTC4 : B.IsTC4) (s t : C) :
    B.leftPseudoproduct hTC4.isLMU s t = B.rightPseudoproduct hTC4.isRMU s t :=
  (B.leftPseudoproduct_eq_tripleComp_left hTC4 s t).trans
    ((B.tripleComp_left_eq_right_of_isTC4 hTC4 s t).trans
      (B.rightPseudoproduct_eq_tripleComp_right hTC4 s t).symm)
/-- The common *pseudoproduct* $s \otimes t$ on a category with biaction `B` satisfying `(TC4)`. -/
def pseudoproduct (hTC4 : B.IsTC4) (s t : C) : C := B.leftPseudoproduct hTC4.isLMU s t
theorem pseudoproduct_def (hTC4 : B.IsTC4) (s t : C) :
    B.pseudoproduct hTC4 s t = B.leftPseudoproduct hTC4.isLMU s t := rfl
theorem pseudoproduct_eq_leftPseudoproduct (hTC4 : B.IsTC4) (s t : C) :
    B.pseudoproduct hTC4 s t = B.leftPseudoproduct hTC4.isLMU s t := rfl
theorem pseudoproduct_eq_rightPseudoproduct (hTC4 : B.IsTC4) (s t : C) :
    B.pseudoproduct hTC4 s t = B.rightPseudoproduct hTC4.isRMU s t :=
  B.leftPseudoproduct_eq_rightPseudoproduct_of_isTC4 hTC4 s t
/-- Left-associated symmetric triple-product formula for `B.pseudoproduct hTC4 s t`. -/
theorem pseudoproduct_eq_tripleComp_left (hTC4 : B.IsTC4) (s t : C) :
    B.pseudoproduct hTC4 s t =
      B.comp (B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
          (B.leftAct (B.ranId s) (B.domOp t)) (hTC4.tripleComp_fst_snd_composable s t))
        (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
        (by rw [B.ranOp_comp]; exact hTC4.tripleComp_snd_thd_composable s t) :=
  B.leftPseudoproduct_eq_tripleComp_left hTC4 s t
/-- Right-associated symmetric triple-product formula for `B.pseudoproduct hTC4 s t`. -/
theorem pseudoproduct_eq_tripleComp_right (hTC4 : B.IsTC4) (s t : C) :
    B.pseudoproduct hTC4 s t =
      B.comp (B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t))))
        (B.comp (B.leftAct (B.ranId s) (B.domOp t))
          (B.leftAct (B.ranId (B.leftAct (B.ranId s) (B.domOp t))) t)
          (hTC4.tripleComp_snd_thd_composable s t))
        (by rw [B.domOp_comp]; exact hTC4.tripleComp_fst_snd_composable s t) :=
  (B.pseudoproduct_eq_rightPseudoproduct hTC4 s t).trans
    (B.rightPseudoproduct_eq_tripleComp_right hTC4 s t)
@[simp, grind =] theorem domOp_pseudoproduct (hTC4 : B.IsTC4) (s t : C) :
    B.domOp (B.pseudoproduct hTC4 s t) = B.domOp (B.rightAct s (B.domId t)) :=
  B.domOp_leftPseudoproduct hTC4.isLMU s t
@[simp, grind =] theorem ranOp_pseudoproduct (hTC4 : B.IsTC4) (s t : C) :
    B.ranOp (B.pseudoproduct hTC4 s t) = B.ranOp (B.leftAct (B.ranId s) t) := by
  rw [B.pseudoproduct_eq_rightPseudoproduct, B.ranOp_rightPseudoproduct]
/-- Under `(TC4)`, $e \otimes x = e \mid x$ for all $e \in C^0$ and $x \in C$. -/
theorem pseudoproduct_left_id (hTC4 : B.IsTC4) (e : B.identities) (x : C) :
    B.pseudoproduct hTC4 e.1 x = B.leftAct e x :=
  B.leftPseudoproduct_left_id hTC4.isLMU hTC4.isTC4L e x
/-- Under `(TC4)`, $x \otimes e = x \mid e$ for all $x \in C$ and $e \in C^0$. -/
theorem pseudoproduct_right_id (hTC4 : B.IsTC4) (x : C) (e : B.identities) :
    B.pseudoproduct hTC4 x e.1 = B.rightAct x e :=
  B.leftPseudoproduct_right_id hTC4.isLMU hTC4.isTC4L x e
/-- Under `(TC4)`, $x \otimes y = x \circ y$ whenever $R(x) = D(y)$. -/
theorem pseudoproduct_eq_comp (hTC4 : B.IsTC4) {x y : C} (h : B.ranOp x = B.domOp y) :
    B.pseudoproduct hTC4 x y = B.comp x y h := B.leftPseudoproduct_eq_comp hTC4.isLMU h
/-- Associativity of the symmetric pseudoproduct $\otimes$ on a `(TC4)` category with biaction. -/
def IsPseudoproductAssoc (hTC4 : B.IsTC4) : Prop :=
  ∀ s t u : C, B.pseudoproduct hTC4 (B.pseudoproduct hTC4 s t) u =
    B.pseudoproduct hTC4 s (B.pseudoproduct hTC4 t u)
theorem isPseudoproductAssoc_def (hTC4 : B.IsTC4) : B.IsPseudoproductAssoc hTC4 =
    ∀ s t u : C, B.pseudoproduct hTC4 (B.pseudoproduct hTC4 s t) u =
      B.pseudoproduct hTC4 s (B.pseudoproduct hTC4 t u) := rfl
variable {B} in @[grind =] theorem isPseudoproductAssoc_iff {hTC4 : B.IsTC4} :
    B.IsPseudoproductAssoc hTC4 ↔ ∀ s t u : C, B.pseudoproduct hTC4 (B.pseudoproduct hTC4 s t) u =
      B.pseudoproduct hTC4 s (B.pseudoproduct hTC4 t u) := Iff.rfl
theorem isPseudoproductAssoc_iff_isLeftPseudoproductAssoc (hTC4 : B.IsTC4) :
    B.IsPseudoproductAssoc hTC4 ↔ B.IsLeftPseudoproductAssoc hTC4.isLMU := Iff.rfl
theorem isPseudoproductAssoc_iff_isRightPseudoproductAssoc (hTC4 : B.IsTC4) :
    B.IsPseudoproductAssoc hTC4 ↔ B.IsRightPseudoproductAssoc hTC4.isRMU := by
  simp only [isPseudoproductAssoc_iff, isRightPseudoproductAssoc_iff,
    pseudoproduct_eq_rightPseudoproduct]
/-- The two-sided extension ${\mathcal S}(C) = (C, \otimes, D, R)$ of a `(TC4)` category with
biaction `B` in which $\otimes$ is associative. -/
@[instance_reducible] def extensionBiunary (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    BiunarySemigroup C := B.leftExtensionBiunary hTC4.isLMU hAssoc
@[simp] theorem extensionBiunary_mul (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    (B.extensionBiunary hTC4 hAssoc).mul = B.pseudoproduct hTC4 := rfl
@[simp] theorem extensionBiunary_domOp (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    (B.extensionBiunary hTC4 hAssoc).domOp = B.domOp := rfl
@[simp] theorem extensionBiunary_ranOp (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    (B.extensionBiunary hTC4 hAssoc).ranOp = B.ranOp := rfl
theorem extensionBiunary_eq_leftExtensionBiunary (hTC4 : B.IsTC4)
    (hAssoc : B.IsPseudoproductAssoc hTC4) :
    B.extensionBiunary hTC4 hAssoc = B.leftExtensionBiunary hTC4.isLMU hAssoc := rfl
theorem extensionBiunary_eq_rightExtensionBiunary (hTC4 : B.IsTC4)
    (hAssoc : B.IsPseudoproductAssoc hTC4) :
    B.extensionBiunary hTC4 hAssoc = B.rightExtensionBiunary hTC4.isRMU
      ((B.isPseudoproductAssoc_iff_isRightPseudoproductAssoc hTC4).mp hAssoc) :=
  BiunarySemigroup.ext (B.pseudoproduct_eq_rightPseudoproduct hTC4) rfl rfl
end SymmetricPseudoproduct
end BiactionCategory

namespace BiactionFunctor
section SymmetricPseudoproductPreservation
variable {α : Type u} {β : Type v} {γ : Type w}
  {B₁ : BiactionCategory α} {B₂ : BiactionCategory β} {B₃ : BiactionCategory γ}
/-- Every `BiactionFunctor` between `(TC4)` categories with biaction preserves `pseudoproduct`. -/
theorem map_pseudoproduct (F : BiactionFunctor B₁ B₂) (h₁ : B₁.IsTC4) (h₂ : B₂.IsTC4) (s t : α) :
    F (B₁.pseudoproduct h₁ s t) = B₂.pseudoproduct h₂ (F s) (F t) :=
  F.map_leftPseudoproduct h₁.isLMU h₂.isLMU s t
/-- Induced `Papers.arxiv_2305_08064.BiunaryHom` between two-sided extensions from a
`BiactionFunctor`. -/
def toExtensionBiunaryHom (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsTC4) (ha₁ : B₁.IsPseudoproductAssoc h₁)
    (h₂ : B₂.IsTC4) (ha₂ : B₂.IsPseudoproductAssoc h₂) :
    @BiunaryHom α β (B₁.extensionBiunary h₁ ha₁) (B₂.extensionBiunary h₂ ha₂) :=
  F.toLeftExtensionBiunaryHom h₁.isLMU ha₁ h₂.isLMU ha₂
@[simp, grind =] theorem toExtensionBiunaryHom_apply (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsTC4) (ha₁ : B₁.IsPseudoproductAssoc h₁)
    (h₂ : B₂.IsTC4) (ha₂ : B₂.IsPseudoproductAssoc h₂) (x : α) :
    F.toExtensionBiunaryHom h₁ ha₁ h₂ ha₂ x = F x := rfl
@[simp, grind =] theorem toExtensionBiunaryHom_id
    (h₁ : B₁.IsTC4) (ha₁ : B₁.IsPseudoproductAssoc h₁) :
    (BiactionFunctor.id B₁).toExtensionBiunaryHom h₁ ha₁ h₁ ha₁ =
      @BiunaryHom.id α (B₁.extensionBiunary h₁ ha₁) :=
  BiactionFunctor.toLeftExtensionBiunaryHom_id h₁.isLMU ha₁
@[grind =] theorem toExtensionBiunaryHom_comp
    (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂)
    (h₁ : B₁.IsTC4) (ha₁ : B₁.IsPseudoproductAssoc h₁)
    (h₂ : B₂.IsTC4) (ha₂ : B₂.IsPseudoproductAssoc h₂)
    (h₃ : B₃.IsTC4) (ha₃ : B₃.IsPseudoproductAssoc h₃) :
    (G.comp F).toExtensionBiunaryHom h₁ ha₁ h₃ ha₃ =
      @BiunaryHom.comp α β γ
        (B₁.extensionBiunary h₁ ha₁) (B₂.extensionBiunary h₂ ha₂) (B₃.extensionBiunary h₃ ha₃)
        (G.toExtensionBiunaryHom h₂ ha₂ h₃ ha₃) (F.toExtensionBiunaryHom h₁ ha₁ h₂ ha₂) :=
  BiactionFunctor.toLeftExtensionBiunaryHom_comp G F h₁.isLMU ha₁ h₂.isLMU ha₂ h₃.isLMU ha₃
end SymmetricPseudoproductPreservation
end BiactionFunctor

/-- The symmetric pseudoproduct on `notAssocBiactionCategory` is not associative, witnessing that
`(TC4)` alone does not force associativity of $\otimes$. -/
theorem not_isPseudoproductAssoc_notAssocBiactionCategory :
    ¬ notAssocBiactionCategory.IsPseudoproductAssoc isTC4_notAssocBiactionCategory :=
  not_isLeftPseudoproductAssoc_notAssocBiactionCategory

/-! ### 2. Match-Up Extensions and First ESN Category Isomorphism -/

namespace BiactionCategory
section MatchUpExtension
variable (S : Type u) [BiunarySemigroup S] [IsCatSemigroup S]
/-- For a cat-semigroup `S` satisfying `IsMatchUp`, `ofCatSemigroup S` satisfies `(TC4)`. -/
theorem isTC4_ofCatSemigroup_of_isMatchUp [IsMatchUp S] : (ofCatSemigroup S).IsTC4 :=
  (isTC4_ofCatSemigroup_iff S).mpr inferInstance
variable {S} in
/-- On `ofCatSemigroup S`, `pseudoproduct` coincides with semigroup multiplication. -/
@[simp, grind =] theorem ofCatSemigroup_pseudoproduct
    (hTC4 : (ofCatSemigroup S).IsTC4) (s t : S) :
    (ofCatSemigroup S).pseudoproduct hTC4 s t = s * t :=
  ofCatSemigroup_leftPseudoproduct hTC4.isLMU s t
variable {S} in
/-- On `ofCatSemigroup S`, `pseudoproduct` is associative whenever `(TC4)` holds. -/
theorem isPseudoproductAssoc_ofCatSemigroup (hTC4 : (ofCatSemigroup S).IsTC4) :
    (ofCatSemigroup S).IsPseudoproductAssoc hTC4 :=
  isLeftPseudoproductAssoc_ofCatSemigroup hTC4.isLMU
variable {S} in
/-- The two-sided extension of `ofCatSemigroup S` recovers `‹BiunarySemigroup S›`. -/
theorem ofCatSemigroup_extensionBiunary (hTC4 : (ofCatSemigroup S).IsTC4)
    (hAssoc : (ofCatSemigroup S).IsPseudoproductAssoc hTC4) :
    (ofCatSemigroup S).extensionBiunary hTC4 hAssoc = ‹BiunarySemigroup S› :=
  ofCatSemigroup_leftExtensionBiunary hTC4.isLMU hAssoc
/-- If `S` is a cat-semigroup satisfying `IsMatchUp`, `ofCatSemigroup S` satisfies `(TC4)` and its
pseudoproduct coincides with multiplication on `S`. -/
theorem isTC4_and_pseudoproduct_ofCatSemigroup [IsMatchUp S] :
    ∃ hTC4 : (ofCatSemigroup S).IsTC4,
      ∀ s t : S, (ofCatSemigroup S).pseudoproduct hTC4 s t = s * t :=
  ⟨isTC4_ofCatSemigroup_of_isMatchUp S, ofCatSemigroup_pseudoproduct _⟩
end MatchUpExtension

section TwoSidedExtensionProperties
variable {C : Type u} (B : BiactionCategory C)
/-- Under `(TC4)` and associativity of $\otimes$, `B.extensionBiunary` is a precat-semigroup. -/
theorem isPrecatSemigroup_extensionBiunary (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    @IsPrecatSemigroup C (B.extensionBiunary hTC4 hAssoc) :=
  B.isPrecatSemigroup_leftExtensionBiunary hTC4.isLMU hAssoc
/-- Under `(TC4)` and associativity of $\otimes$, `B.extensionBiunary` is a cat-semigroup. -/
theorem isCatSemigroup_extensionBiunary (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    @IsCatSemigroup C (B.extensionBiunary hTC4 hAssoc) :=
  B.isCatSemigroup_leftExtensionBiunary hTC4.isLMU hAssoc
/-- Under `(TC4)` and associativity of $\otimes$, `B.extensionBiunary` satisfies `IsMatchUp`. -/
theorem isMatchUp_extensionBiunary (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    @IsMatchUp C (B.extensionBiunary hTC4 hAssoc) := by
  have hL := B.isLeftMatchUp_leftExtensionBiunary hTC4.isLMU hTC4.isTC4L hAssoc
  have hAssocR := (B.isPseudoproductAssoc_iff_isRightPseudoproductAssoc hTC4).mp hAssoc
  have hR' := B.isRightMatchUp_rightExtensionBiunary hTC4.isRMU hTC4.isTC4R hAssocR
  have hR : @IsRightMatchUp C (B.extensionBiunary hTC4 hAssoc) := by
    rwa [B.extensionBiunary_eq_rightExtensionBiunary hTC4 hAssoc]
  exact (@isMatchUp_iff C (B.extensionBiunary hTC4 hAssoc)).mpr ⟨hL, hR⟩
/-- Round-trip identity ${\mathcal C}({\mathcal S}(B)) = B$ under `(TC4)` and associativity of
$\otimes$. -/
theorem ofCatSemigroup_extensionBiunary_eq (hTC4 : B.IsTC4) (hAssoc : B.IsPseudoproductAssoc hTC4) :
    @BiactionCategory.ofCatSemigroup C (B.extensionBiunary hTC4 hAssoc)
      (B.isCatSemigroup_extensionBiunary hTC4 hAssoc) = B :=
  B.ofCatSemigroup_leftExtensionBiunary_eq hTC4.isLMU hTC4.isTC4L hAssoc
end TwoSidedExtensionProperties
end BiactionCategory

/-- Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between cat-semigroups
satisfying `IsMatchUp` and `(TC4)` categories with biaction in which $\otimes$ is associative. -/
noncomputable def matchUpESNCatIso :
    Cat.of (BundledBiunarySubcat.{u}
      (fun S _ ↦ IsCatSemigroup S ∧ IsMatchUp S)) ≅
    Cat.of (BundledBiactionSubcat.{u} (fun B ↦ ∃ hTC4 : B.IsTC4, B.IsPseudoproductAssoc hTC4)) :=
  restrictESNCatIso (fun S _ ↦ IsCatSemigroup S ∧ IsMatchUp S)
    (fun B ↦ ∃ hTC4 : B.IsTC4, B.IsPseudoproductAssoc hTC4)
    (fun _ _ ⟨hCat, hMU⟩ ↦ ⟨hCat, hMU.toIsLeftMatchUp⟩)
    (fun S _ ⟨hCat, hMU⟩ ↦ let _ := hCat; let _ := hMU
      ⟨BiactionCategory.isTC4_ofCatSemigroup_of_isMatchUp S,
       BiactionCategory.isPseudoproductAssoc_ofCatSemigroup _⟩)
    (fun B ⟨hTC4, hAssoc⟩ ↦ ⟨hTC4.isLMU, hTC4.isTC4L, hAssoc,
      B.isCatSemigroup_extensionBiunary hTC4 hAssoc, B.isMatchUp_extensionBiunary hTC4 hAssoc⟩)

/-! ### 3. Conditions `(TC7)` and `(TC7')` and DRC-Semigroup Specialization -/

namespace BiactionCategory
section TC7AndPrime
variable {C : Type u} (B : BiactionCategory C)
/-- Condition `(TC7a)`: whenever $(a \mid D(b)) \circ (R(a \mid D(b)) \mid b) = ab$, for every
$e \in C^0$, $(e \mid (a \mid D(b))) \circ (R(e \mid (a \mid D(b))) \mid b) = e \mid ab$. -/
def IsTC7a : Prop := ∀ {a b ab : C},
  B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId (B.rightAct a (B.domId b))) b) =
    some ab → ∀ e : B.identities, B.comp? (B.leftAct e (B.rightAct a (B.domId b)))
      (B.leftAct (B.ranId (B.leftAct e (B.rightAct a (B.domId b)))) b) = some (B.leftAct e ab)
theorem isTC7a_def : B.IsTC7a = ∀ {a b ab : C},
    B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId (B.rightAct a (B.domId b))) b) =
      some ab → ∀ e : B.identities, B.comp? (B.leftAct e (B.rightAct a (B.domId b)))
        (B.leftAct (B.ranId (B.leftAct e (B.rightAct a (B.domId b)))) b) =
        some (B.leftAct e ab) := rfl
variable {B} in @[grind =] theorem isTC7a_iff : B.IsTC7a ↔ ∀ {a b ab : C},
    B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId (B.rightAct a (B.domId b))) b) =
      some ab → ∀ e : B.identities, B.comp? (B.leftAct e (B.rightAct a (B.domId b)))
        (B.leftAct (B.ranId (B.leftAct e (B.rightAct a (B.domId b)))) b) =
        some (B.leftAct e ab) := Iff.rfl
/-- Condition `(TC7b)`: whenever $(a \mid D(R(a) \mid b)) \circ (R(a) \mid b) = ab$, for every
$e \in C^0$, $(a \mid D((R(a) \mid b) \mid e)) \circ ((R(a) \mid b) \mid e) = ab \mid e$. -/
def IsTC7b : Prop := ∀ {a b ab : C},
  B.comp? (B.rightAct a (B.domId (B.leftAct (B.ranId a) b))) (B.leftAct (B.ranId a) b) =
    some ab → ∀ e : B.identities,
    B.comp? (B.rightAct a (B.domId (B.rightAct (B.leftAct (B.ranId a) b) e)))
      (B.rightAct (B.leftAct (B.ranId a) b) e) = some (B.rightAct ab e)
theorem isTC7b_def : B.IsTC7b = ∀ {a b ab : C},
    B.comp? (B.rightAct a (B.domId (B.leftAct (B.ranId a) b))) (B.leftAct (B.ranId a) b) =
      some ab → ∀ e : B.identities,
      B.comp? (B.rightAct a (B.domId (B.rightAct (B.leftAct (B.ranId a) b) e)))
        (B.rightAct (B.leftAct (B.ranId a) b) e) = some (B.rightAct ab e) := rfl
variable {B} in @[grind =] theorem isTC7b_iff : B.IsTC7b ↔ ∀ {a b ab : C},
    B.comp? (B.rightAct a (B.domId (B.leftAct (B.ranId a) b))) (B.leftAct (B.ranId a) b) =
      some ab → ∀ e : B.identities,
      B.comp? (B.rightAct a (B.domId (B.rightAct (B.leftAct (B.ranId a) b) e)))
        (B.rightAct (B.leftAct (B.ranId a) b) e) = some (B.rightAct ab e) := Iff.rfl
/-- Condition `(TC7)`: conjunction of `(TC7a)` and `(TC7b)`. -/
def IsTC7 : Prop := B.IsTC7a ∧ B.IsTC7b
theorem isTC7_def : B.IsTC7 = (B.IsTC7a ∧ B.IsTC7b) := rfl
variable {B} in @[grind =] theorem isTC7_iff : B.IsTC7 ↔ B.IsTC7a ∧ B.IsTC7b := Iff.rfl
/-- Under `(TC4)`, `(TC7a)` is equivalent to $e \mid (a \otimes_l b) = (e \mid a) \otimes_l b$. -/
theorem isTC7a_iff_leftAct_leftPseudoproduct (hTC4 : B.IsTC4) :
    B.IsTC7a ↔ ∀ (e : B.identities) (a b : C), B.leftAct e (B.leftPseudoproduct hTC4.isLMU a b) =
      B.leftPseudoproduct hTC4.isLMU (B.leftAct e a) b := by
  refine ⟨fun h7a e a b ↦ ?_, fun heq {a b ab} hab e ↦ ?_⟩
  · have hc := B.isTC7a_iff.mp h7a (B.comp?_eq_some_leftPseudoproduct hTC4.isLMU a b) e
    rw [← B.tc6 e (B.domId b) a] at hc
    exact Option.some.inj
      (hc.symm.trans (B.comp?_eq_some_leftPseudoproduct hTC4.isLMU (B.leftAct e a) b))
  · have hab' := Option.some.inj (hab.symm.trans (B.comp?_eq_some_leftPseudoproduct hTC4.isLMU a b))
    rw [hab', heq e a b, ← B.tc6 e (B.domId b) a]
    exact B.comp?_eq_some_leftPseudoproduct hTC4.isLMU (B.leftAct e a) b
/-- Under `(TC4)`, `(TC7b)` is equivalent to $(a \otimes_r b) \mid e = a \otimes_r (b \mid e)$. -/
theorem isTC7b_iff_rightAct_rightPseudoproduct (hTC4 : B.IsTC4) :
    B.IsTC7b ↔ ∀ (a b : C) (e : B.identities), B.rightAct (B.rightPseudoproduct hTC4.isRMU a b) e =
      B.rightPseudoproduct hTC4.isRMU a (B.rightAct b e) := by
  refine ⟨fun h7b a b e ↦ ?_, fun heq {a b ab} hab e ↦ ?_⟩
  · have hc := B.isTC7b_iff.mp h7b (B.comp?_eq_some_rightPseudoproduct hTC4.isRMU a b) e
    rw [B.tc6 (B.ranId a) e b] at hc
    exact Option.some.inj
      (hc.symm.trans (B.comp?_eq_some_rightPseudoproduct hTC4.isRMU a (B.rightAct b e)))
  · have hab' :=
      Option.some.inj (hab.symm.trans (B.comp?_eq_some_rightPseudoproduct hTC4.isRMU a b))
    rw [hab', heq a b e, B.tc6 (B.ranId a) e b]
    exact B.comp?_eq_some_rightPseudoproduct hTC4.isRMU a (B.rightAct b e)
/-- Under `(TC4)`, `(TC7)` is equivalent to $e \mid (a \otimes_l b) = (e \mid a) \otimes_l b$ and
$(a \otimes_r b) \mid e = a \otimes_r (b \mid e)$. -/
theorem isTC7_iff_leftAct_and_rightAct (hTC4 : B.IsTC4) :
    B.IsTC7 ↔ (∀ (e : B.identities) (a b : C), B.leftAct e (B.leftPseudoproduct hTC4.isLMU a b) =
        B.leftPseudoproduct hTC4.isLMU (B.leftAct e a) b) ∧
      (∀ (a b : C) (e : B.identities), B.rightAct (B.rightPseudoproduct hTC4.isRMU a b) e =
        B.rightPseudoproduct hTC4.isRMU a (B.rightAct b e)) :=
  B.isTC7_iff.trans <| and_congr (B.isTC7a_iff_leftAct_leftPseudoproduct hTC4)
    (B.isTC7b_iff_rightAct_rightPseudoproduct hTC4)
/-- Under `(TC4)`, `(TC7)` is equivalent to $e \mid (a \otimes b) = (e \mid a) \otimes b$ and
$(a \otimes b) \mid e = a \otimes (b \mid e)$ for all $a, b \in C$ and $e \in C^0$. -/
theorem isTC7_iff_pseudoproduct_act (hTC4 : B.IsTC4) :
    B.IsTC7 ↔ (∀ (e : B.identities) (a b : C),
        B.leftAct e (B.pseudoproduct hTC4 a b) = B.pseudoproduct hTC4 (B.leftAct e a) b) ∧
      (∀ (a b : C) (e : B.identities),
        B.rightAct (B.pseudoproduct hTC4 a b) e = B.pseudoproduct hTC4 a (B.rightAct b e)) := by
  rw [B.isTC7_iff_leftAct_and_rightAct hTC4]
  simp only [B.pseudoproduct_def, B.leftPseudoproduct_eq_rightPseudoproduct_of_isTC4 hTC4]
/-- In a `(TC4)` category with biaction, $\otimes$ is associative if and only if `(TC7)` holds. -/
theorem isPseudoproductAssoc_iff_isTC7 (hTC4 : B.IsTC4) :
    B.IsPseudoproductAssoc hTC4 ↔ B.IsTC7 := by
  rw [B.isTC7_iff_leftAct_and_rightAct hTC4]
  refine ⟨fun hAssoc ↦ ⟨fun e a b ↦ ?_, fun a b e ↦ ?_⟩, fun ⟨h7a, h7b⟩ a b c ↦ ?_⟩
  · rw [← B.pseudoproduct_eq_leftPseudoproduct hTC4, ← B.pseudoproduct_left_id hTC4 e,
      ← hAssoc e.1 a b, B.pseudoproduct_left_id, B.pseudoproduct_eq_leftPseudoproduct]
  · rw [← B.pseudoproduct_eq_rightPseudoproduct hTC4, ← B.pseudoproduct_right_id hTC4 _ e,
      hAssoc a b e.1, B.pseudoproduct_right_id, B.pseudoproduct_eq_rightPseudoproduct]
  · let M := B.rightAct (B.leftAct (B.ranId a) b) (B.domId c)
    let v₁ := B.rightAct a (B.domId M); let v₃ := B.leftAct (B.ranId M) c
    let X := B.rightAct (B.rightPseudoproduct hTC4.isRMU a b) (B.domId c)
    let Y := B.leftAct (B.ranId a) (B.leftPseudoproduct hTC4.isLMU b c)
    have hX : B.comp? v₁ M = some X := by
      have hc := B.comp?_eq_some_rightPseudoproduct hTC4.isRMU a (B.rightAct b (B.domId c))
      rwa [← h7b a b (B.domId c), ← B.tc6 (B.ranId a) (B.domId c) b] at hc
    have hY : B.comp? M v₃ = some Y := by
      have hc := B.comp?_eq_some_leftPseudoproduct hTC4.isLMU (B.leftAct (B.ranId a) b) c
      rwa [← h7a (B.ranId a) b c] at hc
    have hranX : B.ranId X = B.ranId M := Subtype.ext (B.ranOp_of_comp?_eq_some hX)
    have hdomY : B.domId Y = B.domId M := Subtype.ext (B.domOp_of_comp?_eq_some hY)
    have h_lhs : B.comp? X v₃ = some (B.pseudoproduct hTC4 (B.pseudoproduct hTC4 a b) c) := by
      rw [B.pseudoproduct_def hTC4 _ c, B.pseudoproduct_eq_rightPseudoproduct hTC4 a b]
      have hc := B.comp?_eq_some_leftPseudoproduct hTC4.isLMU
        (B.rightPseudoproduct hTC4.isRMU a b) c
      rwa [hranX] at hc
    have h_rhs : B.comp? v₁ Y = some (B.pseudoproduct hTC4 a (B.pseudoproduct hTC4 b c)) := by
      rw [B.pseudoproduct_eq_rightPseudoproduct hTC4 a _, B.pseudoproduct_def hTC4 b c]
      have hc := B.comp?_eq_some_rightPseudoproduct hTC4.isRMU a
        (B.leftPseudoproduct hTC4.isLMU b c)
      rwa [hdomY] at hc
    exact (B.comp?_assoc hY h_rhs hX h_lhs).symm
/-- Condition `(TC7a')`: $(a \mid D(b)) \circ (R(a \mid D(b)) \mid b)$ exists and satisfies
`(TC7a)` for all $a, b \in C$ and $e \in C^0$. -/
def IsTC7aPrime : Prop := ∀ a b : C, ∃ ab : C,
  B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId (B.rightAct a (B.domId b))) b) =
    some ab ∧ ∀ e : B.identities, B.comp? (B.leftAct e (B.rightAct a (B.domId b)))
      (B.leftAct (B.ranId (B.leftAct e (B.rightAct a (B.domId b)))) b) = some (B.leftAct e ab)
theorem isTC7aPrime_def : B.IsTC7aPrime = ∀ a b : C, ∃ ab : C,
    B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId (B.rightAct a (B.domId b))) b) =
      some ab ∧ ∀ e : B.identities, B.comp? (B.leftAct e (B.rightAct a (B.domId b)))
        (B.leftAct (B.ranId (B.leftAct e (B.rightAct a (B.domId b)))) b) =
        some (B.leftAct e ab) := rfl
variable {B} in @[grind =] theorem isTC7aPrime_iff : B.IsTC7aPrime ↔ ∀ a b : C, ∃ ab : C,
    B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId (B.rightAct a (B.domId b))) b) =
      some ab ∧ ∀ e : B.identities, B.comp? (B.leftAct e (B.rightAct a (B.domId b)))
        (B.leftAct (B.ranId (B.leftAct e (B.rightAct a (B.domId b)))) b) =
        some (B.leftAct e ab) := Iff.rfl
/-- Condition `(TC7b')`: $(a \mid D(R(a) \mid b)) \circ (R(a) \mid b)$ exists and satisfies
`(TC7b)` for all $a, b \in C$ and $e \in C^0$. -/
def IsTC7bPrime : Prop := ∀ a b : C, ∃ ab : C,
  B.comp? (B.rightAct a (B.domId (B.leftAct (B.ranId a) b))) (B.leftAct (B.ranId a) b) =
    some ab ∧ ∀ e : B.identities,
    B.comp? (B.rightAct a (B.domId (B.rightAct (B.leftAct (B.ranId a) b) e)))
      (B.rightAct (B.leftAct (B.ranId a) b) e) = some (B.rightAct ab e)
theorem isTC7bPrime_def : B.IsTC7bPrime = ∀ a b : C, ∃ ab : C,
    B.comp? (B.rightAct a (B.domId (B.leftAct (B.ranId a) b))) (B.leftAct (B.ranId a) b) =
      some ab ∧ ∀ e : B.identities,
      B.comp? (B.rightAct a (B.domId (B.rightAct (B.leftAct (B.ranId a) b) e)))
        (B.rightAct (B.leftAct (B.ranId a) b) e) = some (B.rightAct ab e) := rfl
variable {B} in @[grind =] theorem isTC7bPrime_iff : B.IsTC7bPrime ↔ ∀ a b : C, ∃ ab : C,
    B.comp? (B.rightAct a (B.domId (B.leftAct (B.ranId a) b))) (B.leftAct (B.ranId a) b) =
      some ab ∧ ∀ e : B.identities,
      B.comp? (B.rightAct a (B.domId (B.rightAct (B.leftAct (B.ranId a) b) e)))
        (B.rightAct (B.leftAct (B.ranId a) b) e) = some (B.rightAct ab e) := Iff.rfl
/-- Condition `(TC7')`: conjunction of `(TC7a')` and `(TC7b')`. -/
def IsTC7Prime : Prop := B.IsTC7aPrime ∧ B.IsTC7bPrime
theorem isTC7Prime_def : B.IsTC7Prime = (B.IsTC7aPrime ∧ B.IsTC7bPrime) := rfl
variable {B} in @[grind =] theorem isTC7Prime_iff : B.IsTC7Prime ↔ B.IsTC7aPrime ∧ B.IsTC7bPrime :=
  Iff.rfl
variable {B} in
/-- Condition `(TC7a')` implies `(TC7a)`. -/
theorem IsTC7aPrime.isTC7a (h : B.IsTC7aPrime) : B.IsTC7a := fun {a b _} hab e ↦ by
  obtain ⟨_, hab', he'⟩ := B.isTC7aPrime_iff.mp h a b; cases hab'.symm.trans hab; exact he' e
variable {B} in
/-- Condition `(TC7b')` implies `(TC7b)`. -/
theorem IsTC7bPrime.isTC7b (h : B.IsTC7bPrime) : B.IsTC7b := fun {a b _} hab e ↦ by
  obtain ⟨_, hab', he'⟩ := B.isTC7bPrime_iff.mp h a b; cases hab'.symm.trans hab; exact he' e
variable {B} in
/-- Condition `(TC7a')` implies `(TC4a)`. -/
theorem IsTC7aPrime.isTC4a (h : B.IsTC7aPrime) : B.IsTC4a :=
  B.isTC4a_iff.mpr fun {a b _} hab e ↦ by
    obtain ⟨_, hab', he'⟩ := B.isTC7aPrime_iff.mp h a b
    have hdid : B.domId b = B.ranId a := Subtype.ext (B.ranOp_eq_domOp_of_comp?_eq_some hab).symm
    have ha : B.rightAct a (B.domId b) = a := by rw [hdid, B.rightAct_ranId]
    rw [ha, ← hdid, B.leftAct_domId] at hab'; cases hab'.symm.trans hab
    have hc := he' e; rwa [ha] at hc
variable {B} in
/-- Condition `(TC7b')` implies `(TC4b)`. -/
theorem IsTC7bPrime.isTC4b (h : B.IsTC7bPrime) : B.IsTC4b :=
  B.isTC4b_iff.mpr fun {a b _} hab e ↦ by
    obtain ⟨_, hab', he'⟩ := B.isTC7bPrime_iff.mp h a b
    have hrid : B.ranId a = B.domId b := Subtype.ext (B.ranOp_eq_domOp_of_comp?_eq_some hab)
    have hb : B.leftAct (B.ranId a) b = b := by rw [hrid, B.leftAct_domId]
    have ha : B.rightAct a (B.domId (B.leftAct (B.ranId a) b)) = a := by
      rw [hb, ← hrid, B.rightAct_ranId]
    rw [ha, hb] at hab'; cases hab'.symm.trans hab
    have hc := he' e; rwa [hb] at hc
variable {B} in
/-- Condition `(TC7')` implies `(TC4)`. -/
theorem IsTC7Prime.isTC4 (h : B.IsTC7Prime) : B.IsTC4 :=
  B.isTC4_iff.mpr ⟨(B.isTC7Prime_iff.mp h).1.isTC4a, (B.isTC7Prime_iff.mp h).2.isTC4b⟩
variable {B} in
/-- Condition `(TC7')` implies `(TC7)`. -/
theorem IsTC7Prime.isTC7 (h : B.IsTC7Prime) : B.IsTC7 :=
  B.isTC7_iff.mpr ⟨(B.isTC7Prime_iff.mp h).1.isTC7a, (B.isTC7Prime_iff.mp h).2.isTC7b⟩
/-- A category with biaction satisfies `(TC4)` and `(TC7)` if and only if it satisfies `(TC7')`. -/
theorem isTC4_and_isTC7_iff_isTC7Prime : (B.IsTC4 ∧ B.IsTC7) ↔ B.IsTC7Prime := by
  refine ⟨fun ⟨h4, h7⟩ ↦ B.isTC7Prime_iff.mpr ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun h7' ↦ ⟨h7'.isTC4, h7'.isTC7⟩⟩
  · have hc := B.comp?_eq_some_leftPseudoproduct h4.isLMU a b
    exact ⟨_, hc, B.isTC7a_iff.mp (B.isTC7_iff.mp h7).1 hc⟩
  · have hc := B.comp?_eq_some_rightPseudoproduct h4.isRMU a b
    exact ⟨_, hc, B.isTC7b_iff.mp (B.isTC7_iff.mp h7).2 hc⟩
/-- A category with biaction satisfies `(TC4)` and associativity of $\otimes$ if and only if it
satisfies `(TC7')`. -/
theorem isTC4_and_isPseudoproductAssoc_iff_isTC7Prime :
    (∃ hTC4 : B.IsTC4, B.IsPseudoproductAssoc hTC4) ↔ B.IsTC7Prime :=
  ⟨fun ⟨h4, hAssoc⟩ ↦ B.isTC4_and_isTC7_iff_isTC7Prime.mp
      ⟨h4, (B.isPseudoproductAssoc_iff_isTC7 h4).mp hAssoc⟩,
   fun h7' ↦ ⟨h7'.isTC4, (B.isPseudoproductAssoc_iff_isTC7 h7'.isTC4).mpr h7'.isTC7⟩⟩
end TC7AndPrime
end BiactionCategory

/-- `notAssocBiactionCategory` refutes `(TC7)` while satisfying `(TC4)`. -/
theorem not_isTC7_notAssocBiactionCategory : ¬ notAssocBiactionCategory.IsTC7 := fun h7 ↦
  not_isPseudoproductAssoc_notAssocBiactionCategory
    ((notAssocBiactionCategory.isPseudoproductAssoc_iff_isTC7 isTC4_notAssocBiactionCategory).mpr
      h7)

/-- Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between cat-semigroups
satisfying `IsMatchUp` and categories with biaction satisfying `(TC4)` and `(TC7)`. -/
noncomputable def matchUpTC7ESNCatIso :
    Cat.of (BundledBiunarySubcat.{u}
      (fun S _ ↦ IsCatSemigroup S ∧ IsMatchUp S)) ≅
    Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsTC4 ∧ B.IsTC7)) :=
  restrictESNCatIso (fun S _ ↦ IsCatSemigroup S ∧ IsMatchUp S)
    (fun B ↦ B.IsTC4 ∧ B.IsTC7) (fun _ _ ⟨hCat, hMU⟩ ↦ ⟨hCat, hMU.toIsLeftMatchUp⟩)
    (fun S _ ⟨hCat, hMU⟩ ↦
      let _ := hCat; let _ := hMU; let h4 := BiactionCategory.isTC4_ofCatSemigroup_of_isMatchUp S
      ⟨h4, ((BiactionCategory.ofCatSemigroup S).isPseudoproductAssoc_iff_isTC7 h4).mp
        (BiactionCategory.isPseudoproductAssoc_ofCatSemigroup h4)⟩)
    (fun B ⟨h4, h7⟩ ↦ let hAssoc := (B.isPseudoproductAssoc_iff_isTC7 h4).mpr h7
      ⟨h4.isLMU, h4.isTC4L, hAssoc, B.isCatSemigroup_extensionBiunary h4 hAssoc,
       B.isMatchUp_extensionBiunary h4 hAssoc⟩)

/-- Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between cat-semigroups
satisfying `IsMatchUp` and categories with biaction satisfying `(TC7')`. -/
noncomputable def matchUpTC7PrimeESNCatIso :
    Cat.of (BundledBiunarySubcat.{u}
      (fun S _ ↦ IsCatSemigroup S ∧ IsMatchUp S)) ≅
    Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsTC7Prime)) :=
  restrictESNCatIso (fun S _ ↦ IsCatSemigroup S ∧ IsMatchUp S)
    (fun B ↦ B.IsTC7Prime) (fun _ _ ⟨hCat, hMU⟩ ↦ ⟨hCat, hMU.toIsLeftMatchUp⟩)
    (fun S _ ⟨hCat, hMU⟩ ↦
      let _ := hCat; let _ := hMU; let h4 := BiactionCategory.isTC4_ofCatSemigroup_of_isMatchUp S
      (BiactionCategory.ofCatSemigroup S).isTC4_and_isPseudoproductAssoc_iff_isTC7Prime.mp
        ⟨h4, BiactionCategory.isPseudoproductAssoc_ofCatSemigroup h4⟩)
    (fun B h7' ↦
      let h4 := h7'.isTC4; let hAssoc := (B.isPseudoproductAssoc_iff_isTC7 h4).mpr h7'.isTC7
      ⟨h4.isLMU, h4.isTC4L, hAssoc, B.isCatSemigroup_extensionBiunary h4 hAssoc,
       B.isMatchUp_extensionBiunary h4 hAssoc⟩)

namespace BiactionCategory
section DRCBiaction
variable {C : Type u} (B : BiactionCategory C)
/-- Category-with-biaction axioms characterizing categories arising from DRC-semigroups: `(TC4)`,
`(TC7)`, $R(e \mid f) = R(e \mid f) \mid f = f \mid R(e \mid f)$, and
$D(e \mid f) = e \mid D(e \mid f) = D(e \mid f) \mid e$ for all $e, f \in C^0$. -/
def IsDRCBiaction : Prop := B.IsTC4 ∧ B.IsTC7 ∧
  (∀ e f : B.identities, B.ranOp (B.leftAct e f.1) = B.rightAct (B.ranOp (B.leftAct e f.1)) f) ∧
  (∀ e f : B.identities, B.ranOp (B.leftAct e f.1) = B.leftAct f (B.ranOp (B.leftAct e f.1))) ∧
  (∀ e f : B.identities, B.domOp (B.leftAct e f.1) = B.leftAct e (B.domOp (B.leftAct e f.1))) ∧
  (∀ e f : B.identities, B.domOp (B.leftAct e f.1) = B.rightAct (B.domOp (B.leftAct e f.1)) e)
theorem isDRCBiaction_def : B.IsDRCBiaction = (B.IsTC4 ∧ B.IsTC7 ∧
    (∀ e f : B.identities, B.ranOp (B.leftAct e f.1) = B.rightAct (B.ranOp (B.leftAct e f.1)) f) ∧
    (∀ e f : B.identities, B.ranOp (B.leftAct e f.1) = B.leftAct f (B.ranOp (B.leftAct e f.1))) ∧
    (∀ e f : B.identities, B.domOp (B.leftAct e f.1) = B.leftAct e (B.domOp (B.leftAct e f.1))) ∧
    (∀ e f : B.identities,
      B.domOp (B.leftAct e f.1) = B.rightAct (B.domOp (B.leftAct e f.1)) e)) := rfl
variable {B} in @[grind =] theorem isDRCBiaction_iff : B.IsDRCBiaction ↔ B.IsTC4 ∧ B.IsTC7 ∧
    (∀ e f : B.identities, B.ranOp (B.leftAct e f.1) = B.rightAct (B.ranOp (B.leftAct e f.1)) f) ∧
    (∀ e f : B.identities, B.ranOp (B.leftAct e f.1) = B.leftAct f (B.ranOp (B.leftAct e f.1))) ∧
    (∀ e f : B.identities, B.domOp (B.leftAct e f.1) = B.leftAct e (B.domOp (B.leftAct e f.1))) ∧
    (∀ e f : B.identities,
      B.domOp (B.leftAct e f.1) = B.rightAct (B.domOp (B.leftAct e f.1)) e) := Iff.rfl
variable {B} in
/-- Every DRC category with biaction satisfies `(TC4)`. -/
theorem IsDRCBiaction.isTC4 (h : B.IsDRCBiaction) : B.IsTC4 := (B.isDRCBiaction_iff.mp h).1
variable {B} in
/-- Every DRC category with biaction satisfies `(TC7)`. -/
theorem IsDRCBiaction.isTC7 (h : B.IsDRCBiaction) : B.IsTC7 := (B.isDRCBiaction_iff.mp h).2.1
variable {B} in
/-- Every DRC category with biaction has an associative pseudoproduct. -/
theorem IsDRCBiaction.isPseudoproductAssoc (h : B.IsDRCBiaction) :
    B.IsPseudoproductAssoc h.isTC4 := (B.isPseudoproductAssoc_iff_isTC7 h.isTC4).mpr h.isTC7
/-- For any DRC-semigroup `S`, `ofCatSemigroup S` satisfies `IsDRCBiaction`. -/
theorem isDRCBiaction_ofCatSemigroup (S : Type u) [BiunarySemigroup S]
    [IsDRCSemigroup S] : (ofCatSemigroup S).IsDRCBiaction := by
  have h4 := isTC4_ofCatSemigroup_of_isMatchUp S
  have h7 := ((ofCatSemigroup S).isPseudoproductAssoc_iff_isTC7 h4).mp
    (isPseudoproductAssoc_ofCatSemigroup h4)
  refine (ofCatSemigroup S).isDRCBiaction_iff.mpr
    ⟨h4, h7, fun e f ↦ ?_, fun e f ↦ ?_, fun e f ↦ ?_, fun e f ↦ ?_⟩
  · have hf : ranOp f.1 = f.1 := f.2.ranOp_eq
    simpa [hf] using ranOp_mul_eq_mul_ranOp e.1 f.1
  · have hf : ranOp f.1 = f.1 := f.2.ranOp_eq
    simpa [hf] using ranOp_mul_eq_ranOp_mul e.1 f.1
  · have he : domOp e.1 = e.1 := e.2.domOp_eq
    simpa [he] using domOp_mul_eq_domOp_mul e.1 f.1
  · have he : domOp e.1 = e.1 := e.2.domOp_eq
    simpa [he] using domOp_mul_eq_mul_domOp e.1 f.1
/-- For any category with biaction `B` satisfying `IsDRCBiaction`, `B.extensionBiunary` is a
DRC-semigroup. -/
theorem isDRCSemigroup_extensionBiunary (hDRC : B.IsDRCBiaction) :
    @IsDRCSemigroup C (B.extensionBiunary hDRC.isTC4 hDRC.isPseudoproductAssoc) := by
  let h4 := hDRC.isTC4; let hAssoc := hDRC.isPseudoproductAssoc
  let _inst := B.extensionBiunary h4 hAssoc
  obtain ⟨_, _, hranR, hranL, hdomL, hdomR⟩ := B.isDRCBiaction_iff.mp hDRC
  have hCong := (isCatSemigroup_and_isMatchUp_iff.mp
    ⟨B.isCatSemigroup_extensionBiunary h4 hAssoc, B.isMatchUp_extensionBiunary h4 hAssoc⟩).2.1
  have hrEq : ∀ s t : C,
      B.ranOp (B.leftAct (B.ranId (s * t)) (B.ranId t).1) = ranOp (s * t) := fun s t ↦ by
    have hst : (s * t) * ranOp t = s * t := by rw [mul_assoc, mul_ranOp_self]
    rw [← B.pseudoproduct_left_id h4]
    exact (hCong.ranOp_mul_eq_ranOp_ranOp_mul (s * t) (ranOp t)).symm.trans
      (congrArg ranOp hst)
  have hdEq : ∀ s t : C,
      B.domOp (B.leftAct (B.domId s) (B.domId (s * t)).1) = domOp (s * t) := fun s t ↦ by
    have hst : domOp s * (s * t) = s * t := by rw [← mul_assoc, domOp_mul_self]
    rw [← B.pseudoproduct_left_id h4]
    exact (hCong.domOp_mul_eq_domOp_mul_domOp (domOp s) (s * t)).symm.trans
      (congrArg domOp hst)
  refine isDRCSemigroup_iff.mpr
    ⟨hCong, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · have hlaw := hranR (B.ranId (s * t)) (B.ranId t)
    rw [hrEq s t, ← B.pseudoproduct_right_id h4] at hlaw; exact hlaw
  · have hlaw := hranL (B.ranId (s * t)) (B.ranId t)
    rw [hrEq s t, ← B.pseudoproduct_left_id h4] at hlaw; exact hlaw
  · have hlaw := hdomL (B.domId s) (B.domId (s * t))
    rw [hdEq s t, ← B.pseudoproduct_left_id h4] at hlaw; exact hlaw
  · have hlaw := hdomR (B.domId s) (B.domId (s * t))
    rw [hdEq s t, ← B.pseudoproduct_right_id h4] at hlaw; exact hlaw
/-- For any cat-semigroup `S`, `ofCatSemigroup S` satisfies `IsDRCBiaction` if and only if `S` is a
DRC-semigroup. -/
theorem isDRCBiaction_ofCatSemigroup_iff (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] :
    (ofCatSemigroup S).IsDRCBiaction ↔ IsDRCSemigroup S :=
  ⟨fun h ↦ ofCatSemigroup_extensionBiunary h.isTC4 h.isPseudoproductAssoc ▸
    (ofCatSemigroup S).isDRCSemigroup_extensionBiunary h,
   fun _ ↦ isDRCBiaction_ofCatSemigroup S⟩
end DRCBiaction
end BiactionCategory

/-- Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between DRC-semigroups and
categories with biaction satisfying `IsDRCBiaction`. -/
noncomputable def drcESNCatIso :
    Cat.of (BundledBiunarySubcat.{u} (fun S _ ↦ IsDRCSemigroup S)) ≅
    Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsDRCBiaction)) :=
  restrictESNCatIso (fun S _ ↦ IsDRCSemigroup S) (fun B ↦ B.IsDRCBiaction)
    (fun _ _ hDRC ↦ let _ := hDRC
      ⟨inferInstance, isCatSemigroup_and_isMatchUp_of_isDRCSemigroup.2.toIsLeftMatchUp⟩)
    (fun S _ hDRC ↦ let _ := hDRC; BiactionCategory.isDRCBiaction_ofCatSemigroup S)
    (fun B hDRC ↦ ⟨hDRC.isTC4.isLMU, hDRC.isTC4.isTC4L, hDRC.isPseudoproductAssoc,
      B.isDRCSemigroup_extensionBiunary hDRC⟩)

/-- Non-degenerate concrete instantiation of `drcESNCatIso` on $Rel(\mathrm{Bool})$, witnessing
nontriviality on both carrier and identities. -/
theorem exists_nontrivial_drcESN_relBool :
    ∃ (X : BundledBiunarySubcat.{0} (fun S _ ↦ IsDRCSemigroup S))
      (Y : BundledBiactionSubcat.{0} (fun B ↦ B.IsDRCBiaction)),
      drcESNCatIso.{0}.hom.toFunctor.obj X = Y ∧
      Nontrivial X.carrier ∧ Nontrivial Y.str.identities := by
  let B := BiactionCategory.ofCatSemigroup (RelBiunary Bool)
  have hId : Nontrivial B.identities := ⟨B.domId ⟨∅⟩, B.domId ⟨{(true, true)}⟩, fun h ↦ by
    have hval : domOp (⟨∅⟩ : RelBiunary Bool) =
        domOp (⟨{(true, true)}⟩ : RelBiunary Bool) := congrArg Subtype.val h
    have hmem : (true, true) ∈ (domOp (⟨∅⟩ : RelBiunary Bool)).toSetRel := by
      rw [hval]; simp
    simp at hmem⟩
  exact ⟨{ carrier := RelBiunary Bool, prop := inferInstance },
    { carrier := RelBiunary Bool, str := B
      prop := BiactionCategory.isDRCBiaction_ofCatSemigroup _ }, rfl, inferInstance, hId⟩

/-- Non-localisable, non-Ehresmann concrete instantiation of `drcESNCatIso` on
`Papers.arxiv_2305_08064.RectBandDRCCarrier`, strictly separating DRC-semigroups and
`IsDRCBiaction` from
localisable/Ehresmann semigroups and transcription categories. -/
theorem exists_nontrivial_drcESN_rectBandDRC :
    ∃ (X : BundledBiunarySubcat.{0} (fun S _ ↦ IsDRCSemigroup S))
      (Y : BundledBiactionSubcat.{0} (fun B ↦ B.IsDRCBiaction)),
      drcESNCatIso.{0}.hom.toFunctor.obj X = Y ∧
      drcESNCatIso.{0}.inv.toFunctor.obj Y = X ∧
      Nontrivial X.carrier ∧ Nontrivial Y.str.identities ∧
      ¬ @IsLocalisable X.carrier X.biunary ∧
      ¬ @IsEhresmann X.carrier X.biunary ∧ ¬ Y.str.IsTranscription := by
  let B := BiactionCategory.ofCatSemigroup RectBandDRCCarrier
  have hId : Nontrivial B.identities :=
    ⟨B.domId ⟨false, false⟩, B.domId ⟨true, true⟩, fun h ↦ by
      have hval := congrArg Subtype.val h; simp [B] at hval⟩
  have hNotT : ¬ B.IsTranscription := fun hT ↦ by
    obtain ⟨⟨hcl, _, _⟩, _, _⟩ := B.isTranscription_iff.mp hT
    exact RectBandDRCCarrier.not_isProjectionBand ⟨fun {e f} he hf ↦ by
      rw [← ObjectFreeCategory.ofCatSemigroup_isIdentity_iff] at he hf ⊢
      exact B.isIdentityClosed_iff.mp hcl ⟨e, he⟩ ⟨f, hf⟩⟩
  let X : BundledBiunarySubcat.{0} (fun S _ ↦ IsDRCSemigroup S) :=
    { carrier := RectBandDRCCarrier, prop := inferInstance }
  let Y : BundledBiactionSubcat.{0} (fun B ↦ B.IsDRCBiaction) :=
    { carrier := RectBandDRCCarrier, str := B
      prop := BiactionCategory.isDRCBiaction_ofCatSemigroup _ }
  have hYX : drcESNCatIso.{0}.inv.toFunctor.obj Y = X :=
    BundledBiunarySubcat.mk_eq_of_biunary_eq
      (BiactionCategory.ofCatSemigroup_leftExtensionBiunary _ _)
  exact ⟨X, Y, rfl, hYX, inferInstance, hId, RectBandDRCCarrier.not_isLocalisable,
    RectBandDRCCarrier.not_isEhresmann, hNotT⟩

/-! ### 4. Strong Match-Up Conditions `(SMU)` and ESN Category Isomorphism -/

namespace BiactionCategory
section StrongMatchUp
variable {C : Type u} (B : BiactionCategory C)
/-- Condition `(SMU1)`: $D(R(s) \mid t) = R(s \mid D(t))$ for all $s, t \in C$. -/
def IsSMU1 : Prop :=
  ∀ s t : C, B.domOp (B.leftAct (B.ranId s) t) = B.ranOp (B.rightAct s (B.domId t))
theorem isSMU1_def : B.IsSMU1 =
    ∀ s t : C, B.domOp (B.leftAct (B.ranId s) t) = B.ranOp (B.rightAct s (B.domId t)) := rfl
variable {B} in @[grind =] theorem isSMU1_iff : B.IsSMU1 ↔
    ∀ s t : C, B.domOp (B.leftAct (B.ranId s) t) = B.ranOp (B.rightAct s (B.domId t)) := Iff.rfl
/-- Condition `(SMU2)`: $(e \mid f) \circ (e \mid f) = e \mid f$ for all $e, f \in C^0$. -/
def IsSMU2 : Prop :=
  ∀ e f : B.identities, B.comp? (B.leftAct e f.1) (B.leftAct e f.1) = some (B.leftAct e f.1)
theorem isSMU2_def : B.IsSMU2 = ∀ e f : B.identities,
    B.comp? (B.leftAct e f.1) (B.leftAct e f.1) = some (B.leftAct e f.1) := rfl
variable {B} in @[grind =] theorem isSMU2_iff : B.IsSMU2 ↔ ∀ e f : B.identities,
    B.comp? (B.leftAct e f.1) (B.leftAct e f.1) = some (B.leftAct e f.1) := Iff.rfl
/-- Condition `(SMU)`: conjunction of `(SMU1)` and `(SMU2)`. -/
def IsSMU : Prop := B.IsSMU1 ∧ B.IsSMU2
theorem isSMU_def : B.IsSMU = (B.IsSMU1 ∧ B.IsSMU2) := rfl
variable {B} in @[grind =] theorem isSMU_iff : B.IsSMU ↔ B.IsSMU1 ∧ B.IsSMU2 := Iff.rfl
variable {B} in
/-- Under `(SMU1)`, $R(e \mid f) = D(e \mid f)$ for all $e, f \in C^0$. -/
theorem IsSMU1.ranOp_leftAct_eq_domOp (h1 : B.IsSMU1) (e f : B.identities) :
    B.ranOp (B.leftAct e f.1) = B.domOp (B.leftAct e f.1) := by
  calc B.ranOp (B.leftAct e f.1)
      = B.ranOp (B.rightAct e.1 (B.domId f.1)) := by rw [B.domId_coe f, B.tc1 e f]
    _ = B.domOp (B.leftAct (B.ranId e.1) f.1) := (B.isSMU1_iff.mp h1 e.1 f.1).symm
    _ = B.domOp (B.leftAct e f.1) := by rw [B.ranId_coe e]
variable {B} in
/-- Under `(SMU1)`, $(e \mid f) \circ (e \mid f)$ is defined for all $e, f \in C^0$. -/
theorem IsSMU1.isSome_comp?_leftAct_self (h1 : B.IsSMU1) (e f : B.identities) :
    (B.comp? (B.leftAct e f.1) (B.leftAct e f.1)).isSome :=
  (B.isSome_comp?_iff _ _).mpr (h1.ranOp_leftAct_eq_domOp e f)
/-- In a `(TC4)` and `(SMU)` category with biaction, $(s \mid D(t)) \circ (R(s) \mid t)$ is defined
and equals $s \otimes t$ for all $s, t \in C$. -/
theorem comp?_eq_some_pseudoproduct_of_isSMU (hTC4 : B.IsTC4) (hSMU : B.IsSMU) (s t : C) :
    B.comp? (B.rightAct s (B.domId t)) (B.leftAct (B.ranId s) t) =
      some (B.pseudoproduct hTC4 s t) := by
  obtain ⟨hSMU1, hSMU2⟩ := B.isSMU_iff.mp hSMU
  let u₁ := B.rightAct s (B.domId (B.leftAct (B.ranId s) (B.domOp t)))
  let u₂ := B.leftAct (B.ranId s) (B.domOp t); let u₃ := B.leftAct (B.ranId u₂) t
  have h₁₂ := B.comp?_tripleComp_fst_snd_of_isTC4 hTC4 s t
  have h₂₃ := B.comp?_tripleComp_snd_thd_of_isTC4 hTC4 s t
  have h₂₂ : B.comp? u₂ u₂ = some u₂ := B.isSMU2_iff.mp hSMU2 (B.ranId s) (B.domId t)
  have hrd₂ : B.ranOp u₂ = B.domOp (B.leftAct (B.ranId s) t) :=
    (B.ranOp_eq_domOp_of_comp?_eq_some h₂₂).trans (B.domOp_of_comp?_eq_some h₂₃).symm
  have hw₀ := B.comp?_eq_some u₂ (B.leftAct (B.ranId s) t) hrd₂
  have hw : B.comp? u₂ (B.leftAct (B.ranId s) t) = some (B.leftAct (B.ranId s) t) := by
    rwa [B.comp?_assoc h₂₃ hw₀ h₂₂ h₂₃] at hw₀
  have hdid : B.domId (B.leftAct (B.ranId s) t) = B.domId u₂ :=
    Subtype.ext (B.domOp_of_comp?_eq_some h₂₃)
  have h_pseudo : B.comp? u₁ (B.leftAct (B.ranId s) t) = some (B.pseudoproduct hTC4 s t) := by
    rw [B.pseudoproduct_eq_rightPseudoproduct]
    have hc := B.comp?_eq_some_rightPseudoproduct hTC4.isRMU s t; rwa [hdid] at hc
  have hZ := B.comp?_eq_some (B.rightAct s (B.domId t)) (B.leftAct (B.ranId s) t)
    (B.isSMU1_iff.mp hSMU1 s t).symm
  rwa [← B.comp?_assoc hw h_pseudo h₁₂ hZ] at hZ
/-- In a `(TC4)` and `(SMU)` category with biaction,
$s \otimes t = (s \mid D(t)) \circ (R(s) \mid t)$ for all $s, t \in C$. -/
theorem pseudoproduct_eq_comp_of_isSMU (hTC4 : B.IsTC4) (hSMU : B.IsSMU) (s t : C) :
    B.pseudoproduct hTC4 s t = B.comp (B.rightAct s (B.domId t)) (B.leftAct (B.ranId s) t)
      ((B.isSMU_iff.mp hSMU).1 s t).symm :=
  ((B.comp_eq_iff _).mpr (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU s t)).symm
/-- For a cat-semigroup `S` satisfying `IsStrongMatchUp`, `ofCatSemigroup S` satisfies `(SMU1)`. -/
theorem isSMU1_ofCatSemigroup_of_isStrongMatchUp (S : Type u) [BiunarySemigroup S]
    [IsCatSemigroup S] [IsStrongMatchUp S] : (ofCatSemigroup S).IsSMU1 :=
  (ofCatSemigroup S).isSMU1_iff.mpr fun s t ↦ (ranOp_mul_domOp_eq s t).symm
/-- For a cat-semigroup `S` satisfying `IsStrongMatchUp`, `ofCatSemigroup S` satisfies `(SMU2)`. -/
theorem isSMU2_ofCatSemigroup_of_isStrongMatchUp (S : Type u) [BiunarySemigroup S]
    [IsCatSemigroup S] [IsStrongMatchUp S] : (ofCatSemigroup S).IsSMU2 :=
  (ofCatSemigroup S).isSMU2_iff.mpr fun e f ↦ by
    have hrd := (isSMU1_ofCatSemigroup_of_isStrongMatchUp S).ranOp_leftAct_eq_domOp e f
    have hidem : (e.1 * f.1) * (e.1 * f.1) = e.1 * f.1 := by
      have hm := mul_domOp_mul_ranOp_mul e.1 f.1
      have he : ranOp e.1 = e.1 := e.2.ranOp_eq
      have hf : domOp f.1 = f.1 := f.2.domOp_eq
      rw [hf, he, mul_assoc (e.1 * f.1) e.1 f.1] at hm; exact hm
    exact (ObjectFreeCategory.ofCatSemigroup_comp?_of_eq hrd).trans (congrArg some hidem)
/-- If `S` is a cat-semigroup satisfying `IsStrongMatchUp`, `ofCatSemigroup S` satisfies `(SMU)`. -/
theorem isSMU_ofCatSemigroup_of_isStrongMatchUp (S : Type u) [BiunarySemigroup S]
    [IsCatSemigroup S] [IsStrongMatchUp S] : (ofCatSemigroup S).IsSMU :=
  (ofCatSemigroup S).isSMU_iff.mpr
    ⟨isSMU1_ofCatSemigroup_of_isStrongMatchUp S, isSMU2_ofCatSemigroup_of_isStrongMatchUp S⟩
/-- If `S` is a cat-semigroup satisfying `IsStrongMatchUp`, `ofCatSemigroup S` satisfies `(TC4)`
and `(SMU)`, and its pseudoproduct coincides with multiplication on `S`. -/
theorem isTC4_and_isSMU_and_pseudoproduct_ofCatSemigroup (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] [IsStrongMatchUp S] :
    ∃ hTC4 : (ofCatSemigroup S).IsTC4, (ofCatSemigroup S).IsSMU ∧
      ∀ s t : S, (ofCatSemigroup S).pseudoproduct hTC4 s t = s * t :=
  ⟨isTC4_ofCatSemigroup_of_isMatchUp S, isSMU_ofCatSemigroup_of_isStrongMatchUp S,
    ofCatSemigroup_pseudoproduct _⟩
variable {B} in
/-- In any transcription category, $D(R(x) \mid y) \mid y = R(x) \mid y$ for all $x, y \in C$. -/
theorem IsTranscription.leftAct_domId_leftAct_ranId_eq (hT : B.IsTranscription) (x y : C) :
    B.leftAct (B.domId (B.leftAct (B.ranId x) y)) y = B.leftAct (B.ranId x) y := by
  obtain ⟨h3, _, h5⟩ := B.isTranscription_iff.mp hT; obtain ⟨hcl, h3l, _⟩ := B.isTC3_iff.mp h3
  have h5a := B.isTC5a_iff.mp (B.isTC5_iff.mp h5).1
  have hd : B.domId (B.leftAct (B.ranId x) y) = ⟨B.leftAct (B.ranId x) (B.domId y).1,
      B.isIdentityClosed_iff.mp hcl (B.ranId x) (B.domId y)⟩ := Subtype.ext (h5a (B.ranId x) y)
  rw [hd, ← h3l (B.ranId x) (B.domId y) y, B.leftAct_domId]
/-- If `B` satisfies `(TC4)`, `(TC7)`, and `(SMU)`, then `B.extensionBiunary` satisfies
`Papers.arxiv_2305_08064.IsStrongMatchUp`. -/
theorem isStrongMatchUp_extensionBiunary (hTC4 : B.IsTC4) (hTC7 : B.IsTC7) (hSMU : B.IsSMU) :
    @IsStrongMatchUp C
      (B.extensionBiunary hTC4 ((B.isPseudoproductAssoc_iff_isTC7 hTC4).mpr hTC7)) := by
  let hAssoc := (B.isPseudoproductAssoc_iff_isTC7 hTC4).mpr hTC7
  let _inst := B.extensionBiunary hTC4 hAssoc
  obtain ⟨hSMU1, _⟩ := B.isSMU_iff.mp hSMU
  refine isStrongMatchUp_iff.mpr
    ⟨B.isPrecatSemigroup_extensionBiunary hTC4 hAssoc, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · change B.ranOp (B.pseudoproduct hTC4 s (B.domId t).1) =
      B.domOp (B.pseudoproduct hTC4 (B.ranId s).1 t)
    rw [B.pseudoproduct_right_id, B.pseudoproduct_left_id]; exact (B.isSMU1_iff.mp hSMU1 s t).symm
  · change B.pseudoproduct hTC4
      (B.pseudoproduct hTC4 (B.pseudoproduct hTC4 s (B.domId t).1) (B.ranId s).1) t =
      B.pseudoproduct hTC4 s t
    rw [hAssoc (B.pseudoproduct hTC4 s (B.domId t).1) (B.ranId s).1 t,
      B.pseudoproduct_right_id, B.pseudoproduct_left_id,
      B.pseudoproduct_eq_comp hTC4 (B.isSMU1_iff.mp hSMU1 s t).symm,
      ← B.pseudoproduct_eq_comp_of_isSMU hTC4 hSMU s t]
/-- Under `(TC4)` and `(SMU)`, `(TC7)` simplifies to partial-composite laws using
$(a \mid D(b)) \circ (R(a) \mid b)$. -/
theorem isTC7_iff_smu_form (hTC4 : B.IsTC4) (hSMU : B.IsSMU) :
    B.IsTC7 ↔ (∀ {a b ab : C},
        B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId a) b) = some ab →
        ∀ e : B.identities, B.comp? (B.rightAct (B.leftAct e a) (B.domId b))
          (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab)) ∧
      (∀ {a b ab : C},
        B.comp? (B.rightAct a (B.domId b)) (B.leftAct (B.ranId a) b) = some ab →
        ∀ e : B.identities, B.comp? (B.rightAct a (B.domId (B.rightAct b e)))
          (B.leftAct (B.ranId a) (B.rightAct b e)) = some (B.rightAct ab e)) := by
  rw [B.isTC7_iff_pseudoproduct_act hTC4]
  refine and_congr ⟨fun h7a {a b ab} hab e ↦ ?_, fun hsmu e a b ↦ ?_⟩
    ⟨fun h7b {a b ab} hab e ↦ ?_, fun hsmu a b e ↦ ?_⟩
  · have hab' := Option.some.inj
      (hab.symm.trans (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU a b))
    rw [hab', h7a e a b]; exact B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU (B.leftAct e a) b
  · exact Option.some.inj <| (hsmu (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU a b)
      e).symm.trans (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU (B.leftAct e a) b)
  · have hab' := Option.some.inj
      (hab.symm.trans (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU a b))
    rw [hab', h7b a b e]; exact B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU a (B.rightAct b e)
  · exact Option.some.inj <| (hsmu (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU a b)
      e).symm.trans (B.comp?_eq_some_pseudoproduct_of_isSMU hTC4 hSMU a (B.rightAct b e))
/-- Totalized `B.comp` version of `isTC7_iff_smu_form` under `(TC4)` and `(SMU)`. -/
theorem isTC7_iff_smu_comp (hTC4 : B.IsTC4) (hSMU : B.IsSMU) :
    B.IsTC7 ↔ (∀ (e : B.identities) (a b : C),
        B.leftAct e (B.comp (B.rightAct a (B.domId b)) (B.leftAct (B.ranId a) b)
          ((B.isSMU_iff.mp hSMU).1 a b).symm) =
        B.comp (B.rightAct (B.leftAct e a) (B.domId b)) (B.leftAct (B.ranId (B.leftAct e a)) b)
          ((B.isSMU_iff.mp hSMU).1 (B.leftAct e a) b).symm) ∧
      (∀ (a b : C) (e : B.identities),
        B.rightAct (B.comp (B.rightAct a (B.domId b)) (B.leftAct (B.ranId a) b)
          ((B.isSMU_iff.mp hSMU).1 a b).symm) e =
        B.comp (B.rightAct a (B.domId (B.rightAct b e))) (B.leftAct (B.ranId a) (B.rightAct b e))
          ((B.isSMU_iff.mp hSMU).1 a (B.rightAct b e)).symm) := by
  rw [B.isTC7_iff_pseudoproduct_act hTC4]
  simp only [B.pseudoproduct_eq_comp_of_isSMU hTC4 hSMU]
end StrongMatchUp
end BiactionCategory

/-- `notAssocBiactionCategory` satisfies `(SMU)` in addition to `(TC4)`, showing that `(TC4)` and
`(SMU)` together do not force associativity of $\otimes$. -/
theorem isSMU_notAssocBiactionCategory : notAssocBiactionCategory.IsSMU :=
  notAssocBiactionCategory.isSMU_iff.mpr
    ⟨notAssocBiactionCategory.isSMU1_iff.mpr (by rintro ⟨⟩ ⟨⟩ <;> rfl),
     notAssocBiactionCategory.isSMU2_iff.mpr (by
       rintro ⟨u, hu⟩ ⟨v, hv⟩; cases u <;> cases v <;> cases hu <;> cases hv <;> rfl)⟩

private theorem strongNotLoc_a_ne_e :
    StrongNotLocCarrier.a ≠ StrongNotLocCarrier.e := fun hae ↦
  not_isProjectionBand_strongNotLocCarrier <|
    isProjectionBand_iff_domOp_mul_domOp.mpr fun x y ↦ by
      rcases StrongNotLocCarrier.eq_e_or_f_or_a x with rfl | rfl | rfl <;>
        rcases StrongNotLocCarrier.eq_e_or_f_or_a y with rfl | rfl | rfl <;> simp [hae]

private theorem strongNotLoc_e_ne_f :
    StrongNotLocCarrier.e ≠ StrongNotLocCarrier.f := fun hef ↦
  strongNotLoc_a_ne_e <| StrongNotLocCarrier.f_mul_e.symm.trans
    (by rw [← hef, StrongNotLocCarrier.e_mul_e])

/-- In the `(TC4)` and `(SMU)` category with biaction determined by
`Papers.arxiv_2305_08064.StrongNotLocCarrier`,
there exist arrows $x, y$ (`f, e`) with $R(x) \mid y \ne D(R(x) \mid y) \mid y$, even though
$x \otimes y = x \otimes_l y$. -/
theorem exists_leftAct_ranId_ne_domId_strongNotLoc :
    let B := BiactionCategory.ofCatSemigroup StrongNotLocCarrier
    ∃ x y : StrongNotLocCarrier,
      B.leftAct (B.ranId x) y ≠ B.leftAct (B.domId (B.leftAct (B.ranId x) y)) y := by
  refine ⟨StrongNotLocCarrier.f, StrongNotLocCarrier.e, fun h ↦ ?_⟩
  have hlhs : (BiactionCategory.ofCatSemigroup StrongNotLocCarrier).leftAct
      ((BiactionCategory.ofCatSemigroup StrongNotLocCarrier).ranId
        StrongNotLocCarrier.f) StrongNotLocCarrier.e =
      StrongNotLocCarrier.a := by rw [BiactionCategory.ofCatSemigroup_leftAct]; simp
  have hrhs : (BiactionCategory.ofCatSemigroup StrongNotLocCarrier).leftAct
      ((BiactionCategory.ofCatSemigroup StrongNotLocCarrier).domId
        StrongNotLocCarrier.a) StrongNotLocCarrier.e =
      StrongNotLocCarrier.e := by rw [BiactionCategory.ofCatSemigroup_leftAct]; simp
  have h0 := h; rw [hlhs] at h0; exact strongNotLoc_a_ne_e (h0.trans hrhs)

/-- `BiactionCategory.ofCatSemigroup StrongNotLocCarrier` is not a transcription
category. -/
theorem not_isTranscription_ofCatSemigroup_strongNotLoc :
    ¬ (BiactionCategory.ofCatSemigroup StrongNotLocCarrier).IsTranscription :=
  fun hT ↦ let ⟨x, y, hne⟩ := exists_leftAct_ranId_ne_domId_strongNotLoc
    hne (hT.leftAct_domId_leftAct_ranId_eq x y).symm

/-- `BiactionCategory.ofCatSemigroup StrongNotLocCarrier` fails `(TC5)` (Section 3, line 513). -/
theorem not_isTC5_ofCatSemigroup_strongNotLoc :
    ¬ (BiactionCategory.ofCatSemigroup StrongNotLocCarrier).IsTC5 := fun h5 ↦ by
  let B := BiactionCategory.ofCatSemigroup StrongNotLocCarrier
  have h5b := (B.isTC5b_iff.mp (B.isTC5_iff.mp h5).2)
    StrongNotLocCarrier.f (B.domId StrongNotLocCarrier.e)
  change ranOp (StrongNotLocCarrier.f * domOp StrongNotLocCarrier.e) =
    ranOp StrongNotLocCarrier.f * domOp StrongNotLocCarrier.e at h5b
  simp only [StrongNotLocCarrier.domOp_e, StrongNotLocCarrier.ranOp_f,
    StrongNotLocCarrier.f_mul_e, StrongNotLocCarrier.ranOp_a] at h5b
  exact strongNotLoc_a_ne_e h5b.symm

/-- Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between cat-semigroups
satisfying `IsStrongMatchUp` and categories with biaction satisfying `(TC4)`, `(TC7)`, and `(SMU)`.
-/
noncomputable def strongMatchUpESNCatIso :
    Cat.of (BundledBiunarySubcat.{u}
      (fun S _ ↦ IsCatSemigroup S ∧ IsStrongMatchUp S)) ≅
    Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsTC4 ∧ B.IsTC7 ∧ B.IsSMU)) :=
  restrictESNCatIso (fun S _ ↦ IsCatSemigroup S ∧ IsStrongMatchUp S)
    (fun B ↦ B.IsTC4 ∧ B.IsTC7 ∧ B.IsSMU)
    (fun _ _ ⟨hCat, hSMU⟩ ↦ ⟨hCat, hSMU.toIsMatchUp.toIsLeftMatchUp⟩)
    (fun S _ ⟨hCat, hSMU⟩ ↦
      let _ := hCat; let _ := hSMU; let h4 := BiactionCategory.isTC4_ofCatSemigroup_of_isMatchUp S
      ⟨h4, ((BiactionCategory.ofCatSemigroup S).isPseudoproductAssoc_iff_isTC7 h4).mp
        (BiactionCategory.isPseudoproductAssoc_ofCatSemigroup h4),
       BiactionCategory.isSMU_ofCatSemigroup_of_isStrongMatchUp S⟩)
    (fun B ⟨h4, h7, hSMU⟩ ↦ let hAssoc := (B.isPseudoproductAssoc_iff_isTC7 h4).mpr h7
      ⟨h4.isLMU, h4.isTC4L, hAssoc, B.isCatSemigroup_extensionBiunary h4 hAssoc,
       B.isStrongMatchUp_extensionBiunary h4 h7 hSMU⟩)

/-- The set of identities `{e, f}` of
`BiactionCategory.ofCatSemigroup StrongNotLocCarrier` is nontrivial. -/
instance instNontrivialIdentitiesStrongNotLocCarrier :
    Nontrivial (BiactionCategory.ofCatSemigroup StrongNotLocCarrier).identities := by
  let B := BiactionCategory.ofCatSemigroup StrongNotLocCarrier
  refine ⟨B.domId StrongNotLocCarrier.e, B.domId StrongNotLocCarrier.f,
    fun h ↦ strongNotLoc_e_ne_f ?_⟩
  have hval := congrArg Subtype.val h; simpa [B] using hval

/-- Non-degenerate concrete instantiation of `strongMatchUpESNCatIso` on
`Papers.arxiv_2305_08064.StrongNotLocCarrier`, witnessing nontriviality on both carrier and
identities while
strictly separating `strongMatchUpESNCatIso` from localisable semigroups and transcription
categories. -/
theorem exists_nontrivial_strongMatchUpESN_strongNotLoc :
    (¬ IsLocalisable StrongNotLocCarrier ∧
      ¬ (BiactionCategory.ofCatSemigroup StrongNotLocCarrier).IsTranscription) ∧
    ∃ (X : BundledBiunarySubcat.{0}
        (fun S _ ↦ IsCatSemigroup S ∧ IsStrongMatchUp S))
      (Y : BundledBiactionSubcat.{0} (fun B ↦ B.IsTC4 ∧ B.IsTC7 ∧ B.IsSMU)),
      strongMatchUpESNCatIso.{0}.hom.toFunctor.obj X = Y ∧
      strongMatchUpESNCatIso.{0}.inv.toFunctor.obj Y = X ∧
      Nontrivial X.carrier ∧ Nontrivial Y.str.identities ∧
      ¬ @IsLocalisable X.carrier X.biunary ∧ ¬ Y.str.IsTranscription := by
  let h4 := BiactionCategory.isTC4_ofCatSemigroup_of_isMatchUp StrongNotLocCarrier
  let X : BundledBiunarySubcat.{0}
      (fun S _ ↦ IsCatSemigroup S ∧ IsStrongMatchUp S) :=
    { carrier := StrongNotLocCarrier, prop := ⟨inferInstance, inferInstance⟩ }
  let Y : BundledBiactionSubcat.{0} (fun B ↦ B.IsTC4 ∧ B.IsTC7 ∧ B.IsSMU) :=
    { carrier := StrongNotLocCarrier
      str := BiactionCategory.ofCatSemigroup StrongNotLocCarrier
      prop := ⟨h4, ((BiactionCategory.ofCatSemigroup StrongNotLocCarrier
        ).isPseudoproductAssoc_iff_isTC7 h4).mp
          (BiactionCategory.isPseudoproductAssoc_ofCatSemigroup h4),
        BiactionCategory.isSMU_ofCatSemigroup_of_isStrongMatchUp _⟩ }
  have hYX : strongMatchUpESNCatIso.{0}.inv.toFunctor.obj Y = X :=
    BundledBiunarySubcat.mk_eq_of_biunary_eq
      (BiactionCategory.ofCatSemigroup_leftExtensionBiunary h4.isLMU
        (BiactionCategory.isLeftPseudoproductAssoc_ofCatSemigroup h4.isLMU))
  exact ⟨⟨not_isLocalisable_strongNotLocCarrier,
      not_isTranscription_ofCatSemigroup_strongNotLoc⟩, X, Y, rfl, hYX, inferInstance,
    inferInstance, not_isLocalisable_strongNotLocCarrier,
    not_isTranscription_ofCatSemigroup_strongNotLoc⟩

end Papers.arxiv_2305_08064
