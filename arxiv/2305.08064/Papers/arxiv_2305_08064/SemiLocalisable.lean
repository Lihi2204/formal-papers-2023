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

public import Papers.arxiv_2305_08064.LeftExtension
public import Papers.arxiv_2305_08064.VarietiesAndExamples

/-!
# Semi-Localisable, Left Restriction, Localisable, and Ehresmann ESN Theorems

Restricted Ehresmann–Schein–Nambooripad category isomorphisms for left (and dual right)
semi-localisable semigroups, left restriction semigroups with range, FitzGerald–Kinyon localisable
semigroups and transcription categories, and Lawson Ehresmann semigroups and Ehresmann biactions,
together with the comparison of ${\mathcal C}(Rel^d(X))$ and ${\mathcal C}(Rel(X))$ following Tim
Stokes (`arXiv:2305.08064v1`, Section 1 and Subsections 4.1–4.2).

## Main declarations

- **Semi-localisable categories with biaction**:
  `Papers.arxiv_2305_08064.BiactionCategory.IsLeftSemiLocalisableBiaction`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsRightSemiLocalisableBiaction`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftSemiLocalisableBiaction_ofCatSemigroup`,
  `Papers.arxiv_2305_08064.BiactionCategory.isRightSemiLocalisableBiaction_ofCatSemigroup`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLMU_of_isTC3_isTC4L_isTC5a`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftSemiLocalisable_leftExtensionBiunary`,
  `Papers.arxiv_2305_08064.BiactionCategory.isRightSemiLocalisable_rightExtensionBiunary`,
  `Papers.arxiv_2305_08064.leftSemiLocalisableESNCatIso`.
- **Left restriction semigroups with range**:
  `Papers.arxiv_2305_08064.BiactionCategory.IsLeftRestrictionRangeBiaction`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftRestrictionRangeBiaction_ofCatSemigroup`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftRestrictionWithRange_leftExtensionBiunary`,
  `Papers.arxiv_2305_08064.leftRestrictionWithRangeESNCatIso`.
- **FitzGerald–Kinyon and Lawson restricted ESN category isomorphisms**:
  `Papers.arxiv_2305_08064.BiactionCategory.IsTranscription.comp?_eq_some_leftPseudoproduct`,
  `Papers.«arxiv-
  2305.08064».BiactionCategory.IsTranscription.leftPseudoproduct_eq_rightPseudoproduct`,
  `Papers.«arxiv-
  2305.08064».BiactionCategory.isLocalisable_leftExtensionBiunary_of_isTranscription`,
  `Papers.arxiv_2305_08064.localisableTranscriptionESNCatIso`,
  `Papers.«arxiv-
  2305.08064».BiactionCategory.isEhresmann_leftExtensionBiunary_of_isEhresmannBiaction`,
  `Papers.arxiv_2305_08064.ehresmannBiactionESNCatIso`.
- **Relational vs. demonic relational biaction categories & non-vacuity**:
  `Papers.arxiv_2305_08064.relToDemonicEquiv`,
  `Papers.arxiv_2305_08064.relDemonicObjectFreeIso`,
  `Papers.arxiv_2305_08064.demonicRel_leftAct_eq_rel_leftAct`,
  `Papers.arxiv_2305_08064.exists_demonicRel_rightAct_ne_rel_rightAct`,
  `Papers.arxiv_2305_08064.exists_nontrivial_leftRestrictionRangeESN_demonicRelBool`.

## Source correspondence

- `main.tex` (`arXiv:2305.08064v1`):
  - Section 1 (`\label{sec:intro}`, lines 102–126) and Subsection 4.1 (`\label{subsec:leftext}`,
    lines 716–717): `Papers.arxiv_2305_08064.localisableTranscriptionESNCatIso`,
    `Papers.arxiv_2305_08064.ehresmannBiactionESNCatIso`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTranscription.comp?_eq_some_leftPseudoproduct`.
  - Subsection 4.2 (`\label{subsec:special}`, Theorem `\label{bigsp1}`, lines 720–801):
    `Papers.arxiv_2305_08064.BiactionCategory.IsLeftSemiLocalisableBiaction`,
    `Papers.arxiv_2305_08064.BiactionCategory.isLMU_of_isTC3_isTC4L_isTC5a`,
    `Papers.arxiv_2305_08064.BiactionCategory.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a`,
    `Papers.arxiv_2305_08064.leftSemiLocalisableESNCatIso`.
  - Subsection 4.2 (Corollary 4.12 and relational comparison, lines 802–810):
    `Papers.arxiv_2305_08064.BiactionCategory.IsLeftRestrictionRangeBiaction`,
    `Papers.arxiv_2305_08064.leftRestrictionWithRangeESNCatIso`,
    `Papers.arxiv_2305_08064.relDemonicObjectFreeIso`,
    `Papers.arxiv_2305_08064.demonicRel_leftAct_eq_rel_leftAct`,
    `Papers.arxiv_2305_08064.exists_demonicRel_rightAct_ne_rel_rightAct`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08064
open CategoryTheory
universe u

/-! ### 1. Left and Right Semi-Localisable Categories with Biaction -/

namespace BiactionCategory
section Defs
variable {C : Type u} (B : BiactionCategory C)
/-- A category with biaction `B` is *left semi-localisable* if `(TC3)`, `(TC4L)`, and `(TC5a)` hold.
-/
def IsLeftSemiLocalisableBiaction : Prop := B.IsTC3 ∧ B.IsTC4L ∧ B.IsTC5a
theorem isLeftSemiLocalisableBiaction_def :
    B.IsLeftSemiLocalisableBiaction = (B.IsTC3 ∧ B.IsTC4L ∧ B.IsTC5a) := rfl
variable {B} in
@[grind =] theorem isLeftSemiLocalisableBiaction_iff :
    B.IsLeftSemiLocalisableBiaction ↔ B.IsTC3 ∧ B.IsTC4L ∧ B.IsTC5a := Iff.rfl
/-- Dual to `IsLeftSemiLocalisableBiaction`: `(TC3)`, `(TC4R)`, and `(TC5b)` hold on `B`. -/
def IsRightSemiLocalisableBiaction : Prop := B.IsTC3 ∧ B.IsTC4R ∧ B.IsTC5b
theorem isRightSemiLocalisableBiaction_def :
    B.IsRightSemiLocalisableBiaction = (B.IsTC3 ∧ B.IsTC4R ∧ B.IsTC5b) := rfl
variable {B} in
@[grind =] theorem isRightSemiLocalisableBiaction_iff :
    B.IsRightSemiLocalisableBiaction ↔ B.IsTC3 ∧ B.IsTC4R ∧ B.IsTC5b := Iff.rfl
end Defs

section ForwardSemiLocalisable
private theorem isTC3_ofCatSemigroup_of_isProjectionBand (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] [IsProjectionBand S] :
    (ofCatSemigroup S).IsTC3 :=
  (ofCatSemigroup S).isTC3_iff.mpr
    ⟨(ofCatSemigroup S).isIdentityClosed_iff.mpr fun e f ↦
      (ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mpr (mul_mem_projections
        ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2)
        ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp f.2)),
      fun e f a ↦ (mul_assoc e.1 f.1 a).symm, fun e f a ↦ (mul_assoc a e.1 f.1).symm⟩

section Left
variable (S : Type u) [BiunarySemigroup S] [IsLeftSemiLocalisable S]
/-- For a left semi-localisable semigroup `S`, `ofCatSemigroup S` satisfies `(TC3)`. -/
theorem isTC3_ofCatSemigroup_of_isLeftSemiLocalisable : (ofCatSemigroup S).IsTC3 :=
  isTC3_ofCatSemigroup_of_isProjectionBand S
/-- For a left semi-localisable semigroup `S`, `ofCatSemigroup S` satisfies `(TC5a)`. -/
theorem isTC5a_ofCatSemigroup_of_isLeftSemiLocalisable : (ofCatSemigroup S).IsTC5a :=
  (ofCatSemigroup S).isTC5a_iff.mpr fun e a ↦
    (domOp_mul_eq_domOp_mul_domOp e.1 a).trans (domOp_mul_of_mem_projections
      ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2)
      (domOp_mem_projections a))
/-- For a left semi-localisable semigroup `S`, `ofCatSemigroup S` satisfies `(TC3)`, `(TC4L)`, and
`(TC5a)`. -/
theorem isLeftSemiLocalisableBiaction_ofCatSemigroup :
    (ofCatSemigroup S).IsLeftSemiLocalisableBiaction :=
  isLeftSemiLocalisableBiaction_iff.mpr ⟨isTC3_ofCatSemigroup_of_isLeftSemiLocalisable S,
    isTC4L_ofCatSemigroup_of_isLeftMatchUp S, isTC5a_ofCatSemigroup_of_isLeftSemiLocalisable S⟩
end Left

section Right
variable (S : Type u) [BiunarySemigroup S] [IsRightSemiLocalisable S]
/-- For a right semi-localisable semigroup `S`, `ofCatSemigroup S` satisfies `(TC3)`. -/
theorem isTC3_ofCatSemigroup_of_isRightSemiLocalisable : (ofCatSemigroup S).IsTC3 :=
  isTC3_ofCatSemigroup_of_isProjectionBand S
/-- For a right semi-localisable semigroup `S`, `ofCatSemigroup S` satisfies `(TC5b)`. -/
theorem isTC5b_ofCatSemigroup_of_isRightSemiLocalisable : (ofCatSemigroup S).IsTC5b :=
  (ofCatSemigroup S).isTC5b_iff.mpr fun a e ↦
    (ranOp_mul_eq_ranOp_ranOp_mul a e.1).trans (ranOp_mul_of_mem_projections
      (ranOp_mem_projections a)
      ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2))
/-- For a right semi-localisable semigroup `S`, `ofCatSemigroup S` satisfies `(TC3)`, `(TC4R)`, and
`(TC5b)`. -/
theorem isRightSemiLocalisableBiaction_ofCatSemigroup :
    (ofCatSemigroup S).IsRightSemiLocalisableBiaction :=
  isRightSemiLocalisableBiaction_iff.mpr ⟨isTC3_ofCatSemigroup_of_isRightSemiLocalisable S,
    isTC4R_ofCatSemigroup_of_isRightMatchUp S, isTC5b_ofCatSemigroup_of_isRightSemiLocalisable S⟩
end Right
end ForwardSemiLocalisable

section ConverseLeftSemiLocalisable
variable {C : Type u} (B : BiactionCategory C)
private def idProd {B : BiactionCategory C} (hcl : B.IsIdentityClosed)
    (e f : B.identities) : B.identities :=
  ⟨B.leftAct e f.1, B.mem_identities_iff.mpr (B.isIdentityClosed_iff.mp hcl e f)⟩
private theorem isTC3_leftAct {B : BiactionCategory C} (h3 : B.IsTC3)
    (hcl : B.IsIdentityClosed) (e f : B.identities) (a : C) :
    B.leftAct e (B.leftAct f a) = B.leftAct (idProd hcl e f) a :=
  (B.isTC3_iff.mp h3).choose_spec.1 e f a
private theorem isTC3_rightAct {B : BiactionCategory C} (h3 : B.IsTC3)
    (hcl : B.IsIdentityClosed) (a : C) (e f : B.identities) :
    B.rightAct (B.rightAct a e) f = B.rightAct a (idProd hcl e f) :=
  ((B.isTC3_iff.mp h3).choose_spec.2 e f a).symm

/-- In a category with biaction satisfying `(TC3)` and `(TC5a)`, $x \mid e = x \mid (R(x) \mid e)$
for all $x \in C$ and $e \in C^0$. -/
theorem rightAct_eq_rightAct_ranId_leftAct (h3 : B.IsTC3) (h5a : B.IsTC5a)
    (x : C) (e : B.identities) :
    B.rightAct x e =
      B.rightAct x ⟨B.leftAct (B.ranId x) e.1, h5a.isIdentityClosed (B.ranId x) e⟩ :=
  (congrArg (fun z ↦ B.rightAct z e) (B.rightAct_ranId x)).symm.trans
    (isTC3_rightAct h3 h5a.isIdentityClosed x (B.ranId x) e)

/-- In a category with biaction satisfying `(TC3)`, `(TC4L)`, and `(TC5a)`,
$R(x \mid e) \mid e = R(x \mid e)$ for all $x \in C$ and $e \in C^0$. -/
theorem rightAct_ranOp_rightAct_self (h3 : B.IsTC3) (h4L : B.IsTC4L) (h5a : B.IsTC5a)
    (x : C) (e : B.identities) :
    B.rightAct (B.ranOp (B.rightAct x e)) e = B.ranOp (B.rightAct x e) := by
  obtain ⟨_, h4b'⟩ := B.isTC4L_iff.mp h4L
  let hcl := h5a.isIdentityClosed; let re : B.identities := idProd hcl (B.ranId x) e
  have htc1_re : B.rightAct (B.ranOp x) e = re.1 := (B.tc1 (B.ranId x) e).symm
  have hdom_re : B.domId (B.rightAct (B.ranOp x) e) = re := Subtype.ext <| by
    rw [B.coe_domId, htc1_re, B.coe_domOp_identities]
  have hre_act : B.rightAct x re = B.rightAct x e :=
    (B.rightAct_eq_rightAct_ranId_leftAct h3 h5a x e).symm
  have hcomp := B.isTC4bPrime_iff.mp h4b' (B.comp?_self_ranOp x) e
  rw [hdom_re, htc1_re, hre_act] at hcomp
  let v : B.identities := idProd hcl (B.ranId (B.rightAct x e)) re
  have hran_eq : B.ranOp (B.rightAct x e) = v.1 :=
    (B.ranOp_eq_domOp_of_comp?_eq_some hcomp).trans (B.coe_domOp_identities v)
  let w := B.rightAct (B.ranOp (B.rightAct x e)) (B.ranId x)
  have hw : B.ranOp (B.rightAct x e) = B.rightAct w e :=
    (hran_eq.trans (B.tc1 (B.ranId (B.rightAct x e)) re)).trans
      (isTC3_rightAct h3 hcl (B.ranOp (B.rightAct x e)) (B.ranId x) e).symm
  have hee : idProd hcl e e = e := Subtype.ext (B.leftAct_self e)
  exact (congrArg (fun z ↦ B.rightAct z e) hw).trans
    (((isTC3_rightAct h3 hcl w e e).trans (by rw [hee])).trans hw.symm)

/-- Every category with biaction satisfying `(TC3)`, `(TC4L)`, and `(TC5a)` satisfies `(LMU)`. -/
theorem isLMU_of_isTC3_isTC4L_isTC5a (h3 : B.IsTC3) (h4L : B.IsTC4L) (h5a : B.IsTC5a) :
    B.IsLMU :=
  B.isLMU_iff.mpr fun x y ↦
    let ⟨h4a, _⟩ := B.isTC4L_iff.mp h4L
    (B.domOp_ranOp _).symm.trans <|
      (congrArg B.domOp (B.rightAct_ranOp_rightAct_self h3 h4L h5a x (B.domId y)).symm).trans <|
      (congrArg B.domOp (B.tc1 (B.ranId (B.rightAct x (B.domId y))) (B.domId y)).symm).trans
        (h4a.domOp_leftAct_eq _ y).symm

/-- In any category with biaction satisfying `(TC3)`, `(TC4L)`, and `(TC5a)`, the left pseudoproduct
$\otimes_l$ is associative. -/
theorem isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a
    (h3 : B.IsTC3) (h4L : B.IsTC4L) (h5a : B.IsTC5a) :
    B.IsLeftPseudoproductAssoc (B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a) := by
  let hLMU := B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a
  obtain ⟨h4a, h4b'⟩ := B.isTC4L_iff.mp h4L; let hcl := h5a.isIdentityClosed
  refine B.isLeftPseudoproductAssoc_iff.mpr fun s t u ↦ ?_
  let x₀ := B.rightAct s (B.domId t); let tu := B.rightAct t (B.domId u)
  let e₁ : B.identities := idProd hcl (B.ranId x₀) (B.domId tu)
  have hdom_rx₀_tu : B.domId (B.leftAct (B.ranId x₀) tu) = e₁ :=
    Subtype.ext ((B.coe_domId _).trans (B.isTC5a_iff.mp h5a (B.ranId x₀) tu))
  have h_tc4b :
      B.comp? (B.rightAct x₀ (B.domId (B.rightAct (B.leftAct (B.ranId x₀) t) (B.domId u))))
        (B.leftAct (B.ranId (B.rightAct x₀
          (B.domId (B.rightAct (B.leftAct (B.ranId x₀) t) (B.domId u)))))
          (B.rightAct (B.leftAct (B.ranId x₀) t) (B.domId u))) =
        some (B.rightAct (B.leftPseudoproduct hLMU s t) (B.domId u)) :=
    B.isTC4bPrime_iff.mp h4b' (B.comp?_eq_some_leftPseudoproduct hLMU s t) (B.domId u)
  rw [B.tc6 (B.ranId x₀) (B.domId u) t, hdom_rx₀_tu] at h_tc4b
  have hid_dt_dtu : idProd hcl (B.domId t) (B.domId tu) = B.domId tu := Subtype.ext <| by
    change B.leftAct (B.domId t) ↑(B.domId tu) = ↑(B.domId tu)
    rw [B.coe_domId, ← B.isTC5a_iff.mp h5a (B.domId t) tu, ← B.tc6 (B.domId t) (B.domId u) t,
      B.leftAct_domId]
  let x₁ := B.rightAct s (B.domId tu)
  have hA : B.rightAct x₀ e₁ = x₁ :=
    (B.rightAct_eq_rightAct_ranId_leftAct h3 h5a x₀ (B.domId tu)).symm.trans
      ((isTC3_rightAct h3 hcl s (B.domId t) (B.domId tu)).trans (by rw [hid_dt_dtu]))
  have h_rx₀_tu : B.leftAct (B.ranId x₀) tu = B.leftAct e₁ tu := by
    conv_lhs => rw [← B.leftAct_domId tu]
    exact isTC3_leftAct h3 hcl (B.ranId x₀) (B.domId tu) tu
  have hid_rx₁_e₁ : idProd hcl (B.ranId x₁) e₁ = B.ranId x₁ := Subtype.ext <| by
    change B.leftAct (B.ranId x₁) e₁.1 = ↑(B.ranId x₁)
    rw [B.coe_ranId, ← hA, B.tc1 (B.ranId (B.rightAct x₀ e₁)) e₁]
    exact B.rightAct_ranOp_rightAct_self h3 h4L h5a x₀ e₁
  have hB : B.leftAct (B.ranId x₁) (B.leftAct (B.ranId x₀) tu) = B.leftAct (B.ranId x₁) tu := by
    rw [h_rx₀_tu, isTC3_leftAct h3 hcl (B.ranId x₁) e₁ tu, hid_rx₁_e₁]
  have h_xy : B.comp? x₁ (B.leftAct (B.ranId x₁) tu) =
      some (B.rightAct (B.leftPseudoproduct hLMU s t) (B.domId u)) := by rwa [hA, hB] at h_tc4b
  let m := B.leftAct (B.ranId x₁) tu
  have hran_st_du : B.ranId (B.rightAct (B.leftPseudoproduct hLMU s t) (B.domId u)) = B.ranId m :=
    Subtype.ext <| by rw [B.coe_ranId, B.coe_ranId]; exact B.ranOp_of_comp?_eq_some h_xy
  have hid_rm_rtu : idProd hcl (B.ranId m) (B.ranId tu) = B.ranId m := Subtype.ext <| by
    change B.leftAct (B.ranId m) ↑(B.ranId tu) = ↑(B.ranId m)
    have hr := B.rightAct_ranOp_rightAct_self h3 h4L h5a m (B.ranId tu)
    rw [B.tc6 (B.ranId x₁) (B.ranId tu) tu, B.rightAct_ranId] at hr
    exact (B.tc1 (B.ranId m) (B.ranId tu)).trans (hr.trans (B.coe_ranId m).symm)
  have hm_u : B.leftAct (B.ranId m) (B.leftAct (B.ranId tu) u) = B.leftAct (B.ranId m) u := by
    rw [isTC3_leftAct h3 hcl (B.ranId m) (B.ranId tu) u, hid_rm_rtu]
  have h_yz : B.comp? m (B.leftAct (B.ranId m) u) =
      some (B.leftAct (B.ranId x₁) (B.leftPseudoproduct hLMU t u)) := by
    have hc := B.isTC4a_iff.mp h4a (B.comp?_eq_some_leftPseudoproduct hLMU t u) (B.ranId x₁)
    rwa [hm_u] at hc
  have hdom_tu : B.domId (B.leftPseudoproduct hLMU t u) = B.domId tu := Subtype.ext <| by
    rw [B.coe_domId, B.coe_domId, B.domOp_leftPseudoproduct hLMU t u]
  have h_xyz₁ : B.comp? x₁ (B.leftAct (B.ranId x₁) (B.leftPseudoproduct hLMU t u)) =
      some (B.leftPseudoproduct hLMU s (B.leftPseudoproduct hLMU t u)) := by
    have hc := B.comp?_eq_some_leftPseudoproduct hLMU s (B.leftPseudoproduct hLMU t u)
    rwa [hdom_tu] at hc
  have h_xyz₂ :
      B.comp? (B.rightAct (B.leftPseudoproduct hLMU s t) (B.domId u)) (B.leftAct (B.ranId m) u) =
        some (B.leftPseudoproduct hLMU (B.leftPseudoproduct hLMU s t) u) := by
    have hc := B.comp?_eq_some_leftPseudoproduct hLMU (B.leftPseudoproduct hLMU s t) u
    rwa [hran_st_du] at hc
  exact (B.comp?_assoc h_yz h_xyz₁ h_xy h_xyz₂).symm

/-- Under `(TC3)`, `(TC4L)`, and `(TC5a)`, the projections of the left extension of `B` form a
band. -/
theorem isProjectionBand_leftExtensionBiunary_of_isTC3_isTC4L_isTC5a
    (h3 : B.IsTC3) (h4L : B.IsTC4L) (h5a : B.IsTC5a) :
    @IsProjectionBand C
      (B.leftExtensionBiunary (B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a)
        (B.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a h3 h4L h5a)) := by
  let hLMU := B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a
  let hAssoc := B.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a h3 h4L h5a
  refine (@isProjectionBand_iff_domOp_mul_domOp C (B.leftExtensionBiunary hLMU hAssoc)
    (B.isPrecatSemigroup_leftExtensionBiunary hLMU hAssoc)).mpr fun x y ↦ ?_
  have hl := B.leftPseudoproduct_left_id hLMU h4L (B.domId x) (B.domOp y)
  exact (congrArg B.domOp hl).trans
    ((B.isIdentityClosed_iff.mp h5a.isIdentityClosed (B.domId x) (B.domId y)).domOp_eq.trans
      hl.symm)

/-- Under `(TC3)`, `(TC4L)`, and `(TC5a)`, the left extension ${\mathcal S}(B)$ is a left
semi-localisable semigroup. -/
theorem isLeftSemiLocalisable_leftExtensionBiunary
    (h3 : B.IsTC3) (h4L : B.IsTC4L) (h5a : B.IsTC5a) :
    @IsLeftSemiLocalisable C
      (B.leftExtensionBiunary (B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a)
        (B.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a h3 h4L h5a)) := by
  let hLMU := B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a
  let hAssoc := B.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a h3 h4L h5a
  exact (@isCatSemigroup_and_isLeftMatchUp_and_isProjectionBand_iff C
    (B.leftExtensionBiunary hLMU hAssoc)).mp ⟨B.isCatSemigroup_leftExtensionBiunary hLMU hAssoc,
      B.isLeftMatchUp_leftExtensionBiunary hLMU h4L hAssoc,
      B.isProjectionBand_leftExtensionBiunary_of_isTC3_isTC4L_isTC5a h3 h4L h5a⟩

variable {B} in
/-- `(LMU)` extracted from `IsLeftSemiLocalisableBiaction`. -/
theorem IsLeftSemiLocalisableBiaction.isLMU (h : B.IsLeftSemiLocalisableBiaction) : B.IsLMU :=
  let ⟨h3, h4L, h5a⟩ := B.isLeftSemiLocalisableBiaction_iff.mp h
  B.isLMU_of_isTC3_isTC4L_isTC5a h3 h4L h5a
variable {B} in
/-- Associativity of $\otimes_l$ extracted from `IsLeftSemiLocalisableBiaction`. -/
theorem IsLeftSemiLocalisableBiaction.isLeftPseudoproductAssoc
    (h : B.IsLeftSemiLocalisableBiaction) : B.IsLeftPseudoproductAssoc h.isLMU :=
  let ⟨h3, h4L, h5a⟩ := B.isLeftSemiLocalisableBiaction_iff.mp h
  B.isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a h3 h4L h5a
variable {B} in
/-- Left semi-localisability of `leftExtensionBiunary` from `IsLeftSemiLocalisableBiaction`. -/
theorem IsLeftSemiLocalisableBiaction.isLeftSemiLocalisable_leftExtensionBiunary
    (h : B.IsLeftSemiLocalisableBiaction) :
    @IsLeftSemiLocalisable C
      (B.leftExtensionBiunary h.isLMU h.isLeftPseudoproductAssoc) :=
  let ⟨h3, h4L, h5a⟩ := B.isLeftSemiLocalisableBiaction_iff.mp h
  B.isLeftSemiLocalisable_leftExtensionBiunary h3 h4L h5a

/-- For any cat-semigroup `S`, `ofCatSemigroup S` satisfies `IsLeftSemiLocalisableBiaction` if and
only if `S` is left semi-localisable. -/
theorem isLeftSemiLocalisableBiaction_ofCatSemigroup_iff (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] :
    (ofCatSemigroup S).IsLeftSemiLocalisableBiaction ↔ IsLeftSemiLocalisable S :=
  ⟨fun h ↦ ofCatSemigroup_leftExtensionBiunary h.isLMU h.isLeftPseudoproductAssoc ▸
    h.isLeftSemiLocalisable_leftExtensionBiunary,
   fun _ ↦ isLeftSemiLocalisableBiaction_ofCatSemigroup S⟩
end ConverseLeftSemiLocalisable

section ConverseRightSemiLocalisable
variable {C : Type u}
private abbrev opObjectFree (C₀ : ObjectFreeCategory C) : ObjectFreeCategory C :=
  ⟨fun x y ↦ C₀.comp? y x, C₀.ranOp, C₀.domOp, C₀.comp?_self_ranOp, C₀.comp?_domOp_self,
    C₀.domOp_ranOp, C₀.ranOp_domOp, fun x y ↦ (C₀.isSome_comp?_iff y x).trans eq_comm,
    fun h ↦ And.symm (C₀.domOp_ranOp_of_comp?_eq_some h),
    fun hyz hxyz₁ hxy hxyz₂ ↦ (C₀.comp?_assoc hxy hxyz₂ hyz hxyz₁).symm⟩
private abbrev opId {C₀ : ObjectFreeCategory C}
    (e : (opObjectFree C₀).identities) : C₀.identities :=
  ⟨e.1, C₀.mem_identities_iff.mpr
    (C₀.isIdentity_iff_ranOp_eq.mpr ((opObjectFree C₀).isIdentity_iff.mp e.2))⟩
private abbrev opBiaction (B : BiactionCategory C) : BiactionCategory C :=
  ⟨opObjectFree B.toObjectFreeCategory, fun e a ↦ B.rightAct a (opId e),
    fun a e ↦ B.leftAct (opId e) a, fun e f ↦ (B.tc1 (opId f) (opId e)).symm,
    B.tc2_right, B.tc2_left, fun e f a ↦ (B.tc6 (opId f) (opId e) a).symm⟩

private theorem opBiaction_isTC3 {B : BiactionCategory C} (h3 : B.IsTC3) :
    (opBiaction B).IsTC3 := by
  obtain ⟨hcl, hl, hr⟩ := B.isTC3_iff.mp h3
  have hcl' : (opBiaction B).IsIdentityClosed :=
    (opBiaction B).isIdentityClosed_iff.mpr fun e f ↦
      (opBiaction B).isIdentity_iff.mpr <| (congrArg B.ranOp (B.tc1 (opId f) (opId e)).symm).trans
        (((B.isIdentityClosed_iff.mp hcl (opId f) (opId e)).ranOp_eq).trans
          (B.tc1 (opId f) (opId e)))
  have hid (e f : (opBiaction B).identities) : opId (C₀ := B.toObjectFreeCategory)
      ⟨(opBiaction B).leftAct e f.1, (opBiaction B).isIdentityClosed_iff.mp hcl' e f⟩ =
      ⟨B.leftAct (opId f) (opId e).1, B.isIdentityClosed_iff.mp hcl (opId f) (opId e)⟩ :=
    Subtype.ext (B.tc1 (opId f) (opId e)).symm
  exact (opBiaction B).isTC3_iff.mpr ⟨hcl',
    fun e f a ↦ (hr (opId f) (opId e) a).symm.trans (congrArg (B.rightAct a) (hid e f).symm),
    fun e f a ↦ (congrArg (fun u ↦ B.leftAct u a) (hid e f)).trans (hl (opId f) (opId e) a).symm⟩

private theorem opBiaction_isTC4L {B : BiactionCategory C} (h4R : B.IsTC4R) :
    (opBiaction B).IsTC4L :=
  let ⟨h4a', h4b⟩ := B.isTC4R_iff.mp h4R
  (opBiaction B).isTC4L_iff.mpr
    ⟨(opBiaction B).isTC4a_iff.mpr fun hab e ↦ B.isTC4b_iff.mp h4b hab (opId e),
     (opBiaction B).isTC4bPrime_iff.mpr fun hab e ↦ B.isTC4aPrime_iff.mp h4a' hab (opId e)⟩
private theorem opBiaction_isTC5a {B : BiactionCategory C} (h5b : B.IsTC5b) :
    (opBiaction B).IsTC5a :=
  (opBiaction B).isTC5a_iff.mpr fun e a ↦ B.isTC5b_iff.mp h5b a (opId e)
private theorem opBiaction_leftPseudoproduct_eq {B : BiactionCategory C}
    (hLMU : (opBiaction B).IsLMU) (hRMU : B.IsRMU) (s t : C) :
    (opBiaction B).leftPseudoproduct hLMU t s = B.rightPseudoproduct hRMU s t :=
  Option.some.inj (((opBiaction B).comp?_eq_some_leftPseudoproduct hLMU t s).symm.trans
    (B.comp?_eq_some_rightPseudoproduct hRMU s t))

variable (B : BiactionCategory C)
/-- Dual to `isLMU_of_isTC3_isTC4L_isTC5a`: every category with biaction satisfying `(TC3)`,
`(TC4R)`, and `(TC5b)` satisfies `(RMU)`. -/
theorem isRMU_of_isTC3_isTC4R_isTC5b (h3 : B.IsTC3) (h4R : B.IsTC4R) (h5b : B.IsTC5b) :
    B.IsRMU :=
  let hlmu := (opBiaction B).isLMU_of_isTC3_isTC4L_isTC5a
    (opBiaction_isTC3 h3) (opBiaction_isTC4L h4R) (opBiaction_isTC5a h5b)
  B.isRMU_iff.mpr fun s t ↦ (opBiaction B).isLMU_iff.mp hlmu t s

/-- Dual to `isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a`: under `(TC3)`, `(TC4R)`, and
`(TC5b)`, the right pseudoproduct $\otimes_r$ is associative. -/
theorem isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b
    (h3 : B.IsTC3) (h4R : B.IsTC4R) (h5b : B.IsTC5b) :
    B.IsRightPseudoproductAssoc (B.isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b) := by
  let hRMU := B.isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b
  let hLMU_op := (opBiaction B).isLMU_of_isTC3_isTC4L_isTC5a
    (opBiaction_isTC3 h3) (opBiaction_isTC4L h4R) (opBiaction_isTC5a h5b)
  have hassoc_op := (opBiaction B).isLeftPseudoproductAssoc_iff.mp
    ((opBiaction B).isLeftPseudoproductAssoc_of_isTC3_isTC4L_isTC5a
      (opBiaction_isTC3 h3) (opBiaction_isTC4L h4R) (opBiaction_isTC5a h5b))
  refine B.isRightPseudoproductAssoc_iff.mpr fun s t u ↦ ?_
  have heq := opBiaction_leftPseudoproduct_eq (B := B) hLMU_op hRMU
  rw [← heq, ← heq, ← hassoc_op u t s, heq, heq]

/-- Under `(TC3)`, `(TC4R)`, and `(TC5b)`, the projections of the right extension of `B` form a
band. -/
theorem isProjectionBand_rightExtensionBiunary_of_isTC3_isTC4R_isTC5b
    (h3 : B.IsTC3) (h4R : B.IsTC4R) (h5b : B.IsTC5b) :
    @IsProjectionBand C
      (B.rightExtensionBiunary (B.isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b)
        (B.isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b h3 h4R h5b)) := by
  let hRMU := B.isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b
  let hAssoc := B.isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b h3 h4R h5b
  refine (@isProjectionBand_iff_domOp_mul_domOp C (B.rightExtensionBiunary hRMU hAssoc)
    (B.isPrecatSemigroup_rightExtensionBiunary hRMU hAssoc)).mpr fun x y ↦ ?_
  have hr := B.rightPseudoproduct_left_id hRMU h4R (B.domId x) (B.domOp y)
  exact (congrArg B.domOp hr).trans
    ((B.isIdentityClosed_iff.mp h5b.isIdentityClosed (B.domId x) (B.domId y)).domOp_eq.trans
      hr.symm)

/-- Dual to `isLeftSemiLocalisable_leftExtensionBiunary`: under `(TC3)`, `(TC4R)`, and `(TC5b)`,
the right extension $(C, \otimes_r, D, R)$ is a right semi-localisable semigroup. -/
theorem isRightSemiLocalisable_rightExtensionBiunary
    (h3 : B.IsTC3) (h4R : B.IsTC4R) (h5b : B.IsTC5b) :
    @IsRightSemiLocalisable C
      (B.rightExtensionBiunary (B.isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b)
        (B.isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b h3 h4R h5b)) := by
  let hRMU := B.isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b
  let hAssoc := B.isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b h3 h4R h5b
  exact (@isCatSemigroup_and_isRightMatchUp_and_isProjectionBand_iff C
    (B.rightExtensionBiunary hRMU hAssoc)).mp ⟨B.isCatSemigroup_rightExtensionBiunary hRMU hAssoc,
      B.isRightMatchUp_rightExtensionBiunary hRMU h4R hAssoc,
      B.isProjectionBand_rightExtensionBiunary_of_isTC3_isTC4R_isTC5b h3 h4R h5b⟩

/-- For any cat-semigroup `S`, `ofCatSemigroup S` satisfies `IsRightSemiLocalisableBiaction` if and
only if `S` is right semi-localisable. -/
theorem isRightSemiLocalisableBiaction_ofCatSemigroup_iff (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] :
    (ofCatSemigroup S).IsRightSemiLocalisableBiaction ↔ IsRightSemiLocalisable S :=
  ⟨fun h ↦ by
    obtain ⟨h3, h4R, h5b⟩ := (ofCatSemigroup S).isRightSemiLocalisableBiaction_iff.mp h
    exact ofCatSemigroup_rightExtensionBiunary
      ((ofCatSemigroup S).isRMU_of_isTC3_isTC4R_isTC5b h3 h4R h5b)
      ((ofCatSemigroup S).isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b h3 h4R h5b) ▸
      (ofCatSemigroup S).isRightSemiLocalisable_rightExtensionBiunary h3 h4R h5b,
   fun _ ↦ isRightSemiLocalisableBiaction_ofCatSemigroup S⟩
end ConverseRightSemiLocalisable
end BiactionCategory

section LeftSemiLocalisableESN
/-- Forward functor sending each left semi-localisable semigroup `S` to `ofCatSemigroup S`. -/
noncomputable def leftSemiLocalisableToBiactionFunctor :
    BundledBiunarySubcat.{u} (fun S _ ↦ IsLeftSemiLocalisable S) ⥤
      BundledBiactionSubcat.{u} (fun B ↦ B.IsLeftSemiLocalisableBiaction) :=
  restrictToBiactionSubcatFunctor
    (fun S _ ↦ IsLeftSemiLocalisable S) (fun B ↦ B.IsLeftSemiLocalisableBiaction)
    (fun S _ hS ↦ ⟨@IsLeftSemiLocalisable.toIsCatSemigroup S _ hS,
      @IsLeftSemiLocalisable.toIsLeftMatchUp S _ hS⟩)
    (fun S _ hS ↦ @BiactionCategory.isLeftSemiLocalisableBiaction_ofCatSemigroup S _ hS)
/-- Inverse functor sending each left semi-localisable category with biaction `B` to its left
extension ${\mathcal S}(B)$. -/
def leftSemiLocalisableToBiunaryFunctor :
    BundledBiactionSubcat.{u} (fun B ↦ B.IsLeftSemiLocalisableBiaction) ⥤
      BundledBiunarySubcat.{u} (fun S _ ↦ IsLeftSemiLocalisable S) :=
  restrictToBiunarySubcatFunctor
    (fun S _ ↦ IsLeftSemiLocalisable S) (fun B ↦ B.IsLeftSemiLocalisableBiaction)
    fun B hB ↦ ⟨hB.isLMU, (B.isLeftSemiLocalisableBiaction_iff.mp hB).2.1,
      hB.isLeftPseudoproductAssoc, hB.isLeftSemiLocalisable_leftExtensionBiunary⟩
/-- Restricted Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between the category
of left semi-localisable semigroups and the category of categories with biaction satisfying `(TC3)`,
`(TC4L)`, and `(TC5a)`. -/
noncomputable def leftSemiLocalisableESNCatIso :
    Cat.of (BundledBiunarySubcat.{u} (fun S _ ↦ IsLeftSemiLocalisable S)) ≅
      Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsLeftSemiLocalisableBiaction)) :=
  restrictESNCatIso
    (fun S _ ↦ IsLeftSemiLocalisable S) (fun B ↦ B.IsLeftSemiLocalisableBiaction)
    (fun S _ hS ↦ ⟨@IsLeftSemiLocalisable.toIsCatSemigroup S _ hS,
      @IsLeftSemiLocalisable.toIsLeftMatchUp S _ hS⟩)
    (fun S _ hS ↦ @BiactionCategory.isLeftSemiLocalisableBiaction_ofCatSemigroup S _ hS)
    fun B hB ↦ ⟨hB.isLMU, (B.isLeftSemiLocalisableBiaction_iff.mp hB).2.1,
      hB.isLeftPseudoproductAssoc, hB.isLeftSemiLocalisable_leftExtensionBiunary⟩
@[simp] theorem leftSemiLocalisableESNCatIso_hom_toFunctor :
    leftSemiLocalisableESNCatIso.{u}.hom.toFunctor = leftSemiLocalisableToBiactionFunctor.{u} := rfl
@[simp] theorem leftSemiLocalisableESNCatIso_inv_toFunctor :
    leftSemiLocalisableESNCatIso.{u}.inv.toFunctor = leftSemiLocalisableToBiunaryFunctor.{u} := rfl
@[grind =] theorem leftSemiLocalisableToBiactionFunctor_obj_carrier (X) :
    (leftSemiLocalisableToBiactionFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem leftSemiLocalisableToBiactionFunctor_obj_str (X) :
    (leftSemiLocalisableToBiactionFunctor.{u}.obj X).str =
      @BiactionCategory.ofCatSemigroup X.carrier X.biunary
        (@IsLeftSemiLocalisable.toIsCatSemigroup X.carrier X.biunary X.prop) := rfl
@[simp, grind =] theorem leftSemiLocalisableToBiactionFunctor_map_apply {X Y}
    (f : X ⟶ Y) (x : X.carrier) : (leftSemiLocalisableToBiactionFunctor.{u}.map f) x = f x := rfl
@[grind =] theorem leftSemiLocalisableToBiunaryFunctor_obj_carrier (X) :
    (leftSemiLocalisableToBiunaryFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem leftSemiLocalisableToBiunaryFunctor_obj_biunary (X) :
    (leftSemiLocalisableToBiunaryFunctor.{u}.obj X).biunary =
      X.str.leftExtensionBiunary X.prop.isLMU X.prop.isLeftPseudoproductAssoc := rfl
@[simp, grind =] theorem leftSemiLocalisableToBiunaryFunctor_map_apply {X Y}
    (F : X ⟶ Y) (x : X.carrier) : (leftSemiLocalisableToBiunaryFunctor.{u}.map F) x = F x := rfl
end LeftSemiLocalisableESN

/-! ### 2. Left Restriction Semigroups with Range -/

namespace BiactionCategory
section LeftRestrictionRange
variable {C : Type u} (B : BiactionCategory C)
/-- A category with biaction `B` corresponds to a *left restriction semigroup with range* if it
satisfies `IsLeftSemiLocalisableBiaction`, commutativity of identity actions
($e \mid f = f \mid e$), and the D-ample identity law $s \mid e = D(s \mid e) \mid s$ for all
$s \in C$ and $e \in C^0$. -/
def IsLeftRestrictionRangeBiaction : Prop :=
  B.IsLeftSemiLocalisableBiaction ∧
    (∀ e f : B.identities, B.leftAct e f.1 = B.leftAct f e.1) ∧
    (∀ (s : C) (e : B.identities), B.rightAct s e = B.leftAct (B.domId (B.rightAct s e)) s)
theorem isLeftRestrictionRangeBiaction_def :
    B.IsLeftRestrictionRangeBiaction = (B.IsLeftSemiLocalisableBiaction ∧
      (∀ e f : B.identities, B.leftAct e f.1 = B.leftAct f e.1) ∧
      (∀ (s : C) (e : B.identities), B.rightAct s e = B.leftAct (B.domId (B.rightAct s e)) s)) :=
  rfl
variable {B} in
@[grind =] theorem isLeftRestrictionRangeBiaction_iff :
    B.IsLeftRestrictionRangeBiaction ↔ B.IsLeftSemiLocalisableBiaction ∧
      (∀ e f : B.identities, B.leftAct e f.1 = B.leftAct f e.1) ∧
      (∀ (s : C) (e : B.identities), B.rightAct s e = B.leftAct (B.domId (B.rightAct s e)) s) :=
  Iff.rfl

/-- For any left restriction semigroup with range `S`, `ofCatSemigroup S` satisfies
`IsLeftRestrictionRangeBiaction`. -/
theorem isLeftRestrictionRangeBiaction_ofCatSemigroup (S : Type u)
    [BiunarySemigroup S] [IsLeftRestrictionWithRange S] :
    (ofCatSemigroup S).IsLeftRestrictionRangeBiaction :=
  isLeftRestrictionRangeBiaction_iff.mpr
    ⟨isLeftSemiLocalisableBiaction_ofCatSemigroup S,
      fun e f ↦ mul_comm_of_mem_projections
        ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2)
        ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp f.2),
      fun s e ↦ (congrArg (s * ·) ((ofCatSemigroup S).isIdentity_iff.mp e.2).symm).trans
        (mul_domOp_eq s e.1)⟩

/-- Converse for left restriction semigroups with range: if `B` satisfies
`IsLeftRestrictionRangeBiaction`, then its left extension ${\mathcal S}(B)$ is a left restriction
semigroup with range. -/
theorem isLeftRestrictionWithRange_leftExtensionBiunary (h : B.IsLeftRestrictionRangeBiaction) :
    @IsLeftRestrictionWithRange C
      (B.leftExtensionBiunary h.1.isLMU h.1.isLeftPseudoproductAssoc) := by
  obtain ⟨hSLB, hcomm, hdamp⟩ := B.isLeftRestrictionRangeBiaction_iff.mp h
  obtain ⟨h3, h4L, h5a⟩ := B.isLeftSemiLocalisableBiaction_iff.mp hSLB
  let hLMU := hSLB.isLMU; let hAssoc := hSLB.isLeftPseudoproductAssoc
  let inst := B.leftExtensionBiunary hLMU hAssoc
  have hDAmple : @IsDAmple C inst := (@isDAmple_iff C inst).mpr
    ⟨B.isPrecatSemigroup_leftExtensionBiunary hLMU hAssoc, fun s t ↦ by
      have hd : B.domId (B.leftPseudoproduct hLMU s t) = B.domId (B.rightAct s (B.domId t)) :=
        Subtype.ext <| by rw [B.coe_domId, B.coe_domId, B.domOp_leftPseudoproduct hLMU s t]
      exact (B.leftPseudoproduct_right_id hLMU h4L s (B.domId t)).trans
        ((hdamp s (B.domId t)).trans
          (by rw [← hd]; exact (B.leftPseudoproduct_left_id hLMU h4L _ s).symm))⟩
  have hSemilat : @IsProjectionSemilattice C inst :=
    (@isProjectionSemilattice_iff C inst).mpr
      ⟨B.isProjectionBand_leftExtensionBiunary_of_isTC3_isTC4L_isTC5a h3 h4L h5a, fun x y ↦
        (B.leftPseudoproduct_left_id hLMU h4L (B.domId x) (B.domOp y)).trans
          ((hcomm (B.domId x) (B.domId y)).trans
            (B.leftPseudoproduct_left_id hLMU h4L (B.domId y) (B.domOp x)).symm)⟩
  exact (@isLeftRestrictionWithRange_iff_leftSemiLocalisable_and_dAmple C inst).mpr
    ⟨hSLB.isLeftSemiLocalisable_leftExtensionBiunary, hDAmple, hSemilat⟩

/-- For any cat-semigroup `S`, `ofCatSemigroup S` satisfies `IsLeftRestrictionRangeBiaction` if and
only if `S` is a left restriction semigroup with range. -/
theorem isLeftRestrictionRangeBiaction_ofCatSemigroup_iff (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] :
    (ofCatSemigroup S).IsLeftRestrictionRangeBiaction ↔ IsLeftRestrictionWithRange S :=
  ⟨fun h ↦ ofCatSemigroup_leftExtensionBiunary h.1.isLMU h.1.isLeftPseudoproductAssoc ▸
    (ofCatSemigroup S).isLeftRestrictionWithRange_leftExtensionBiunary h,
   fun _ ↦ isLeftRestrictionRangeBiaction_ofCatSemigroup S⟩
end LeftRestrictionRange
end BiactionCategory

section LeftRestrictionWithRangeESN
/-- Forward functor sending each left restriction semigroup with range `S` to `ofCatSemigroup S`. -/
noncomputable def leftRestrictionWithRangeToBiactionFunctor :
    BundledBiunarySubcat.{u} (fun S _ ↦ IsLeftRestrictionWithRange S) ⥤
      BundledBiactionSubcat.{u} (fun B ↦ B.IsLeftRestrictionRangeBiaction) :=
  restrictToBiactionSubcatFunctor
    (fun S _ ↦ IsLeftRestrictionWithRange S) (fun B ↦ B.IsLeftRestrictionRangeBiaction)
    (fun S _ hS ↦ by let _ := hS; exact ⟨inferInstance, inferInstance⟩)
    (fun S _ hS ↦ @BiactionCategory.isLeftRestrictionRangeBiaction_ofCatSemigroup S _ hS)
/-- Inverse functor sending each `IsLeftRestrictionRangeBiaction` category with biaction `B` to its
left extension ${\mathcal S}(B)$. -/
def leftRestrictionWithRangeToBiunaryFunctor :
    BundledBiactionSubcat.{u} (fun B ↦ B.IsLeftRestrictionRangeBiaction) ⥤
      BundledBiunarySubcat.{u} (fun S _ ↦ IsLeftRestrictionWithRange S) :=
  restrictToBiunarySubcatFunctor
    (fun S _ ↦ IsLeftRestrictionWithRange S) (fun B ↦ B.IsLeftRestrictionRangeBiaction)
    fun B hB ↦ ⟨hB.1.isLMU, (B.isLeftSemiLocalisableBiaction_iff.mp hB.1).2.1,
      hB.1.isLeftPseudoproductAssoc, B.isLeftRestrictionWithRange_leftExtensionBiunary hB⟩
/-- Restricted Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between the category
of left restriction semigroups with range and the category of categories with biaction satisfying
`IsLeftRestrictionRangeBiaction`. -/
noncomputable def leftRestrictionWithRangeESNCatIso :
    Cat.of (BundledBiunarySubcat.{u} (fun S _ ↦ IsLeftRestrictionWithRange S)) ≅
      Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsLeftRestrictionRangeBiaction)) :=
  restrictESNCatIso
    (fun S _ ↦ IsLeftRestrictionWithRange S) (fun B ↦ B.IsLeftRestrictionRangeBiaction)
    (fun S _ hS ↦ by let _ := hS; exact ⟨inferInstance, inferInstance⟩)
    (fun S _ hS ↦ @BiactionCategory.isLeftRestrictionRangeBiaction_ofCatSemigroup S _ hS)
    fun B hB ↦ ⟨hB.1.isLMU, (B.isLeftSemiLocalisableBiaction_iff.mp hB.1).2.1,
      hB.1.isLeftPseudoproductAssoc, B.isLeftRestrictionWithRange_leftExtensionBiunary hB⟩
@[simp] theorem leftRestrictionWithRangeESNCatIso_hom_toFunctor :
    leftRestrictionWithRangeESNCatIso.{u}.hom.toFunctor =
      leftRestrictionWithRangeToBiactionFunctor.{u} := rfl
@[simp] theorem leftRestrictionWithRangeESNCatIso_inv_toFunctor :
    leftRestrictionWithRangeESNCatIso.{u}.inv.toFunctor =
      leftRestrictionWithRangeToBiunaryFunctor.{u} := rfl
@[grind =] theorem leftRestrictionWithRangeToBiactionFunctor_obj_carrier (X) :
    (leftRestrictionWithRangeToBiactionFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem leftRestrictionWithRangeToBiactionFunctor_obj_str (X) :
    (leftRestrictionWithRangeToBiactionFunctor.{u}.obj X).str =
      @BiactionCategory.ofCatSemigroup X.carrier X.biunary
        (@IsLeftSemiLocalisable.toIsCatSemigroup X.carrier X.biunary
          (@IsLeftRestrictionWithRange.toIsLeftSemiLocalisable X.carrier X.biunary
            X.prop)) := rfl
@[simp, grind =] theorem leftRestrictionWithRangeToBiactionFunctor_map_apply {X Y}
    (f : X ⟶ Y) (x : X.carrier) : (leftRestrictionWithRangeToBiactionFunctor.{u}.map f) x = f x :=
  rfl
@[grind =] theorem leftRestrictionWithRangeToBiunaryFunctor_obj_carrier (X) :
    (leftRestrictionWithRangeToBiunaryFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem leftRestrictionWithRangeToBiunaryFunctor_obj_biunary (X) :
    (leftRestrictionWithRangeToBiunaryFunctor.{u}.obj X).biunary =
      X.str.leftExtensionBiunary X.prop.1.isLMU X.prop.1.isLeftPseudoproductAssoc := rfl
@[simp, grind =] theorem leftRestrictionWithRangeToBiunaryFunctor_map_apply {X Y}
    (F : X ⟶ Y) (x : X.carrier) : (leftRestrictionWithRangeToBiunaryFunctor.{u}.map F) x = F x :=
  rfl
end LeftRestrictionWithRangeESN

/-! ### 3. FitzGerald–Kinyon and Lawson Restricted ESN Category Isomorphisms -/

namespace BiactionCategory
section TranscriptionAndEhresmann
variable {C : Type u} {B : BiactionCategory C}
/-- Every transcription category is a left semi-localisable category with biaction. -/
theorem IsTranscription.isLeftSemiLocalisableBiaction (hT : B.IsTranscription) :
    B.IsLeftSemiLocalisableBiaction :=
  let ⟨h3, h4, h5⟩ := B.isTranscription_iff.mp hT
  B.isLeftSemiLocalisableBiaction_iff.mpr ⟨h3, h4.isTC4L, (B.isTC5_iff.mp h5).1⟩
/-- Every transcription category is a right semi-localisable category with biaction. -/
theorem IsTranscription.isRightSemiLocalisableBiaction (hT : B.IsTranscription) :
    B.IsRightSemiLocalisableBiaction :=
  let ⟨h3, h4, h5⟩ := B.isTranscription_iff.mp hT
  B.isRightSemiLocalisableBiaction_iff.mpr ⟨h3, h4.isTC4R, (B.isTC5_iff.mp h5).2⟩

/-- FitzGerald–Kinyon pseudoproduct formula in a transcription category:
$(s \mid D(t)) \circ (R(s) \mid t) = s \otimes_l t$ for all $s, t \in C$. -/
theorem IsTranscription.comp?_eq_some_leftPseudoproduct (hT : B.IsTranscription) (s t : C) :
    B.comp? (B.rightAct s (B.domId t)) (B.leftAct (B.ranId s) t) =
      some (B.leftPseudoproduct hT.2.1.isLMU s t) := by
  obtain ⟨h3, _, h5⟩ := B.isTranscription_iff.mp hT; obtain ⟨h5a, h5b⟩ := B.isTC5_iff.mp h5
  let hcl := h5a.isIdentityClosed
  have hrid : B.ranId (B.rightAct s (B.domId t)) = idProd hcl (B.ranId s) (B.domId t) :=
    Subtype.ext <| (B.coe_ranId _).trans
      ((B.isTC5b_iff.mp h5b s (B.domId t)).trans (B.tc1 (B.ranId s) (B.domId t)).symm)
  have hfactor : B.leftAct (B.ranId (B.rightAct s (B.domId t))) t = B.leftAct (B.ranId s) t := by
    rw [hrid, ← isTC3_leftAct h3 hcl (B.ranId s) (B.domId t) t, B.leftAct_domId]
  rw [← hfactor]; exact B.comp?_eq_some_leftPseudoproduct hT.2.1.isLMU s t

/-- Dual FitzGerald–Kinyon pseudoproduct formula in a transcription category:
$(s \mid D(t)) \circ (R(s) \mid t) = s \otimes_r t$ for all $s, t \in C$. -/
theorem IsTranscription.comp?_eq_some_rightPseudoproduct (hT : B.IsTranscription) (s t : C) :
    B.comp? (B.rightAct s (B.domId t)) (B.leftAct (B.ranId s) t) =
      some (B.rightPseudoproduct hT.2.1.isRMU s t) := by
  obtain ⟨h3, _, h5⟩ := B.isTranscription_iff.mp hT; obtain ⟨h5a, _⟩ := B.isTC5_iff.mp h5
  let hcl := h5a.isIdentityClosed
  have hdid : B.domId (B.leftAct (B.ranId s) t) = idProd hcl (B.ranId s) (B.domId t) :=
    Subtype.ext <| (B.coe_domId _).trans ((B.isTC5a_iff.mp h5a (B.ranId s) t).trans
      (congrArg (B.leftAct (B.ranId s)) (B.coe_domId t).symm))
  have hfactor : B.rightAct s (B.domId (B.leftAct (B.ranId s) t)) = B.rightAct s (B.domId t) := by
    rw [hdid, ← isTC3_rightAct h3 hcl s (B.ranId s) (B.domId t), B.rightAct_ranId]
  rw [← hfactor]; exact B.comp?_eq_some_rightPseudoproduct hT.2.1.isRMU s t

/-- In any transcription category, the left and right pseudoproducts coincide. -/
theorem IsTranscription.leftPseudoproduct_eq_rightPseudoproduct
    (hT : B.IsTranscription) (s t : C) :
    B.leftPseudoproduct hT.2.1.isLMU s t = B.rightPseudoproduct hT.2.1.isRMU s t :=
  Option.some.inj
    ((hT.comp?_eq_some_leftPseudoproduct s t).symm.trans (hT.comp?_eq_some_rightPseudoproduct s t))
/-- Associativity of the left pseudoproduct on a transcription category. -/
theorem IsTranscription.isLeftPseudoproductAssoc (hT : B.IsTranscription) :
    B.IsLeftPseudoproductAssoc hT.2.1.isLMU :=
  hT.isLeftSemiLocalisableBiaction.isLeftPseudoproductAssoc
/-- Associativity of the right pseudoproduct on a transcription category. -/
theorem IsTranscription.isRightPseudoproductAssoc (hT : B.IsTranscription) :
    B.IsRightPseudoproductAssoc hT.2.1.isRMU :=
  let ⟨h3, h4, h5⟩ := B.isTranscription_iff.mp hT
  B.isRightPseudoproductAssoc_of_isTC3_isTC4R_isTC5b h3 h4.isTC4R (B.isTC5_iff.mp h5).2

variable (B) in
/-- FitzGerald–Kinyon converse: for any transcription category `B`, its extension ${\mathcal S}(B)$
is a localisable semigroup. -/
theorem isLocalisable_leftExtensionBiunary_of_isTranscription (hT : B.IsTranscription) :
    @IsLocalisable C
      (B.leftExtensionBiunary hT.2.1.isLMU hT.isLeftPseudoproductAssoc) := by
  obtain ⟨h3, h4, h5⟩ := B.isTranscription_iff.mp hT; obtain ⟨_, h5b⟩ := B.isTC5_iff.mp h5
  let instL := B.leftExtensionBiunary hT.2.1.isLMU hT.isLeftPseudoproductAssoc
  let instR := B.rightExtensionBiunary hT.2.1.isRMU hT.isRightPseudoproductAssoc
  have hLR : instL = instR :=
    BiunarySemigroup.ext hT.leftPseudoproduct_eq_rightPseudoproduct rfl rfl
  exact (@isLocalisable_iff_left_and_right_semiLocalisable C instL).mpr
    ⟨hT.isLeftSemiLocalisableBiaction.isLeftSemiLocalisable_leftExtensionBiunary,
      hLR.symm ▸ B.isRightSemiLocalisable_rightExtensionBiunary h3 h4.isTC4R h5b⟩

/-- For any cat-semigroup `S`, `ofCatSemigroup S` is a transcription category if and only if `S` is
localisable. -/
theorem isTranscription_ofCatSemigroup_iff (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] :
    (ofCatSemigroup S).IsTranscription ↔ IsLocalisable S :=
  ⟨fun hT ↦ ofCatSemigroup_leftExtensionBiunary hT.2.1.isLMU hT.isLeftPseudoproductAssoc ▸
    (ofCatSemigroup S).isLocalisable_leftExtensionBiunary_of_isTranscription hT,
   fun _ ↦ isTranscription_ofCatSemigroup_of_isLocalisable S⟩

variable (B) in
/-- Lawson converse: for any category `B` with an Ehresmann biaction, its extension
${\mathcal S}(B)$ is an Ehresmann semigroup. -/
theorem isEhresmann_leftExtensionBiunary_of_isEhresmannBiaction (hE : B.IsEhresmannBiaction) :
    @IsEhresmann C
      (B.leftExtensionBiunary hE.1.2.1.isLMU hE.1.isLeftPseudoproductAssoc) := by
  obtain ⟨hT, hcomm⟩ := B.isEhresmannBiaction_iff.mp hE
  obtain ⟨_, h4, _⟩ := B.isTranscription_iff.mp hT
  refine (@isEhresmann_iff C
    (B.leftExtensionBiunary hT.2.1.isLMU hT.isLeftPseudoproductAssoc)).mpr
    ⟨B.isLocalisable_leftExtensionBiunary_of_isTranscription hT, fun x y ↦
      (B.leftPseudoproduct_left_id h4.isLMU h4.isTC4L (B.domId x) (B.domOp y)).trans
        ((hcomm (B.domId x) (B.domId y)).trans
          (B.leftPseudoproduct_left_id h4.isLMU h4.isTC4L (B.domId y) (B.domOp x)).symm)⟩

/-- For any cat-semigroup `S`, `ofCatSemigroup S` has an Ehresmann biaction if and only if `S` is
an Ehresmann semigroup. -/
theorem isEhresmannBiaction_ofCatSemigroup_iff (S : Type u)
    [BiunarySemigroup S] [IsCatSemigroup S] :
    (ofCatSemigroup S).IsEhresmannBiaction ↔ IsEhresmann S :=
  ⟨fun hE ↦ ofCatSemigroup_leftExtensionBiunary hE.1.2.1.isLMU hE.1.isLeftPseudoproductAssoc ▸
    (ofCatSemigroup S).isEhresmann_leftExtensionBiunary_of_isEhresmannBiaction hE,
   fun _ ↦ isEhresmannBiaction_ofCatSemigroup_of_isEhresmann S⟩
end TranscriptionAndEhresmann
end BiactionCategory

section FitzGeraldKinyonAndLawsonESN
/-- Forward FitzGerald–Kinyon functor sending each localisable semigroup `S` to `ofCatSemigroup S`.
-/
noncomputable def localisableToTranscriptionFunctor :
    BundledBiunarySubcat.{u} (fun S _ ↦ IsLocalisable S) ⥤
      BundledBiactionSubcat.{u} (fun B ↦ B.IsTranscription) :=
  restrictToBiactionSubcatFunctor (fun S _ ↦ IsLocalisable S) (fun B ↦ B.IsTranscription)
    (fun S _ hS ↦ by let _ := hS; exact ⟨inferInstance, inferInstance⟩)
    (fun S _ hS ↦ by
      let _ := hS; exact BiactionCategory.isTranscription_ofCatSemigroup_of_isLocalisable S)
/-- Inverse FitzGerald–Kinyon functor sending `B` to its extension ${\mathcal S}(B)$. -/
def transcriptionToLocalisableFunctor :
    BundledBiactionSubcat.{u} (fun B ↦ B.IsTranscription) ⥤
      BundledBiunarySubcat.{u} (fun S _ ↦ IsLocalisable S) :=
  restrictToBiunarySubcatFunctor (fun S _ ↦ IsLocalisable S) (fun B ↦ B.IsTranscription)
    fun B hT ↦ ⟨hT.2.1.isLMU, hT.2.1.isTC4L, hT.isLeftPseudoproductAssoc,
      B.isLocalisable_leftExtensionBiunary_of_isTranscription hT⟩
/-- FitzGerald–Kinyon restricted Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}`
between the category of localisable semigroups and the category of transcription categories. -/
noncomputable def localisableTranscriptionESNCatIso :
    Cat.of (BundledBiunarySubcat.{u} (fun S _ ↦ IsLocalisable S)) ≅
      Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsTranscription)) :=
  restrictESNCatIso (fun S _ ↦ IsLocalisable S) (fun B ↦ B.IsTranscription)
    (fun S _ hS ↦ by let _ := hS; exact ⟨inferInstance, inferInstance⟩)
    (fun S _ hS ↦ by
      let _ := hS; exact BiactionCategory.isTranscription_ofCatSemigroup_of_isLocalisable S)
    fun B hT ↦ ⟨hT.2.1.isLMU, hT.2.1.isTC4L, hT.isLeftPseudoproductAssoc,
      B.isLocalisable_leftExtensionBiunary_of_isTranscription hT⟩
@[simp] theorem localisableTranscriptionESNCatIso_hom_toFunctor :
    localisableTranscriptionESNCatIso.{u}.hom.toFunctor = localisableToTranscriptionFunctor.{u} :=
  rfl
@[simp] theorem localisableTranscriptionESNCatIso_inv_toFunctor :
    localisableTranscriptionESNCatIso.{u}.inv.toFunctor = transcriptionToLocalisableFunctor.{u} :=
  rfl
@[grind =] theorem localisableToTranscriptionFunctor_obj_carrier (X) :
    (localisableToTranscriptionFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem localisableToTranscriptionFunctor_obj_str (X) :
    (localisableToTranscriptionFunctor.{u}.obj X).str =
      @BiactionCategory.ofCatSemigroup X.carrier X.biunary
        (@IsLeftSemiLocalisable.toIsCatSemigroup X.carrier X.biunary
          (@IsLocalisable.toIsLeftSemiLocalisable X.carrier X.biunary X.prop)) := rfl
@[simp, grind =] theorem localisableToTranscriptionFunctor_map_apply {X Y}
    (f : X ⟶ Y) (x : X.carrier) : (localisableToTranscriptionFunctor.{u}.map f) x = f x := rfl
@[grind =] theorem transcriptionToLocalisableFunctor_obj_carrier (X) :
    (transcriptionToLocalisableFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem transcriptionToLocalisableFunctor_obj_biunary (X) :
    (transcriptionToLocalisableFunctor.{u}.obj X).biunary =
      X.str.leftExtensionBiunary X.prop.2.1.isLMU X.prop.isLeftPseudoproductAssoc := rfl
@[simp, grind =] theorem transcriptionToLocalisableFunctor_map_apply {X Y}
    (F : X ⟶ Y) (x : X.carrier) : (transcriptionToLocalisableFunctor.{u}.map F) x = F x := rfl
/-- Forward Lawson functor sending each Ehresmann semigroup `S` to `ofCatSemigroup S`. -/
noncomputable def ehresmannToBiactionFunctor :
    BundledBiunarySubcat.{u} (fun S _ ↦ IsEhresmann S) ⥤
      BundledBiactionSubcat.{u} (fun B ↦ B.IsEhresmannBiaction) :=
  restrictToBiactionSubcatFunctor
    (fun S _ ↦ IsEhresmann S) (fun B ↦ B.IsEhresmannBiaction)
    (fun S _ hS ↦ by let _ := hS; exact ⟨inferInstance, inferInstance⟩)
    (fun S _ hS ↦ by
      let _ := hS; exact BiactionCategory.isEhresmannBiaction_ofCatSemigroup_of_isEhresmann S)
/-- Inverse Lawson functor sending `B` to its extension ${\mathcal S}(B)$. -/
def ehresmannToBiunaryFunctor :
    BundledBiactionSubcat.{u} (fun B ↦ B.IsEhresmannBiaction) ⥤
      BundledBiunarySubcat.{u} (fun S _ ↦ IsEhresmann S) :=
  restrictToBiunarySubcatFunctor (fun S _ ↦ IsEhresmann S) (fun B ↦ B.IsEhresmannBiaction)
    fun B hE ↦ ⟨hE.1.2.1.isLMU, hE.1.2.1.isTC4L, hE.1.isLeftPseudoproductAssoc,
      B.isEhresmann_leftExtensionBiunary_of_isEhresmannBiaction hE⟩
/-- Lawson restricted Ehresmann–Schein–Nambooripad 1-isomorphism in `Cat.{u, u + 1}` between the
category of Ehresmann semigroups and the category of categories with an Ehresmann biaction. -/
noncomputable def ehresmannBiactionESNCatIso :
    Cat.of (BundledBiunarySubcat.{u} (fun S _ ↦ IsEhresmann S)) ≅
      Cat.of (BundledBiactionSubcat.{u} (fun B ↦ B.IsEhresmannBiaction)) :=
  restrictESNCatIso (fun S _ ↦ IsEhresmann S) (fun B ↦ B.IsEhresmannBiaction)
    (fun S _ hS ↦ by let _ := hS; exact ⟨inferInstance, inferInstance⟩)
    (fun S _ hS ↦ by
      let _ := hS; exact BiactionCategory.isEhresmannBiaction_ofCatSemigroup_of_isEhresmann S)
    fun B hE ↦ ⟨hE.1.2.1.isLMU, hE.1.2.1.isTC4L, hE.1.isLeftPseudoproductAssoc,
      B.isEhresmann_leftExtensionBiunary_of_isEhresmannBiaction hE⟩
@[simp] theorem ehresmannBiactionESNCatIso_hom_toFunctor :
    ehresmannBiactionESNCatIso.{u}.hom.toFunctor = ehresmannToBiactionFunctor.{u} := rfl
@[simp] theorem ehresmannBiactionESNCatIso_inv_toFunctor :
    ehresmannBiactionESNCatIso.{u}.inv.toFunctor = ehresmannToBiunaryFunctor.{u} := rfl
@[grind =] theorem ehresmannToBiactionFunctor_obj_carrier (X) :
    (ehresmannToBiactionFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem ehresmannToBiactionFunctor_obj_str (X) :
    (ehresmannToBiactionFunctor.{u}.obj X).str =
      @BiactionCategory.ofCatSemigroup X.carrier X.biunary
        (@IsLeftSemiLocalisable.toIsCatSemigroup X.carrier X.biunary
          (@IsLocalisable.toIsLeftSemiLocalisable X.carrier X.biunary
            X.prop.toIsLocalisable)) := rfl
@[simp, grind =] theorem ehresmannToBiactionFunctor_map_apply {X Y}
    (f : X ⟶ Y) (x : X.carrier) : (ehresmannToBiactionFunctor.{u}.map f) x = f x := rfl
@[grind =] theorem ehresmannToBiunaryFunctor_obj_carrier (X) :
    (ehresmannToBiunaryFunctor.{u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem ehresmannToBiunaryFunctor_obj_biunary (X) :
    (ehresmannToBiunaryFunctor.{u}.obj X).biunary =
      X.str.leftExtensionBiunary X.prop.1.2.1.isLMU X.prop.1.isLeftPseudoproductAssoc := rfl
@[simp, grind =] theorem ehresmannToBiunaryFunctor_map_apply {X Y}
    (F : X ⟶ Y) (x : X.carrier) : (ehresmannToBiunaryFunctor.{u}.map F) x = F x := rfl
end FitzGeraldKinyonAndLawsonESN
/-! ### 4. Comparison of ${\mathcal C}(Rel^d(X))$ and ${\mathcal C}(Rel(X))$ and Non-Vacuity -/

/-- Canonical underlying bijection between angelic binary relations `RelBiunary X` ($Rel(X)$) and
demonic binary relations `DemonicRelBiunary X` ($Rel^d(X)$) preserving `SetRel X X`. -/
def relToDemonicEquiv (X : Type u) : RelBiunary X ≃ DemonicRelBiunary X :=
  ⟨fun ρ ↦ ⟨ρ.toSetRel⟩, fun ρ ↦ ⟨ρ.toSetRel⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem relToDemonicEquiv_def (X : Type u) :
    relToDemonicEquiv X = ⟨fun ρ ↦ ⟨ρ.toSetRel⟩, fun ρ ↦ ⟨ρ.toSetRel⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl
@[simp, grind =] theorem relToDemonicEquiv_apply (X : Type u) (ρ : RelBiunary X) :
    relToDemonicEquiv X ρ = ⟨ρ.toSetRel⟩ := rfl
@[simp, grind =] theorem relToDemonicEquiv_symm_apply (X : Type u) (ρ : DemonicRelBiunary X) :
    (relToDemonicEquiv X).symm ρ = ⟨ρ.toSetRel⟩ := rfl
@[grind =] theorem relToDemonicEquiv_domOp (X : Type u) (ρ : RelBiunary X) :
    relToDemonicEquiv X (domOp ρ) = domOp (relToDemonicEquiv X ρ) := DemonicRelBiunary.ext <| by
  rw [relToDemonicEquiv_apply, RelBiunary.domOp_toSetRel, DemonicRelBiunary.domOp_toSetRel,
    relToDemonicEquiv_apply]
@[grind =] theorem relToDemonicEquiv_ranOp (X : Type u) (ρ : RelBiunary X) :
    relToDemonicEquiv X (ranOp ρ) = ranOp (relToDemonicEquiv X ρ) := DemonicRelBiunary.ext <| by
  rw [relToDemonicEquiv_apply, RelBiunary.ranOp_toSetRel, DemonicRelBiunary.ranOp_toSetRel,
    relToDemonicEquiv_apply]

/-- Isomorphism of underlying object-free categories ${\mathcal C}(Rel(X)) \cong
{\mathcal C}(Rel^d(X))$ over `Papers.arxiv_2305_08064.relToDemonicEquiv X`, witnessing that
their arrows, domains,
ranges, and restricted partial compositions coincide identically. -/
noncomputable def relDemonicObjectFreeIso (X : Type u) :
    ObjectFreeIso (ObjectFreeCategory.ofCatSemigroup (RelBiunary X))
      (ObjectFreeCategory.ofCatSemigroup (DemonicRelBiunary X)) where
  toEquiv := relToDemonicEquiv X
  map_domOp' ρ := relToDemonicEquiv_domOp X ρ
  map_ranOp' ρ := relToDemonicEquiv_ranOp X ρ
  map_comp?' {ρ τ υ} h := by
    obtain ⟨hrd, rfl⟩ := restrictedComp?_eq_some_iff.mp h
    have hrd' : ranOp (relToDemonicEquiv X ρ) =
        domOp (relToDemonicEquiv X τ) := by
      rw [← relToDemonicEquiv_ranOp, ← relToDemonicEquiv_domOp, hrd]
    refine (restrictedComp?_of_eq hrd').trans
      (congrArg some (DemonicRelBiunary.ext (Set.ext fun ⟨x, y⟩ ↦ ?_)))
    rw [DemonicRelBiunary.mem_mul_toSetRel]; simp only [relToDemonicEquiv_apply]
    refine ⟨And.left, fun hxy ↦ ⟨hxy, fun z hxz ↦ ?_⟩⟩
    have hzz : (z, z) ∈ (domOp τ).toSetRel := by
      rw [← hrd, RelBiunary.mem_ranOp_toSetRel]; exact ⟨rfl, x, hxz⟩
    exact (RelBiunary.mem_domOp_toSetRel.mp hzz).2
@[simp] theorem relDemonicObjectFreeIso_toEquiv (X : Type u) :
    (relDemonicObjectFreeIso X).toEquiv = relToDemonicEquiv X := rfl
@[simp, grind =] theorem relDemonicObjectFreeIso_apply (X : Type u) (ρ : RelBiunary X) :
    relDemonicObjectFreeIso X ρ = relToDemonicEquiv X ρ := rfl
@[simp, grind =] theorem relDemonicObjectFreeIso_symm_apply
    (X : Type u) (ρ : DemonicRelBiunary X) :
    (relDemonicObjectFreeIso X).symm ρ = (relToDemonicEquiv X).symm ρ := rfl

/-- The left identity actions of ${\mathcal C}(Rel(X))$ and ${\mathcal C}(Rel^d(X))$ coincide under
`Papers.arxiv_2305_08064.relToDemonicEquiv X`. -/
theorem demonicRel_leftAct_eq_rel_leftAct (X : Type u)
    (e : (BiactionCategory.ofCatSemigroup (RelBiunary X)).identities)
    (ρ : RelBiunary X) :
    relToDemonicEquiv X
        ((BiactionCategory.ofCatSemigroup (RelBiunary X)).leftAct e ρ) =
      (BiactionCategory.ofCatSemigroup (DemonicRelBiunary X)).leftAct
        ⟨relToDemonicEquiv X e.1,
          (relDemonicObjectFreeIso X).toObjectFreeFunctor.map_isIdentity e.2⟩
        (relToDemonicEquiv X ρ) := by
  have he_dom : domOp e.1 = e.1 :=
    (ObjectFreeCategory.ofCatSemigroup (RelBiunary X)).isIdentity_iff.mp e.2
  rw [BiactionCategory.ofCatSemigroup_leftAct, BiactionCategory.ofCatSemigroup_leftAct]
  refine DemonicRelBiunary.ext (Set.ext fun ⟨x, y⟩ ↦ ?_)
  rw [DemonicRelBiunary.mem_mul_toSetRel]; simp only [relToDemonicEquiv_apply]
  refine ⟨fun ⟨z, hxz, hzy⟩ ↦ ⟨⟨z, hxz, hzy⟩, fun z' hxz' ↦ ?_⟩, And.left⟩
  have hzx : x = z := by rw [← he_dom, RelBiunary.mem_domOp_toSetRel] at hxz; exact hxz.1
  have hzx' : x = z' := by
    rw [← he_dom, RelBiunary.mem_domOp_toSetRel] at hxz'; exact hxz'.1
  subst hzx hzx'; exact ⟨y, hzy⟩

/-- Whenever `X` is nontrivial, the right identity actions of ${\mathcal C}(Rel(X))$ and
${\mathcal C}(Rel^d(X))$ differ under `Papers.arxiv_2305_08064.relToDemonicEquiv X`. -/
theorem exists_demonicRel_rightAct_ne_rel_rightAct (X : Type u) [Nontrivial X] :
    ∃ (ρ : RelBiunary X)
      (e : (BiactionCategory.ofCatSemigroup (RelBiunary X)).identities),
      relToDemonicEquiv X
          ((BiactionCategory.ofCatSemigroup (RelBiunary X)).rightAct ρ e) ≠
        (BiactionCategory.ofCatSemigroup (DemonicRelBiunary X)).rightAct
          (relToDemonicEquiv X ρ)
          ⟨relToDemonicEquiv X e.1,
            (relDemonicObjectFreeIso X).toObjectFreeFunctor.map_isIdentity e.2⟩ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let B := BiactionCategory.ofCatSemigroup (RelBiunary X)
  let ρ : RelBiunary X := ⟨{(x₀, x₀), (x₀, x₁)}⟩
  let τ : RelBiunary X := ⟨{(x₀, x₀)}⟩
  refine ⟨ρ, B.domId τ, fun h ↦ ?_⟩
  have hmem : (x₀, x₀) ∈
      (relToDemonicEquiv X (B.rightAct ρ (B.domId τ))).toSetRel := by
    rw [BiactionCategory.ofCatSemigroup_rightAct, relToDemonicEquiv_apply,
      RelBiunary.mem_mul_toSetRel]
    exact ⟨x₀, Or.inl rfl, by
      rw [ObjectFreeCategory.coe_domId]
      exact RelBiunary.mem_domOp_toSetRel.mpr ⟨rfl, x₀, rfl⟩⟩
  rw [h, BiactionCategory.ofCatSemigroup_rightAct,
    DemonicRelBiunary.mem_mul_toSetRel] at hmem
  obtain ⟨w, hw⟩ := hmem.2 x₁ (Or.inr rfl)
  change (x₁, w) ∈ (domOp τ).toSetRel at hw
  exact hne (Prod.mk.inj (RelBiunary.mem_domOp_toSetRel.mp hw).2.choose_spec).1.symm

section NonVacuity
/-- For any nonempty set `X`, the identities of ${\mathcal C}(Rel(X))$ are nontrivial. -/
instance instNontrivialIdentitiesRelBiunary {X : Type u} [Nonempty X] :
    Nontrivial (BiactionCategory.ofCatSemigroup (RelBiunary X)).identities := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; let B := BiactionCategory.ofCatSemigroup (RelBiunary X)
  refine ⟨B.domId ⟨∅⟩, B.domId ⟨SetRel.id⟩, fun h ↦ ?_⟩
  have hx := (RelBiunary.mem_domOp_toSetRel (ρ := ⟨SetRel.id⟩)).mpr ⟨rfl, x₀, rfl⟩
  have hval : domOp (⟨∅⟩ : RelBiunary X) = domOp ⟨SetRel.id⟩ :=
    congrArg Subtype.val h
  rw [← hval, RelBiunary.mem_domOp_toSetRel] at hx; exact hx.2.choose_spec
/-- For any nonempty set `X`, the identities of ${\mathcal C}(Rel^d(X))$ are nontrivial. -/
instance instNontrivialIdentitiesDemonicRelBiunary {X : Type u} [Nonempty X] :
    Nontrivial (BiactionCategory.ofCatSemigroup (DemonicRelBiunary X)).identities := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let B := BiactionCategory.ofCatSemigroup (DemonicRelBiunary X)
  refine ⟨B.domId ⟨∅⟩, B.domId ⟨SetRel.id⟩, fun h ↦ ?_⟩
  have hx := (DemonicRelBiunary.mem_domOp_toSetRel (ρ := ⟨SetRel.id⟩)).mpr ⟨rfl, x₀, rfl⟩
  have hval : domOp (⟨∅⟩ : DemonicRelBiunary X) = domOp ⟨SetRel.id⟩ :=
    congrArg Subtype.val h
  rw [← hval, DemonicRelBiunary.mem_domOp_toSetRel] at hx; exact hx.2.choose_spec

/-- Intended-domain non-vacuity for `leftRestrictionWithRangeESNCatIso` on
`Papers.arxiv_2305_08064.DemonicRelBiunary Bool` ($Rel^d(\mathrm{Bool})$), witnessing
nontriviality of both the
carrier and identity subtype while separating the correspondence strictly from localisable
semigroups and transcription categories. -/
theorem exists_nontrivial_leftRestrictionRangeESN_demonicRelBool :
    ∃ (X : BundledBiunarySubcat.{0} (fun S _ ↦ IsLeftRestrictionWithRange S))
      (Y : BundledBiactionSubcat.{0} (fun B ↦ B.IsLeftRestrictionRangeBiaction)),
      X.carrier = DemonicRelBiunary Bool ∧
      Y = leftRestrictionWithRangeToBiactionFunctor.obj X ∧
      Nontrivial X.carrier ∧ Nontrivial Y.str.identities ∧
      ¬ IsLocalisable (DemonicRelBiunary Bool) ∧
      ¬ (BiactionCategory.ofCatSemigroup (DemonicRelBiunary Bool)).IsTranscription :=
  let X : BundledBiunarySubcat.{0} (fun S _ ↦ IsLeftRestrictionWithRange S) :=
    { carrier := DemonicRelBiunary Bool, prop := inferInstance }
  ⟨X, leftRestrictionWithRangeToBiactionFunctor.obj X, rfl, rfl, inferInstance,
    instNontrivialIdentitiesDemonicRelBiunary, DemonicRelBiunary.not_isLocalisable,
    fun hT ↦ DemonicRelBiunary.not_isLocalisable
      ((BiactionCategory.isTranscription_ofCatSemigroup_iff
        (DemonicRelBiunary Bool)).mp hT)⟩
end NonVacuity
end Papers.arxiv_2305_08064
