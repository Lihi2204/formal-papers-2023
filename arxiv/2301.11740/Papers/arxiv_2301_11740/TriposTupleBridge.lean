module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11740.InternalSemantics
public import Papers.arxiv_2301_11740.TriposStrictPreds

/-!
# Tuple Contexts and Subobject Predicate Translation in `TriposSet P`

This module constructs functional morphisms `funcRel` / `funcHom`, finite context tuple objects
`tupleObj X n`, the canonical isomorphism `powObjIsoTuple X n : powObj X n ≅ tupleObj X n`, and
the exact `subobjectToStrictPred` translation theorems for pullback, internal equality, internal
membership, existential quantification, and universal quantification in `TriposSet P` (Section 5 of
Samuele Maschio, *Implicative models of intuitionistic set theory*, `arXiv:2301.11740v1`).

## Main declarations

- `Papers.«arxiv-2301.11740».funcRel`, `Papers.«arxiv-2301.11740».funcHom`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_pullback_funcHom`: functional morphisms in
  `TriposSet P` and subobject pullback correspondence.
- `Papers.«arxiv-2301.11740».tupleRel`, `Papers.«arxiv-2301.11740».tupleObj`,
  `Papers.«arxiv-2301.11740».powObjIsoTuple`: `n`-tuple objects `X^n` and canonical context
  isomorphism `powObj X n ≅ tupleObj X n`.
- `Papers.«arxiv-2301.11740».subobjectToStrictPred_pullback_powObjIsoTuple_diag`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_pullback_powObjIsoTuple_mem`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_pullback_powObjIsoTuple_exists`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_pullback_powObjIsoTuple_forall`: subobject
  translation across `powObjIsoTuple`.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 5, lines 437–443).

-/

public section

universe w u

namespace Papers.arxiv_2301_11740

open CategoryTheory CategoryTheory.Limits

attribute [local instance] InternalSetModel.mono_memHom
section TriposTupleBridge

variable {P : SetTripos.{w, u}}

private lemma le_pullback_iff_exists_comm'' {C : Type*} [Category C] [HasFiniteLimits C]
    {X Z : C} (f : X ⟶ Z) (R : Subobject X) (S : Subobject Z) :
    R ≤ (Subobject.pullback f).obj S ↔ ∃ u : (R : C) ⟶ (S : C), R.arrow ≫ f = u ≫ S.arrow :=
  ⟨fun h ↦ ⟨Subobject.ofLE R _ h ≫ Subobject.pullbackπ f S,
      by rw [Category.assoc, (Subobject.isPullback f S).w, ← Category.assoc, Subobject.ofLE_arrow]⟩,
    fun ⟨u, hu⟩ ↦ Subobject.le_pullback_of_comm f u hu.symm⟩

/-- Functional relation in `TriposSet P` induced by a set map `f : X.carrier → Y.carrier`
preserving `X.rel`. -/
def funcRel {X Y : TriposSet P} (f : X.carrier → Y.carrier)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel) :
    TriposSet.FunctionalRel X Y where
  rel := P.subst (fun p : X.carrier × Y.carrier ↦ (p.1, p.1)) X.rel ⊓
    P.subst (fun p : X.carrier × Y.carrier ↦ (f p.1, p.2)) Y.rel
  strict := by
    rw [TriposSet.eqDiag_def, TriposSet.eqDiag_def]
    simp only [← P.subst_comp, Function.comp_def]
    exact le_inf inf_le_left ((le_inf (inf_le_right.trans (Y.subst_swap_rel _ _))
      inf_le_right).trans (Y.subst_trans_rel _ _ _))
  relExt := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let Q := X.carrier × X.carrier × Y.carrier × Y.carrier
    have hf12 : P.subst (fun q : Q ↦ (q.1, q.2.1)) X.rel ≤
        P.subst (fun q : Q ↦ (f q.1, f q.2.1)) Y.rel := by
      simpa only [← P.subst_comp, Function.comp_def] using
        (P.subst (fun q : Q ↦ (q.1, q.2.1))).monotone hf
    have hx11 : P.subst (fun q : Q ↦ (q.1, q.2.1)) X.rel ≤
        P.subst (fun q : Q ↦ (q.1, q.1)) X.rel := by
      simpa only [TriposSet.eqDiag_def, ← P.subst_comp, Function.comp_def] using
        X.subst_rel_le_eqDiag_left (fun q : Q ↦ q.1) (fun q ↦ q.2.1)
    refine le_inf ((inf_le_left.trans inf_le_left).trans hx11) ?_
    exact (le_inf ((le_inf ((inf_le_left.trans inf_le_left).trans hf12)
        (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans
        (Y.subst_trans_rel (fun q : Q ↦ f q.1) (fun q ↦ f q.2.1) (fun q ↦ q.2.2.1)))
        inf_le_right).trans
      (Y.subst_trans_rel (fun q : Q ↦ f q.1) (fun q ↦ q.2.2.1) (fun q ↦ q.2.2.2))
  singleValued := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact (le_inf ((inf_le_left.trans inf_le_right).trans (Y.subst_swap_rel _ _))
      (inf_le_right.trans inf_le_right)).trans (Y.subst_trans_rel _ _ _)
  total := by
    rw [TriposSet.eqDiag_def, ← P.subst_id (P.ex _root_.Prod.fst _)]
    refine P.le_subst_ex_of_witness _root_.id _root_.Prod.fst (fun x : X.carrier ↦ (x, f x)) rfl ?_
    rw [P.subst_inf, ← P.subst_comp, ← P.subst_comp]
    have h0 := (P.subst (fun x : X.carrier ↦ (x, x))).monotone hf
    exact le_inf le_rfl (by simpa only [← P.subst_comp, Function.comp_def] using h0)

@[simp] theorem funcRel_rel {X Y : TriposSet P} (f : X.carrier → Y.carrier)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel) :
    (funcRel f hf).rel =
      P.subst (fun p : X.carrier × Y.carrier ↦ (p.1, p.1)) X.rel ⊓
        P.subst (fun p : X.carrier × Y.carrier ↦ (f p.1, p.2)) Y.rel := by rfl

/-- Morphism `X ⟶ Y` in `TriposSet P` induced by a set map `f : X.carrier → Y.carrier`. -/
def funcHom {X Y : TriposSet P} (f : X.carrier → Y.carrier)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel) : X ⟶ Y :=
  _root_.Quotient.mk (TriposSet.functionalRelSetoid X Y) (funcRel f hf)

theorem funcHom_def {X Y : TriposSet P} (f : X.carrier → Y.carrier)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel) :
    funcHom f hf = _root_.Quotient.mk (TriposSet.functionalRelSetoid X Y) (funcRel f hf) := by rfl

private lemma funcHom_congr {X Y : TriposSet P} {f g : X.carrier → Y.carrier} (h : f = g)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel)
    (hg : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (g p.1, g p.2)) Y.rel) :
    funcHom f hf = funcHom g hg := by
  subst h; rfl

private lemma funcHom_comp {X Y Z : TriposSet P}
    (f : X.carrier → Y.carrier) (g : Y.carrier → Z.carrier)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel)
    (hg : Y.rel ≤ P.subst (fun p : Y.carrier × Y.carrier ↦ (g p.1, g p.2)) Z.rel)
    (hfg : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (g (f p.1), g (f p.2))) Z.rel) :
    funcHom f hf ≫ funcHom g hg = funcHom (g ∘ f) hfg := by
  apply congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid X Z))
  refine TriposSet.FunctionalRel.eq_of_le ?_
  rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, funcRel_rel]
  simp only [funcRel_rel, P.subst_inf, ← P.subst_comp, Function.comp_def]
  let T := X.carrier × Y.carrier × Z.carrier
  have hg' : P.subst (fun t : T ↦ (f t.1, t.2.1)) Y.rel ≤
      P.subst (fun t : T ↦ (g (f t.1), g t.2.1)) Z.rel := by
    simpa only [← P.subst_comp, Function.comp_def] using
      (P.subst (fun t : T ↦ (f t.1, t.2.1))).monotone hg
  exact le_inf (inf_le_left.trans inf_le_left)
    ((le_inf ((inf_le_left.trans inf_le_right).trans hg')
      (inf_le_right.trans inf_le_right)).trans (Z.subst_trans_rel _ _ _))

private lemma funcHom_id {X : TriposSet P} :
    funcHom _root_.id (P.subst_id X.rel).ge = 𝟙 X := by
  apply congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid X X))
  refine TriposSet.FunctionalRel.eq_of_le ?_
  rw [funcRel_rel, TriposSet.FunctionalRel.id_rel, P.subst_id]; exact inf_le_right

private lemma funcHom_comp_prodFst {Z X Y : TriposSet P}
    (f : Z.carrier → (TriposSet.prodObj X Y).carrier)
    (hf : Z.rel ≤ P.subst (fun p ↦ (f p.1, f p.2)) (TriposSet.prodObj X Y).rel)
    (hf1 : Z.rel ≤ P.subst (fun p ↦ ((f p.1).1, (f p.2).1)) X.rel) :
    funcHom f hf ≫ _root_.Quotient.mk (TriposSet.functionalRelSetoid _ X)
      (TriposSet.prodFst X Y) = funcHom (fun z ↦ (f z).1) hf1 := by
  apply congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid Z X))
  refine TriposSet.FunctionalRel.eq_of_le ?_
  rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, funcRel_rel]
  simp only [TriposSet.prodFst_rel, funcRel_rel, P.subst_inf, ← P.subst_comp, Function.comp_def]
  let T := Z.carrier × (X.carrier × Y.carrier) × X.carrier
  exact le_inf (inf_le_left.trans inf_le_left)
    ((le_inf ((inf_le_left.trans inf_le_right).trans inf_le_left)
      (inf_le_right.trans inf_le_left)).trans
      (X.subst_trans_rel (fun t : T ↦ (f t.1).1) (fun t ↦ t.2.1.1) (fun t ↦ t.2.2)))

private lemma funcHom_comp_prodSnd {Z X Y : TriposSet P}
    (f : Z.carrier → (TriposSet.prodObj X Y).carrier)
    (hf : Z.rel ≤ P.subst (fun p ↦ (f p.1, f p.2)) (TriposSet.prodObj X Y).rel)
    (hf2 : Z.rel ≤ P.subst (fun p ↦ ((f p.1).2, (f p.2).2)) Y.rel) :
    funcHom f hf ≫ _root_.Quotient.mk (TriposSet.functionalRelSetoid _ Y)
      (TriposSet.prodSnd X Y) = funcHom (fun z ↦ (f z).2) hf2 := by
  apply congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid Z Y))
  refine TriposSet.FunctionalRel.eq_of_le ?_
  rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, funcRel_rel]
  simp only [TriposSet.prodSnd_rel, funcRel_rel, P.subst_inf, ← P.subst_comp, Function.comp_def]
  let T := Z.carrier × (X.carrier × Y.carrier) × Y.carrier
  exact le_inf (inf_le_left.trans inf_le_left)
    ((le_inf ((inf_le_left.trans inf_le_right).trans inf_le_right)
      (inf_le_right.trans inf_le_right)).trans
      (Y.subst_trans_rel (fun t : T ↦ (f t.1).2) (fun t ↦ t.2.1.2) (fun t ↦ t.2.2)))

/-- Canonical isomorphism between `Limits.prod X Y` and `TriposSet.prodObj X Y` in `TriposSet P`. -/
noncomputable def prodObjIso (X Y : TriposSet P) :
    Limits.prod X Y ≅ TriposSet.prodObj X Y :=
  (limit.isLimit (pair X Y)).conePointUniqueUpToIso (TriposSet.isLimitProdObj X Y)

@[reassoc]
private lemma prodObjIso_inv_fst (X Y : TriposSet P) :
    (prodObjIso X Y).inv ≫ Limits.prod.fst =
      _root_.Quotient.mk (TriposSet.functionalRelSetoid (TriposSet.prodObj X Y) X)
        (TriposSet.prodFst X Y) :=
  (limit.isLimit (pair X Y)).conePointUniqueUpToIso_inv_comp
    (TriposSet.isLimitProdObj X Y) ⟨WalkingPair.left⟩

@[reassoc]
private lemma prodObjIso_inv_snd (X Y : TriposSet P) :
    (prodObjIso X Y).inv ≫ Limits.prod.snd =
      _root_.Quotient.mk (TriposSet.functionalRelSetoid (TriposSet.prodObj X Y) Y)
        (TriposSet.prodSnd X Y) :=
  (limit.isLimit (pair X Y)).conePointUniqueUpToIso_inv_comp
    (TriposSet.isLimitProdObj X Y) ⟨WalkingPair.right⟩

/-- Subobject pullback along `funcHom f hf` corresponds to `X.eqDiag ⊓ P.subst f _`. -/
theorem subobjectToStrictPred_pullback_funcHom {X Y : TriposSet P} (f : X.carrier → Y.carrier)
    (hf : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ (f p.1, f p.2)) Y.rel)
    (S : Subobject Y) :
    subobjectToStrictPred ((Subobject.pullback (funcHom f hf)).obj S) =
      X.eqDiag ⊓ P.subst f (subobjectToStrictPred S) := by
  let ψ := subobjectToStrictPred S
  have hS := (isStrictExtPred_def Y ψ).mp (isStrictExtPred_subobjectToStrictPred S)
  have hpb_ext : IsStrictExtPred X (X.eqDiag ⊓ P.subst f ψ) := by
    rw [isStrictExtPred_def]
    refine ⟨inf_le_left, fun {Γ} a₁ a₂ ↦ ?_⟩
    rw [P.subst_inf, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
    have hf12 : P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel ≤
        P.subst (fun γ ↦ (f (a₁ γ), f (a₂ γ))) Y.rel := by
      simpa only [← P.subst_comp, Function.comp_def] using
        (P.subst (fun γ ↦ (a₁ γ, a₂ γ))).monotone hf
    exact le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (((isStrictExtPred_def X X.eqDiag).mp (isStrictExtPred_eqDiag X)).2 a₁ a₂))
      ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hf12)).trans
        (hS.2 (f ∘ a₁) (f ∘ a₂)))
  refine subobjectToStrictPred_eq_of_strict _ hpb_ext fun R ↦ ?_
  rw [le_pullback_iff_exists_comm'']
  constructor
  · rintro ⟨u, hu⟩
    have hR_ext := (isStrictExtPred_def X (subobjectToStrictPred R)).mp
      (isStrictExtPred_subobjectToStrictPred R)
    refine le_inf hR_ext.1 ?_
    rw [subobjectToStrictPred_def, P.ex_le_iff]
    have hcomp := quotient_comp_out_eq hu
    have hfunc : (funcHom f hf).out = funcRel f hf :=
      TriposSet.functionalRelSetoid_rel_eq (_root_.Quotient.exact (_root_.Quotient.out_eq _))
    have h1 : R.arrow.out.rel ≤
        P.subst (fun p : (R : TriposSet P).carrier × X.carrier ↦ (p.1, f p.2))
          (TriposSet.FunctionalRel.comp R.arrow.out (funcRel f hf)).rel := by
      rw [TriposSet.FunctionalRel.comp_rel]
      refine P.le_subst_ex_of_witness
        (fun p : (R : TriposSet P).carrier × X.carrier ↦ (p.1, f p.2))
        (fun t : (R : TriposSet P).carrier × X.carrier × Y.carrier ↦ (t.1, t.2.2))
        (fun p ↦ (p.1, p.2, f p.2)) rfl ?_
      simp only [funcRel_rel, P.subst_inf, ← P.subst_comp, Function.comp_def]
      have hf0 := (P.subst (fun p : (R : TriposSet P).carrier × X.carrier ↦ (p.2, p.2))).monotone
        hf
      have hxx : R.arrow.out.rel ≤
          P.subst (fun p : (R : TriposSet P).carrier × X.carrier ↦ (p.2, p.2)) X.rel := by
        have hs := R.arrow.out.subst_strict_rel_right _root_.Prod.fst _root_.Prod.snd
        have hid : (fun γ : (R : TriposSet P).carrier × X.carrier ↦ (γ.1, γ.2)) = _root_.id :=
          funext fun _ ↦ rfl
        rwa [hid, P.subst_id] at hs
      have hidR : (fun p : (R : TriposSet P).carrier × X.carrier ↦ (p.1, p.2)) = _root_.id :=
        funext fun _ ↦ rfl
      rw [hidR, P.subst_id]
      exact le_inf le_rfl (le_inf hxx (hxx.trans
        (by simpa only [← P.subst_comp, Function.comp_def] using hf0)))
    have h2 : (TriposSet.FunctionalRel.comp R.arrow.out (funcRel f hf)).rel ≤
        P.subst _root_.Prod.snd ψ := by
      have huo : (u ≫ S.arrow).out = TriposSet.FunctionalRel.comp u.out S.arrow.out :=
        (quotient_comp_out_eq (rfl : u ≫ S.arrow = u ≫ S.arrow)).symm
      rw [← hfunc, hcomp, huo, TriposSet.FunctionalRel.comp_rel, P.ex_le_iff]
      dsimp only [ψ]; rw [subobjectToStrictPred_def]
      let t := (R : TriposSet P).carrier × (S : TriposSet P).carrier × Y.carrier
      have hw : P.subst (fun q : t ↦ (q.2.1, q.2.2)) S.arrow.out.rel ≤
          P.subst (fun q : t ↦ q.2.2) (P.ex _root_.Prod.snd S.arrow.out.rel) :=
        P.le_subst_ex_of_witness (fun q : t ↦ q.2.2) _root_.Prod.snd
          (fun q : t ↦ (q.2.1, q.2.2)) rfl le_rfl
      simpa only [← P.subst_comp, Function.comp_def] using inf_le_right.trans hw
    simpa only [← P.subst_comp, Function.comp_def] using
      h1.trans ((P.subst (fun p : (R : TriposSet P).carrier × X.carrier ↦ (p.1, f p.2))).monotone
        h2)
  · intro hR
    have hR_ext := (isStrictExtPred_def X (subobjectToStrictPred R)).mp
      (isStrictExtPred_subobjectToStrictPred R)
    let W := TriposSet.restrictObj X (subobjectToStrictPred R) hR_ext.2
    let V := TriposSet.restrictObj Y ψ hS.2
    have hfWV : W.rel ≤ P.subst (fun p : W.carrier × W.carrier ↦ (f p.1, f p.2)) V.rel := by
      rw [TriposSet.restrictObj_rel, TriposSet.restrictObj_rel, P.subst_inf, ← P.subst_comp]
      have h2 := (P.subst (fun p : X.carrier × X.carrier ↦ p.1)).monotone (hR.trans inf_le_right)
      simpa only [← P.subst_comp, Function.comp_def] using le_inf (inf_le_left.trans hf)
        (inf_le_right.trans h2)
    let iW : (W ⟶ X) := _root_.Quotient.mk (TriposSet.functionalRelSetoid W X)
      (TriposSet.restrictIncl X (subobjectToStrictPred R) hR_ext.2)
    let iV : (V ⟶ Y) := _root_.Quotient.mk (TriposSet.functionalRelSetoid V Y)
      (TriposSet.restrictIncl Y ψ hS.2)
    have hsq : iW ≫ funcHom f hf = funcHom (X := W) (Y := V) f hfWV ≫ iV := by
      apply congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid W Y))
      refine TriposSet.FunctionalRel.eq_of_le ?_
      rw [TriposSet.FunctionalRel.comp_rel, TriposSet.FunctionalRel.comp_rel, P.ex_le_iff]
      simp only [TriposSet.restrictIncl_rel, funcRel_rel, P.subst_inf, ← P.subst_comp,
        Function.comp_def]
      let T := X.carrier × X.carrier × Y.carrier
      refine P.le_subst_ex_of_witness (fun t : T ↦ (t.1, t.2.2))
        (fun t : W.carrier × V.carrier × Y.carrier ↦ (t.1, t.2.2))
        (fun t : T ↦ (t.1, f t.2.1, t.2.2)) rfl ?_
      dsimp only [W, V]
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have hfx : P.subst (fun t : T ↦ (t.1, t.2.1)) X.rel ≤
          P.subst (fun t : T ↦ (f t.1, f t.2.1)) Y.rel := by
        simpa only [← P.subst_comp, Function.comp_def] using
          (P.subst (fun t : T ↦ (t.1, t.2.1))).monotone hf
      have hψ1 := hR_ext.2 (fun t : T ↦ t.1) (fun t ↦ t.2.1)
      have hf1 : P.subst (fun t : T ↦ t.1) (subobjectToStrictPred R) ≤
          P.subst (fun t : T ↦ f t.1) ψ := by
        simpa only [← P.subst_comp, Function.comp_def] using
          (P.subst (fun t : T ↦ t.1)).monotone (hR.trans inf_le_right)
      have hf2 : P.subst (fun t : T ↦ t.2.1) (subobjectToStrictPred R) ≤
          P.subst (fun t : T ↦ f t.2.1) ψ := by
        simpa only [← P.subst_comp, Function.comp_def] using
          (P.subst (fun t : T ↦ t.2.1)).monotone (hR.trans inf_le_right)
      have hx11 : P.subst (fun t : T ↦ (t.1, t.2.1)) X.rel ≤
          P.subst (fun t : T ↦ (t.1, t.1)) X.rel := by
        simpa only [TriposSet.eqDiag_def, ← P.subst_comp, Function.comp_def] using
          X.subst_rel_le_eqDiag_left (fun t : T ↦ t.1) (fun t ↦ t.2.1)
      exact le_inf
        (le_inf (le_inf ((inf_le_left.trans inf_le_left).trans hx11)
            (inf_le_left.trans inf_le_right))
          (le_inf ((inf_le_left.trans inf_le_left).trans hfx)
            ((inf_le_left.trans inf_le_right).trans hf1)))
        (le_inf (inf_le_right.trans inf_le_right)
          ((le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)).trans
            (hψ1.trans hf2)))
    have : Mono iW := mono_restrictIncl X _ hR_ext.2
    have : Mono iV := mono_restrictIncl Y ψ hS.2
    have hmk_eq : ∀ {Z : TriposSet P} (U : Subobject Z)
        (hU : ∀ {Γ : Type u} (a₁ a₂ : Γ → Z.carrier),
          P.subst a₁ (subobjectToStrictPred U) ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) Z.rel ≤
            P.subst a₂ (subobjectToStrictPred U)),
        @Subobject.mk (TriposSet P) _ Z (TriposSet.restrictObj Z (subobjectToStrictPred U) hU)
          (_root_.Quotient.mk _ (TriposSet.restrictIncl Z (subobjectToStrictPred U) hU))
          (mono_restrictIncl Z (subobjectToStrictPred U) hU) = U := fun {Z} U hU ↦ by
      have : @Mono (TriposSet P) _ (TriposSet.restrictObj Z (subobjectToStrictPred U) hU) Z
          (_root_.Quotient.mk (TriposSet.functionalRelSetoid
            (TriposSet.restrictObj Z (subobjectToStrictPred U) hU) Z)
            (TriposSet.restrictIncl Z (subobjectToStrictPred U) hU)) :=
        mono_restrictIncl Z (subobjectToStrictPred U) hU
      refine le_antisymm ((subobjectToStrictPred_le_iff _ U).mp ?_)
        ((subobjectToStrictPred_le_iff U _).mp ?_)
      · rw [subobjectToStrictPred_mk, TriposSet.restrictIncl_rel, P.ex_le_iff, inf_comm]
        have hid : (fun γ : Z.carrier × Z.carrier ↦ (γ.1, γ.2)) = _root_.id := funext fun _ ↦ rfl
        have h2 := hU _root_.Prod.fst _root_.Prod.snd
        rwa [hid, P.subst_id] at h2
      · rw [subobjectToStrictPred_mk, TriposSet.restrictIncl_rel]
        conv_rhs => rw [← P.subst_id (P.ex (_root_.Prod.snd : Z.carrier × Z.carrier → Z.carrier)
          (Z.rel ⊓ P.subst _root_.Prod.fst (subobjectToStrictPred U)))]
        refine P.le_subst_ex_of_witness _root_.id _root_.Prod.snd
          (fun x : Z.carrier ↦ (x, x)) rfl ?_
        rw [P.subst_inf, ← P.subst_comp, P.subst_id]
        exact le_inf (((isStrictExtPred_def Z _).mp
          (isStrictExtPred_subobjectToStrictPred U)).1.trans (le_of_eq (TriposSet.eqDiag_def Z)))
          le_rfl
    have hRW : R ≤ @Subobject.mk (TriposSet P) _ X W iW ‹Mono iW› := (hmk_eq R hR_ext.2).ge
    have hVS : @Subobject.mk (TriposSet P) _ Y V iV ‹Mono iV› ≤ S := (hmk_eq S hS.2).le
    let eW : (R : TriposSet P) ⟶ W := Subobject.ofLE R _ hRW ≫ (Subobject.underlyingIso iW).hom
    let eV : V ⟶ (S : TriposSet P) := (Subobject.underlyingIso iV).inv ≫ Subobject.ofLE _ S hVS
    have hw : eW ≫ iW = R.arrow := by
      dsimp [eW]; rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
      exact Subobject.ofLE_arrow _
    have hv : eV ≫ S.arrow = iV := by
      dsimp [eV]; rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
    exact ⟨eW ≫ funcHom (X := W) (Y := V) f hfWV ≫ eV, by
      symm
      calc (eW ≫ funcHom (X := W) (Y := V) f hfWV ≫ eV) ≫ S.arrow
          = eW ≫ funcHom (X := W) (Y := V) f hfWV ≫ (eV ≫ S.arrow) := by
              simp only [Category.assoc]
        _ = eW ≫ funcHom (X := W) (Y := V) f hfWV ≫ iV := by rw [hv]
        _ = eW ≫ (iW ≫ funcHom f hf) := by rw [hsq]
        _ = (eW ≫ iW) ≫ funcHom f hf := by simp only [eW, Category.assoc]
        _ = R.arrow ≫ funcHom f hf := by rw [hw]⟩

/-- Coordinatewise equivalence relation on `n`-tuples `Fin n → X.carrier` in `P`. -/
def tupleRel (X : TriposSet P) (n : ℕ) :
    P.fiber ((Fin n → X.carrier) × (Fin n → X.carrier)) :=
  Finset.univ.inf fun i : Fin n ↦
    P.subst (fun p : (Fin n → X.carrier) × (Fin n → X.carrier) ↦ (p.1 i, p.2 i)) X.rel

theorem tupleRel_def (X : TriposSet P) (n : ℕ) :
    tupleRel X n = Finset.univ.inf fun i : Fin n ↦
      P.subst (fun p : (Fin n → X.carrier) × (Fin n → X.carrier) ↦ (p.1 i, p.2 i)) X.rel := by
  rfl

/-- Finite context tuple object `X^n` in `TriposSet P` with carrier `Fin n → X.carrier` and
coordinatewise equivalence relation. -/
@[expose, reducible]
def tupleObj (X : TriposSet P) (n : ℕ) : TriposSet P where
  carrier := Fin n → X.carrier
  rel := tupleRel X n
  symm := by
    let sw : (Fin n → X.carrier) × (Fin n → X.carrier) →
        (Fin n → X.carrier) × (Fin n → X.carrier) := _root_.Prod.swap
    rw [tupleRel_def, Finset.apply_inf_eq_inf_comp (P.subst sw) (P.subst_inf sw) (P.subst_top sw)]
    refine Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans ?_
    dsimp only [Function.comp_def]; rw [← P.subst_comp]; exact X.subst_swap_rel _ _
  trans := by
    let T := (Fin n → X.carrier) × (Fin n → X.carrier) × (Fin n → X.carrier)
    let π₁ : T → (Fin n → X.carrier) × (Fin n → X.carrier) := fun t ↦ (t.1, t.2.1)
    let π₂ : T → (Fin n → X.carrier) × (Fin n → X.carrier) := fun t ↦ (t.2.1, t.2.2)
    let π₃ : T → (Fin n → X.carrier) × (Fin n → X.carrier) := fun t ↦ (t.1, t.2.2)
    rw [tupleRel_def, Finset.apply_inf_eq_inf_comp (P.subst π₃) (P.subst_inf π₃) (P.subst_top π₃)]
    refine Finset.le_inf fun i _ ↦ ?_
    dsimp only [Function.comp_def]; rw [← P.subst_comp]
    exact (le_inf (inf_le_left.trans ((P.subst π₁).monotone (Finset.inf_le (Finset.mem_univ i))))
      (inf_le_right.trans ((P.subst π₂).monotone (Finset.inf_le (Finset.mem_univ i))))).trans
      (by rw [← P.subst_comp, ← P.subst_comp]
          exact X.subst_trans_rel (fun t : T ↦ t.1 i) (fun t ↦ t.2.1 i) (fun t ↦ t.2.2 i))

theorem tupleObj_carrier (X : TriposSet P) (n : ℕ) :
    (tupleObj X n).carrier = (Fin n → X.carrier) := by rfl

theorem tupleObj_rel (X : TriposSet P) (n : ℕ) :
    (tupleObj X n).rel = Finset.univ.inf fun i : Fin n ↦
      P.subst (fun p : (Fin n → X.carrier) × (Fin n → X.carrier) ↦ (p.1 i, p.2 i)) X.rel := by
  rfl

theorem tupleObj_eqDiag (X : TriposSet P) (n : ℕ) :
    (tupleObj X n).eqDiag = Finset.univ.inf fun i : Fin n ↦ P.subst (fun α ↦ α i) X.eqDiag := by
  let δ : (Fin n → X.carrier) → (Fin n → X.carrier) × (Fin n → X.carrier) := fun α ↦ (α, α)
  rw [TriposSet.eqDiag_def, tupleObj_rel,
    Finset.apply_inf_eq_inf_comp (P.subst δ) (P.subst_inf δ) (P.subst_top δ)]
  congr 1; funext i; rw [Function.comp_apply, ← P.subst_comp, TriposSet.eqDiag_def, ← P.subst_comp]

private lemma tupleObj_rel_le_coord (X : TriposSet P) (n : ℕ) (i : Fin n) :
    (tupleObj X n).rel ≤
      P.subst (fun p : (Fin n → X.carrier) × (Fin n → X.carrier) ↦ (p.1 i, p.2 i)) X.rel := by
  rw [tupleObj_rel]; exact Finset.inf_le (Finset.mem_univ i)

private lemma tupleObj_rel_init (X : TriposSet P) (n : ℕ) :
    (tupleObj X (n + 1)).rel ≤
      P.subst (fun p : (Fin (n + 1) → X.carrier) × (Fin (n + 1) → X.carrier) ↦
        (Fin.init p.1, Fin.init p.2)) (tupleObj X n).rel := by
  let f : (Fin (n + 1) → X.carrier) × (Fin (n + 1) → X.carrier) →
      (Fin n → X.carrier) × (Fin n → X.carrier) := fun p ↦ (Fin.init p.1, Fin.init p.2)
  conv_rhs => rw [tupleObj_rel, Finset.apply_inf_eq_inf_comp (P.subst f) (P.subst_inf f)
    (P.subst_top f)]
  refine Finset.le_inf fun i _ ↦ ?_; rw [Function.comp_apply, ← P.subst_comp]
  exact (tupleObj_rel_le_coord X (n + 1) i.castSucc)

/-- Canonical isomorphism `powObj X n ≅ tupleObj X n` in `TriposSet P`. -/
noncomputable def powObjIsoTuple (X : TriposSet P) : (n : ℕ) → powObj X n ≅ tupleObj X n
  | 0 =>
      let f0 : (TriposSet.terminalObj P).carrier → (tupleObj X 0).carrier := fun _ ↦ Fin.elim0
      let hf0 : (TriposSet.terminalObj P).rel ≤
          P.subst (fun p : (TriposSet.terminalObj P).carrier × (TriposSet.terminalObj P).carrier ↦
            (f0 p.1, f0 p.2)) (tupleObj X 0).rel := by
        conv_rhs =>
          rw [tupleObj_rel, Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _)
            (P.subst_top _)]
        exact Finset.le_inf fun i _ ↦ i.elim0
      let g0 : (tupleObj X 0).carrier → (TriposSet.terminalObj P).carrier := fun _ ↦ PUnit.unit
      let hg0 : (tupleObj X 0).rel ≤
          P.subst (fun p : (tupleObj X 0).carrier × (tupleObj X 0).carrier ↦
            (g0 p.1, g0 p.2)) (TriposSet.terminalObj P).rel := by
        rw [TriposSet.terminalObj_rel, P.subst_top]; exact le_top
      let e0 : powObj X 0 ≅ TriposSet.terminalObj P :=
        terminalIsTerminal.uniqueUpToIso (TriposSet.isTerminalTerminalObj P)
      { hom := e0.hom ≫ funcHom f0 hf0
        inv := funcHom g0 hg0 ≫ e0.inv
        hom_inv_id := terminalIsTerminal.hom_ext _ _
        inv_hom_id := by
          have heq : f0 ∘ g0 = (_root_.id : (Fin 0 → X.carrier) → _) :=
            funext fun α ↦ Subsingleton.elim _ _
          have hfg0 : (tupleObj X 0).rel ≤ P.subst (fun p : (tupleObj X 0).carrier ×
                (tupleObj X 0).carrier ↦ (f0 (g0 p.1), f0 (g0 p.2))) (tupleObj X 0).rel := by
            have hp : (fun p : (Fin 0 → X.carrier) × (Fin 0 → X.carrier) ↦
                (f0 (g0 p.1), f0 (g0 p.2))) = _root_.id :=
              funext fun p ↦ Prod.ext (congrFun heq p.1) (congrFun heq p.2)
            rw [hp, P.subst_id]
          rw [Category.assoc, ← Category.assoc e0.inv, e0.inv_hom_id, Category.id_comp,
            funcHom_comp _ _ _ _ hfg0]
          exact (funcHom_congr heq _ (P.subst_id (tupleObj X 0).rel).ge).trans funcHom_id }
  | n + 1 =>
      Limits.prod.mapIso (powObjIsoTuple X n) (Iso.refl X) ≪≫
        prodObjIso (tupleObj X n) X ≪≫
        { hom := funcHom (X := TriposSet.prodObj (tupleObj X n) X) (Y := tupleObj X (n + 1))
            (fun p ↦ Fin.snoc (α := fun _ ↦ X.carrier) p.1 p.2) (by
            rw [TriposSet.prodObj_rel]
            let h : ((Fin n → X.carrier) × X.carrier) × ((Fin n → X.carrier) × X.carrier) →
                (Fin (n + 1) → X.carrier) × (Fin (n + 1) → X.carrier) :=
              fun p ↦ (Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2,
                Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2)
            conv_rhs =>
              rw [tupleObj_rel, Finset.apply_inf_eq_inf_comp (P.subst h) (P.subst_inf h)
                (P.subst_top h)]
            refine Finset.le_inf fun i _ ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
            · rw [Function.comp_apply, ← P.subst_comp]
              dsimp only [h, Function.comp_def]
              have heq : (fun p : ((Fin n → X.carrier) × X.carrier) ×
                    ((Fin n → X.carrier) × X.carrier) ↦
                    (Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2 (Fin.last n),
                     Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2 (Fin.last n))) =
                  fun p : ((Fin n → X.carrier) × X.carrier) ×
                    ((Fin n → X.carrier) × X.carrier) ↦ (p.1.2, p.2.2) :=
                funext fun p ↦ Prod.ext
                  (Fin.snoc_last (α := fun _ ↦ X.carrier) p.1.2 p.1.1)
                  (Fin.snoc_last (α := fun _ ↦ X.carrier) p.2.2 p.2.1)
              rw [heq]; exact inf_le_right
            · rw [Function.comp_apply, ← P.subst_comp]
              dsimp only [h, Function.comp_def]
              have heq : (fun p : ((Fin n → X.carrier) × X.carrier) ×
                    ((Fin n → X.carrier) × X.carrier) ↦
                    (Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2 j.castSucc,
                     Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2 j.castSucc)) =
                  (fun p : (Fin n → X.carrier) × (Fin n → X.carrier) ↦ (p.1 j, p.2 j)) ∘
                    fun p : ((Fin n → X.carrier) × X.carrier) ×
                      ((Fin n → X.carrier) × X.carrier) ↦ (p.1.1, p.2.1) :=
                funext fun p ↦ Prod.ext
                  (Fin.snoc_castSucc (α := fun _ ↦ X.carrier) p.1.2 p.1.1 j)
                  (Fin.snoc_castSucc (α := fun _ ↦ X.carrier) p.2.2 p.2.1 j)
              rw [heq, P.subst_comp]
              exact inf_le_left.trans ((P.subst _).monotone (tupleObj_rel_le_coord X n j)))
          inv := funcHom (X := tupleObj X (n + 1)) (Y := TriposSet.prodObj (tupleObj X n) X)
            (fun α ↦ (Fin.init α, α (Fin.last n))) (by
            rw [TriposSet.prodObj_rel, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
            exact le_inf (tupleObj_rel_init X n) (tupleObj_rel_le_coord X (n + 1) (Fin.last n)))
          hom_inv_id := by
            have heq : (fun p : (Fin n → X.carrier) × X.carrier ↦
                (Fin.init (Fin.snoc (α := fun _ ↦ X.carrier) p.1 p.2),
                 Fin.snoc (α := fun _ ↦ X.carrier) p.1 p.2 (Fin.last n))) =
                (_root_.id : (Fin n → X.carrier) × X.carrier → _) :=
              funext fun p ↦ Prod.ext
                (@Fin.init_snoc n (fun _ ↦ X.carrier) p.2 p.1)
                (Fin.snoc_last (α := fun _ ↦ X.carrier) p.2 p.1)
            have hfg : (TriposSet.prodObj (tupleObj X n) X).rel ≤
                P.subst (fun p : ((Fin n → X.carrier) × X.carrier) ×
                    ((Fin n → X.carrier) × X.carrier) ↦
                  ((Fin.init (Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2),
                    Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2 (Fin.last n)),
                   (Fin.init (Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2),
                    Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2 (Fin.last n))))
                  (TriposSet.prodObj (tupleObj X n) X).rel := by
              have hp : (fun p : ((Fin n → X.carrier) × X.carrier) ×
                    ((Fin n → X.carrier) × X.carrier) ↦
                  ((Fin.init (Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2),
                    Fin.snoc (α := fun _ ↦ X.carrier) p.1.1 p.1.2 (Fin.last n)),
                   (Fin.init (Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2),
                    Fin.snoc (α := fun _ ↦ X.carrier) p.2.1 p.2.2 (Fin.last n)))) =
                  _root_.id :=
                funext fun p ↦ Prod.ext (congrFun heq p.1) (congrFun heq p.2)
              rw [hp, P.subst_id]
            rw [funcHom_comp _ _ _ _ hfg]
            exact (funcHom_congr heq _
              (P.subst_id (TriposSet.prodObj (tupleObj X n) X).rel).ge).trans funcHom_id
          inv_hom_id := by
            have heq : (fun α : Fin (n + 1) → X.carrier ↦
                Fin.snoc (α := fun _ ↦ X.carrier) (Fin.init α) (α (Fin.last n))) = _root_.id :=
              funext fun α ↦ Fin.snoc_init_self α
            have hfg : (tupleObj X (n + 1)).rel ≤ P.subst (fun p :
                (Fin (n + 1) → X.carrier) × (Fin (n + 1) → X.carrier) ↦
                (Fin.snoc (α := fun _ ↦ X.carrier) (Fin.init p.1) (p.1 (Fin.last n)),
                 Fin.snoc (α := fun _ ↦ X.carrier) (Fin.init p.2) (p.2 (Fin.last n))))
                (tupleObj X (n + 1)).rel := by
              have hp : (fun p : (Fin (n + 1) → X.carrier) × (Fin (n + 1) → X.carrier) ↦
                  (Fin.snoc (α := fun _ ↦ X.carrier) (Fin.init p.1) (p.1 (Fin.last n)),
                   Fin.snoc (α := fun _ ↦ X.carrier) (Fin.init p.2) (p.2 (Fin.last n)))) =
                  _root_.id :=
                funext fun p ↦ Prod.ext (congrFun heq p.1) (congrFun heq p.2)
              rw [hp, P.subst_id]
            rw [funcHom_comp _ _ _ _ hfg]
            exact (funcHom_congr heq _
              (P.subst_id (tupleObj X (n + 1)).rel).ge).trans funcHom_id }

private lemma powObjIsoTuple_succ_inv_rel (X : TriposSet P) (n : ℕ) :
    (tupleObj X (n + 1)).rel ≤
      P.subst (fun p : (Fin (n + 1) → X.carrier) × (Fin (n + 1) → X.carrier) ↦
        ((Fin.init p.1, p.1 (Fin.last n)), (Fin.init p.2, p.2 (Fin.last n))))
        (TriposSet.prodObj (tupleObj X n) X).rel := by
  rw [TriposSet.prodObj_rel, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
  exact le_inf (tupleObj_rel_init X n) (tupleObj_rel_le_coord X (n + 1) (Fin.last n))

private lemma powObjIsoTuple_succ_inv (X : TriposSet P) (n : ℕ) :
    (powObjIsoTuple X (n + 1)).inv =
      funcHom (X := tupleObj X (n + 1)) (Y := TriposSet.prodObj (tupleObj X n) X)
        (fun α ↦ (Fin.init α, α (Fin.last n))) (powObjIsoTuple_succ_inv_rel X n) ≫
        (prodObjIso (tupleObj X n) X).inv ≫
        (Limits.prod.map (powObjIsoTuple X n).inv (𝟙 X) :
          Limits.prod (tupleObj X n) X ⟶ powObj X (n + 1)) := by
  change (Limits.prod.mapIso (powObjIsoTuple X n) (Iso.refl X) ≪≫
    prodObjIso (tupleObj X n) X ≪≫ _).inv = _
  simp only [Iso.trans_inv, Limits.prod.mapIso_inv, Iso.refl_inv, Category.assoc]

private lemma dropLastProj_powObjIsoTuple (X : TriposSet P) (n : ℕ) :
    (powObjIsoTuple X (n + 1)).inv ≫ dropLastProj X n =
      funcHom (X := tupleObj X (n + 1)) (Y := tupleObj X n) Fin.init (tupleObj_rel_init X n) ≫
        (powObjIsoTuple X n).inv := by
  have hfst_map : (Limits.prod.map (powObjIsoTuple X n).inv (𝟙 X) :
      Limits.prod (tupleObj X n) X ⟶ powObj X (n + 1)) ≫ dropLastProj X n =
      Limits.prod.fst ≫ (powObjIsoTuple X n).inv := by
    rw [dropLastProj_def]; exact Limits.prod.map_fst _ _
  rw [powObjIsoTuple_succ_inv]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ hfst_map))).trans ?_
  rw [← Category.assoc _ Limits.prod.fst, prodObjIso_inv_fst, ← Category.assoc,
    funcHom_comp_prodFst _ _ (tupleObj_rel_init X n)]

private lemma varProj_powObjIsoTuple (X : TriposSet P) :
    ∀ {n : ℕ} (i : Fin n),
      (powObjIsoTuple X n).inv ≫ varProj X i =
        funcHom (X := tupleObj X n) (Y := X) (fun α ↦ α i) (tupleObj_rel_le_coord X n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases (by
      have hsnd_var : (Limits.prod.map (powObjIsoTuple X n).inv (𝟙 X) :
          Limits.prod (tupleObj X n) X ⟶ powObj X (n + 1)) ≫ varProj X (Fin.last n) =
          Limits.prod.snd := by
        rw [varProj_last]; exact (Limits.prod.map_snd _ _).trans (Category.comp_id _)
      rw [powObjIsoTuple_succ_inv]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ hsnd_var))).trans ?_
      rw [prodObjIso_inv_snd]
      exact funcHom_comp_prodSnd (Z := tupleObj X (n + 1)) (X := tupleObj X n) (Y := X)
        (fun α ↦ (Fin.init α, α (Fin.last n))) _
        (tupleObj_rel_le_coord X (n + 1) (Fin.last n)))
      (fun j ↦ by
        have hfst : (Limits.prod.fst : powObj X (n + 1) ⟶ powObj X n) ≫ varProj X j =
            dropLastProj X n ≫ varProj X j := by rw [dropLastProj_def]; rfl
        rw [varProj_castSucc, hfst, ← Category.assoc, dropLastProj_powObjIsoTuple, Category.assoc,
          varProj_powObjIsoTuple X j,
          funcHom_comp _ _ _ _ (tupleObj_rel_le_coord X (n + 1) j.castSucc)]
        rfl) i

private lemma varPair_powObjIsoTuple (X : TriposSet P) {n : ℕ} (i j : Fin n)
    (h12 : (tupleObj X n).rel ≤ P.subst (fun p ↦ ((p.1 i, p.1 j), (p.2 i, p.2 j)))
      (TriposSet.prodObj X X).rel) :
    (powObjIsoTuple X n).inv ≫ Limits.prod.lift (varProj X i) (varProj X j) =
      funcHom (X := tupleObj X n) (Y := TriposSet.prodObj X X) (fun α ↦ (α i, α j)) h12 ≫
        (prodObjIso X X).inv := by
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, varProj_powObjIsoTuple, Category.assoc,
      prodObjIso_inv_fst, funcHom_comp_prodFst _ _ (tupleObj_rel_le_coord X n i)]
  · rw [Category.assoc, Limits.prod.lift_snd, varProj_powObjIsoTuple, Category.assoc,
      prodObjIso_inv_snd, funcHom_comp_prodSnd _ _ (tupleObj_rel_le_coord X n j)]

/-- Translation of internal equality
`(Subobject.pullback (prod.lift (varProj X i) (varProj X j))).obj (diagSubobject X)`
across `powObjIsoTuple X n` into `(tupleObj X n).eqDiag ⊓ P.subst (fun α ↦ (α i, α j)) X.rel`. -/
theorem subobjectToStrictPred_pullback_powObjIsoTuple_diag (X : TriposSet P) {n : ℕ}
    (i j : Fin n) :
    subobjectToStrictPred ((Subobject.pullback (powObjIsoTuple X n).inv).obj
        ((Subobject.pullback (Limits.prod.lift (varProj X i) (varProj X j))).obj
          (diagSubobject X))) =
      (tupleObj X n).eqDiag ⊓ P.subst (fun α : Fin n → X.carrier ↦ (α i, α j)) X.rel := by
  have h12 : (tupleObj X n).rel ≤ P.subst (fun p ↦ ((p.1 i, p.1 j), (p.2 i, p.2 j)))
      (TriposSet.prodObj X X).rel := by
    rw [TriposSet.prodObj_rel, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
    exact le_inf (tupleObj_rel_le_coord X n i) (tupleObj_rel_le_coord X n j)
  rw [← Subobject.pullback_comp, varPair_powObjIsoTuple X i j h12, Subobject.pullback_comp,
    subobjectToStrictPred_pullback_funcHom]
  have hdiag : subobjectToStrictPred ((Subobject.pullback (prodObjIso X X).inv).obj
      (diagSubobject X)) = X.rel := by
    have hδ : X.rel ≤ P.subst (fun p : X.carrier × X.carrier ↦ ((p.1, p.1), (p.2, p.2)))
        (TriposSet.prodObj X X).rel := by
      have heq1 : ((fun p : (X.carrier × X.carrier) × (X.carrier × X.carrier) ↦ (p.1.1, p.2.1)) ∘
          fun p : X.carrier × X.carrier ↦ ((p.1, p.1), (p.2, p.2))) = _root_.id :=
        funext fun _ ↦ rfl
      have heq2 : ((fun p : (X.carrier × X.carrier) × (X.carrier × X.carrier) ↦ (p.1.2, p.2.2)) ∘
          fun p : X.carrier × X.carrier ↦ ((p.1, p.1), (p.2, p.2))) = _root_.id :=
        funext fun _ ↦ rfl
      rw [TriposSet.prodObj_rel, P.subst_inf, ← P.subst_comp, ← P.subst_comp,
        heq1, heq2, P.subst_id]
      exact le_inf le_rfl le_rfl
    let mδ : X ⟶ TriposSet.prodObj X X :=
      _root_.Quotient.mk (TriposSet.functionalRelSetoid X (TriposSet.prodObj X X))
        (funcRel (fun x : X.carrier ↦ (x, x)) hδ)
    have hfst : mδ ≫ (prodObjIso X X).inv ≫ Limits.prod.fst = 𝟙 X := by
      change funcHom (X := X) (Y := TriposSet.prodObj X X) (fun x : X.carrier ↦ (x, x)) hδ ≫
        (prodObjIso X X).inv ≫ Limits.prod.fst = 𝟙 X
      rw [prodObjIso_inv_fst, funcHom_comp_prodFst _ _ (P.subst_id X.rel).ge]; exact funcHom_id
    have hsnd : mδ ≫ (prodObjIso X X).inv ≫ Limits.prod.snd = 𝟙 X := by
      change funcHom (X := X) (Y := TriposSet.prodObj X X) (fun x : X.carrier ↦ (x, x)) hδ ≫
        (prodObjIso X X).inv ≫ Limits.prod.snd = 𝟙 X
      rw [prodObjIso_inv_snd, funcHom_comp_prodSnd _ _ (P.subst_id X.rel).ge]; exact funcHom_id
    have hinv_eq : mδ ≫ (prodObjIso X X).inv = Limits.prod.lift (𝟙 X) (𝟙 X) := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, hfst, Limits.prod.lift_fst]
      · rw [Category.assoc, hsnd, Limits.prod.lift_snd]
    have hm : Mono mδ := mono_of_mono_fac hfst
    have : Mono (Limits.prod.lift (𝟙 X) (𝟙 X)) := mono_of_mono_fac (Limits.prod.lift_fst _ _)
    have hpb : (Subobject.pullback (prodObjIso X X).inv).obj (diagSubobject X) =
        @Subobject.mk (TriposSet P) _ (TriposSet.prodObj X X) X mδ hm := by
      rw [diagSubobject_def]
      refine le_antisymm ?_ (Subobject.le_pullback_of_comm _
        ((Subobject.underlyingIso mδ).hom ≫
          (Subobject.underlyingIso (Limits.prod.lift (𝟙 X) (𝟙 X))).inv) (by
        rw [Category.assoc, Subobject.underlyingIso_arrow, ← hinv_eq,
          Subobject.underlyingIso_hom_comp_eq_mk_assoc]))
      obtain ⟨u, hu⟩ := (le_pullback_iff_exists_comm'' (prodObjIso X X).inv _
        (Subobject.mk (Limits.prod.lift (𝟙 X) (𝟙 X)))).mp le_rfl
      refine Subobject.le_mk_of_comm
        (u ≫ (Subobject.underlyingIso (Limits.prod.lift (𝟙 X) (𝟙 X))).hom) ?_
      apply (cancel_mono (prodObjIso X X).inv).mp
      rw [Category.assoc, Category.assoc, hinv_eq, Subobject.underlyingIso_hom_comp_eq_mk, ← hu]
    rw [hpb, subobjectToStrictPred_mk, funcRel_rel, TriposSet.prodObj_rel, P.subst_inf,
      ← P.subst_comp, ← P.subst_comp]
    refine le_antisymm ?_ ?_
    · rw [P.ex_le_iff]
      exact (le_inf ((inf_le_right.trans inf_le_left).trans (X.subst_swap_rel _ _))
        (inf_le_right.trans inf_le_right)).trans (X.subst_trans_rel _ _ _)
    · rw [← P.subst_id (P.ex (_root_.Prod.snd : X.carrier × (X.carrier × X.carrier) → _) _)]
      refine P.le_subst_ex_of_witness _root_.id _root_.Prod.snd
        (fun q : X.carrier × X.carrier ↦ (q.1, q)) rfl ?_
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have h11 : X.rel ≤ P.subst (fun q : X.carrier × X.carrier ↦ (q.1, q.1)) X.rel := by
        have h0 := X.subst_rel_le_eqDiag_left _root_.Prod.fst _root_.Prod.snd
        rw [TriposSet.eqDiag_def, ← P.subst_comp] at h0
        simpa only [show (fun γ : X.carrier × X.carrier ↦ (γ.1, γ.2)) = _root_.id from rfl,
          P.subst_id] using h0
      have hid : P.subst (fun q : X.carrier × X.carrier ↦ (q.1, q.2)) X.rel = X.rel := by
        rw [show (fun q : X.carrier × X.carrier ↦ (q.1, q.2)) = _root_.id from rfl, P.subst_id]
      rw [hid]
      exact le_inf h11 (le_inf h11 le_rfl)
  rw [hdiag]

/-- Translation of internal membership
`(Subobject.pullback (prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j))).obj (memSubobject ℳ)`
across `powObjIsoTuple ℳ.obj n`. -/
theorem subobjectToStrictPred_pullback_powObjIsoTuple_mem
    (ℳ : InternalSetModel (TriposSet P)) {n : ℕ} (i j : Fin n) :
    subobjectToStrictPred ((Subobject.pullback (powObjIsoTuple ℳ.obj n).inv).obj
        ((Subobject.pullback (Limits.prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j))).obj
          (memSubobject ℳ))) =
      (tupleObj ℳ.obj n).eqDiag ⊓
        P.subst (fun α : Fin n → ℳ.obj.carrier ↦ (α i, α j))
          (subobjectToStrictPred ((Subobject.pullback (prodObjIso ℳ.obj ℳ.obj).inv).obj
            (memSubobject ℳ))) := by
  have h12 : (tupleObj ℳ.obj n).rel ≤ P.subst (fun p ↦ ((p.1 i, p.1 j), (p.2 i, p.2 j)))
      (TriposSet.prodObj ℳ.obj ℳ.obj).rel := by
    rw [TriposSet.prodObj_rel, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
    exact le_inf (tupleObj_rel_le_coord ℳ.obj n i) (tupleObj_rel_le_coord ℳ.obj n j)
  rw [← Subobject.pullback_comp, varPair_powObjIsoTuple ℳ.obj i j h12, Subobject.pullback_comp,
    subobjectToStrictPred_pullback_funcHom]

private lemma isStrictExtPred_ex_init (X : TriposSet P) (n : ℕ)
    {φ : P.fiber (Fin (n + 1) → X.carrier)} (hφ : IsStrictExtPred (tupleObj X (n + 1)) φ) :
    IsStrictExtPred (tupleObj X n) (P.ex Fin.init φ) := by
  have hφ_ext := (isStrictExtPred_def (tupleObj X (n + 1)) φ).mp hφ
  rw [isStrictExtPred_def]
  refine ⟨?_, fun {Γ} a₁ a₂ ↦ ?_⟩
  · rw [P.ex_le_iff]; refine hφ_ext.1.trans ?_
    rw [tupleObj_eqDiag, tupleObj_eqDiag,
      Finset.apply_inf_eq_inf_comp (P.subst Fin.init) (P.subst_inf Fin.init) (P.subst_top Fin.init)]
    exact Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i.castSucc)).trans (by
      dsimp only [Function.comp_def]; rw [← P.subst_comp]; exact le_rfl)
  · refine P.subst_ex_inf_le a₁ Fin.init φ _ _ ?_
    let Q := {q : Γ × (Fin (n + 1) → X.carrier) // a₁ q.1 = Fin.init q.2}
    let w : Q → Fin (n + 1) → X.carrier := fun q ↦ Fin.snoc (a₂ q.1.1) (q.1.2 (Fin.last n))
    conv_rhs => rw [← P.subst_comp]
    refine P.le_subst_ex_of_witness (fun q : Q ↦ a₂ q.1.1) Fin.init w
      (funext fun q ↦ by
        dsimp only [w]
        exact @Fin.init_snoc n (fun _ ↦ X.carrier) (q.1.2 (Fin.last n)) (a₂ q.1.1))
      ?_
    refine le_trans ?_ (hφ_ext.2 (fun q : Q ↦ q.1.2) w)
    refine le_inf inf_le_left ?_
    conv_rhs =>
      rw [tupleObj_rel, Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _) (P.subst_top _)]
    refine Finset.le_inf fun i _ ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · conv_rhs => rw [Function.comp_apply, ← P.subst_comp]; dsimp only [Function.comp_def]
      have hwlast : (fun q : Q ↦ (q.1.2 (Fin.last n), w q (Fin.last n))) =
          fun q : Q ↦ (q.1.2 (Fin.last n), q.1.2 (Fin.last n)) :=
        funext fun q ↦ Prod.ext rfl (Fin.snoc_last (α := fun _ ↦ X.carrier) _ _)
      rw [hwlast]
      refine (inf_le_left.trans ((P.subst (fun q : Q ↦ q.1.2)).monotone hφ_ext.1)).trans ?_
      rw [tupleObj_eqDiag,
        Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _) (P.subst_top _)]
      refine (Finset.inf_le (Finset.mem_univ (Fin.last n))).trans ?_
      rw [Function.comp_apply, ← P.subst_comp, TriposSet.eqDiag_def, ← P.subst_comp]
    · conv_rhs => rw [Function.comp_apply, ← P.subst_comp]; dsimp only [Function.comp_def]
      have heq : (fun q : Q ↦ (q.1.2 j.castSucc, w q j.castSucc)) =
          fun q : Q ↦ (a₁ q.1.1 j, a₂ q.1.1 j) := funext fun q ↦ by
        dsimp [w]; rw [Fin.snoc_castSucc]; congr 1; exact (congrFun q.2 j).symm
      rw [heq]
      refine inf_le_right.trans ?_
      rw [← P.subst_comp, tupleObj_rel,
        Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _) (P.subst_top _)]
      refine (Finset.inf_le (Finset.mem_univ j)).trans ?_
      rw [Function.comp_apply, ← P.subst_comp]

private lemma pullback_iso_obj_le_iff {X₁ X₂ Y₁ Y₂ : TriposSet P}
    {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂} {e₁ : X₁ ≅ Y₁} {e₂ : X₂ ≅ Y₂}
    (hcomm : e₁.inv ≫ f = g ≫ e₂.inv) {S : Subobject X₁} {R : Subobject Y₂} :
    (Subobject.pullback e₁.inv).obj S ≤ (Subobject.pullback g).obj R ↔
      S ≤ (Subobject.pullback f).obj ((Subobject.pullback e₂.hom).obj R) := by
  have hcomp : f ≫ e₂.hom = e₁.hom ≫ g := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [← Subobject.pullback_comp, hcomp, Subobject.pullback_comp]
  constructor <;> intro h
  · have h' := (Subobject.pullback e₁.hom).monotone h
    rwa [← Subobject.pullback_comp, Iso.hom_inv_id, Subobject.pullback_id] at h'
  · have h' := (Subobject.pullback e₁.inv).monotone h
    rwa [← Subobject.pullback_comp, Iso.inv_hom_id, Subobject.pullback_id] at h'

private lemma pullback_iso_le_iff {A B : TriposSet P} (e : A ≅ B)
    (U : Subobject A) (R : Subobject B) :
    (Subobject.pullback e.inv).obj U ≤ R ↔ U ≤ (Subobject.pullback e.hom).obj R := by
  constructor <;> intro h
  · have h' := (Subobject.pullback e.hom).monotone h
    rwa [← Subobject.pullback_comp, Iso.hom_inv_id, Subobject.pullback_id] at h'
  · have h' := (Subobject.pullback e.inv).monotone h
    rwa [← Subobject.pullback_comp, Iso.inv_hom_id, Subobject.pullback_id] at h'

private lemma le_pullback_iso_iff {A B : TriposSet P} (e : A ≅ B)
    (R : Subobject B) (U : Subobject A) :
    R ≤ (Subobject.pullback e.inv).obj U ↔ (Subobject.pullback e.hom).obj R ≤ U := by
  constructor <;> intro h
  · have h' := (Subobject.pullback e.hom).monotone h
    rwa [← Subobject.pullback_comp, Iso.hom_inv_id, Subobject.pullback_id] at h'
  · have h' := (Subobject.pullback e.inv).monotone h
    rwa [← Subobject.pullback_comp, Iso.inv_hom_id, Subobject.pullback_id] at h'

private lemma subobjectToStrictPred_eq_of_strict_ge {X : TriposSet P} (S : Subobject X)
    {ψ : P.fiber X.carrier} (hψ : IsStrictExtPred X ψ)
    (hiff : ∀ R : Subobject X, S ≤ R ↔ ψ ≤ subobjectToStrictPred R) :
    subobjectToStrictPred S = ψ := by
  have heq : S = strictPredToSubobject ψ hψ := eq_of_forall_ge_iff fun R ↦ by
    rw [hiff R, ← subobjectToStrictPred_le_iff, subobjectToStrictPred_strictPredToSubobject]
  rw [heq, subobjectToStrictPred_strictPredToSubobject]

/-- Translation of existential quantification `(Subobject.exists (dropLastProj X n)).obj S` across
`powObjIsoTuple X n`. -/
theorem subobjectToStrictPred_pullback_powObjIsoTuple_exists (X : TriposSet P) (n : ℕ)
    (S : Subobject (powObj X (n + 1))) :
    subobjectToStrictPred ((Subobject.pullback (powObjIsoTuple X n).inv).obj
        ((Subobject.exists (dropLastProj X n)).obj S)) =
      P.ex (Fin.init : (Fin (n + 1) → X.carrier) → Fin n → X.carrier)
        (subobjectToStrictPred ((Subobject.pullback (powObjIsoTuple X (n + 1)).inv).obj S)) := by
  let T := (Subobject.pullback (powObjIsoTuple X (n + 1)).inv).obj S
  let finit : tupleObj X (n + 1) ⟶ tupleObj X n :=
    funcHom (X := tupleObj X (n + 1)) (Y := tupleObj X n) Fin.init (tupleObj_rel_init X n)
  have hT_ex : (Subobject.pullback (powObjIsoTuple X n).inv).obj
      ((Subobject.exists (dropLastProj X n)).obj S) = (Subobject.exists finit).obj T := by
    refine eq_of_forall_ge_iff fun R ↦ ?_
    rw [(Subobject.existsPullbackAdj finit).gc.le_iff_le,
      pullback_iso_le_iff (powObjIsoTuple X n) ((Subobject.exists (dropLastProj X n)).obj S) R,
      (Subobject.existsPullbackAdj (dropLastProj X n)).gc.le_iff_le,
      ← pullback_iso_obj_le_iff (dropLastProj_powObjIsoTuple X n)]
  rw [hT_ex]
  refine subobjectToStrictPred_eq_of_strict_ge _
    (isStrictExtPred_ex_init X n (isStrictExtPred_subobjectToStrictPred T)) fun R ↦ ?_
  rw [(Subobject.existsPullbackAdj finit).gc.le_iff_le, ← subobjectToStrictPred_le_iff,
    subobjectToStrictPred_pullback_funcHom, le_inf_iff, P.ex_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨((isStrictExtPred_def _ _).mp (isStrictExtPred_subobjectToStrictPred T)).1, h⟩⟩

private lemma isStrictExtPred_fa_init (X : TriposSet P) (n : ℕ)
    {φ : P.fiber (Fin (n + 1) → X.carrier)} (hφ : IsStrictExtPred (tupleObj X (n + 1)) φ) :
    IsStrictExtPred (tupleObj X n)
      ((tupleObj X n).eqDiag ⊓
        P.fa (Fin.init : (Fin (n + 1) → X.carrier) → Fin n → X.carrier)
          ((tupleObj X (n + 1)).eqDiag ⇨ φ)) := by
  have hφ_ext := (isStrictExtPred_def (tupleObj X (n + 1)) φ).mp hφ
  rw [isStrictExtPred_def]
  refine ⟨inf_le_left, fun {Γ} a₁ a₂ ↦ ?_⟩
  rw [P.subst_inf, P.subst_inf]
  refine le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
      (((isStrictExtPred_def _ _).mp (isStrictExtPred_eqDiag (tupleObj X n))).2 a₁ a₂)) ?_
  let K := {p : Γ × (Fin (n + 1) → X.carrier) // a₂ p.1 = Fin.init p.2}
  have h1 := P.subst_fa_of_types (fun p : K ↦ p.1.2) (fun p : K ↦ p.1.1) Fin.init a₂
    (fun p ↦ p.2.symm) (fun h1 h2 ↦ Subtype.ext (Prod.ext h2 h1))
    (fun α γ h ↦ ⟨⟨(γ, α), h.symm⟩, rfl, rfl⟩) ((tupleObj X (n + 1)).eqDiag ⇨ φ)
  rw [h1, P.le_fa_iff, P.subst_himp, le_himp_iff]
  let w : K → Fin (n + 1) → X.carrier := fun p ↦ Fin.snoc (a₁ p.1.1) (p.1.2 (Fin.last n))
  have hc : P.subst (fun p : K ↦ a₁ p.1.1)
      (P.fa (Fin.init : (Fin (n + 1) → X.carrier) → Fin n → X.carrier)
        ((tupleObj X (n + 1)).eqDiag ⇨ φ)) ≤ P.subst w ((tupleObj X (n + 1)).eqDiag ⇨ φ) := by
    have hle := (P.le_fa_iff (Fin.init : (Fin (n + 1) → X.carrier) → Fin n → X.carrier)
      (P.fa Fin.init ((tupleObj X (n + 1)).eqDiag ⇨ φ)) ((tupleObj X (n + 1)).eqDiag ⇨ φ)).mp le_rfl
    have hcomp : Fin.init ∘ w = fun p : K ↦ a₁ p.1.1 :=
      funext fun p ↦ by
        dsimp only [w]
        exact @Fin.init_snoc n (fun _ ↦ X.carrier) (p.1.2 (Fin.last n)) (a₁ p.1.1)
    simpa only [← P.subst_comp, hcomp] using (P.subst w).monotone hle
  rw [P.subst_himp] at hc
  have hmain : ∀ i : Fin (n + 1),
      P.subst (fun p : K ↦ p.1.1) (P.subst (fun γ ↦ (a₁ γ, a₂ γ)) (tupleObj X n).rel) ⊓
        P.subst (fun p : K ↦ p.1.2) (tupleObj X (n + 1)).eqDiag ≤
        P.subst (fun p : K ↦ (w p i, p.1.2 i)) X.rel := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hwlast : (fun p : K ↦ (w p (Fin.last n), p.1.2 (Fin.last n))) =
          fun p : K ↦ (p.1.2 (Fin.last n), p.1.2 (Fin.last n)) :=
        funext fun p ↦ Prod.ext (Fin.snoc_last (α := fun _ ↦ X.carrier) _ _) rfl
      rw [hwlast]
      exact inf_le_right.trans (by
        rw [tupleObj_eqDiag,
          Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _) (P.subst_top _)]
        exact (Finset.inf_le (Finset.mem_univ (Fin.last n))).trans (by
          dsimp only [Function.comp_def]
          rw [← P.subst_comp, TriposSet.eqDiag_def, ← P.subst_comp]))
    · have heq : (fun p : K ↦ (w p j.castSucc, p.1.2 j.castSucc)) =
          fun p : K ↦ (a₁ p.1.1 j, a₂ p.1.1 j) := funext fun p ↦ by
        dsimp [w]; rw [Fin.snoc_castSucc]; congr 1; exact (congrFun p.2 j).symm
      rw [heq]
      exact inf_le_left.trans (by
        rw [← P.subst_comp, tupleObj_rel,
          Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _) (P.subst_top _)]
        exact (Finset.inf_le (Finset.mem_univ j)).trans (by
          rw [Function.comp_apply, ← P.subst_comp]))
  have hw_diag : P.subst (fun p : K ↦ p.1.1) (P.subst (fun γ ↦ (a₁ γ, a₂ γ))
        (tupleObj X n).rel) ⊓ P.subst (fun p : K ↦ p.1.2) (tupleObj X (n + 1)).eqDiag ≤
      P.subst w (tupleObj X (n + 1)).eqDiag := by
    conv_rhs => rw [tupleObj_eqDiag,
      Finset.apply_inf_eq_inf_comp (P.subst w) (P.subst_inf w) (P.subst_top w)]
    refine Finset.le_inf fun i _ ↦ ?_
    conv_rhs => rw [Function.comp_apply, ← P.subst_comp]; dsimp only [Function.comp_def]
    exact (hmain i).trans (X.subst_rel_le_eqDiag_left _ _)
  have hw_rel : P.subst (fun p : K ↦ p.1.1) (P.subst (fun γ ↦ (a₁ γ, a₂ γ)) (tupleObj X n).rel) ⊓
      P.subst (fun p : K ↦ p.1.2) (tupleObj X (n + 1)).eqDiag ≤
      P.subst (fun p : K ↦ (w p, p.1.2)) (tupleObj X (n + 1)).rel := by
    conv_rhs =>
      rw [tupleObj_rel, Finset.apply_inf_eq_inf_comp (P.subst _) (P.subst_inf _) (P.subst_top _)]
    refine Finset.le_inf fun i _ ↦ ?_
    conv_rhs => rw [Function.comp_apply, ← P.subst_comp]; dsimp only [Function.comp_def]
    exact hmain i
  have hc' : P.subst (fun p : K ↦ p.1.1)
      (P.subst a₁ (P.fa Fin.init ((tupleObj X (n + 1)).eqDiag ⇨ φ))) ≤
      P.subst w (tupleObj X (n + 1)).eqDiag ⇨ P.subst w φ := by
    rw [← P.subst_comp]; exact hc
  calc P.subst (fun p : K ↦ p.1.1) (P.subst a₁ (tupleObj X n).eqDiag ⊓
          P.subst a₁ (P.fa Fin.init ((tupleObj X (n + 1)).eqDiag ⇨ φ)) ⊓
          P.subst (fun γ ↦ (a₁ γ, a₂ γ)) (tupleObj X n).rel) ⊓
        P.subst (fun p : K ↦ p.1.2) (tupleObj X (n + 1)).eqDiag
      ≤ (P.subst w (tupleObj X (n + 1)).eqDiag ⇨ P.subst w φ) ⊓
          P.subst w (tupleObj X (n + 1)).eqDiag ⊓
          P.subst (fun p : K ↦ (w p, p.1.2)) (tupleObj X (n + 1)).rel := by
        rw [P.subst_inf, P.subst_inf]
        exact le_inf (le_inf ((inf_le_left.trans (inf_le_left.trans inf_le_right)).trans hc')
            ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans hw_diag))
          ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans hw_rel)
    _ ≤ P.subst w φ ⊓ P.subst (fun p : K ↦ (w p, p.1.2)) (tupleObj X (n + 1)).rel :=
        inf_le_inf_right _ himp_inf_le
    _ ≤ P.subst (fun p : K ↦ p.1.2) φ := hφ_ext.2 _ _

/-- Translation of universal quantification `(Subobject.forall (dropLastProj X n)).obj S` across
`powObjIsoTuple X n`. -/
theorem subobjectToStrictPred_pullback_powObjIsoTuple_forall (X : TriposSet P) (n : ℕ)
    (S : Subobject (powObj X (n + 1))) :
    subobjectToStrictPred ((Subobject.pullback (powObjIsoTuple X n).inv).obj
        ((Subobject.forall (dropLastProj X n)).obj S)) =
      (tupleObj X n).eqDiag ⊓
        P.fa (Fin.init : (Fin (n + 1) → X.carrier) → Fin n → X.carrier)
          ((tupleObj X (n + 1)).eqDiag ⇨
            subobjectToStrictPred ((Subobject.pullback (powObjIsoTuple X (n + 1)).inv).obj S)) := by
  let T := (Subobject.pullback (powObjIsoTuple X (n + 1)).inv).obj S
  let finit : tupleObj X (n + 1) ⟶ tupleObj X n :=
    funcHom (X := tupleObj X (n + 1)) (Y := tupleObj X n) Fin.init (tupleObj_rel_init X n)
  have hcomp : dropLastProj X n ≫ (powObjIsoTuple X n).hom =
      (powObjIsoTuple X (n + 1)).hom ≫ finit := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, dropLastProj_powObjIsoTuple, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hT_fa : (Subobject.pullback (powObjIsoTuple X n).inv).obj
      ((Subobject.forall (dropLastProj X n)).obj S) = (Subobject.forall finit).obj T := by
    refine eq_of_forall_le_iff fun R ↦ ?_
    rw [Subobject.le_forall_iff, le_pullback_iso_iff (powObjIsoTuple X n),
      Subobject.le_forall_iff, ← Subobject.pullback_comp, hcomp, Subobject.pullback_comp,
      ← le_pullback_iso_iff (powObjIsoTuple X (n + 1))]
  rw [hT_fa]
  refine subobjectToStrictPred_eq_of_strict _
    (isStrictExtPred_fa_init X n (isStrictExtPred_subobjectToStrictPred T)) fun R ↦ ?_
  rw [Subobject.le_forall_iff, ← subobjectToStrictPred_le_iff,
    subobjectToStrictPred_pullback_funcHom, le_inf_iff, P.le_fa_iff, le_himp_iff, inf_comm]
  exact ⟨fun h ↦ ⟨((isStrictExtPred_def _ _).mp (isStrictExtPred_subobjectToStrictPred R)).1, h⟩,
    fun h ↦ h.2⟩

end TriposTupleBridge

end Papers.arxiv_2301_11740
