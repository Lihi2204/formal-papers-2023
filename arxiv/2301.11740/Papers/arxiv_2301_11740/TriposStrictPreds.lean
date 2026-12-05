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

public import PaperLib.CategoryTheory.Logic.TriposExponential
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Papers.arxiv_2301_11740.InternalSemantics

/-!
# Strict Extensional Predicates and Subobject Lattice in `TriposSet P`

This module establishes the order-isomorphism between subobjects `Subobject X` in the
tripos-to-topos category `TriposSet P` and strict `X`-extensional predicates `IsStrictExtPred X ψ`
in `P.fiber X.carrier`, preserving `⊤`, `⊥`, `⊓`, `⊔`, and Heyting implication `⇨` (used in the
Section 5 soundness proof of Samuele Maschio, *Implicative models of intuitionistic set theory*,
`arXiv:2301.11740v1`).

## Main declarations

- `Papers.«arxiv-2301.11740».IsStrictExtPred`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred`,
  `Papers.«arxiv-2301.11740».strictPredToSubobject`: maps between `Subobject X` and strict
  extensional predicates in `P.fiber X.carrier`.
- `Papers.«arxiv-2301.11740».subobjectToStrictPred_le_iff`,
  `Papers.«arxiv-2301.11740».strictPredToSubobject_subobjectToStrictPred`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_strictPredToSubobject`: order-embedding and
  round-trip identities.
- `Papers.«arxiv-2301.11740».subobjectToStrictPred_top`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_bot`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_inf`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_sup`,
  `Papers.«arxiv-2301.11740».subobjectToStrictPred_imp`: preservation of the Heyting lattice
  connectives.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 5, lines 437–443).
-/

public section

universe w u

namespace Papers.arxiv_2301_11740

open CategoryTheory
open scoped Papers.arxiv_2301_11740

attribute [local instance] InternalSetModel.mono_memHom
section TriposStrictPreds

variable {P : SetTripos.{w, u}}

/-- Strictness and `X`-extensionality of a predicate `ψ : P.fiber X.carrier` over
`X : TriposSet P`: `ψ ≤ X.eqDiag` and `ψ(a₁) ⊓ (a₁ ~_X a₂) ≤ ψ(a₂)` in every context. -/
def IsStrictExtPred (X : TriposSet P) (ψ : P.fiber X.carrier) : Prop :=
  ψ ≤ X.eqDiag ∧
    ∀ {Γ : Type u} (a₁ a₂ : Γ → X.carrier),
      P.subst a₁ ψ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel ≤ P.subst a₂ ψ

theorem isStrictExtPred_def (X : TriposSet P) (ψ : P.fiber X.carrier) :
    IsStrictExtPred X ψ ↔
      ψ ≤ X.eqDiag ∧
        ∀ {Γ : Type u} (a₁ a₂ : Γ → X.carrier),
          P.subst a₁ ψ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel ≤ P.subst a₂ ψ := by rfl

/-- Image predicate `subobjectToStrictPred S := ∃_{snd} S.arrow.out.rel` in `P.fiber X.carrier`
associated to a subobject `S : Subobject X` in `TriposSet P`. -/
noncomputable def subobjectToStrictPred {X : TriposSet P} (S : Subobject X) : P.fiber X.carrier :=
  P.ex (_root_.Prod.snd : (S : TriposSet P).carrier × X.carrier → X.carrier) S.arrow.out.rel

theorem subobjectToStrictPred_def {X : TriposSet P} (S : Subobject X) :
    subobjectToStrictPred S =
      P.ex (_root_.Prod.snd : (S : TriposSet P).carrier × X.carrier → X.carrier)
        S.arrow.out.rel := by rfl

private lemma ex_snd_comp_le {U V X : TriposSet P}
    (F : TriposSet.FunctionalRel U V) (G : TriposSet.FunctionalRel V X) :
    P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier)
        (TriposSet.FunctionalRel.comp F G).rel ≤
      P.ex (_root_.Prod.snd : V.carrier × X.carrier → X.carrier) G.rel := by
  rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, P.ex_le_iff, ← P.subst_comp]
  exact inf_le_right.trans
    (P.le_subst_ex_of_witness (fun t : U.carrier × V.carrier × X.carrier ↦ t.2.2)
      _root_.Prod.snd (fun t ↦ (t.2.1, t.2.2)) rfl le_rfl)

/-- The canonical restriction inclusion `restrictIncl X ψ hψ` is a monomorphism in `TriposSet P`.
-/
theorem mono_restrictIncl (X : TriposSet P) (ψ : P.fiber X.carrier)
    (hψ : ∀ {Γ : Type u} (a₁ a₂ : Γ → X.carrier),
      P.subst a₁ ψ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel ≤ P.subst a₂ ψ) :
    @Mono (TriposSet P) _ (TriposSet.restrictObj X ψ hψ) X
      (_root_.Quotient.mk (TriposSet.functionalRelSetoid (TriposSet.restrictObj X ψ hψ) X)
        (TriposSet.restrictIncl X ψ hψ)) := by
  refine TriposSet.mono_of_injective (TriposSet.restrictIncl X ψ hψ) ?_
  rw [TriposSet.restrictIncl_rel, TriposSet.restrictObj_rel]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  let T := X.carrier × X.carrier × X.carrier
  exact le_inf ((le_inf (inf_le_left.trans inf_le_left)
    ((inf_le_right.trans inf_le_left).trans
      (X.subst_swap_rel (fun t : T ↦ t.2.1) (fun t ↦ t.2.2)))).trans
    (X.subst_trans_rel (fun t : T ↦ t.1) (fun t ↦ t.2.2) (fun t ↦ t.2.1)))
    (inf_le_left.trans inf_le_right)

/-- Subobject in `TriposSet P` carved out by a strict extensional predicate `ψ`. -/
noncomputable def strictPredToSubobject {X : TriposSet P} (ψ : P.fiber X.carrier)
    (hψ : IsStrictExtPred X ψ) : Subobject X :=
  @Subobject.mk (TriposSet P) _ X (TriposSet.restrictObj X ψ hψ.2)
    (_root_.Quotient.mk
      (TriposSet.functionalRelSetoid (TriposSet.restrictObj X ψ hψ.2) X)
      (TriposSet.restrictIncl X ψ hψ.2))
    (mono_restrictIncl X ψ hψ.2)

/-- Composition of chosen representatives equals the chosen representative of the composite
morphism in `TriposSet P`. -/
theorem quotient_comp_out_eq {U V X : TriposSet P}
    {f : U ⟶ V} {g : V ⟶ X} {h : U ⟶ X} (heq : f ≫ g = h) :
    TriposSet.FunctionalRel.comp f.out g.out = h.out := by
  let f' : U ⟶ V := _root_.Quotient.mk (TriposSet.functionalRelSetoid U V) f.out
  let g' : V ⟶ X := _root_.Quotient.mk (TriposSet.functionalRelSetoid V X) g.out
  let fg' : U ⟶ X := _root_.Quotient.mk (TriposSet.functionalRelSetoid U X)
    (TriposSet.FunctionalRel.comp f.out g.out)
  let h' : U ⟶ X := _root_.Quotient.mk (TriposSet.functionalRelSetoid U X) h.out
  have hcomp : f' ≫ g' = fg' := rfl
  have hq : fg' = h' := by
    rw [← hcomp]
    have hf : f' = f := _root_.Quotient.out_eq f
    have hg : g' = g := _root_.Quotient.out_eq g
    have hh : h' = h := _root_.Quotient.out_eq h
    rw [hf, hg, heq, ← hh]
  exact TriposSet.functionalRelSetoid_rel_eq (_root_.Quotient.exact hq)

/-- For any monomorphism `m : U ⟶ X` represented by `M : TriposSet.FunctionalRel U X`,
`subobjectToStrictPred (Subobject.mk m)` equals `P.ex Prod.snd M.rel`. -/
theorem subobjectToStrictPred_mk {U X : TriposSet P} (M : TriposSet.FunctionalRel U X)
    [@Mono (TriposSet P) _ U X (_root_.Quotient.mk (TriposSet.functionalRelSetoid U X) M)] :
    subobjectToStrictPred
        (@Subobject.mk (TriposSet P) _ X U
          (_root_.Quotient.mk (TriposSet.functionalRelSetoid U X) M) ‹_›) =
      P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel := by
  let m : U ⟶ X := _root_.Quotient.mk (TriposSet.functionalRelSetoid U X) M
  let S := Subobject.mk m; let e := Subobject.underlyingIso m
  have hM : m.out = M :=
    TriposSet.functionalRelSetoid_rel_eq (_root_.Quotient.exact (_root_.Quotient.out_eq _))
  have he : TriposSet.FunctionalRel.comp e.hom.out M = S.arrow.out := by
    rw [← hM]; exact quotient_comp_out_eq (Subobject.underlyingIso_hom_comp_eq_mk m)
  have hi : TriposSet.FunctionalRel.comp e.inv.out S.arrow.out = M :=
    (quotient_comp_out_eq (Subobject.underlyingIso_arrow m)).trans hM
  refine le_antisymm ?_ ?_
  · rw [subobjectToStrictPred_def]; conv_lhs => rw [← he]
    exact ex_snd_comp_le _ _
  · rw [subobjectToStrictPred_def]; conv_lhs => rw [← hi]
    exact ex_snd_comp_le _ _

/-- Every `subobjectToStrictPred S` is a strict extensional predicate on `X`. -/
theorem isStrictExtPred_subobjectToStrictPred {X : TriposSet P} (S : Subobject X) :
    IsStrictExtPred X (subobjectToStrictPred S) := by
  refine ⟨?_, fun {Γ} a₁ a₂ ↦ ?_⟩
  · rw [subobjectToStrictPred_def, P.ex_le_iff]; exact S.arrow.out.strict.trans inf_le_right
  · rw [subobjectToStrictPred_def]
    refine P.subst_ex_inf_le a₁ _root_.Prod.snd S.arrow.out.rel _ _ ?_
    let Q := {q : Γ × ((S : TriposSet P).carrier × X.carrier) // a₁ q.1 = q.2.2}
    rw [← P.subst_comp, ← P.subst_comp]
    refine P.le_subst_ex_of_witness (fun q : Q ↦ a₂ q.1.1) _root_.Prod.snd
      (fun q : Q ↦ (q.1.2.1, a₂ q.1.1)) rfl ?_
    have hS : P.subst (fun q : Q ↦ (q.1.2.1, a₁ q.1.1)) S.arrow.out.rel =
        P.subst (fun q : Q ↦ q.1.2) S.arrow.out.rel := by
      congr 2; funext q; exact Prod.ext rfl q.2
    refine le_trans ?_ (S.arrow.out.subst_relExt (fun q : Q ↦ q.1.2.1) (fun q ↦ q.1.2.1)
      (fun q ↦ a₁ q.1.1) (fun q ↦ a₂ q.1.1))
    rw [hS]
    exact le_inf (le_inf (inf_le_left.trans
      (S.arrow.out.subst_strict_rel_left (fun q : Q ↦ q.1.2.1) (fun q ↦ q.1.2.2)))
      inf_le_left) inf_le_right

/-- Left inverse `subobjectToStrictPred (strictPredToSubobject ψ hψ) = ψ`. -/
theorem subobjectToStrictPred_strictPredToSubobject {X : TriposSet P}
    (ψ : P.fiber X.carrier) (hψ : IsStrictExtPred X ψ) :
    subobjectToStrictPred (strictPredToSubobject ψ hψ) = ψ := by
  have : @Mono (TriposSet P) _ (TriposSet.restrictObj X ψ hψ.2) X
      (_root_.Quotient.mk
        (TriposSet.functionalRelSetoid (TriposSet.restrictObj X ψ hψ.2) X)
        (TriposSet.restrictIncl X ψ hψ.2)) :=
    mono_restrictIncl X ψ hψ.2
  dsimp only [strictPredToSubobject]
  rw [subobjectToStrictPred_mk (TriposSet.restrictIncl X ψ hψ.2), TriposSet.restrictIncl_rel]
  refine le_antisymm ?_ ?_
  · rw [P.ex_le_iff, inf_comm]
    have hid : (fun γ : X.carrier × X.carrier ↦ (γ.1, γ.2)) = _root_.id := funext fun _ ↦ rfl
    have h2 := hψ.2 _root_.Prod.fst _root_.Prod.snd
    rwa [hid, P.subst_id] at h2
  · conv_rhs => rw [← P.subst_id (P.ex _root_.Prod.snd _)]
    refine P.le_subst_ex_of_witness _root_.id _root_.Prod.snd (fun x : X.carrier ↦ (x, x)) rfl ?_
    rw [P.subst_inf, ← P.subst_comp, P.subst_id]
    exact le_inf (hψ.1.trans (le_of_eq (TriposSet.eqDiag_def X))) le_rfl

private lemma subobjectToStrictPred_mono {X : TriposSet P} {S T : Subobject X} (h : S ≤ T) :
    subobjectToStrictPred S ≤ subobjectToStrictPred T := by
  rw [subobjectToStrictPred_def, subobjectToStrictPred_def,
    ← quotient_comp_out_eq (Subobject.ofLE_arrow h)]
  exact ex_snd_comp_le _ _

private lemma le_strictPredToSubobject_of_le {X : TriposSet P} (S : Subobject X)
    (ψ : P.fiber X.carrier) (hψ : IsStrictExtPred X ψ) (hle : subobjectToStrictPred S ≤ ψ) :
    S ≤ strictPredToSubobject ψ hψ := by
  let U := TriposSet.restrictObj X ψ hψ.2
  have : @Mono (TriposSet P) _ U X (_root_.Quotient.mk (TriposSet.functionalRelSetoid U X)
      (TriposSet.restrictIncl X ψ hψ.2)) := mono_restrictIncl X ψ hψ.2
  have hmem : S.arrow.out.rel ≤ P.subst _root_.Prod.snd ψ :=
    (P.le_subst_ex_of_witness _root_.Prod.snd _root_.Prod.snd _root_.id rfl
      (by rw [P.subst_id])).trans ((P.subst _root_.Prod.snd).monotone hle)
  let K : TriposSet.FunctionalRel (S : TriposSet P) U :=
    { rel := S.arrow.out.rel
      strict := by
        rw [TriposSet.restrictObj_eqDiag, P.subst_inf]
        exact le_inf (S.arrow.out.strict.trans inf_le_left)
          (le_inf (S.arrow.out.strict.trans inf_le_right) hmem)
      relExt := by
        rw [TriposSet.restrictObj_rel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
          (inf_le_right.trans inf_le_left)).trans S.arrow.out.relExt
      singleValued := by
        rw [TriposSet.restrictObj_rel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        refine le_inf S.arrow.out.singleValued ?_
        have h0 := (P.subst (fun t : (S : TriposSet P).carrier × X.carrier × X.carrier ↦
          (t.1, t.2.1))).monotone hmem
        simpa only [← P.subst_comp, Function.comp_def] using inf_le_left.trans h0
      total := S.arrow.out.total }
  have hfac : TriposSet.FunctionalRel.comp K (TriposSet.restrictIncl X ψ hψ.2) = S.arrow.out := by
    refine TriposSet.FunctionalRel.eq_of_le ?_
    rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, TriposSet.restrictIncl_rel]
    simp only [K, P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (S : TriposSet P).carrier × X.carrier × X.carrier
    exact (le_inf (le_inf (inf_le_left.trans (S.arrow.out.subst_strict_rel_left (fun t : T ↦ t.1)
      (fun t ↦ t.2.1))) inf_le_left) (inf_le_right.trans inf_le_left)).trans
      (S.arrow.out.subst_relExt (fun t : T ↦ t.1) (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2))
  exact Subobject.le_mk_of_comm
    (_root_.Quotient.mk (TriposSet.functionalRelSetoid (S : TriposSet P) U) K :
      (S : TriposSet P) ⟶ U)
    ((congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid (S : TriposSet P) X))
      hfac).trans (_root_.Quotient.out_eq S.arrow))

private lemma strictPredToSubobject_subobjectToStrictPred_le {X : TriposSet P} (T : Subobject X) :
    strictPredToSubobject (subobjectToStrictPred T) (isStrictExtPred_subobjectToStrictPred T) ≤
      T := by
  let ψ := subobjectToStrictPred T; let hψ := isStrictExtPred_subobjectToStrictPred T
  let U := TriposSet.restrictObj X ψ hψ.2
  have : @Mono (TriposSet P) _ U X (_root_.Quotient.mk (TriposSet.functionalRelSetoid U X)
      (TriposSet.restrictIncl X ψ hψ.2)) := mono_restrictIncl X ψ hψ.2
  have hinj := @TriposSet.injective_of_mono P (T : TriposSet P) X T.arrow.out (by
    rw [_root_.Quotient.out_eq]; infer_instance)
  let G : TriposSet.FunctionalRel U (T : TriposSet P) :=
    { rel := P.subst _root_.Prod.swap T.arrow.out.rel
      strict := by
        rw [TriposSet.restrictObj_eqDiag, P.subst_inf]
        refine le_inf (le_inf (T.arrow.out.subst_strict_right _root_.Prod.snd _root_.Prod.fst)
          ?_) (T.arrow.out.subst_strict_left _root_.Prod.snd _root_.Prod.fst)
        dsimp only [ψ]; rw [subobjectToStrictPred_def]
        exact P.le_subst_ex_of_witness _root_.Prod.fst _root_.Prod.snd _root_.Prod.swap rfl le_rfl
      relExt := by
        rw [TriposSet.restrictObj_rel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        let Q := X.carrier × X.carrier × (T : TriposSet P).carrier × (T : TriposSet P).carrier
        exact (le_inf (le_inf (inf_le_right.trans
          ((T : TriposSet P).subst_swap_rel (fun q : Q ↦ q.2.2.1) (fun q ↦ q.2.2.2)))
          (inf_le_left.trans inf_le_right))
          ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans
            (X.subst_swap_rel (fun q : Q ↦ q.1) (fun q ↦ q.2.1)))).trans
          (T.arrow.out.subst_relExt (fun q : Q ↦ q.2.2.2) (fun q ↦ q.2.2.1)
            (fun q ↦ q.2.1) (fun q ↦ q.1))
      singleValued := by
        simp only [← P.subst_comp, Function.comp_def]
        let k : X.carrier × (T : TriposSet P).carrier × (T : TriposSet P).carrier →
          (T : TriposSet P).carrier × (T : TriposSet P).carrier × X.carrier :=
          fun q ↦ (q.2.1, q.2.2, q.1)
        simpa only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] using
          (P.subst k).monotone hinj
      total := by
        rw [TriposSet.restrictObj_eqDiag]
        refine inf_le_right.trans ?_; change subobjectToStrictPred T ≤ _
        rw [subobjectToStrictPred_def, P.ex_le_iff]
        have hsw : (_root_.Prod.swap : X.carrier × (T : TriposSet P).carrier → _) ∘
            _root_.Prod.swap = _root_.id := funext fun _ ↦ rfl
        exact P.le_subst_ex_of_witness _root_.Prod.snd _root_.Prod.fst _root_.Prod.swap rfl
          (by rw [← P.subst_comp, hsw, P.subst_id]) }
  have hfac : TriposSet.FunctionalRel.comp G T.arrow.out = TriposSet.restrictIncl X ψ hψ.2 := by
    refine TriposSet.FunctionalRel.eq_of_le ?_
    rw [TriposSet.FunctionalRel.comp_rel, P.ex_le_iff, TriposSet.restrictIncl_rel]
    simp only [G, P.subst_inf, ← P.subst_comp, Function.comp_def]
    let Q := X.carrier × (T : TriposSet P).carrier × X.carrier
    exact le_inf (T.arrow.out.subst_singleValued (fun q : Q ↦ q.2.1) (fun q ↦ q.1)
        (fun q ↦ q.2.2))
      (P.le_subst_ex_of_witness (fun q : Q ↦ q.1) _root_.Prod.snd (fun q ↦ (q.2.1, q.1)) rfl
        inf_le_left)
  let gHom : U ⟶ (T : TriposSet P) :=
    _root_.Quotient.mk (TriposSet.functionalRelSetoid U (T : TriposSet P)) G
  let tArrow : (T : TriposSet P) ⟶ X :=
    _root_.Quotient.mk (TriposSet.functionalRelSetoid (T : TriposSet P) X) T.arrow.out
  let iHom : U ⟶ X :=
    _root_.Quotient.mk (TriposSet.functionalRelSetoid U X) (TriposSet.restrictIncl X ψ hψ.2)
  exact Subobject.mk_le_of_comm gHom (by
    have hcomp : gHom ≫ tArrow = iHom :=
      congrArg (_root_.Quotient.mk (TriposSet.functionalRelSetoid U X)) hfac
    simpa only [tArrow, _root_.Quotient.out_eq] using hcomp)

/-- Order-embedding equivalence `subobjectToStrictPred S ≤ subobjectToStrictPred T ↔ S ≤ T`. -/
theorem subobjectToStrictPred_le_iff {X : TriposSet P} (S T : Subobject X) :
    subobjectToStrictPred S ≤ subobjectToStrictPred T ↔ S ≤ T :=
  ⟨fun h ↦ (le_strictPredToSubobject_of_le S _ (isStrictExtPred_subobjectToStrictPred T) h).trans
      (strictPredToSubobject_subobjectToStrictPred_le T),
    subobjectToStrictPred_mono⟩

/-- Exact reconstruction `strictPredToSubobject (subobjectToStrictPred S) _ = S`. -/
theorem strictPredToSubobject_subobjectToStrictPred {X : TriposSet P} (S : Subobject X) :
    strictPredToSubobject (subobjectToStrictPred S) (isStrictExtPred_subobjectToStrictPred S) =
      S :=
  le_antisymm (strictPredToSubobject_subobjectToStrictPred_le S)
    (le_strictPredToSubobject_of_le S _ (isStrictExtPred_subobjectToStrictPred S) le_rfl)

/-- The diagonal predicate `X.eqDiag` is strict and `X`-extensional. -/
theorem isStrictExtPred_eqDiag (X : TriposSet P) : IsStrictExtPred X X.eqDiag :=
  ⟨le_rfl, fun a₁ a₂ ↦ inf_le_right.trans (X.subst_rel_le_eqDiag_right a₁ a₂)⟩

private lemma isStrictExtPred_bot (X : TriposSet P) :
    IsStrictExtPred X (⊥ : P.fiber X.carrier) :=
  ⟨bot_le, fun _ _ ↦ by rw [P.subst_bot, bot_inf_eq]; exact bot_le⟩

private lemma isStrictExtPred_inf {X : TriposSet P} {ψ₁ ψ₂ : P.fiber X.carrier}
    (h₁ : IsStrictExtPred X ψ₁) (h₂ : IsStrictExtPred X ψ₂) : IsStrictExtPred X (ψ₁ ⊓ ψ₂) :=
  ⟨inf_le_left.trans h₁.1, fun {Γ} a₁ a₂ ↦ by
    rw [P.subst_inf, P.subst_inf]
    exact le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (h₁.2 a₁ a₂))
      ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (h₂.2 a₁ a₂))⟩

private lemma isStrictExtPred_sup {X : TriposSet P} {ψ₁ ψ₂ : P.fiber X.carrier}
    (h₁ : IsStrictExtPred X ψ₁) (h₂ : IsStrictExtPred X ψ₂) : IsStrictExtPred X (ψ₁ ⊔ ψ₂) :=
  ⟨sup_le h₁.1 h₂.1, fun {Γ} a₁ a₂ ↦ by
    rw [P.subst_sup, P.subst_sup, inf_sup_right]
    exact sup_le ((h₁.2 a₁ a₂).trans le_sup_left) ((h₂.2 a₁ a₂).trans le_sup_right)⟩

private lemma isStrictExtPred_relHimp {X : TriposSet P} {ψ₁ ψ₂ : P.fiber X.carrier}
    (h₁ : IsStrictExtPred X ψ₁) (h₂ : IsStrictExtPred X ψ₂) :
    IsStrictExtPred X (X.eqDiag ⊓ (ψ₁ ⇨ ψ₂)) := by
  refine ⟨inf_le_left, fun {Γ} a₁ a₂ ↦ ?_⟩
  rw [P.subst_inf, P.subst_himp, P.subst_inf, P.subst_himp]
  refine le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
    ((isStrictExtPred_eqDiag X).2 a₁ a₂)) ?_
  rw [le_himp_iff]
  have hψ₁ : P.subst a₂ ψ₁ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel ≤ P.subst a₁ ψ₁ :=
    calc P.subst a₂ ψ₁ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel
        ≤ P.subst a₂ ψ₁ ⊓ P.subst (fun γ ↦ (a₂ γ, a₁ γ)) X.rel :=
          inf_le_inf_left _ (X.subst_swap_rel a₁ a₂)
      _ ≤ P.subst a₁ ψ₁ := h₁.2 a₂ a₁
  calc (P.subst a₁ X.eqDiag ⊓ (P.subst a₁ ψ₁ ⇨ P.subst a₁ ψ₂) ⊓
          P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel) ⊓ P.subst a₂ ψ₁
      ≤ (P.subst a₁ ψ₁ ⇨ P.subst a₁ ψ₂) ⊓
          (P.subst a₂ ψ₁ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel) ⊓
          P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel :=
        le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (le_inf inf_le_right (inf_le_left.trans inf_le_right))) (inf_le_left.trans inf_le_right)
    _ ≤ ((P.subst a₁ ψ₁ ⇨ P.subst a₁ ψ₂) ⊓ P.subst a₁ ψ₁) ⊓
          P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel := inf_le_inf_right _ (inf_le_inf_left _ hψ₁)
    _ ≤ P.subst a₁ ψ₂ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) X.rel := inf_le_inf_right _ himp_inf_le
    _ ≤ P.subst a₂ ψ₂ := h₂.2 a₁ a₂

@[simp] theorem subobjectToStrictPred_top (X : TriposSet P) :
    subobjectToStrictPred (⊤ : Subobject X) = X.eqDiag := by
  refine le_antisymm (isStrictExtPred_subobjectToStrictPred ⊤).1 ?_
  rw [← subobjectToStrictPred_strictPredToSubobject X.eqDiag (isStrictExtPred_eqDiag X)]
  exact subobjectToStrictPred_mono le_top

@[simp] theorem subobjectToStrictPred_bot (X : TriposSet P) :
    subobjectToStrictPred (⊥ : Subobject X) = ⊥ := by
  have h0 : strictPredToSubobject (⊥ : P.fiber X.carrier) (isStrictExtPred_bot X) = ⊥ :=
    eq_bot_iff.mpr ((subobjectToStrictPred_le_iff _ ⊥).mp
      (by rw [subobjectToStrictPred_strictPredToSubobject]; exact bot_le))
  rw [← h0, subobjectToStrictPred_strictPredToSubobject]

/-- Characterization of `subobjectToStrictPred S = ψ` via order-membership of subobjects
`R ≤ S ↔ subobjectToStrictPred R ≤ ψ` when `ψ` is strict and extensional. -/
theorem subobjectToStrictPred_eq_of_strict {X : TriposSet P} (S : Subobject X)
    {ψ : P.fiber X.carrier} (hψ : IsStrictExtPred X ψ)
    (hiff : ∀ R : Subobject X, R ≤ S ↔ subobjectToStrictPred R ≤ ψ) :
    subobjectToStrictPred S = ψ := by
  have heq : S = strictPredToSubobject ψ hψ :=
    eq_of_forall_le_iff fun R ↦ (hiff R).trans
      ⟨fun h ↦ le_strictPredToSubobject_of_le R ψ hψ h, fun h ↦ by
        have h' := subobjectToStrictPred_mono h
        rwa [subobjectToStrictPred_strictPredToSubobject] at h'⟩
  rw [heq, subobjectToStrictPred_strictPredToSubobject]

@[simp] theorem subobjectToStrictPred_inf {X : TriposSet P} (S T : Subobject X) :
    subobjectToStrictPred (S ⊓ T) = subobjectToStrictPred S ⊓ subobjectToStrictPred T :=
  subobjectToStrictPred_eq_of_strict (S ⊓ T)
    (isStrictExtPred_inf (isStrictExtPred_subobjectToStrictPred S)
      (isStrictExtPred_subobjectToStrictPred T))
    fun R ↦ by
      rw [le_inf_iff, le_inf_iff, subobjectToStrictPred_le_iff, subobjectToStrictPred_le_iff]

@[simp] theorem subobjectToStrictPred_sup {X : TriposSet P} (S T : Subobject X) :
    subobjectToStrictPred (S ⊔ T) = subobjectToStrictPred S ⊔ subobjectToStrictPred T := by
  have hST := isStrictExtPred_sup
    (isStrictExtPred_subobjectToStrictPred S) (isStrictExtPred_subobjectToStrictPred T)
  have heq : S ⊔ T =
      strictPredToSubobject (subobjectToStrictPred S ⊔ subobjectToStrictPred T) hST := by
    refine le_antisymm (sup_le (le_strictPredToSubobject_of_le S _ hST le_sup_left)
      (le_strictPredToSubobject_of_le T _ hST le_sup_right)) ?_
    rw [← subobjectToStrictPred_le_iff, subobjectToStrictPred_strictPredToSubobject]
    exact sup_le (subobjectToStrictPred_mono le_sup_left) (subobjectToStrictPred_mono le_sup_right)
  rw [heq, subobjectToStrictPred_strictPredToSubobject]

theorem subobjectToStrictPred_imp {X : TriposSet P} (S T : Subobject X) :
    subobjectToStrictPred (Subobject.imp S T) =
      X.eqDiag ⊓ (subobjectToStrictPred S ⇨ subobjectToStrictPred T) :=
  subobjectToStrictPred_eq_of_strict (Subobject.imp S T)
    (isStrictExtPred_relHimp (isStrictExtPred_subobjectToStrictPred S)
      (isStrictExtPred_subobjectToStrictPred T))
    fun R ↦ by
      rw [Subobject.le_imp_iff, le_inf_iff, le_himp_iff, ← subobjectToStrictPred_inf,
        subobjectToStrictPred_le_iff]
      exact ⟨fun h ↦ ⟨(isStrictExtPred_subobjectToStrictPred R).1, h⟩, fun h ↦ h.2⟩

end TriposStrictPreds

end Papers.arxiv_2301_11740
