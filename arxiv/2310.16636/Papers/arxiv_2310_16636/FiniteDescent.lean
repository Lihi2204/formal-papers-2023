module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Janelidze, Manuela Sobral, "Strict
   monadic topology II: descent for closure spaces", arXiv:2310.16636,
   https://arxiv.org/abs/2310.16636v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_16636/README.md.
-/

public import Papers.arxiv_2310_16636.ClosureSpaces

import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic

/-!
# General Descent Remarks and Effective Descent for Finite Closure Spaces

Formalizes Sections 3 and 4 of George Janelidze and Manuela Sobral, *"Strict monadic topology II:
descent for closure spaces"* (`arXiv:2310.16636v1`), under standard Lean axioms:

- **Section 3 (Remark 3.2(a)–(f))**: Connects the general descent theorems on `DescentCategory`,
  `DiscreteFibEqRel`, `DescentCategory.comparisonLeftAdjoint`,
  `DescentCategory.comparisonAdjunction`, the Janelidze–Tholen pullback-regular-epimorphism
  characterization, base-change reduction, and the Sobral–Tholen coequalizer criterion to
  Remark 3.2(a)–(f) of the paper, including the specialized characterization of effective descent
  morphisms in $\mathbf{CLS}$ (Remark 3.2(f)).
- **Section 4 (Lemmas 4.1–4.2 and Theorem 4.3)**:
  - `lem_4_1_tfae`: the 8-way equivalence characterizing when a finer closure space structure
    $E'$ on the underlying set of $E$ admits a descent datum $(E', 1_E, \xi)$ along a surjective
    morphism $p : E \to B$ in $\mathbf{CLS}$.
  - `lem_4_2_strictly_larger_closed` and `lem_4_2_infinite_of_ne`: when both $p : E \to B$ and
    $p' : E' \to B$ are regular epimorphisms under the conditions of Lemma 4.1, every
    $Y \in \mathcal{C}_{E'} \setminus \mathcal{C}_E$ produces a strictly larger
    $Y^* \in \mathcal{C}_{E'} \setminus \mathcal{C}_E$, forcing $E$ to be infinite whenever
    $\mathcal{C}_{E'} \neq \mathcal{C}_E$.
  - `FinClosureSpaceCat` and `every_isDescentMorphism_hasEffectiveDescent_fincls`: the full
    subcategory $\mathbf{FCLS}$ of finite closure spaces admits pullbacks and coequalizers, and
    every descent morphism in $\mathbf{FCLS}$ is an effective descent morphism (Theorem 4.3).

## Main declarations

- `rem_3_2_a_equiv_discreteFibEqRel`, `rem_3_2_b_comparisonAdjunction`,
  `rem_3_2_b_coequalizer_desc`, `rem_3_2_c_hasEffectiveDescent_iff`,
  `rem_3_2_c_hasEffectiveDescent_iff_discreteFibEqRel`, `rem_3_2_d_isDescentMorphism_iff`,
  `rem_3_2_e_forall_isDescentMorphism_hasEffectiveDescent_iff`,
  `rem_3_2_e_hasEffectiveDescent_of_morphismProperty`, `rem_3_2_f_hasEffectiveDescent_iff`,
  `rem_3_2_f_hasEffectiveDescent_iff_cls`: Remark 3.2(a)–(f).
- `ClosureSpaceCat.withStr`, `ClosureSpaceCat.withStrToSelf`, `lem_4_1_tfae`: Lemma 4.1 (8-way
  TFAE characterization of descent data on $(E', 1_E)$).
- `lem_4_2_strictly_larger_closed`, `lem_4_2_infinite_of_ne`: Lemma 4.2.
- `isFiniteClosureSpace`, `FinClosureSpaceCat`,
  `every_isDescentMorphism_hasEffectiveDescent_fincls`: Theorem 4.3.

## Source correspondence

- `main.tex`, Section 3 (lines 268–308):
  - Definition 3.1: `DescentCategory`, `DescentCategory.comparison`,
    `DescentCategory.IsDescentMorphism`, `DescentCategory.HasEffectiveDescent`.
  - Remark 3.2(a): `rem_3_2_a_equiv_discreteFibEqRel`.
  - Remark 3.2(b): `rem_3_2_b_comparisonAdjunction`, `rem_3_2_b_coequalizer_desc`.
  - Remark 3.2(c): `rem_3_2_c_hasEffectiveDescent_iff`,
    `rem_3_2_c_hasEffectiveDescent_iff_discreteFibEqRel`.
  - Remark 3.2(d): `rem_3_2_d_isDescentMorphism_iff`.
  - Remark 3.2(e): `rem_3_2_e_forall_isDescentMorphism_hasEffectiveDescent_iff`,
    `rem_3_2_e_hasEffectiveDescent_of_morphismProperty`.
  - Remark 3.2(f): `rem_3_2_f_hasEffectiveDescent_iff`, `rem_3_2_f_hasEffectiveDescent_iff_cls`.
- `main.tex`, Section 4 (lines 310–362):
  - Lemma 4.1: `lem_4_1_tfae`.
  - Lemma 4.2: `lem_4_2_strictly_larger_closed`, `lem_4_2_infinite_of_ne`.
  - Theorem 4.3: `isFiniteClosureSpace`, `FinClosureSpaceCat`,
    `every_isDescentMorphism_hasEffectiveDescent_fincls`.

## Formalization Notes

None for Sections 3 and 4.
-/

@[expose] public section

namespace Papers.arxiv_2310_16636

open CategoryTheory CategoryTheory.Limits ClosureSpace PaperLib.CategoryTheory

universe u v w

/-! ### Section 3: General remarks on descent (Remark 3.2(a)–(f)) -/

section GeneralDescentRemarks

/-- **Remark 3.2(a)**: For any morphism `p : E ⟶ B` in a category `C` with pullbacks, the
category `DescentCategory p` of descent data is equivalent to the category `DiscreteFibEqRel p` of
discrete fibrations of internal equivalence relations over the kernel pair of `p`. -/
noncomputable def rem_3_2_a_equiv_discreteFibEqRel {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E B : C} (p : E ⟶ B) : DescentCategory p ≌ DiscreteFibEqRel p :=
  DescentCategory.equivDiscreteFibEqRel p

/-- **Remark 3.2(b) (adjunction)**: When `C` has pullbacks and coequalizers of internal
equivalence relations, the coequalizer functor `DescentCategory.comparisonLeftAdjoint p` is left
adjoint to the comparison functor `DescentCategory.comparison p`. -/
noncomputable def rem_3_2_b_comparisonAdjunction {C : Type u} [Category.{v} C] [HasPullbacks C]
    [HasCoequalizersOfInternalEqRel C] {E B : C} (p : E ⟶ B) :
    DescentCategory.comparisonLeftAdjoint p ⊣ DescentCategory.comparison p :=
  DescentCategory.comparisonAdjunction p

/-- **Remark 3.2(b) (coequalizer factorization)**: When `p : E ⟶ B` is a regular epimorphism,
the structure morphism of `(comparisonLeftAdjoint p).obj D` over `B` factors as the induced
morphism between coequalizers composed with the canonical isomorphism
`coequalizer (pullback.fst p p) (pullback.snd p p) ≅ B`. -/
theorem rem_3_2_b_coequalizer_desc {C : Type u} [Category.{v} C] [HasPullbacks C]
    [HasCoequalizersOfInternalEqRel C] {E B : C} (p : E ⟶ B) [IsRegularEpi p]
    (D : DescentCategory p) :
    ∃ (hcond : D.datum.act ≫ (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p)) =
        D.snd ≫ (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p))),
      ((DescentCategory.comparisonLeftAdjoint p).obj D).hom =
        coequalizer.desc (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p)) hcond ≫
          coequalizer.desc p pullback.condition ∧
      IsIso (coequalizer.desc p pullback.condition) :=
  DescentCategory.comparisonLeftAdjoint_obj_hom_eq_coequalizer_desc p D

/-- **Remark 3.2(c) (conservativity criterion)**: A morphism `p : E ⟶ B` is an effective descent
morphism if and only if it is a descent morphism and `DescentCategory.comparisonLeftAdjoint p`
reflects isomorphisms. -/
theorem rem_3_2_c_hasEffectiveDescent_iff {C : Type u} [Category.{v} C] [HasPullbacks C]
    [HasCoequalizersOfInternalEqRel C] {E B : C} (p : E ⟶ B) :
    DescentCategory.HasEffectiveDescent p ↔
      DescentCategory.IsDescentMorphism p ∧
        (DescentCategory.comparisonLeftAdjoint p).ReflectsIsomorphisms :=
  DescentCategory.hasEffectiveDescent_iff_isDescentMorphism_and_reflectsIsomorphisms p

/-- **Remark 3.2(c) (discrete-fibration coequalizer form)**: Equivalently, `p` is an effective
descent morphism if and only if it is a descent morphism and `DiscreteFibEqRel.coequalizerFunctor p`
reflects isomorphisms. -/
theorem rem_3_2_c_hasEffectiveDescent_iff_discreteFibEqRel {C : Type u} [Category.{v} C]
    [HasPullbacks C] [HasCoequalizersOfInternalEqRel C] {E B : C} (p : E ⟶ B) :
    DescentCategory.HasEffectiveDescent p ↔
      DescentCategory.IsDescentMorphism p ∧
        (DiscreteFibEqRel.coequalizerFunctor p).ReflectsIsomorphisms :=
  DiscreteFibEqRel.hasEffectiveDescent_iff_isDescentMorphism_and_reflectsIsomorphisms p

/-- **Remark 3.2(d)**: A morphism in `C` is a descent morphism if and only if it is a
pullback-stable regular epimorphism. -/
theorem rem_3_2_d_isDescentMorphism_iff {C : Type u} [Category.{v} C] [HasPullbacks C]
    [HasCoequalizersOfInternalEqRel C] {E B : C} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism p ↔
      ∀ ⦃P A : C⦄ {fst : P ⟶ A} {snd : P ⟶ E} {α : A ⟶ B},
        IsPullback fst snd α p → IsRegularEpi fst :=
  DescentCategory.isDescentMorphism_iff_forall_isPullback_isRegularEpi p

/-- **Remark 3.2(e) (global reduction)**: Every descent morphism in `C` is an effective descent
morphism if and only if for every descent morphism `p : E ⟶ B`, descent datum `D`, coequalizer
`q : D.obj.left ⟶ A` of `(D.datum.act, D.snd)`, and `α : A ⟶ B` with `q ≫ α = D.obj.hom ≫ p`,
`IsIso α` implies `IsIso D.obj.hom`. -/
theorem rem_3_2_e_forall_isDescentMorphism_hasEffectiveDescent_iff {C : Type u} [Category.{v} C]
    [HasPullbacks C] [HasCoequalizersOfInternalEqRel C] :
    (∀ ⦃E B : C⦄ (p : E ⟶ B),
        DescentCategory.IsDescentMorphism p → DescentCategory.HasEffectiveDescent p) ↔
      (∀ ⦃E B : C⦄ (p : E ⟶ B), DescentCategory.IsDescentMorphism p →
        ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
          (hq : D.datum.act ≫ q = D.snd ≫ q),
          IsColimit (Cofork.ofπ q hq) →
          ∀ (α : A ⟶ B), q ≫ α = D.obj.hom ≫ p → IsIso α → IsIso D.obj.hom) :=
  DescentCategory.forall_isDescentMorphism_hasEffectiveDescent_iff

/-- **Remark 3.2(e) (`MorphismProperty` form)**: More generally, if `P` is a pullback-stable
class of morphisms contained in `IsDescentMorphism` such that `IsIso α` implies `IsIso D.obj.hom`
for every coequalizer diagram of a descent datum over `p` in `P`, then every `p` in `P` is an
effective descent morphism. -/
theorem rem_3_2_e_hasEffectiveDescent_of_morphismProperty {C : Type u} [Category.{v} C]
    [HasPullbacks C] [HasCoequalizersOfInternalEqRel C] (P : MorphismProperty C)
    [P.IsStableUnderBaseChange]
    (hDesc : ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → DescentCategory.IsDescentMorphism p)
    (hIso : ∀ ⦃E B : C⦄ (p : E ⟶ B), P p →
      ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A) (hq : D.datum.act ≫ q = D.snd ≫ q),
        IsColimit (Cofork.ofπ q hq) →
        ∀ (α : A ⟶ B), q ≫ α = D.obj.hom ≫ p → IsIso α → IsIso D.obj.hom) :
    ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → DescentCategory.HasEffectiveDescent p :=
  DescentCategory.hasEffectiveDescent_of_morphismProperty_isIso_hom P hDesc hIso

/-- **Remark 3.2(f) (Sobral–Tholen criterion)**: When `U : C ⥤ Type w` is faithful, preserves
pullbacks, and preserves coequalizers of internal equivalence relations, a regular epimorphism
`p : E ⟶ B` is an effective descent morphism if and only if for every descent datum `D` for `p`,
the coequalizer of `(D.datum.act, D.snd)` is a universally effective epimorphism. -/
theorem rem_3_2_f_hasEffectiveDescent_iff {C : Type u} [Category.{v} C] [HasPullbacks C]
    [HasCoequalizersOfInternalEqRel C] (U : C ⥤ Type w) [U.Faithful]
    [PreservesLimitsOfShape WalkingCospan U]
    (hU : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U)
    {E B : C} (p : E ⟶ B) [IsRegularEpi p] :
    DescentCategory.HasEffectiveDescent p ↔
      ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
        (hq : D.datum.act ≫ q = D.snd ≫ q),
        IsColimit (Cofork.ofπ q hq) → UniversalEffectiveEpi q :=
  DescentCategory.hasEffectiveDescent_iff_forall_isColimit_universalEffectiveEpi U hU p

/-- **Remark 3.2(f) in $\mathbf{CLS}$**: A regular epimorphism `p : E ⟶ B` in `ClosureSpaceCat.{u}`
is an effective descent morphism if and only if for every descent datum `D` for `p`, the
coequalizer `q` of `(D.datum.act, D.snd)` is a descent morphism (equivalently, a pullback-stable
regular epimorphism). -/
theorem rem_3_2_f_hasEffectiveDescent_iff_cls {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    [IsRegularEpi p] :
    DescentCategory.HasEffectiveDescent p ↔
      ∀ (D : DescentCategory p) {A : ClosureSpaceCat.{u}} (q : D.obj.left ⟶ A)
        (hq : D.datum.act ≫ q = D.snd ≫ q),
        IsColimit (Cofork.ofπ q hq) → DescentCategory.IsDescentMorphism q := by
  rw [rem_3_2_f_hasEffectiveDescent_iff ClosureSpaceCat.forget.{u}
    (fun _ _ _ _ _ ↦ inferInstance) p]
  refine ⟨fun h D A q hq hc ↦ ?_, fun h D A q hq hc ↦ ?_⟩
  · exact (DescentCategory.isDescentMorphism_iff_universalEffectiveEpi q).mpr (h D q hq hc)
  · exact (DescentCategory.isDescentMorphism_iff_universalEffectiveEpi q).mp (h D q hq hc)

end GeneralDescentRemarks

/-! ### Section 4: Descent for closure spaces and effective descent in $\mathbf{FCLS}$ -/

section FiniteClosureDescent

/-- The closure space `E' = (E, str')` sharing the underlying carrier of
`E : ClosureSpaceCat.{u}`. -/
def ClosureSpaceCat.withStr (E : ClosureSpaceCat.{u}) (str' : ClosureSpace E) :
    ClosureSpaceCat.{u} :=
  @ClosureSpaceCat.of E str'

@[simp]
lemma ClosureSpaceCat.withStr_carrier (E : ClosureSpaceCat.{u}) (str' : ClosureSpace E) :
    (ClosureSpaceCat.withStr E str' : Type u) = (E : Type u) := rfl

/-- The identity map `1_E : (E, str') ⟶ E` as a morphism in `ClosureSpaceCat.{u}` when
`str' ≤ E.str` (i.e., every `E`-closed subset is `str'`-closed). -/
def ClosureSpaceCat.withStrToSelf (E : ClosureSpaceCat.{u}) {str' : ClosureSpace E}
    (hid : str' ≤ E.str) :
    ClosureSpaceCat.withStr E str' ⟶ E :=
  @ClosureMap.mk (ClosureSpaceCat.withStr E str') E str' E.str id (ClosureSpace.le_def.mp hid)

@[simp]
lemma ClosureSpaceCat.toFun_withStrToSelf (E : ClosureSpaceCat.{u}) {str' : ClosureSpace E}
    (hid : str' ≤ E.str) :
    ClosureSpaceCat.toFun (ClosureSpaceCat.withStrToSelf E hid) = id := rfl

/-- **Lemma 4.1**: Let $p : E \to B$ be a morphism in $\mathbf{CLS}$ and let
$E' = (E, \mathrm{str}')$ be a closure space on the same underlying set such that
$1_E : E' \to E$ is a morphism in $\mathbf{CLS}$ (i.e., $\overline{Y}' \subseteq \overline{Y}$
for all $Y \subseteq E$). Then conditions (a)–(h) are equivalent. -/
theorem lem_4_1_tfae {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (str' : ClosureSpace E) (hid : str' ≤ E.str) :
    [ ∃ D : DescentCategory p,
        D.obj = Over.mk (ClosureSpaceCat.withStrToSelf E hid),
      ∃! D : DescentCategory p,
        D.obj = Over.mk (ClosureSpaceCat.withStrToSelf E hid),
      ∃ (_ : @IsClosureMap
          (ClosureSpaceCat.PullbackCarrier p (ClosureSpaceCat.withStrToSelf E hid ≫ p))
          (ClosureSpaceCat.withStr E str')
          (ClosureSpaceCat.pullbackObj p (ClosureSpaceCat.withStrToSelf E hid ≫ p)).str
          (ClosureSpaceCat.withStr E str').str (fun q ↦ q.1.1))
        (D : DescentCategory p)
        (hD : D.obj = Over.mk (ClosureSpaceCat.withStrToSelf E hid)),
        ∀ q : ClosureSpaceCat.PullbackCarrier p (ClosureSpaceCat.withStrToSelf E hid ≫ p),
          ClosureSpaceCat.toFun
            (D.datum.act ≫ eqToHom (congrArg Comma.left hD))
            (cast (by rw [hD]; rfl)
              (ClosureSpaceCat.toFun ((ClosureSpaceCat.isPullback_pullbackObj p
                (ClosureSpaceCat.withStrToSelf E hid ≫ p)).isoPullback.hom)
                (q : ClosureSpaceCat.pullbackObj p
                  (ClosureSpaceCat.withStrToSelf E hid ≫ p)))) =
            q.1.1,
      @IsClosureMap
        (ClosureSpaceCat.PullbackCarrier p (ClosureSpaceCat.withStrToSelf E hid ≫ p))
        (ClosureSpaceCat.withStr E str')
        (ClosureSpaceCat.pullbackObj p (ClosureSpaceCat.withStrToSelf E hid ≫ p)).str
        (ClosureSpaceCat.withStr E str').str (fun q ↦ q.1.1),
      ∀ Y : Set E,
        @ClosureSpace.closure E E.str Y ∩
          (ClosureSpaceCat.toFun p ⁻¹'
            (ClosureSpaceCat.toFun p ''
              (@ClosureSpace.closure E str'
                (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))))) ⊆
          @ClosureSpace.closure E str' Y,
      ∀ Y : Set E,
        @ClosureSpace.closure E E.str Y ∩
          (ClosureSpaceCat.toFun p ⁻¹'
            (ClosureSpaceCat.toFun p ''
              (@ClosureSpace.closure E str'
                (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))))) =
          @ClosureSpace.closure E str' Y,
      ∀ Y : Set E, @ClosureSpace.IsClosed E str' Y →
        @ClosureSpace.closure E E.str Y ∩
          (ClosureSpaceCat.toFun p ⁻¹'
            (ClosureSpaceCat.toFun p ''
              (@ClosureSpace.closure E str'
                (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))))) ⊆ Y,
      ∀ Y : Set E, @ClosureSpace.IsClosed E str' Y →
        @ClosureSpace.closure E E.str Y ∩
          (ClosureSpaceCat.toFun p ⁻¹'
            (ClosureSpaceCat.toFun p ''
              (@ClosureSpace.closure E str'
                (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))))) = Y ].TFAE := by
  let E' : ClosureSpaceCat.{u} := ClosureSpaceCat.withStr E str'
  let idToE : E' ⟶ E := ClosureSpaceCat.withStrToSelf E hid
  have hid_mono : Mono idToE := ⟨fun {Z} f g hfg ↦ ClosureSpaceCat.hom_ext fun z ↦
    congrArg (fun φ : Z ⟶ E ↦ ClosureSpaceCat.toFun φ z) hfg⟩
  let iso : ClosureSpaceCat.pullbackObj p (idToE ≫ p) ≅ pullback p (idToE ≫ p) :=
    (ClosureSpaceCat.isPullback_pullbackObj p (idToE ≫ p)).isoPullback
  have hiso_fst : iso.hom ≫ pullback.fst p (idToE ≫ p) =
      ClosureSpaceCat.pullbackObjFst p (idToE ≫ p) :=
    IsPullback.isoPullback_hom_fst _
  have hiso_inv_fst :
      iso.inv ≫ ClosureSpaceCat.pullbackObjFst p (idToE ≫ p) = pullback.fst p (idToE ≫ p) := by
    rw [← hiso_fst, Iso.inv_hom_id_assoc]
  have hact_unique : ∀ (ξ : pullback p (idToE ≫ p) ⟶ E'),
      ξ ≫ idToE = pullback.fst p (idToE ≫ p) →
      ∀ (ξ' : pullback p (idToE ≫ p) ⟶ E'),
      ξ' ≫ idToE = pullback.fst p (idToE ≫ p) → ξ = ξ' := fun ξ hξ ξ' hξ' ↦
    (cancel_mono idToE).mp (hξ.trans hξ'.symm)
  tfae_have 1 → 2 := by
    rintro ⟨D, hD⟩
    refine ⟨D, hD, fun D' hD' ↦ ?_⟩
    cases D with | mk obj datum =>
    cases D' with | mk obj' datum' =>
    dsimp at hD hD'
    subst hD hD'
    congr 1
    exact TauCeti.DescentDatum.ext (hact_unique datum'.act datum'.act_hom datum.act datum.act_hom)
  tfae_have 2 → 1 := fun h ↦ h.exists
  tfae_have 1 → 3 := by
    rintro ⟨D, hD⟩
    cases D with | mk obj datum =>
    dsimp at hD
    subst hD
    let π₁' : ClosureSpaceCat.pullbackObj p (idToE ≫ p) ⟶ E' := iso.hom ≫ datum.act
    have hπ₁_eq : ∀ q : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p),
        ClosureSpaceCat.toFun π₁' q = q.1.1 := fun q ↦ by
      have h1 : π₁' ≫ idToE = ClosureSpaceCat.pullbackObjFst p (idToE ≫ p) := by
        have hact_hom : datum.act ≫ idToE = pullback.fst p (idToE ≫ p) := datum.act_hom
        dsimp [π₁']
        rw [Category.assoc, hact_hom, hiso_fst]
      exact congrArg (fun φ : ClosureSpaceCat.pullbackObj p (idToE ≫ p) ⟶ E ↦
        ClosureSpaceCat.toFun φ q) h1
    have hπ₁_map : @IsClosureMap (ClosureSpaceCat.PullbackCarrier p (idToE ≫ p)) E'
        (ClosureSpaceCat.pullbackObj p (idToE ≫ p)).str E'.str (fun q ↦ q.1.1) := by
      have hfun : (fun q : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p) ↦ (q.1.1 : E')) =
          ClosureSpaceCat.toFun π₁' := funext fun q ↦ (hπ₁_eq q).symm
      rw [hfun]
      exact ClosureSpaceCat.toFun_isClosureMap π₁'
    refine ⟨hπ₁_map, ⟨Over.mk idToE, datum⟩, rfl, fun q ↦ ?_⟩
    have hact_id :
        datum.act ≫ eqToHom (congrArg Comma.left (rfl : Over.mk idToE = Over.mk idToE)) =
          datum.act := Category.comp_id _
    rw [hact_id]
    exact hπ₁_eq q
  tfae_have 3 → 4 := by
    rintro ⟨hπ₁, _⟩
    exact hπ₁
  tfae_have 4 → 1 := by
    intro hπ₁
    let π₁' : ClosureSpaceCat.pullbackObj p (idToE ≫ p) ⟶ E' :=
      @ClosureMap.mk (ClosureSpaceCat.pullbackObj p (idToE ≫ p)) E'
        (ClosureSpaceCat.pullbackObj p (idToE ≫ p)).str E'.str (fun q ↦ q.1.1) hπ₁
    let ξ : pullback p (idToE ≫ p) ⟶ E' := iso.inv ≫ π₁'
    have hξ_hom : ξ ≫ idToE = pullback.fst p (idToE ≫ p) := by
      have hπ₁_id : π₁' ≫ idToE = ClosureSpaceCat.pullbackObjFst p (idToE ≫ p) := by
        ext q; rfl
      dsimp [ξ]
      rw [Category.assoc, hπ₁_id, hiso_inv_fst]
    let datum : TauCeti.DescentDatum p (Over.mk idToE) :=
      { act := ξ
        act_hom := hξ_hom
        lift_act := (cancel_mono idToE).mp (by
          dsimp [Over.mk_left, Over.mk_hom]
          rw [Category.assoc, hξ_hom, pullback.lift_fst, Category.id_comp])
        act_assoc := (cancel_mono idToE).mp (by
          dsimp [Over.mk_left, Over.mk_hom]
          rw [Category.assoc, hξ_hom, pullback.lift_fst, Category.assoc, hξ_hom,
            pullback.lift_fst]) }
    exact ⟨⟨Over.mk idToE, datum⟩, rfl⟩
  have h_image_formula : ∀ Y : Set E,
      (fun q : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p) ↦ q.1.1) ''
        (@ClosureSpace.closure (ClosureSpaceCat.PullbackCarrier p (idToE ≫ p))
          (ClosureSpaceCat.pullbackObj p (idToE ≫ p)).str
          ((fun q : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p) ↦ q.1.1) ⁻¹' Y)) =
      @ClosureSpace.closure E E.str Y ∩
        (ClosureSpaceCat.toFun p ⁻¹'
          (ClosureSpaceCat.toFun p ''
            (@ClosureSpace.closure E str'
              (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))))) := by
    intro Y
    let Z : Set (ClosureSpaceCat.pullbackObj p (idToE ≫ p)) :=
      ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjFst p (idToE ≫ p)) ⁻¹' Y
    have hZ_fst :
        ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjFst p (idToE ≫ p)) '' Z = Y := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Z, ClosureSpaceCat.pullbackObjFst_apply]
      exact ⟨fun ⟨q, hq, hqy⟩ ↦ hqy ▸ hq,
        fun hy ↦ ⟨(⟨(y, y), rfl⟩ : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p)), hy, rfl⟩⟩
    have hZ_snd : ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjSnd p (idToE ≫ p)) '' Z =
        ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y) := by
      ext e'
      simp only [Set.mem_image, Set.mem_preimage, Z, ClosureSpaceCat.pullbackObjFst_apply,
        ClosureSpaceCat.pullbackObjSnd_apply]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.1.1, hq, q.2⟩
      · rintro ⟨y, hy, hye'⟩
        exact ⟨(⟨(y, e'), hye'⟩ : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p)), hy, rfl⟩
    have hclZ : @ClosureSpace.closure (ClosureSpaceCat.pullbackObj p (idToE ≫ p))
          (ClosureSpaceCat.pullbackObj p (idToE ≫ p)).str Z =
        ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjFst p (idToE ≫ p)) ⁻¹'
          @ClosureSpace.closure E E.str Y ∩
        ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjSnd p (idToE ≫ p)) ⁻¹'
          (@ClosureSpace.closure E str'
            (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))) := by
      rw [ClosureSpaceCat.closure_pullbackObj_eq p (idToE ≫ p) Z, hZ_fst, hZ_snd]
      rfl
    change ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjFst p (idToE ≫ p)) ''
      @ClosureSpace.closure (ClosureSpaceCat.pullbackObj p (idToE ≫ p))
        (ClosureSpaceCat.pullbackObj p (idToE ≫ p)).str Z = _
    rw [hclZ]
    ext e
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
      ClosureSpaceCat.pullbackObjFst_apply]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨hq1, q.1.2, hq2, q.2.symm⟩
    · rintro ⟨he1, e', he2, hpe⟩
      exact ⟨(⟨(e, e'), hpe.symm⟩ : ClosureSpaceCat.PullbackCarrier p (idToE ≫ p)),
        ⟨he1, he2⟩, rfl⟩
  tfae_have 4 ↔ 5 := by
    have h13 := ((ClosureSpaceCat.hom_tfae_cls (ClosureSpaceCat.pullbackObj p (idToE ≫ p)) E'
      (fun q ↦ q.1.1)).out 1 3)
    refine h13.trans (forall_congr' fun Y ↦ ?_)
    exact (congrArg (· ⊆ @ClosureSpace.closure E str' Y) (h_image_formula Y)).to_iff
  have h_sub_always : ∀ Y : Set E,
      @ClosureSpace.closure E str' Y ⊆
        @ClosureSpace.closure E E.str Y ∩
          (ClosureSpaceCat.toFun p ⁻¹'
            (ClosureSpaceCat.toFun p ''
              (@ClosureSpace.closure E str'
                (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))))) := by
    intro Y
    refine Set.subset_inter ((@ClosureSpace.le_iff_closure_subset E str' E.str).mp hid Y) ?_
    have h1 : @ClosureSpace.closure E str' Y ⊆
        @ClosureSpace.closure E str' (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y)) :=
      @ClosureSpace.closure_mono E str' _ _ (Set.subset_preimage_image (ClosureSpaceCat.toFun p) Y)
    exact h1.trans (Set.subset_preimage_image (ClosureSpaceCat.toFun p) _)
  tfae_have 5 → 6 := fun h Y ↦ Set.Subset.antisymm (h Y) (h_sub_always Y)
  tfae_have 6 → 5 := fun h Y ↦ (h Y).subset
  tfae_have 5 → 7 := fun h Y hY ↦ by
    have hcl : @ClosureSpace.closure E str' Y = Y := @ClosureSpace.IsClosed.closure_eq E str' Y hY
    simpa only [hcl] using h Y
  tfae_have 7 → 5 := by
    intro h Y
    let Y' : Set E := @ClosureSpace.closure E str' Y
    have hY' : @ClosureSpace.IsClosed E str' Y' := @ClosureSpace.isClosed_closure E str' Y
    have h1 : @ClosureSpace.closure E E.str Y ⊆ @ClosureSpace.closure E E.str Y' :=
      @ClosureSpace.closure_mono E E.str Y Y' (@ClosureSpace.subset_closure E str' Y)
    have h2 : @ClosureSpace.closure E str'
          (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y)) ⊆
        @ClosureSpace.closure E str'
          (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y')) :=
      @ClosureSpace.closure_mono E str' _ _
        (Set.preimage_mono (Set.image_mono (@ClosureSpace.subset_closure E str' Y)))
    exact (Set.inter_subset_inter h1 (Set.preimage_mono (Set.image_mono h2))).trans (h Y' hY')
  tfae_have 7 → 8 := fun h Y hY ↦ by
    refine Set.Subset.antisymm (h Y hY) ?_
    have hcl : @ClosureSpace.closure E str' Y = Y := @ClosureSpace.IsClosed.closure_eq E str' Y hY
    simpa only [hcl] using h_sub_always Y
  tfae_have 8 → 7 := fun h Y hY ↦ (h Y hY).subset
  tfae_finish

/-- **Lemma 4.2 (part 1)**: Under the equivalent conditions of Lemma 4.1, suppose both $p : E \to B$
and $p' = 1_E \circ p : E' \to B$ are regular epimorphisms in $\mathbf{CLS}$. Then for every
$Y \in \mathcal{C}_{E'} \setminus \mathcal{C}_E$, the set
$Y^* = \overline{p^{-1}(p(Y))}'$ satisfies $Y \subset Y^*$ and
$Y^* \in \mathcal{C}_{E'} \setminus \mathcal{C}_E$. -/
theorem lem_4_2_strictly_larger_closed {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (str' : ClosureSpace E) (hid : str' ≤ E.str)
    (h41 : ∃ D : DescentCategory p,
      D.obj = Over.mk (ClosureSpaceCat.withStrToSelf E hid))
    (hreg : IsRegularEpi p)
    (hreg' : IsRegularEpi (ClosureSpaceCat.withStrToSelf E hid ≫ p))
    {Y : Set E} (hY' : @ClosureSpace.IsClosed E str' Y)
    (hYn : ¬ @ClosureSpace.IsClosed E E.str Y) :
    let Ystar : Set E :=
      @ClosureSpace.closure E str' (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))
    Y ⊂ Ystar ∧ @ClosureSpace.IsClosed E str' Ystar ∧ ¬ @ClosureSpace.IsClosed E E.str Ystar := by
  dsimp only
  let Ystar : Set E :=
    @ClosureSpace.closure E str' (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))
  have hY_sub_pre : Y ⊆ ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y) :=
    Set.subset_preimage_image (ClosureSpaceCat.toFun p) Y
  have hY_le_Ystar : Y ⊆ Ystar :=
    hY_sub_pre.trans (@ClosureSpace.subset_closure E str' _)
  have hY_lt_Ystar : Y ⊂ Ystar := by
    refine ssubset_iff_subset_ne.mpr ⟨hY_le_Ystar, fun heq ↦ hYn ?_⟩
    have hY_eq_pre : Y = ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y) := by
      refine Set.Subset.antisymm hY_sub_pre ?_
      calc ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y)
        _ ⊆ Ystar := @ClosureSpace.subset_closure E str' _
        _ = Y := heq.symm
    have himg_closed : ClosureSpace.IsClosed (ClosureSpaceCat.toFun p '' Y) := by
      have h1 := ((ClosureSpaceCat.isRegularEpi_iff_cls
        (ClosureSpaceCat.withStrToSelf E hid ≫ p)).mp hreg').2 (ClosureSpaceCat.toFun p '' Y)
      change ClosureSpace.IsClosed (ClosureSpaceCat.toFun p '' Y) ↔
        @ClosureSpace.IsClosed E str'
          (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y)) at h1
      rw [← hY_eq_pre] at h1
      exact h1.mpr hY'
    have h2 := ((ClosureSpaceCat.isRegularEpi_iff_cls p).mp hreg).2 (ClosureSpaceCat.toFun p '' Y)
    rw [← hY_eq_pre] at h2
    exact h2.mp himg_closed
  have hYstar_closed' : @ClosureSpace.IsClosed E str' Ystar :=
    @ClosureSpace.isClosed_closure E str' _
  have hYstar_not_closed : ¬ @ClosureSpace.IsClosed E E.str Ystar := by
    intro hYstar_closed
    have hcl_sub : @ClosureSpace.closure E E.str Y ⊆ Ystar :=
      @ClosureSpace.closure_minimal E E.str Y Ystar hY_le_Ystar hYstar_closed
    have htfae := lem_4_1_tfae.{u} p str' hid
    have hh := (htfae.out 1 8).mp h41
    have hcond_h := hh Y hY'
    have hcl_eq_Y : @ClosureSpace.closure E E.str Y = Y := by
      refine Set.Subset.antisymm ?_ (@ClosureSpace.subset_closure E E.str Y)
      calc @ClosureSpace.closure E E.str Y
        _ = @ClosureSpace.closure E E.str Y ∩ Ystar := (Set.inter_eq_left.mpr hcl_sub).symm
        _ ⊆ @ClosureSpace.closure E E.str Y ∩
              (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Ystar)) :=
            Set.inter_subset_inter_right _
              (Set.subset_preimage_image (ClosureSpaceCat.toFun p) Ystar)
        _ = Y := hcond_h
    exact hYn ((@ClosureSpace.isClosed_iff_closure_eq E E.str Y).mpr hcl_eq_Y)
  exact ⟨hY_lt_Ystar, hYstar_closed', hYstar_not_closed⟩

/-- **Lemma 4.2 (part 2)**: Under the hypotheses of Lemma 4.2, if $\mathcal{C}_{E'} \neq
\mathcal{C}_E$, then the underlying set $E$ is infinite. -/
theorem lem_4_2_infinite_of_ne {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (str' : ClosureSpace E) (hid : str' ≤ E.str)
    (h41 : ∃ D : DescentCategory p,
      D.obj = Over.mk (ClosureSpaceCat.withStrToSelf E hid))
    (hreg : IsRegularEpi p)
    (hreg' : IsRegularEpi (ClosureSpaceCat.withStrToSelf E hid ≫ p))
    (hne : str' ≠ E.str) : Infinite E := by
  have hex₀ : ∃ Y₀ : Set E,
      @ClosureSpace.IsClosed E str' Y₀ ∧ ¬ @ClosureSpace.IsClosed E E.str Y₀ := by
    by_contra hall
    push Not at hall
    apply hne
    refine ClosureSpace.ext fun Y ↦ ⟨hall Y, fun hY ↦ hid Y hY⟩
  obtain ⟨Y₀, hY₀', hY₀n⟩ := hex₀
  let step : Set E → Set E := fun Y ↦
    @ClosureSpace.closure E str' (ClosureSpaceCat.toFun p ⁻¹' (ClosureSpaceCat.toFun p '' Y))
  let chain : ℕ → Set E := Nat.rec Y₀ (fun _ ih ↦ step ih)
  have hchain_props : ∀ n : ℕ,
      @ClosureSpace.IsClosed E str' (chain n) ∧
        ¬ @ClosureSpace.IsClosed E E.str (chain n) ∧
        chain n ⊂ chain (n + 1) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hlt, _, _⟩ :=
        lem_4_2_strictly_larger_closed p str' hid h41 hreg hreg' hY₀' hY₀n
      exact ⟨hY₀', hY₀n, hlt⟩
    | succ n ih =>
      rcases ih with ⟨hcl_n, hcln_n, _⟩
      obtain ⟨_, hcl'_succ, hcln_succ⟩ :=
        lem_4_2_strictly_larger_closed p str' hid h41 hreg hreg' hcl_n hcln_n
      obtain ⟨hlt_succ, _, _⟩ :=
        lem_4_2_strictly_larger_closed p str' hid h41 hreg hreg' hcl'_succ hcln_succ
      exact ⟨hcl'_succ, hcln_succ, hlt_succ⟩
  have hchain_strictMono : StrictMono chain :=
    strictMono_nat_of_lt_succ fun n ↦ (hchain_props n).2.2
  have h_inf_set : Infinite (Set E) := Infinite.of_injective chain hchain_strictMono.injective
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  have _ : Finite E := hfin
  exact (not_finite_iff_infinite.mpr h_inf_set) inferInstance

/-- Object property selecting closure spaces with finite underlying sets. -/
def isFiniteClosureSpace : ObjectProperty ClosureSpaceCat.{u} :=
  fun X ↦ Finite X

/-- The category $\mathbf{FCLS}$ of finite closure spaces, defined as the full subcategory of
$\mathbf{CLS}$ on closure spaces with finite underlying sets. -/
abbrev FinClosureSpaceCat : Type (u + 1) :=
  isFiniteClosureSpace.{u}.FullSubcategory

instance : isFiniteClosureSpace.{u}.IsClosedUnderIsomorphisms where
  of_iso := fun {X _} e hX ↦
    have _ : Finite X := hX
    Finite.of_equiv X (ClosureSpaceCat.forget.mapIso e).toEquiv

instance : isFiniteClosureSpace.{u}.IsClosedUnderLimitsOfShape WalkingCospan := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have hfin_sec : Finite (F ⋙ ClosureSpaceCat.forget.{u}).sections := by
    have _ : ∀ j : WalkingCospan, Finite ((F ⋙ ClosureSpaceCat.forget.{u}).obj j) := hF
    infer_instance
  have hfin_lim : Finite (limit (F ⋙ ClosureSpaceCat.forget.{u})) :=
    Finite.of_equiv _ (Types.limitEquivSections (F ⋙ ClosureSpaceCat.forget.{u})).symm
  exact Finite.of_equiv _
    (preservesLimitIso ClosureSpaceCat.forget.{u} F).symm.toEquiv

instance : isFiniteClosureSpace.{u}.IsClosedUnderColimitsOfShape WalkingParallelPair := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have _ : ∀ j : WalkingParallelPair, Finite ((F ⋙ ClosureSpaceCat.forget.{u}).obj j) := hF
  let φ : (Σ j : WalkingParallelPair, (F ⋙ ClosureSpaceCat.forget.{u}).obj j) →
      colimit (F ⋙ ClosureSpaceCat.forget.{u}) :=
    fun ⟨j, x⟩ ↦ colimit.ι (F ⋙ ClosureSpaceCat.forget.{u}) j x
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit (F ⋙ ClosureSpaceCat.forget.{u})) y
    exact ⟨⟨j, x⟩, rfl⟩
  have hfin_colim : Finite (colimit (F ⋙ ClosureSpaceCat.forget.{u})) :=
    Finite.of_surjective φ hφ_surj
  exact Finite.of_equiv _
    (preservesColimitIso ClosureSpaceCat.forget.{u} F).symm.toEquiv

private lemma isRegularEpi_of_isIso_comp {C : Type u} [Category.{v} C] {X Y Z : C}
    (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) [hg : IsRegularEpi g] :
    IsRegularEpi (f ≫ g) := by
  obtain ⟨⟨W, a, b, hw, hc⟩⟩ := hg
  have hw' : (a ≫ inv f) ≫ (f ≫ g) = (b ≫ inv f) ≫ (f ≫ g) := by
    rw [Category.assoc, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id_assoc, hw]
  let c' (s : Cofork (a ≫ inv f) (b ≫ inv f)) : Cofork a b :=
    Cofork.ofπ (inv f ≫ s.π) (by
      have hs := s.condition
      simpa [Category.assoc] using hs)
  refine ⟨⟨W, a ≫ inv f, b ≫ inv f, hw', ?_⟩⟩
  refine Cofork.IsColimit.mk _
    (fun s ↦ hc.desc (c' s))
    (fun s ↦ by
      have hfac : g ≫ hc.desc (c' s) = inv f ≫ s.π :=
        hc.fac (c' s) WalkingParallelPair.one
      change (f ≫ g) ≫ hc.desc (c' s) = s.π
      rw [Category.assoc, hfac, IsIso.hom_inv_id_assoc])
    (fun s m hm ↦ hc.uniq (c' s) m (by
      have hm' : (f ≫ g) ≫ m = s.π := hm
      have hg : g ≫ m = inv f ≫ s.π := by
        rw [← hm', ← Category.assoc, IsIso.inv_hom_id_assoc]
      rintro (_ | _)
      · dsimp [Cofork.ofπ, c']
        rw [Category.assoc, hg]
      · dsimp [Cofork.ofπ, c']
        exact hg))

private lemma isRegularEpi_of_comp_isIso {C : Type u} [Category.{v} C] {X Y Z : C}
    (f : X ⟶ Y) [hf : IsRegularEpi f] (g : Y ⟶ Z) [IsIso g] :
    IsRegularEpi (f ≫ g) := by
  obtain ⟨⟨W, a, b, hw, hc⟩⟩ := hf
  have hw' : a ≫ (f ≫ g) = b ≫ (f ≫ g) := by
    rw [← Category.assoc, hw, Category.assoc]
  refine ⟨⟨W, a, b, hw', ?_⟩⟩
  refine Cofork.IsColimit.mk _
    (fun s ↦ inv g ≫ hc.desc (Cofork.ofπ s.π s.condition))
    (fun s ↦ by
      have hfac : f ≫ hc.desc (Cofork.ofπ s.π s.condition) = s.π :=
        hc.fac _ WalkingParallelPair.one
      change (f ≫ g) ≫ inv g ≫ hc.desc (Cofork.ofπ s.π s.condition) = s.π
      rw [Category.assoc, IsIso.hom_inv_id_assoc, hfac])
    (fun s m hm ↦ by
      have hm' : (f ≫ g) ≫ m = s.π := hm
      have huniq : g ≫ m = hc.desc (Cofork.ofπ s.π s.condition) :=
        hc.uniq (Cofork.ofπ s.π s.condition) (g ≫ m) (by
          rintro (_ | _)
          · change (a ≫ f) ≫ (g ≫ m) = a ≫ s.π
            rw [Category.assoc, ← Category.assoc f, hm']
          · change f ≫ (g ≫ m) = s.π
            rw [← Category.assoc, hm'])
      rw [← huniq, IsIso.inv_hom_id_assoc])

/-- **Theorem 4.3**: Every descent morphism in the category $\mathbf{FCLS}$ of finite closure
spaces is an effective descent morphism. -/
theorem every_isDescentMorphism_hasEffectiveDescent_fincls
    {E B : FinClosureSpaceCat.{u}} (p : E ⟶ B)
    (hp : DescentCategory.IsDescentMorphism p) :
    DescentCategory.HasEffectiveDescent p := by
  refine (rem_3_2_e_forall_isDescentMorphism_hasEffectiveDescent_iff
    (C := FinClosureSpaceCat.{u})).mpr ?_ p hp
  intro E B p hp D A q hq hc α hcomm hα
  let ι : FinClosureSpaceCat.{u} ⥤ ClosureSpaceCat.{u} := isFiniteClosureSpace.{u}.ι
  let U : FinClosureSpaceCat.{u} ⥤ Type u := ι ⋙ ClosureSpaceCat.forget.{u}
  have hp_reg_fin : IsRegularEpi p :=
    (rem_3_2_d_isDescentMorphism_iff p).mp hp (IsPullback.id_vert p)
  have hp_reg : IsRegularEpi (ι.map p) := by
    have : EffectiveEpi p := inferInstance
    let hc_p := isColimitCoforkOfEffectiveEpi p _ (pullback.isLimit p p)
    let hc_ιp := isColimitCoforkMapOfIsColimit ι (pullback.condition (f := p) (g := p)) hc_p
    exact ⟨⟨⟨_, ι.map (pullback.fst p p), ι.map (pullback.snd p p),
      by rw [← ι.map_comp, pullback.condition, ι.map_comp], hc_ιp⟩⟩⟩
  have hp_surj : Function.Surjective (ClosureSpaceCat.toFun (ι.map p)) :=
    ((ClosureSpaceCat.isRegularEpi_iff_cls (ι.map p)).mp hp_reg).1
  have hq_reg : IsRegularEpi (ι.map q) := by
    let hc_ιq := isColimitCoforkMapOfIsColimit ι hq hc
    exact ⟨⟨⟨_, ι.map D.datum.act, ι.map D.snd,
      by rw [← ι.map_comp, hq, ι.map_comp], hc_ιq⟩⟩⟩
  have : IsIso (ι.map α) := ι.map_isIso α
  have hqα_reg : IsRegularEpi (ι.map q ≫ ι.map α) :=
    isRegularEpi_of_comp_isIso (ι.map q) (ι.map α)
  have hγp_reg : IsRegularEpi (ι.map D.obj.hom ≫ ι.map p) := by
    have hmap : ι.map q ≫ ι.map α = ι.map D.obj.hom ≫ ι.map p := by
      rw [← ι.map_comp, hcomm, ι.map_comp]
    rwa [← hmap]
  have hγp_surj : Function.Surjective (ClosureSpaceCat.toFun (ι.map D.obj.hom ≫ ι.map p)) :=
    ((ClosureSpaceCat.isRegularEpi_iff_cls (ι.map D.obj.hom ≫ ι.map p)).mp hγp_reg).1
  have hγ_surj : Function.Surjective (ClosureSpaceCat.toFun (ι.map D.obj.hom)) := by
    intro e
    obtain ⟨c, hc_eq⟩ := hγp_surj (ClosureSpaceCat.toFun (ι.map p) e)
    let hpb_ι : IsPullback (ι.map (pullback.fst p (D.obj.hom ≫ p)))
        (ι.map (pullback.snd p (D.obj.hom ≫ p))) (ι.map p) (ι.map D.obj.hom ≫ ι.map p) := by
      rw [← ι.map_comp]
      exact (IsPullback.of_hasPullback p (D.obj.hom ≫ p)).map ι
    let q0 : ClosureSpaceCat.PullbackCarrier (ι.map p) (ι.map D.obj.hom ≫ ι.map p) :=
      ⟨(e, c), hc_eq.symm⟩
    let e_pb : ι.obj (pullback p (D.obj.hom ≫ p)) :=
      ClosureSpaceCat.toFun hpb_ι.isoPullback.inv
        (ClosureSpaceCat.toFun
          ((ClosureSpaceCat.isPullback_pullbackObj (ι.map p)
            (ι.map D.obj.hom ≫ ι.map p)).isoPullback.hom) q0)
    refine ⟨ClosureSpaceCat.toFun (ι.map D.datum.act) e_pb, ?_⟩
    have hact_fst :
        ι.map D.datum.act ≫ ι.map D.obj.hom = ι.map (pullback.fst p (D.obj.hom ≫ p)) := by
      rw [← ι.map_comp, D.datum.act_hom]
    have h1 : ClosureSpaceCat.toFun (ι.map D.obj.hom)
        (ClosureSpaceCat.toFun (ι.map D.datum.act) e_pb) =
        ClosureSpaceCat.toFun (ι.map (pullback.fst p (D.obj.hom ≫ p))) e_pb :=
      congrArg (fun φ : ι.obj (pullback p (D.obj.hom ≫ p)) ⟶ ι.obj E ↦
        ClosureSpaceCat.toFun φ e_pb) hact_fst
    have h2 : hpb_ι.isoPullback.inv ≫ ι.map (pullback.fst p (D.obj.hom ≫ p)) =
        pullback.fst (ι.map p) (ι.map D.obj.hom ≫ ι.map p) := by
      calc hpb_ι.isoPullback.inv ≫ ι.map (pullback.fst p (D.obj.hom ≫ p))
        _ = hpb_ι.isoPullback.inv ≫ hpb_ι.isoPullback.hom ≫
              pullback.fst (ι.map p) (ι.map D.obj.hom ≫ ι.map p) := by
            rw [hpb_ι.isoPullback_hom_fst]
        _ = pullback.fst (ι.map p) (ι.map D.obj.hom ≫ ι.map p) := Iso.inv_hom_id_assoc _ _
    have h3 : (ClosureSpaceCat.isPullback_pullbackObj (ι.map p)
        (ι.map D.obj.hom ≫ ι.map p)).isoPullback.hom ≫
        pullback.fst (ι.map p) (ι.map D.obj.hom ≫ ι.map p) =
        ClosureSpaceCat.pullbackObjFst (ι.map p) (ι.map D.obj.hom ≫ ι.map p) :=
      IsPullback.isoPullback_hom_fst _
    have hcomp :
        (ClosureSpaceCat.isPullback_pullbackObj (ι.map p)
          (ι.map D.obj.hom ≫ ι.map p)).isoPullback.hom ≫
        hpb_ι.isoPullback.inv ≫ ι.map (pullback.fst p (D.obj.hom ≫ p)) =
        ClosureSpaceCat.pullbackObjFst (ι.map p) (ι.map D.obj.hom ≫ ι.map p) := by
      rw [h2, h3]
    rw [h1]
    exact congrArg (fun φ : ClosureSpaceCat.pullbackObj (ι.map p) (ι.map D.obj.hom ≫ ι.map p) ⟶
      ι.obj E ↦ ClosureSpaceCat.toFun φ q0) hcomp
  have hγ_inj : Function.Injective (ClosureSpaceCat.toFun (ι.map D.obj.hom)) := by
    intro c₁ c₂ hceq
    have hq_eq : ClosureSpaceCat.toFun (ι.map q) c₁ = ClosureSpaceCat.toFun (ι.map q) c₂ := by
      have hα_iso : IsIso (ClosureSpaceCat.forget.map (ι.map α)) :=
        ClosureSpaceCat.forget.map_isIso (ι.map α)
      have hp_c : ClosureSpaceCat.toFun (ι.map D.obj.hom ≫ ι.map p) c₁ =
          ClosureSpaceCat.toFun (ι.map D.obj.hom ≫ ι.map p) c₂ := by
        simp [hceq]
      have hqα_c : ClosureSpaceCat.toFun (ι.map q ≫ ι.map α) c₁ =
          ClosureSpaceCat.toFun (ι.map q ≫ ι.map α) c₂ := by
        have hmap : ι.map q ≫ ι.map α = ι.map D.obj.hom ≫ ι.map p := by
          rw [← ι.map_comp, hcomm, ι.map_comp]
        rwa [hmap]
      exact ((isIso_iff_bijective (ClosureSpaceCat.forget.map (ι.map α))).mp hα_iso).1 hqα_c
    have hrel_U : IsInternalEqRel (U.map D.datum.act) (U.map D.snd) := by
      let sqR := (IsPullback.of_hasPullback p (D.obj.hom ≫ p)).map U
      let δ := pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp)
      refine (isInternalEqRel_iff (U.map D.datum.act) (U.map D.snd)).mpr ⟨?_,
        ⟨U.map δ, by rw [← U.map_comp, D.datum.lift_act, U.map_id],
          by rw [← U.map_comp, DescentCategory.snd_def, pullback.lift_snd, U.map_id]⟩,
        ⟨U.map D.symmIso.hom, by rw [← U.map_comp, D.symmIso_hom_comp_act],
          by rw [← U.map_comp, D.symmIso_hom_comp_snd]⟩, ?_⟩
      · intro W u v hu₁ hu₂
        refine sqR.hom_ext ?_ (by simpa only [DescentCategory.snd_def] using hu₂)
        rw [← D.datum.act_hom, U.map_comp, ← Category.assoc, hu₁, Category.assoc]
      · intro W a b hab
        obtain ⟨μ, hμ₁, hμ₂⟩ := D.isInternalEqRel.trans
          (pullback.fst D.snd D.datum.act) (pullback.snd D.snd D.datum.act) pullback.condition
        let sqTr := (IsPullback.of_hasPullback D.snd D.datum.act).map U
        refine ⟨sqTr.lift a b hab ≫ U.map μ, ?_, ?_⟩
        · rw [Category.assoc, ← U.map_comp, hμ₁, U.map_comp, ← Category.assoc, sqTr.lift_fst]
        · rw [Category.assoc, ← U.map_comp, hμ₂, U.map_comp, ← Category.assoc, sqTr.lift_snd]
    obtain ⟨Q₀, q₀, hkp₀⟩ := Types.isBarrExact.exists_isKernelPair hrel_U
    let hcUq := isColimitCoforkMapOfIsColimit U hq hc
    have hq₀_eq : q₀ c₁ = q₀ c₂ := by
      have hfac : U.map q ≫ hcUq.desc (Cofork.ofπ q₀ hkp₀.w) = q₀ :=
        Cofork.IsColimit.π_desc hcUq
      rw [← hfac]
      exact congrArg (hcUq.desc (Cofork.ofπ q₀ hkp₀.w)) hq_eq
    let cCone : PullbackCone q₀ q₀ :=
      PullbackCone.mk (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ c₁)
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ c₂) (by ext; exact hq₀_eq)
    let z : U.obj (pullback p (D.obj.hom ≫ p)) := hkp₀.isLimit.lift cCone ⟨⟩
    have hz₁ : U.map D.datum.act z = c₁ :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ U.obj D.obj.left ↦ φ ⟨⟩)
        (hkp₀.isLimit.fac cCone WalkingCospan.left)
    have hz₂ : U.map D.snd z = c₂ :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ U.obj D.obj.left ↦ φ ⟨⟩)
        (hkp₀.isLimit.fac cCone WalkingCospan.right)
    let δ := pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp)
    let sqR := (IsPullback.of_hasPullback p (D.obj.hom ≫ p)).map U
    have hz_hom : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ z) =
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ U.map δ c₂) := by
      refine sqR.hom_ext ?_ ?_
      · ext ⟨⟩
        have h1 : (U.map (pullback.fst p (D.obj.hom ≫ p))) z =
            ClosureSpaceCat.toFun (ι.map D.obj.hom) c₁ := by
          have haU : U.map D.datum.act ≫ U.map D.obj.hom =
              U.map (pullback.fst p (D.obj.hom ≫ p)) := by
            rw [← U.map_comp, D.datum.act_hom]
          rw [← haU]
          exact congrArg (U.map D.obj.hom) hz₁
        have h2 : (U.map (pullback.fst p (D.obj.hom ≫ p))) (U.map δ c₂) =
            ClosureSpaceCat.toFun (ι.map D.obj.hom) c₂ := by
          have hdU : U.map δ ≫ U.map (pullback.fst p (D.obj.hom ≫ p)) = U.map D.obj.hom := by
            rw [← U.map_comp, pullback.lift_fst]
          exact congrArg (fun φ : U.obj D.obj.left ⟶ U.obj E ↦ φ c₂) hdU
        exact h1.trans (hceq.trans h2.symm)
      · ext ⟨⟩
        have h2 : (U.map (pullback.snd p (D.obj.hom ≫ p))) (U.map δ c₂) = c₂ := by
          have hdU : U.map δ ≫ U.map (pullback.snd p (D.obj.hom ≫ p)) = 𝟙 (U.obj D.obj.left) := by
            rw [← U.map_comp, pullback.lift_snd, U.map_id]
          exact congrArg (fun φ : U.obj D.obj.left ⟶ U.obj D.obj.left ↦ φ c₂) hdU
        exact hz₂.trans h2.symm
    have hz_eq : z = U.map δ c₂ :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ U.obj (pullback p (D.obj.hom ≫ p)) ↦ φ ⟨⟩) hz_hom
    have hlift : U.map δ ≫ U.map D.datum.act = 𝟙 (U.obj D.obj.left) := by
      rw [← U.map_comp, D.datum.lift_act, U.map_id]
    have hact_δ : U.map D.datum.act (U.map δ c₂) = c₂ :=
      congrArg (fun φ : U.obj D.obj.left ⟶ U.obj D.obj.left ↦ φ c₂) hlift
    rw [← hz₁, hz_eq, hact_δ]
  let E₀ : ClosureSpaceCat.{u} := ι.obj E
  let B₀ : ClosureSpaceCat.{u} := ι.obj B
  let C₀ : ClosureSpaceCat.{u} := ι.obj D.obj.left
  let p₀ : E₀ ⟶ B₀ := ι.map p
  let γ : C₀ ⟶ E₀ := ι.map D.obj.hom
  let eEquiv : E₀ ≃ C₀ := (Equiv.ofBijective (ClosureSpaceCat.toFun γ) ⟨hγ_inj, hγ_surj⟩).symm
  have he_right : ∀ x : E₀, ClosureSpaceCat.toFun γ (eEquiv x) = x :=
    (Equiv.ofBijective (ClosureSpaceCat.toFun γ) ⟨hγ_inj, hγ_surj⟩).apply_symm_apply
  have he_left : ∀ c : C₀, eEquiv (ClosureSpaceCat.toFun γ c) = c :=
    (Equiv.ofBijective (ClosureSpaceCat.toFun γ) ⟨hγ_inj, hγ_surj⟩).symm_apply_apply
  let str' : ClosureSpace E₀ := ClosureSpace.induced eEquiv C₀.str
  let E' : ClosureSpaceCat.{u} := ClosureSpaceCat.withStr E₀ str'
  let eHom : E' ⟶ C₀ := @ClosureMap.mk E' C₀ str' C₀.str eEquiv (fun s hs ↦ ⟨s, hs, rfl⟩)
  let eInv : C₀ ⟶ E' :=
    @ClosureMap.mk C₀ E' C₀.str str' (fun c : C₀ ↦ (@ClosureSpaceCat.toFun C₀ E₀ γ c : E'))
      (fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := hs
        convert ht using 1
        ext c
        exact (congrArg (· ∈ t) (he_left c)).to_iff)
  let eIso : E' ≅ C₀ :=
    { hom := eHom
      inv := eInv
      hom_inv_id := ClosureSpaceCat.hom_ext fun x ↦ he_right x
      inv_hom_id := ClosureSpaceCat.hom_ext fun c ↦ he_left c }
  have hid : str' ≤ E₀.str := by
    intro s hs
    have h := ClosureSpaceCat.toFun_isClosureMap (eIso.hom ≫ γ) s hs
    have hfun : ClosureSpaceCat.toFun (eIso.hom ≫ γ) = id := funext fun x ↦ he_right x
    rwa [hfun] at h
  let idToE : E' ⟶ E₀ := ClosureSpaceCat.withStrToSelf E₀ hid
  have hidToE_eq : idToE = eIso.hom ≫ γ := ClosureSpaceCat.hom_ext fun x ↦ (he_right x).symm
  have hγ_eq : γ = eIso.inv ≫ idToE := by rw [hidToE_eq, Iso.inv_hom_id_assoc]
  have hid_mono : Mono idToE := ⟨fun {Z} f g hfg ↦ ClosureSpaceCat.hom_ext fun z ↦
    congrArg (fun φ : Z ⟶ E₀ ↦ ClosureSpaceCat.toFun φ z) hfg⟩
  let hpbD : IsPullback (ι.map (pullback.fst p (D.obj.hom ≫ p)))
      (ι.map (pullback.snd p (D.obj.hom ≫ p))) p₀ (γ ≫ p₀) := by
    rw [← ι.map_comp]
    exact (IsPullback.of_hasPullback p (D.obj.hom ≫ p)).map ι
  let toPbD : pullback p₀ (idToE ≫ p₀) ⟶ ι.obj (pullback p (D.obj.hom ≫ p)) :=
    hpbD.lift (pullback.fst p₀ (idToE ≫ p₀)) (pullback.snd p₀ (idToE ≫ p₀) ≫ eIso.hom)
      (by rw [pullback.condition, Category.assoc, ← Category.assoc eIso.hom, ← hidToE_eq])
  let ξ₀ : pullback p₀ (idToE ≫ p₀) ⟶ E' := toPbD ≫ ι.map D.datum.act ≫ eIso.inv
  have hξ₀_hom : ξ₀ ≫ idToE = pullback.fst p₀ (idToE ≫ p₀) := by
    calc ξ₀ ≫ idToE
      _ = toPbD ≫ ι.map D.datum.act ≫ (eIso.inv ≫ idToE) := by simp [ξ₀, Category.assoc]
      _ = toPbD ≫ (ι.map D.datum.act ≫ γ) := by rw [← hγ_eq]
      _ = toPbD ≫ ι.map (pullback.fst p (D.obj.hom ≫ p)) := by
          rw [← ι.map_comp, D.datum.act_hom]
      _ = pullback.fst p₀ (idToE ≫ p₀) := hpbD.lift_fst _ _ _
  let datum₀ : TauCeti.DescentDatum p₀ (Over.mk idToE) :=
    { act := ξ₀
      act_hom := hξ₀_hom
      lift_act := (cancel_mono idToE).mp (by
        dsimp [Over.mk_left, Over.mk_hom]
        rw [Category.assoc, hξ₀_hom, pullback.lift_fst, Category.id_comp])
      act_assoc := (cancel_mono idToE).mp (by
        dsimp [Over.mk_left, Over.mk_hom]
        rw [Category.assoc, hξ₀_hom, pullback.lift_fst, Category.assoc, hξ₀_hom,
          pullback.lift_fst]) }
  have hp'_reg : IsRegularEpi (idToE ≫ p₀) := by
    rw [hidToE_eq, Category.assoc]
    have : IsIso eIso.hom := eIso.isIso_hom
    exact isRegularEpi_of_isIso_comp eIso.hom (γ ≫ p₀)
  have hstr_eq : str' = E₀.str := by
    by_contra hne
    have hinf : Infinite E₀ :=
      lem_4_2_infinite_of_ne p₀ str' hid ⟨⟨Over.mk idToE, datum₀⟩, rfl⟩
        hp_reg hp'_reg hne
    exact (not_finite_iff_infinite.mpr hinf) E.property
  have hidToE_iso : IsIso idToE := by
    let invHom : E₀ ⟶ E' :=
      @ClosureMap.mk E₀ E' E₀.str str' id (fun s hs ↦ by
        change @ClosureSpace.IsClosed E₀ str' s at hs
        rwa [hstr_eq] at hs)
    refine ⟨⟨invHom, ClosureSpaceCat.hom_ext fun _ ↦ rfl, ClosureSpaceCat.hom_ext fun _ ↦ rfl⟩⟩
  have : IsIso eIso.inv := eIso.symm.isIso_hom
  have hγ_iso : IsIso γ := by
    rw [hγ_eq]
    infer_instance
  exact isIso_of_reflects_iso D.obj.hom ι

end FiniteClosureDescent

end Papers.arxiv_2310_16636
