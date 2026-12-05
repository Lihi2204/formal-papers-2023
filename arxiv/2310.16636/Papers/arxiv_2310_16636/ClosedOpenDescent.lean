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
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Effective Descent for Surjective Closed and Open Maps

Formalizes Sections 6 and 7 of George Janelidze and Manuela Sobral, *"Strict monadic topology II:
descent for closure spaces"* (`arXiv:2310.16636v1`):

- **Section 6**:
  - Theorem 6.1 (`hasEffectiveDescent_of_faithful_exact_coequalizer`,
    `ClosureSpaceCat.hasEffectiveDescent_of_exact_coequalizer_cls`): any pullback-stable class of
    regular epimorphisms closed under `U`-exact coequalizers consists of effective descent
    morphisms.
  - Proposition 6.2 (`ClosureSpaceCat.closedMaps_isStableUnderBaseChange`,
    `ClosureSpaceCat.surjectiveClosedMaps_isStableUnderBaseChange`): pullback stability of closed
    maps and surjective closed maps in $\mathbf{CLS}$.
  - Proposition 6.3 (`ClosureSpaceCat.surjectiveOpenMaps_isStableUnderBaseChange`): pullback
    stability of surjective open maps in $\mathbf{CLS}$.
  - Proposition 6.4 (`ClosureSpaceCat.surjectiveClosedMaps_closed_under_exact_coequalizer`,
    `ClosureSpaceCat.surjectiveOpenMaps_closed_under_exact_coequalizer`): both classes are closed
    under $U$-exact coequalizers for the forgetful functor $U : \mathbf{CLS} \to \mathbf{Sets}$.
  - Theorem 6.5 (`HasEffectiveDescent.of_surjective_isClosedMap`,
    `HasEffectiveDescent.of_surjective_isOpenMap`): every surjective closed map and every surjective
    open map in $\mathbf{CLS}$ is an effective descent morphism.
- **Section 7**:
  - Remark 7.1 (`IsSaturated`, `remark_7_1_a_iff`, `remark_7_1_b_iff`, `remark_7_1_d_imp_c`,
    `remark_7_1_c_imp_b`, `remark_7_1_b_imp_a`, `remark_7_1_not_a_imp_b`,
    `remark_7_1_not_c_imp_d`): saturated subsets, equivalence with regular epimorphisms and
    descent morphisms, the implication chain `(d) → (c) → (b) → (a)`, and explicit
    counterexamples showing `(a) ⇏ (b)` and `(c) ⇏ (d)`.
  - Remark 7.2 (`monadAlgebraClosureSpace`, `monadAlgebraToCLS`,
    `monadAlgebraToCLS_map_isClosedMap`, `monadAlgebraToCLS_effectiveDescent_of_surjective`,
    `monadAlgebraToCLS_not_preserves_kernelPair`): the forgetful functor
    $\mathsf{Alg}(T) \to \mathbf{CLS}$ sends every algebra homomorphism to a closed map (and
    surjective homomorphisms to effective descent morphisms), while failing to preserve kernel
    pairs of non-injective maps.
  - Remark 7.3 (`remark_7_3_pullback_preserves_closed_and_surjectiveOpen`,
    `remark_7_3_effective_descent_descends`, `remark_7_3_open_not_pullback_stable`): pullback
    stability and effective $\mathbf{E}$-descent for closed, surjective closed, and surjective
    open maps, together with the explicit 4-element counterexample $\{-2,-1,1,2\} \to \{1,2\}$
    showing pullback along an effective descent morphism does not preserve the class of all open
    maps.
-/

@[expose] public section

namespace Papers.arxiv_2310_16636

open CategoryTheory CategoryTheory.Limits ClosureSpace PaperLib.CategoryTheory

universe u u₁ v₁

/-! ### Section 6: Exact-coequalizer criterion and surjective closed/open maps -/

section ExactCoequalizerCriterion

/-- **Theorem 6.1**: Let $U : \mathbf{C} \to \mathsf{Sets}$ be a faithful functor between
categories with pullbacks and coequalizers of equivalence relations preserving these
constructions, and let $\mathcal{P}$ be a pullback-stable class of regular epimorphisms in
$\mathbf{C}$ closed under $U$-exact coequalizers. Then every morphism in $\mathcal{P}$ is an
effective descent morphism in $\mathbf{C}$. -/
theorem hasEffectiveDescent_of_faithful_exact_coequalizer
    {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] [HasCoequalizersOfInternalEqRel C]
    (U : C ⥤ Type u) [U.Faithful] [PreservesLimitsOfShape WalkingCospan U]
    (hU : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U)
    (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    (hReg : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P f → IsRegularEpi f)
    (hCoeq : ∀ ⦃X Y Z : C⦄ (f g : X ⟶ Y) (h : Y ⟶ Z) (w : f ≫ h = g ≫ h),
      Nonempty (IsColimit (Cofork.ofπ h w)) →
      Nonempty (IsColimit (Cofork.ofπ (f := U.map f) (g := U.map g) (U.map h)
        (by rw [← U.map_comp, w, U.map_comp]))) →
      IsKernelPair (U.map h) (U.map f) (U.map g) →
      P f → P g → P h) :
    ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → DescentCategory.HasEffectiveDescent p :=
  DescentCategory.hasEffectiveDescent_of_exact_coequalizer_morphismProperty U hU P hReg hCoeq

namespace ClosureSpaceCat

/-- Specialization of **Theorem 6.1** to $\mathbf{CLS}$ and its forgetful functor
`ClosureSpaceCat.forget : ClosureSpaceCat.{u} ⥤ Type u`. -/
theorem hasEffectiveDescent_of_exact_coequalizer_cls
    (P : MorphismProperty ClosureSpaceCat.{u}) [P.IsStableUnderBaseChange]
    (hReg : ∀ ⦃X Y : ClosureSpaceCat.{u}⦄ (f : X ⟶ Y), P f → IsRegularEpi f)
    (hCoeq : ∀ ⦃X Y Z : ClosureSpaceCat.{u}⦄ (f g : X ⟶ Y) (h : Y ⟶ Z) (w : f ≫ h = g ≫ h),
      Nonempty (IsColimit (Cofork.ofπ h w)) →
      Nonempty (IsColimit (Cofork.ofπ (f := forget.map f) (g := forget.map g) (forget.map h)
        (by rw [← forget.map_comp, w, forget.map_comp]))) →
      IsKernelPair (forget.map h) (forget.map f) (forget.map g) →
      P f → P g → P h) :
    ∀ ⦃E B : ClosureSpaceCat.{u}⦄ (p : E ⟶ B), P p → DescentCategory.HasEffectiveDescent p :=
  hasEffectiveDescent_of_faithful_exact_coequalizer forget.{u} (fun _ _ _ _ _ ↦ inferInstance)
    P hReg hCoeq

/-! #### Classes of closed, surjective closed, and surjective open maps (Propositions 6.2–6.3) -/

/-- The `MorphismProperty` of closed maps in `ClosureSpaceCat.{u}`. -/
def closedMaps : MorphismProperty ClosureSpaceCat.{u} :=
  fun _ _ p ↦ ClosureSpace.IsClosedMap (toFun p)

theorem closedMaps_def :
    closedMaps.{u} = fun _ _ p ↦ ClosureSpace.IsClosedMap (toFun p) := rfl

@[simp, grind =]
theorem closedMaps_iff {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    closedMaps p ↔ ClosureSpace.IsClosedMap (toFun p) := Iff.rfl

/-- The `MorphismProperty` of surjective closed maps in `ClosureSpaceCat.{u}`. -/
def surjectiveClosedMaps : MorphismProperty ClosureSpaceCat.{u} :=
  fun _ _ p ↦ Function.Surjective (toFun p) ∧ ClosureSpace.IsClosedMap (toFun p)

theorem surjectiveClosedMaps_def :
    surjectiveClosedMaps.{u} =
      fun _ _ p ↦ Function.Surjective (toFun p) ∧ ClosureSpace.IsClosedMap (toFun p) := rfl

@[simp, grind =]
theorem surjectiveClosedMaps_iff {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    surjectiveClosedMaps p ↔
      Function.Surjective (toFun p) ∧ ClosureSpace.IsClosedMap (toFun p) := Iff.rfl

/-- The `MorphismProperty` of surjective open maps in `ClosureSpaceCat.{u}`. -/
def surjectiveOpenMaps : MorphismProperty ClosureSpaceCat.{u} :=
  fun _ _ p ↦ Function.Surjective (toFun p) ∧ ClosureSpace.IsOpenMap (toFun p)

theorem surjectiveOpenMaps_def :
    surjectiveOpenMaps.{u} =
      fun _ _ p ↦ Function.Surjective (toFun p) ∧ ClosureSpace.IsOpenMap (toFun p) := rfl

@[simp, grind =]
theorem surjectiveOpenMaps_iff {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    surjectiveOpenMaps p ↔
      Function.Surjective (toFun p) ∧ ClosureSpace.IsOpenMap (toFun p) := Iff.rfl

private lemma surjective_snd_of_isPullback {D A E B : ClosureSpaceCat.{u}}
    {π₁ : D ⟶ E} {π₂ : D ⟶ A} {p : E ⟶ B} {α : A ⟶ B}
    (hpb : IsPullback π₁ π₂ p α) (hsurj : Function.Surjective (toFun p)) :
    Function.Surjective (toFun π₂) := by
  have hset := hpb.map forget
  intro a
  obtain ⟨e, hpe⟩ := hsurj (toFun α a)
  let c : PullbackCone (forget.map p) (forget.map α) :=
    PullbackCone.mk (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ e)
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ a) (by ext ⟨⟩; exact hpe)
  exact ⟨hset.isLimit.lift c ⟨⟩,
    congrArg (fun φ : PUnit.{u + 1} ⟶ forget.obj A ↦ φ ⟨⟩)
      (hset.isLimit.fac c WalkingCospan.right)⟩

private lemma image_snd_preimage_inter_of_isPullback {D A E B : ClosureSpaceCat.{u}}
    {π₁ : D ⟶ E} {π₂ : D ⟶ A} {p : E ⟶ B} {α : A ⟶ B}
    (hpb : IsPullback π₁ π₂ p α) (E' : Set E) (A' : Set A) :
    toFun π₂ '' ((toFun π₁) ⁻¹' E' ∩ (toFun π₂) ⁻¹' A') =
      (toFun α) ⁻¹' (toFun p '' E') ∩ A' := by
  have hset := hpb.map forget
  ext a
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
    refine ⟨⟨toFun π₁ d, hd1, ?_⟩, hd2⟩
    change toFun (π₁ ≫ p) d = toFun (π₂ ≫ α) d
    rw [hpb.w]
  · rintro ⟨⟨e, heE, hpe⟩, haA⟩
    let c : PullbackCone (forget.map p) (forget.map α) :=
      PullbackCone.mk (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ e)
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ a) (by ext ⟨⟩; exact hpe)
    let d : D := hset.isLimit.lift c ⟨⟩
    have hd1 : toFun π₁ d = e :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ forget.obj E ↦ φ ⟨⟩)
        (hset.isLimit.fac c WalkingCospan.left)
    have hd2 : toFun π₂ d = a :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ forget.obj A ↦ φ ⟨⟩)
        (hset.isLimit.fac c WalkingCospan.right)
    exact ⟨d, ⟨hd1 ▸ heE, hd2 ▸ haA⟩, hd2⟩

/-- In any pullback square `(π₁, π₂)` of `(p, α)` in $\mathbf{CLS}$, if `p` is closed then `π₂` is
closed (Proposition 6.2). -/
theorem isClosedMap_snd_of_isPullback {D A E B : ClosureSpaceCat.{u}}
    {π₁ : D ⟶ E} {π₂ : D ⟶ A} {p : E ⟶ B} {α : A ⟶ B}
    (hpb : IsPullback π₁ π₂ p α) (hp : ClosureSpace.IsClosedMap (toFun p)) :
    ClosureSpace.IsClosedMap (toFun π₂) := by
  intro Z hZ
  obtain ⟨_, hclosed⟩ := (isPullback_iff_cls π₁ π₂ p α).mp hpb
  obtain ⟨E', A', hE', hA', rfl⟩ := (hclosed Z).mp hZ
  rw [image_snd_preimage_inter_of_isPullback hpb E' A']
  exact (toFun_isClosureMap α (toFun p '' E') (hp E' hE')).inter hA'

/-- **Proposition 6.2 (part 1)**: The class of closed maps in $\mathbf{CLS}$ is stable under base
change. -/
instance closedMaps_isStableUnderBaseChange : (closedMaps.{u}).IsStableUnderBaseChange where
  of_isPullback hpb hf := isClosedMap_snd_of_isPullback hpb hf

/-- **Proposition 6.2 (part 2)**: The class of surjective closed maps in $\mathbf{CLS}$ is stable
under base change. -/
instance surjectiveClosedMaps_isStableUnderBaseChange :
    (surjectiveClosedMaps.{u}).IsStableUnderBaseChange where
  of_isPullback hpb hf :=
    ⟨surjective_snd_of_isPullback hpb hf.1, isClosedMap_snd_of_isPullback hpb hf.2⟩

/-- On the canonical pullback `pullbackObj p α`, if `p` is surjective and open then
`pullbackObjSnd p α` is open (Proposition 6.3). -/
theorem isOpenMap_pullbackObjSnd {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B)
    (hsurj : Function.Surjective (toFun p)) (hopen : ClosureSpace.IsOpenMap (toFun p)) :
    ClosureSpace.IsOpenMap (toFun (pullbackObjSnd p α)) := by
  refine ((isOpenMap_tfae_cls (pullbackObjSnd p α)).out 3 1).mp fun U ↦ ?_
  have hfst_img :
      toFun (pullbackObjFst p α) '' (toFun (pullbackObjSnd p α) ⁻¹' U) =
        toFun p ⁻¹' (toFun α '' U) := by
    ext e
    simp only [Set.mem_image, Set.mem_preimage, pullbackObjFst_apply, pullbackObjSnd_apply]
    refine ⟨fun ⟨q, hqU, hqe⟩ ↦ ⟨q.1.2, hqU, hqe ▸ q.2.symm⟩, ?_⟩
    rintro ⟨a, haU, hpe⟩
    exact ⟨⟨(e, a), hpe.symm⟩, haU, rfl⟩
  have hsnd_img :
      toFun (pullbackObjSnd p α) '' (toFun (pullbackObjSnd p α) ⁻¹' U) = U :=
    Set.image_preimage_eq U (surjective_snd_of_isPullback (isPullback_pullbackObj p α) hsurj)
  have hp_open_cl :
      ∀ Y : Set B,
        ClosureSpace.closure (toFun p ⁻¹' Y) = toFun p ⁻¹' ClosureSpace.closure Y :=
    ((isOpenMap_tfae_cls p).out 1 4).mp hopen
  have hp_cl :
      ClosureSpace.closure (toFun p ⁻¹' (toFun α '' U)) =
        toFun p ⁻¹' ClosureSpace.closure (toFun α '' U) :=
    hp_open_cl (toFun α '' U)
  have hpre_comm :
      toFun (pullbackObjFst p α) ⁻¹' (toFun p ⁻¹' ClosureSpace.closure (toFun α '' U)) =
        toFun (pullbackObjSnd p α) ⁻¹' (toFun α ⁻¹' ClosureSpace.closure (toFun α '' U)) := by
    ext q
    simp only [Set.mem_preimage, pullbackObjFst_apply, pullbackObjSnd_apply]
    rw [q.2]
  have hα_sub_all :
      ∀ V : Set A,
        ClosureSpace.closure V ⊆ toFun α ⁻¹' ClosureSpace.closure (toFun α '' V) :=
    ((hom_tfae_cls A B (toFun α)).out 1 5).mp (toFun_isClosureMap α)
  have hα_sub :
      ClosureSpace.closure U ⊆ toFun α ⁻¹' ClosureSpace.closure (toFun α '' U) :=
    hα_sub_all U
  rw [closure_pullbackObj_eq, hfst_img, hsnd_img, hp_cl, hpre_comm, ← Set.preimage_inter,
    Set.inter_eq_right.mpr hα_sub]

/-- In any pullback square `(π₁, π₂)` of `(p, α)` in $\mathbf{CLS}$, if `p` is surjective and open
then `π₂` is open (Proposition 6.3). -/
theorem isOpenMap_snd_of_isPullback {D A E B : ClosureSpaceCat.{u}}
    {π₁ : D ⟶ E} {π₂ : D ⟶ A} {p : E ⟶ B} {α : A ⟶ B}
    (hpb : IsPullback π₁ π₂ p α)
    (hsurj : Function.Surjective (toFun p)) (hopen : ClosureSpace.IsOpenMap (toFun p)) :
    ClosureSpace.IsOpenMap (toFun π₂) := by
  let iso : D ≅ pullbackObj p α :=
    hpb.isoPullback ≪≫ (isPullback_pullbackObj p α).isoPullback.symm
  have hiso₂ : iso.hom ≫ pullbackObjSnd p α = π₂ := by simp [iso, IsPullback.isoPullback_hom_snd]
  have hiso_open : ClosureSpace.IsOpenMap (toFun iso.hom) := by
    intro U hU
    have hpre_eq : toFun iso.hom '' U = (toFun iso.inv) ⁻¹' U := by
      ext q
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hq ↦ ⟨toFun iso.inv q, hq,
        congrArg (fun φ : pullbackObj p α ⟶ pullbackObj p α ↦ toFun φ q) iso.inv_hom_id⟩⟩
      rintro ⟨d, hdU, rfl⟩
      have hinv := congrArg (fun φ : D ⟶ D ↦ toFun φ d) iso.hom_inv_id
      change toFun (iso.hom ≫ iso.inv) d ∈ U
      rwa [hinv]
    rw [hpre_eq]
    exact (toFun_isClosureMap iso.inv).isOpen_preimage hU
  have hcomp : toFun π₂ = toFun (pullbackObjSnd p α) ∘ toFun iso.hom := by
    rw [← hiso₂, toFun_comp]
  rw [hcomp]
  exact (isOpenMap_pullbackObjSnd p α hsurj hopen).comp hiso_open

/-- **Proposition 6.3**: The class of surjective open maps in $\mathbf{CLS}$ is stable under base
change. -/
instance surjectiveOpenMaps_isStableUnderBaseChange :
    (surjectiveOpenMaps.{u}).IsStableUnderBaseChange where
  of_isPullback hpb hf :=
    ⟨surjective_snd_of_isPullback hpb hf.1, isOpenMap_snd_of_isPullback hpb hf.1 hf.2⟩

/-! #### Closure under $U$-exact coequalizers and effective descent (Proposition 6.4, Theorem 6.5)
-/

private lemma surjective_of_isColimit_cofork_forget {X Y Z : ClosureSpaceCat.{u}}
    {f g : X ⟶ Y} {h : Y ⟶ Z} {wU : forget.map f ≫ forget.map h = forget.map g ≫ forget.map h}
    (hcU : IsColimit (Cofork.ofπ (forget.map h) wU)) :
    Function.Surjective (toFun h) :=
  (epi_iff_surjective (forget.map h)).mp (epi_of_isColimit_cofork hcU)

private lemma preimage_image_eq_image_preimage_of_isKernelPair
    {X Y Z : ClosureSpaceCat.{u}} {f g : X ⟶ Y} {h : Y ⟶ Z} (w : f ≫ h = g ≫ h)
    (hkpU : IsKernelPair (forget.map h) (forget.map f) (forget.map g)) (Y' : Set Y) :
    (toFun h) ⁻¹' (toFun h '' Y') = toFun f '' ((toFun g) ⁻¹' Y') := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨y', hy', hyh⟩
    let k : PUnit.{u + 1} ⟶ forget.obj X :=
      hkpU.lift (TypeCat.ofHom fun _ ↦ y) (TypeCat.ofHom fun _ ↦ y')
        (by ext ⟨⟩; exact hyh.symm)
    have hkf : toFun f (k ⟨⟩) = y :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ forget.obj Y ↦ φ ⟨⟩)
        (hkpU.lift_fst (TypeCat.ofHom fun _ ↦ y) (TypeCat.ofHom fun _ ↦ y') _)
    have hkg : toFun g (k ⟨⟩) = y' :=
      congrArg (fun φ : PUnit.{u + 1} ⟶ forget.obj Y ↦ φ ⟨⟩)
        (hkpU.lift_snd (TypeCat.ofHom fun _ ↦ y) (TypeCat.ofHom fun _ ↦ y') _)
    exact ⟨k ⟨⟩, hkg.symm ▸ hy', hkf⟩
  · rintro ⟨x, hxg, rfl⟩
    exact ⟨toFun g x, hxg, congrArg (fun φ : X ⟶ Z ↦ toFun φ x) w.symm⟩

/-- **Proposition 6.4 (part 1)**: The class of surjective closed maps in $\mathbf{CLS}$ satisfies
condition (b) of Theorem 6.1 for `ClosureSpaceCat.forget`. -/
theorem surjectiveClosedMaps_closed_under_exact_coequalizer
    {X Y Z : ClosureSpaceCat.{u}} (f g : X ⟶ Y) (h : Y ⟶ Z) (w : f ≫ h = g ≫ h)
    (hc : Nonempty (IsColimit (Cofork.ofπ h w)))
    (hcU : Nonempty (IsColimit (Cofork.ofπ (f := forget.map f) (g := forget.map g) (forget.map h)
      (by rw [← forget.map_comp, w, forget.map_comp]))))
    (hkpU : IsKernelPair (forget.map h) (forget.map f) (forget.map g))
    (hf : surjectiveClosedMaps f) (hg : surjectiveClosedMaps g) :
    surjectiveClosedMaps h := by
  let _ := hg
  obtain ⟨hcU₀⟩ := hcU
  have wU : forget.map f ≫ forget.map h = forget.map g ≫ forget.map h := by
    rw [← forget.map_comp, w, forget.map_comp]
  obtain ⟨_, hclosed⟩ := (isColimit_cofork_iff_cls f g h w wU).mp hc
  refine ⟨surjective_of_isColimit_cofork_forget hcU₀, fun Y' hY' ↦ ?_⟩
  rw [hclosed, preimage_image_eq_image_preimage_of_isKernelPair w hkpU]
  exact hf.2 _ (toFun_isClosureMap g Y' hY')

/-- **Proposition 6.4 (part 2)**: The class of surjective open maps in $\mathbf{CLS}$ satisfies
condition (b) of Theorem 6.1 for `ClosureSpaceCat.forget`. -/
theorem surjectiveOpenMaps_closed_under_exact_coequalizer
    {X Y Z : ClosureSpaceCat.{u}} (f g : X ⟶ Y) (h : Y ⟶ Z) (w : f ≫ h = g ≫ h)
    (hc : Nonempty (IsColimit (Cofork.ofπ h w)))
    (hcU : Nonempty (IsColimit (Cofork.ofπ (f := forget.map f) (g := forget.map g) (forget.map h)
      (by rw [← forget.map_comp, w, forget.map_comp]))))
    (hkpU : IsKernelPair (forget.map h) (forget.map f) (forget.map g))
    (hf : surjectiveOpenMaps f) (hg : surjectiveOpenMaps g) :
    surjectiveOpenMaps h := by
  let _ := hg
  obtain ⟨hcU₀⟩ := hcU
  have wU : forget.map f ≫ forget.map h = forget.map g ≫ forget.map h := by
    rw [← forget.map_comp, w, forget.map_comp]
  obtain ⟨_, hclosed⟩ := (isColimit_cofork_iff_cls f g h w wU).mp hc
  refine ⟨surjective_of_isColimit_cofork_forget hcU₀, fun Y' hY' ↦ ?_⟩
  rw [ClosureSpace.isOpen_iff, hclosed]
  have hpre : (toFun h) ⁻¹' (toFun h '' Y')ᶜ = (toFun f '' ((toFun g) ⁻¹' Y'))ᶜ := by
    rw [Set.preimage_compl, preimage_image_eq_image_preimage_of_isKernelPair w hkpU]
  rw [hpre, ← ClosureSpace.isOpen_iff]
  exact hf.2 _ ((toFun_isClosureMap g).isOpen_preimage hY')

lemma isRegularEpi_of_surjective_isClosedMap {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) (hclosed : ClosureSpace.IsClosedMap (toFun p)) :
    IsRegularEpi p := by
  rw [isRegularEpi_iff_cls]
  refine ⟨hsurj, fun B' ↦ ⟨fun hB' ↦ toFun_isClosureMap p B' hB', fun hpre ↦ ?_⟩⟩
  rw [← Set.image_preimage_eq B' hsurj]
  exact hclosed _ hpre

lemma isRegularEpi_of_surjective_isOpenMap {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) (hopen : ClosureSpace.IsOpenMap (toFun p)) :
    IsRegularEpi p := by
  rw [isRegularEpi_iff_cls]
  refine ⟨hsurj, fun B' ↦ ⟨fun hB' ↦ toFun_isClosureMap p B' hB', fun hpre ↦ ?_⟩⟩
  rw [← ClosureSpace.isOpen_compl_iff, ← Set.image_preimage_eq B'ᶜ hsurj]
  exact hopen _ (ClosureSpace.isOpen_compl_iff.mpr hpre)

end ClosureSpaceCat

open ClosureSpaceCat

/-- **Theorem 6.5 (part 1)**: Every surjective closed map in $\mathbf{CLS}$ is an effective
descent morphism. -/
theorem HasEffectiveDescent.of_surjective_isClosedMap {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) (hclosed : ClosureSpace.IsClosedMap (toFun p)) :
    DescentCategory.HasEffectiveDescent p :=
  hasEffectiveDescent_of_exact_coequalizer_cls surjectiveClosedMaps
    (fun _ _ f hf ↦ isRegularEpi_of_surjective_isClosedMap f hf.1 hf.2)
    (fun _ _ _ f g h w hc hcU hkpU hf hg ↦
      surjectiveClosedMaps_closed_under_exact_coequalizer f g h w hc hcU hkpU hf hg)
    p ⟨hsurj, hclosed⟩

/-- **Theorem 6.5 (part 2)**: Every surjective open map in $\mathbf{CLS}$ is an effective descent
morphism. -/
theorem HasEffectiveDescent.of_surjective_isOpenMap {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) (hopen : ClosureSpace.IsOpenMap (toFun p)) :
    DescentCategory.HasEffectiveDescent p :=
  hasEffectiveDescent_of_exact_coequalizer_cls surjectiveOpenMaps
    (fun _ _ f hf ↦ isRegularEpi_of_surjective_isOpenMap f hf.1 hf.2)
    (fun _ _ _ f g h w hc hcU hkpU hf hg ↦
      surjectiveOpenMaps_closed_under_exact_coequalizer f g h w hc hcU hkpU hf hg)
    p ⟨hsurj, hopen⟩

end ExactCoequalizerCriterion

/-! ### Section 7: Final remarks -/

section FinalRemarks

open ClosureSpaceCat

/-! #### Remark 7.1: Saturated subsets, `(d) → (c) → (b) → (a)`, and counterexamples -/

/-- A subset $Y \subseteq E$ is *saturated* along $p : E \to B$ if $Y = p^{-1}(X)$ for some
$X \subseteq B$. -/
def IsSaturated {E B : Type*} (p : E → B) (Y : Set E) : Prop :=
  ∃ X : Set B, Y = p ⁻¹' X

theorem isSaturated_def {E B : Type*} (p : E → B) (Y : Set E) :
    IsSaturated p Y = ∃ X : Set B, Y = p ⁻¹' X := rfl

@[simp, grind =]
theorem isSaturated_iff {E B : Type*} (p : E → B) (Y : Set E) :
    IsSaturated p Y ↔ ∃ X : Set B, Y = p ⁻¹' X := Iff.rfl

/-- **Remark 7.1**: A subset $Y \subseteq E$ is saturated along $p : E \to B$ if and only if
$Y = p^{-1}(p(Y))$. -/
theorem isSaturated_iff_preimage_image {E B : Type*} (p : E → B) (Y : Set E) :
    IsSaturated p Y ↔ Y = p ⁻¹' (p '' Y) :=
  ⟨fun ⟨X, hX⟩ ↦ hX ▸ Set.Subset.antisymm (Set.subset_preimage_image p (p ⁻¹' X))
      (Set.preimage_mono (Set.image_preimage_subset p X)),
   fun h ↦ ⟨p '' Y, h⟩⟩

/-- **Remark 7.1(a)**: For a surjective morphism $p : E \to B$ in $\mathbf{CLS}$, $p(Y)$ is closed
whenever $Y$ is saturated and closed if and only if $p$ is a regular epimorphism. -/
theorem remark_7_1_a_iff {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) :
    (∀ Y : Set E, IsSaturated (toFun p) Y → ClosureSpace.IsClosed Y →
      ClosureSpace.IsClosed (toFun p '' Y)) ↔ IsRegularEpi p := by
  rw [isRegularEpi_iff_cls]
  refine ⟨fun hsat ↦ ⟨hsurj, fun B' ↦ ⟨fun hB' ↦ toFun_isClosureMap p B' hB', fun hpre ↦ ?_⟩⟩, ?_⟩
  · exact (Set.image_preimage_eq B' hsurj) ▸ hsat ((toFun p) ⁻¹' B') ⟨B', rfl⟩ hpre
  · rintro ⟨_, hreg⟩ Y ⟨X, rfl⟩ hY
    rw [Set.image_preimage_eq X hsurj]
    exact (hreg X).mpr hY

/-- **Remark 7.1(b)**: For a surjective morphism $p : E \to B$ in $\mathbf{CLS}$, $p(Y)$ is closed
whenever $Y$ is the closure of a saturated subset if and only if $p$ is a descent morphism. -/
theorem remark_7_1_b_iff {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) :
    (∀ Y : Set E, (∃ S : Set E, IsSaturated (toFun p) S ∧ Y = ClosureSpace.closure S) →
      ClosureSpace.IsClosed (toFun p '' Y)) ↔ DescentCategory.IsDescentMorphism p := by
  have hiff :
      DescentCategory.IsDescentMorphism p ↔
        Function.Surjective (toFun p) ∧
          ∀ X : Set B,
            ClosureSpace.IsClosed (toFun p '' ClosureSpace.closure (toFun p ⁻¹' X)) :=
    (isDescentMorphism_tfae_cls p).out 1 4
  rw [hiff]
  exact ⟨fun h ↦ ⟨hsurj, fun X ↦ h _ ⟨(toFun p) ⁻¹' X, ⟨X, rfl⟩, rfl⟩⟩,
    fun ⟨_, hcl⟩ _ ⟨_, ⟨X, hSX⟩, hY⟩ ↦ hY ▸ hSX ▸ hcl X⟩

/-- **Remark 7.1 `(d) → (c)`**: Every surjective closed map in $\mathbf{CLS}$ is an effective
descent morphism. -/
theorem remark_7_1_d_imp_c {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hsurj : Function.Surjective (toFun p)) (hd : ClosureSpace.IsClosedMap (toFun p)) :
    DescentCategory.HasEffectiveDescent p :=
  HasEffectiveDescent.of_surjective_isClosedMap p hsurj hd

/-- **Remark 7.1 `(c) → (b)`**: Every effective descent morphism in $\mathbf{CLS}$ is a descent
morphism. -/
theorem remark_7_1_c_imp_b {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hc : DescentCategory.HasEffectiveDescent p) :
    DescentCategory.IsDescentMorphism p :=
  hc.isDescentMorphism

/-- **Remark 7.1 `(b) → (a)`**: Every descent morphism in $\mathbf{CLS}$ is a regular epimorphism.
-/
theorem remark_7_1_b_imp_a {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hb : DescentCategory.IsDescentMorphism p) :
    IsRegularEpi p := by
  have _ : UniversalEffectiveEpi p :=
    (DescentCategory.isDescentMorphism_iff_universalEffectiveEpi p).mp hb
  have _ : EffectiveEpi p := inferInstance
  infer_instance

/-- **Remark 7.1 `(a) ⇏ (b)`**: Counterexample of a surjective regular epimorphism in
$\mathbf{CLS}$ that is not a descent morphism. -/
theorem remark_7_1_not_a_imp_b :
    ∃ (E B : ClosureSpaceCat.{0}) (p : E ⟶ B),
      Function.Surjective (toFun p) ∧ IsRegularEpi p ∧ ¬ DescentCategory.IsDescentMorphism p := by
  let strE : ClosureSpace (Fin 4) :=
    ClosureSpace.generateFrom ({{0, 1}, {2, 3}} : Set (Set (Fin 4)))
  let pfun : Fin 4 → Fin 3 := fun x ↦
    match x with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 2
  let strB : ClosureSpace (Fin 3) := ClosureSpace.coinduced pfun strE
  have hsurj_fn : Function.Surjective pfun := by
    intro b; fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  have hpre_sub : (pfun ⁻¹' ({0} : Set (Fin 3))) ⊆ ({0, 1} : Set (Fin 4)) := by
    intro x hx; fin_cases x <;> simp [pfun] at hx ⊢
  have hclE : @ClosureSpace.closure (Fin 4) strE (pfun ⁻¹' ({0} : Set (Fin 3))) ⊆ {0, 1} :=
    @ClosureSpace.closure_minimal (Fin 4) strE _ _ hpre_sub
      (ClosureSpace.isClosed_generateFrom_of_mem (by simp))
  have h2_in : (2 : Fin 3) ∈ @ClosureSpace.closure (Fin 3) strB {0} := by
    rw [@ClosureSpace.mem_closure_iff (Fin 3) strB]
    intro t ⟨𝒮, h𝒮, hpre_eq⟩ h0t
    have h0_pre : (0 : Fin 4) ∈ pfun ⁻¹' t := h0t (Set.mem_singleton (0 : Fin 3))
    have h0_mem : (0 : Fin 4) ∈ ⋂₀ 𝒮 := hpre_eq ▸ h0_pre
    have h_not23 : ({2, 3} : Set (Fin 4)) ∉ 𝒮 := fun h23 ↦
      absurd (Set.mem_sInter.mp h0_mem {2, 3} h23) (by decide)
    have h_not01 : ({0, 1} : Set (Fin 4)) ∉ 𝒮 := by
      intro h01
      have h1_mem : (1 : Fin 4) ∈ ⋂₀ 𝒮 := by
        rw [Set.mem_sInter]
        intro s hs
        rcases h𝒮 hs with rfl | rfl
        · decide
        · exact False.elim (h_not23 hs)
      have h1_pre : (1 : Fin 4) ∈ pfun ⁻¹' t := hpre_eq.symm ▸ h1_mem
      have h2_pre : (2 : Fin 4) ∈ pfun ⁻¹' t := h1_pre
      have h2_mem : (2 : Fin 4) ∈ ⋂₀ 𝒮 := hpre_eq ▸ h2_pre
      exact absurd (Set.mem_sInter.mp h2_mem {0, 1} h01) (by decide)
    have h3_pre : (3 : Fin 4) ∈ pfun ⁻¹' t := by
      rw [hpre_eq, Set.mem_sInter]
      intro s hs
      rcases h𝒮 hs with rfl | rfl
      · exact False.elim (h_not01 hs)
      · exact False.elim (h_not23 hs)
    exact h3_pre
  let p : @ClosureSpaceCat.of (Fin 4) strE ⟶ @ClosureSpaceCat.of (Fin 3) strB :=
    ⟨pfun, fun _ hs ↦ hs⟩
  refine ⟨@ClosureSpaceCat.of (Fin 4) strE, @ClosureSpaceCat.of (Fin 3) strB, p, hsurj_fn,
    (isRegularEpi_iff_cls p).mpr ⟨hsurj_fn, fun _ ↦ Iff.rfl⟩, fun hdesc ↦ ?_⟩
  have hsub := (isDescentMorphism_iff_closure_subset_image p).mp hdesc ({0} : Set (Fin 3))
  obtain ⟨x, hx, hpx⟩ := hsub h2_in
  let x' : Fin 4 := x
  have hx01 : x' ∈ ({0, 1} : Set (Fin 4)) := hclE hx
  have hpx' : pfun x' = 2 := hpx
  match x', hx01, hpx' with
  | 0, _, h => simp [pfun] at h
  | 1, _, h => simp [pfun] at h
  | 2, h, _ => simp at h
  | 3, h, _ => simp at h

/-- **Remark 7.1 `(c) ⇏ (d)`**: Counterexample of an effective descent morphism in $\mathbf{CLS}$
that is not a closed map (constructed via Theorem 6.5 as a surjective open non-closed map). -/
theorem remark_7_1_not_c_imp_d :
    ∃ (E B : ClosureSpaceCat.{0}) (p : E ⟶ B),
      Function.Surjective (toFun p) ∧
      DescentCategory.HasEffectiveDescent p ∧
      ¬ ClosureSpace.IsClosedMap (toFun p) := by
  let strE : ClosureSpace (Fin 3) :=
    ClosureSpace.generateFrom ({{1}, {0, 1}, {0, 2}} : Set (Set (Fin 3)))
  let strB : ClosureSpace Bool :=
    { IsClosed := fun s ↦ s = ∅ ∨ s = {false} ∨ s = Set.univ
      isClosed_sInter := fun 𝒮 h𝒮 ↦ by
        by_cases hemp : ∅ ∈ 𝒮
        · exact Or.inl
            (Set.Subset.antisymm (fun b hb ↦ False.elim (hb ∅ hemp)) (Set.empty_subset _))
        · by_cases hsing : ({false} : Set Bool) ∈ 𝒮
          · refine Or.inr (Or.inl (Set.Subset.antisymm (fun b hb ↦ hb {false} hsing) ?_))
            rintro b rfl s hs
            rcases h𝒮 s hs with rfl | rfl | rfl
            · exact False.elim (hemp hs)
            · rfl
            · trivial
          · refine Or.inr (Or.inr (Set.eq_univ_of_forall fun b s hs ↦ ?_))
            rcases h𝒮 s hs with rfl | rfl | rfl
            · exact False.elim (hemp hs)
            · exact False.elim (hsing hs)
            · trivial }
  let pfun : Fin 3 → Bool := fun x ↦ if x = 0 then false else true
  have hcl_map : @ClosureSpace.IsClosureMap (Fin 3) Bool strE strB pfun := by
    rintro s (rfl | rfl | rfl)
    · refine ⟨{{1}, {0, 2}}, fun u hu ↦ by simp at hu ⊢; tauto, ?_⟩
      ext x; fin_cases x <;> simp [pfun]
    · refine ⟨{{0, 1}, {0, 2}}, fun u hu ↦ by simp at hu ⊢; tauto, ?_⟩
      ext x; fin_cases x <;> simp [pfun]
    · exact ⟨∅, Set.empty_subset _, Set.sInter_empty.symm⟩
  have hopen_fn : @ClosureSpace.IsOpenMap (Fin 3) Bool strE strB pfun := by
    intro U hU
    obtain ⟨𝒮, h𝒮, hUc⟩ := hU
    have hclosed_sets :
        Uᶜ = ∅ ∨ Uᶜ = {0} ∨ Uᶜ = {1} ∨ Uᶜ = {0, 1} ∨ Uᶜ = {0, 2} ∨ Uᶜ = Set.univ := by
      have hsub : ∀ s ∈ 𝒮,
          s = ({1} : Set (Fin 3)) ∨ s = ({0, 1} : Set (Fin 3)) ∨ s = ({0, 2} : Set (Fin 3)) :=
        fun s hs ↦ by simpa using h𝒮 hs
      by_cases hs1 : ({1} : Set (Fin 3)) ∈ 𝒮 <;>
        by_cases hs01 : ({0, 1} : Set (Fin 3)) ∈ 𝒮 <;>
        by_cases hs02 : ({0, 2} : Set (Fin 3)) ∈ 𝒮
      · left; ext x; rw [hUc, Set.mem_sInter]
        simp only [Set.mem_empty_iff_false, iff_false, not_forall]
        fin_cases x
        · exact ⟨{1}, hs1, by decide⟩
        · exact ⟨{0, 2}, hs02, by decide⟩
        · exact ⟨{1}, hs1, by decide⟩
      · right; right; left; ext x; rw [hUc, Set.mem_sInter]; refine ⟨fun h ↦ h {1} hs1, ?_⟩
        intro hx s hs; rcases hsub s hs with rfl | rfl | rfl <;> simp_all
      · left; ext x; rw [hUc, Set.mem_sInter]
        simp only [Set.mem_empty_iff_false, iff_false, not_forall]
        fin_cases x
        · exact ⟨{1}, hs1, by decide⟩
        · exact ⟨{0, 2}, hs02, by decide⟩
        · exact ⟨{1}, hs1, by decide⟩
      · right; right; left; ext x; rw [hUc, Set.mem_sInter]; refine ⟨fun h ↦ h {1} hs1, ?_⟩
        intro hx s hs; rcases hsub s hs with rfl | rfl | rfl <;> simp_all
      · right; left; ext x; rw [hUc, Set.mem_sInter]
        refine ⟨fun h ↦ ?_, fun hx s hs ↦ by rcases hsub s hs with rfl | rfl | rfl <;> simp_all⟩
        have a := h {0, 1} hs01; have b := h {0, 2} hs02
        fin_cases x <;> simp at a b ⊢
      · right; right; right; left; ext x; rw [hUc, Set.mem_sInter]
        refine ⟨fun h ↦ h {0, 1} hs01, ?_⟩
        intro hx s hs; rcases hsub s hs with rfl | rfl | rfl <;> simp_all
      · right; right; right; right; left; ext x; rw [hUc, Set.mem_sInter]
        refine ⟨fun h ↦ h {0, 2} hs02, ?_⟩
        intro hx s hs; rcases hsub s hs with rfl | rfl | rfl <;> simp_all
      · right; right; right; right; right; ext x; rw [hUc, Set.mem_sInter]
        refine ⟨fun _ ↦ trivial, fun _ s hs ↦ ?_⟩
        rcases hsub s hs with rfl | rfl | rfl <;> contradiction
    have hU_eq : U = (Uᶜ)ᶜ := (compl_compl U).symm
    rw [hU_eq]
    rcases hclosed_sets with h | h | h | h | h | h <;> rw [h]
    · left; ext b; rw [Set.mem_compl_iff]; cases b
      · exact iff_of_false (fun hy ↦ hy ⟨0, Set.mem_compl (Set.notMem_empty _), rfl⟩) id
      · exact iff_of_false (fun hy ↦ hy ⟨1, Set.mem_compl (Set.notMem_empty _), rfl⟩) id
    · right; left; ext b; rw [Set.mem_compl_iff]; cases b
      · simp [pfun]
      · exact iff_of_false (fun hy ↦ hy ⟨1, by decide, rfl⟩) (by decide)
    · left; ext b; rw [Set.mem_compl_iff]; cases b
      · exact iff_of_false (fun hy ↦ hy ⟨0, by decide, rfl⟩) id
      · exact iff_of_false (fun hy ↦ hy ⟨2, by decide, rfl⟩) id
    · right; left; ext b; rw [Set.mem_compl_iff]; cases b
      · simp [pfun]
      · exact iff_of_false (fun hy ↦ hy ⟨2, by decide, rfl⟩) (by decide)
    · right; left; ext b; rw [Set.mem_compl_iff]; cases b
      · simp [pfun]
      · exact iff_of_false (fun hy ↦ hy ⟨1, by decide, rfl⟩) (by decide)
    · right; right; simp
  let p : @ClosureSpaceCat.of (Fin 3) strE ⟶ @ClosureSpaceCat.of Bool strB := ⟨pfun, hcl_map⟩
  have hsurj : Function.Surjective (toFun p) := by
    rintro (_ | _)
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
  refine ⟨@ClosureSpaceCat.of (Fin 3) strE, @ClosureSpaceCat.of Bool strB, p, hsurj,
    HasEffectiveDescent.of_surjective_isOpenMap p hsurj hopen_fn, fun hcl ↦ ?_⟩
  have h1_closed : @ClosureSpace.IsClosed (Fin 3) strE ({1} : Set (Fin 3)) :=
    ClosureSpace.isClosed_generateFrom_of_mem (by simp)
  have himg := hcl ({1} : Set (Fin 3)) h1_closed
  have himg_eq : pfun '' ({1} : Set (Fin 3)) = ({true} : Set Bool) := by
    ext b; cases b <;> simp [pfun]
  change pfun '' ({1} : Set (Fin 3)) = ∅ ∨ pfun '' ({1} : Set (Fin 3)) = {false} ∨
    pfun '' ({1} : Set (Fin 3)) = Set.univ at himg
  rw [himg_eq] at himg
  rcases himg with h | h | h
  · exact absurd (Set.ext_iff.mp h true) (by simp)
  · exact absurd (Set.ext_iff.mp h true) (by simp)
  · exact absurd (Set.ext_iff.mp h false) (by simp)

/-! #### Remark 7.2: Forgetful functor $\mathsf{Alg}(T) \to \mathbf{CLS}$ -/

/-- **Remark 7.2**: Closure space structure on a `T`-algebra `A : Monad.Algebra T` whose closed
subsets are the `T`-subalgebras of `A`. -/
@[instance_reducible]
def monadAlgebraClosureSpace {T : Monad (Type u)} (A : Monad.Algebra T) : ClosureSpace A.A where
  IsClosed S := ∀ x : T.obj S, A.a ((T.map (TypeCat.ofHom (Subtype.val : S → A.A))) x) ∈ S
  isClosed_sInter 𝒮 h𝒮 x S hS := by
    let ιS : ↥(⋂₀ 𝒮) → ↥S := fun y ↦ ⟨y.1, y.2 S hS⟩
    have hmap :
        (T.map (TypeCat.ofHom (Subtype.val : ↥(⋂₀ 𝒮) → A.A))) x =
          (T.map (TypeCat.ofHom (Subtype.val : S → A.A))) ((T.map (TypeCat.ofHom ιS)) x) := by
      have hcomp :
          (TypeCat.ofHom ιS) ≫ (TypeCat.ofHom (Subtype.val : S → A.A)) =
            (TypeCat.ofHom (Subtype.val : ↥(⋂₀ 𝒮) → A.A)) := rfl
      rw [← hcomp, T.map_comp]; rfl
    rw [hmap]
    exact h𝒮 S hS _

theorem isClosed_monadAlgebraClosureSpace_iff {T : Monad (Type u)} (A : Monad.Algebra T)
    (S : Set A.A) :
    @ClosureSpace.IsClosed A.A (monadAlgebraClosureSpace A) S ↔
      ∀ x : T.obj S, A.a ((T.map (TypeCat.ofHom (Subtype.val : S → A.A))) x) ∈ S := Iff.rfl

/-- Every `T`-algebra homomorphism is a closure map with respect to `monadAlgebraClosureSpace`. -/
theorem monadAlgebra_isClosureMap {T : Monad (Type u)} {A B : Monad.Algebra T} (f : A ⟶ B) :
    @ClosureSpace.IsClosureMap A.A B.A
      (monadAlgebraClosureSpace A) (monadAlgebraClosureSpace B) f.f := by
  intro S hS x
  let fSub : ↥(f.f ⁻¹' S) → ↥S := fun y ↦ ⟨f.f y.1, y.2⟩
  have hcomp_eq :
      T.map (TypeCat.ofHom (Subtype.val : ↥(f.f ⁻¹' S) → A.A)) ≫ A.a ≫ f.f =
        T.map (TypeCat.ofHom fSub) ≫ T.map (TypeCat.ofHom (Subtype.val : S → B.A)) ≫ B.a := by
    rw [← f.h, ← Category.assoc, ← T.map_comp, ← Category.assoc, ← T.map_comp]; rfl
  have heval :
      f.f (A.a ((T.map (TypeCat.ofHom (Subtype.val : ↥(f.f ⁻¹' S) → A.A))) x)) =
        B.a ((T.map (TypeCat.ofHom (Subtype.val : S → B.A))) ((T.map (TypeCat.ofHom fSub)) x)) :=
    congrArg (fun φ : T.obj ↥(f.f ⁻¹' S) ⟶ B.A ↦ φ x) hcomp_eq
  change f.f (A.a ((T.map (TypeCat.ofHom (Subtype.val : ↥(f.f ⁻¹' S) → A.A))) x)) ∈ S
  rw [heval]
  exact hS _

/-- **Remark 7.2**: Every `T`-algebra homomorphism is a closed map with respect to
`monadAlgebraClosureSpace`. -/
theorem monadAlgebra_isClosedMap {T : Monad (Type u)} {A B : Monad.Algebra T} (f : A ⟶ B) :
    @ClosureSpace.IsClosedMap A.A B.A
      (monadAlgebraClosureSpace A) (monadAlgebraClosureSpace B) f.f := by
  classical
  intro S hS y
  let sec : ↥(f.f '' S) → ↥S := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
  have hcomm :
      (TypeCat.ofHom sec) ≫ (TypeCat.ofHom (Subtype.val : S → A.A)) ≫ f.f =
        (TypeCat.ofHom (Subtype.val : ↥(f.f '' S) → B.A)) := by
    ext z; exact (Classical.choose_spec z.2).2
  let x₀ : T.obj S := (T.map (TypeCat.ofHom sec)) y
  refine ⟨A.a ((T.map (TypeCat.ofHom (Subtype.val : S → A.A))) x₀), hS x₀, ?_⟩
  have hcomp_eq :
      T.map (TypeCat.ofHom sec) ≫ T.map (TypeCat.ofHom (Subtype.val : S → A.A)) ≫ A.a ≫ f.f =
        T.map (TypeCat.ofHom (Subtype.val : ↥(f.f '' S) → B.A)) ≫ B.a := by
    rw [← f.h, ← Category.assoc (T.map (TypeCat.ofHom (Subtype.val : S → A.A))), ← T.map_comp,
      ← Category.assoc, ← T.map_comp, hcomm]
  exact congrArg (fun φ : T.obj ↥(f.f '' S) ⟶ B.A ↦ φ y) hcomp_eq

/-- The forgetful functor $U : \mathsf{Alg}(T) \to \mathbf{CLS}$ equipping each `T`-algebra with
the closure space of its `T`-subalgebras. -/
def monadAlgebraToCLS (T : Monad (Type u)) : Monad.Algebra T ⥤ ClosureSpaceCat.{u} where
  obj A := @ClosureSpaceCat.of A.A (monadAlgebraClosureSpace A)
  map f := ⟨f.f, monadAlgebra_isClosureMap f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Remark 7.2**: `monadAlgebraToCLS T` sends every morphism in $\mathsf{Alg}(T)$ to a closed
map in $\mathbf{CLS}$. -/
theorem monadAlgebraToCLS_map_isClosedMap (T : Monad (Type u)) {A B : Monad.Algebra T} (f : A ⟶ B) :
    ClosureSpace.IsClosedMap (toFun ((monadAlgebraToCLS T).map f)) :=
  monadAlgebra_isClosedMap f

/-- **Remark 7.2**: Every surjective homomorphism in $\mathsf{Alg}(T)$ is sent by
`monadAlgebraToCLS T` to a regular epimorphism, descent morphism, and effective descent morphism
in $\mathbf{CLS}$. -/
theorem monadAlgebraToCLS_effectiveDescent_of_surjective (T : Monad (Type u))
    {A B : Monad.Algebra T} (p : A ⟶ B) (hsurj : Function.Surjective p.f) :
    IsRegularEpi ((monadAlgebraToCLS T).map p) ∧
      DescentCategory.IsDescentMorphism ((monadAlgebraToCLS T).map p) ∧
      DescentCategory.HasEffectiveDescent ((monadAlgebraToCLS T).map p) := by
  have heff := HasEffectiveDescent.of_surjective_isClosedMap ((monadAlgebraToCLS T).map p) hsurj
    (monadAlgebraToCLS_map_isClosedMap T p)
  exact ⟨isRegularEpi_of_surjective_isClosedMap _ hsurj (monadAlgebraToCLS_map_isClosedMap T p),
    heff.isDescentMorphism, heff⟩

/-- **Remark 7.2**: For the identity monad $T = \mathrm{Id}$ on $\mathbf{Sets}$,
`monadAlgebraToCLS T` does not preserve the kernel pair of the non-injective morphism
$\mathrm{Bool} \to \mathrm{PUnit}$. -/
theorem monadAlgebraToCLS_not_preserves_kernelPair :
    ∃ (T : Monad (Type 0)) (A B K : Monad.Algebra T)
      (p : A ⟶ B) (fst snd : K ⟶ A),
      ¬ Function.Injective p.f ∧
      IsKernelPair p fst snd ∧
      ¬ IsKernelPair ((monadAlgebraToCLS T).map p)
        ((monadAlgebraToCLS T).map fst) ((monadAlgebraToCLS T).map snd) := by
  let T : Monad (Type 0) := Monad.id (Type 0)
  let A : Monad.Algebra T := { A := Bool, a := 𝟙 _ }
  let B : Monad.Algebra T := { A := PUnit, a := 𝟙 _ }
  let K : Monad.Algebra T := { A := Bool × Bool, a := 𝟙 _ }
  let p : A ⟶ B := { f := TypeCat.ofHom fun _ : Bool ↦ PUnit.unit }
  let fst : K ⟶ A := { f := TypeCat.ofHom Prod.fst }
  let snd : K ⟶ A := { f := TypeCat.ofHom Prod.snd }
  have hnot_inj : ¬ Function.Injective p.f := fun hinj ↦ by
    have htf : (true : Bool) = false := hinj (rfl : p.f true = p.f false)
    cases htf
  have hkp : IsKernelPair p fst snd :=
    { w := rfl
      isLimit' := ⟨PullbackCone.IsLimit.mk (fst := fst) (snd := snd) rfl
        (fun s ↦
          { f := TypeCat.ofHom fun x : s.pt.A ↦ (s.fst.f x, s.snd.f x)
            h := by
              ext x
              · have h1 : s.fst.f (s.pt.a x) = s.fst.f x :=
                  congrArg (fun φ : s.pt.A ⟶ Bool ↦ φ x) s.fst.h.symm
                exact h1.symm
              · have h2' : s.snd.f (s.pt.a x) = s.snd.f x :=
                  congrArg (fun φ : s.pt.A ⟶ Bool ↦ φ x) s.snd.h.symm
                exact h2'.symm })
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun s m hm₁ hm₂ ↦ by
          refine Monad.Algebra.Hom.ext (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
          exact Prod.ext (congrArg (fun φ : s.pt ⟶ A ↦ φ.f x) hm₁)
            (congrArg (fun φ : s.pt ⟶ A ↦ φ.f x) hm₂))⟩ }
  refine ⟨T, A, B, K, p, fst, snd, hnot_inj, hkp, fun hkp_cls ↦ ?_⟩
  obtain ⟨_, hclosed⟩ := (isPullback_iff_cls _ _ _ _).mp hkp_cls
  let diag : Set ((monadAlgebraToCLS T).obj K) := {(true, true), (false, false)}
  obtain ⟨E', A', _, _, hrect⟩ := (hclosed diag).mp (fun x ↦ x.2)
  have htt : (true, true) ∈ diag := Or.inl rfl
  have hff : (false, false) ∈ diag := Or.inr rfl
  rw [hrect] at htt hff
  have htf_mem : (true, false) ∈ (toFun ((monadAlgebraToCLS T).map fst)) ⁻¹' E' ∩
      (toFun ((monadAlgebraToCLS T).map snd)) ⁻¹' A' := ⟨htt.1, hff.2⟩
  rw [← hrect] at htf_mem
  rcases htf_mem with h | h <;> cases h

/-! #### Remark 7.3: $\mathbf{E}$-descent and the 4-element counterexample for open maps -/

/-- **Remark 7.3 (part 1)**: Pullback along any morphism in $\mathbf{CLS}$ preserves each of the
three classes: (i) closed maps, (ii) surjective closed maps, and (iii) surjective open maps. -/
theorem remark_7_3_pullback_preserves_closed_and_surjectiveOpen
    {D A E B : ClosureSpaceCat.{u}} {π₁ : D ⟶ E} {π₂ : D ⟶ A} {p : E ⟶ B} {α : A ⟶ B}
    (hpb : IsPullback π₁ π₂ p α) :
    (closedMaps α → closedMaps π₁) ∧
      (surjectiveClosedMaps α → surjectiveClosedMaps π₁) ∧
      (surjectiveOpenMaps α → surjectiveOpenMaps π₁) :=
  ⟨fun h ↦ closedMaps.of_isPullback hpb.flip h,
   fun h ↦ surjectiveClosedMaps.of_isPullback hpb.flip h,
   fun h ↦ surjectiveOpenMaps.of_isPullback hpb.flip h⟩

/-- **Remark 7.3 (part 2)**: For an effective descent morphism $p : E \to B$ in $\mathbf{CLS}$ and
any descent datum $D$ over $p$ whose structure map `D.obj.hom` lies in one of the three classes
`closedMaps`, `surjectiveClosedMaps`, or `surjectiveOpenMaps`, the descended morphism
`((DescentCategory.comparisonLeftAdjoint p).obj D).hom` over $B$ lies in the same class. -/
theorem remark_7_3_effective_descent_descends {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (hp : DescentCategory.HasEffectiveDescent p) (D : DescentCategory p) :
    (closedMaps D.obj.hom → closedMaps ((DescentCategory.comparisonLeftAdjoint p).obj D).hom) ∧
      (surjectiveClosedMaps D.obj.hom →
        surjectiveClosedMaps ((DescentCategory.comparisonLeftAdjoint p).obj D).hom) ∧
      (surjectiveOpenMaps D.obj.hom →
        surjectiveOpenMaps ((DescentCategory.comparisonLeftAdjoint p).obj D).hom) := by
  have _ := (DescentCategory.hasEffectiveDescent_iff p).mp hp
  let X₀ : Over B := (DescentCategory.comparisonLeftAdjoint p).obj D
  let α : X₀.left ⟶ B := X₀.hom
  let u := (DescentCategory.comparisonAdjunction p).unit.app D
  have : IsIso u := inferInstance
  have : IsIso u.hom := inferInstance
  let uLeft : D.obj.left ⟶ pullback α p := u.hom.left
  have : IsIso uLeft := inferInstanceAs (IsIso ((Over.forget E).map u.hom))
  have hu_snd : uLeft ≫ pullback.snd α p = D.obj.hom := Over.w u.hom
  let q : D.obj.left ⟶ X₀.left := uLeft ≫ pullback.fst α p
  have hpb : IsPullback D.obj.hom q p α :=
    (IsPullback.of_hasPullback α p).flip.of_iso (asIso uLeft).symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.eq_inv_comp]
          exact hu_snd)
      (by simp only [asIso_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.eq_inv_comp, q])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  obtain ⟨hp_surj, hp_closed⟩ :=
    (isRegularEpi_iff_cls p).mp (remark_7_1_b_imp_a p hp.isDescentMorphism)
  have hq_surj : Function.Surjective (toFun q) := surjective_snd_of_isPullback hpb hp_surj
  have hpre_eq : ∀ A' : Set X₀.left,
      (toFun p) ⁻¹' (toFun α '' A') = toFun D.obj.hom '' ((toFun q) ⁻¹' A') := by
    intro A'
    calc (toFun p) ⁻¹' (toFun α '' A')
      _ = (toFun p) ⁻¹' (toFun α '' (toFun q '' ((toFun q) ⁻¹' A'))) ∩ Set.univ := by
          rw [Set.image_preimage_eq A' hq_surj, Set.inter_univ]
      _ = toFun D.obj.hom '' ((toFun q) ⁻¹' (toFun q '' ((toFun q) ⁻¹' A')) ∩
            (toFun D.obj.hom) ⁻¹' Set.univ) :=
          (image_snd_preimage_inter_of_isPullback hpb.flip
            (toFun q '' ((toFun q) ⁻¹' A')) Set.univ).symm
      _ = toFun D.obj.hom '' ((toFun q) ⁻¹' A') := by
          rw [Set.image_preimage_eq A' hq_surj, Set.preimage_univ, Set.inter_univ]
  have hsurj_α : Function.Surjective (toFun D.obj.hom) → Function.Surjective (toFun α) := by
    intro hγ_surj b
    obtain ⟨e, he⟩ := hp_surj b
    obtain ⟨c, hc⟩ := hγ_surj e
    refine ⟨toFun q c, ?_⟩
    change toFun (q ≫ α) c = b
    rw [← hpb.w, toFun_comp, Function.comp_apply, hc, he]
  refine ⟨fun hγ A' hA' ↦ ?_,
    fun ⟨hγ_surj, hγ_cl⟩ ↦ ⟨hsurj_α hγ_surj, fun A' hA' ↦ ?_⟩,
    fun ⟨hγ_surj, hγ_open⟩ ↦ ⟨hsurj_α hγ_surj, fun A' hA' ↦ ?_⟩⟩
  · rw [hp_closed, hpre_eq]; exact hγ _ (toFun_isClosureMap q A' hA')
  · rw [hp_closed, hpre_eq]; exact hγ_cl _ (toFun_isClosureMap q A' hA')
  · have hpre_compl : (toFun p) ⁻¹' (toFun α '' A')ᶜ =
        (toFun D.obj.hom '' ((toFun q) ⁻¹' A'))ᶜ := by
      rw [Set.preimage_compl, hpre_eq]
    rw [ClosureSpace.isOpen_iff, hp_closed, hpre_compl, ← ClosureSpace.isOpen_iff]
    exact hγ_open _ ((toFun_isClosureMap q).isOpen_preimage hA')

/-- Carrier `{-2, -1, 1, 2}` for the counterexample of Remark 7.3. -/
inductive FourElem : Type
  | negTwo | negOne | posOne | posTwo
  deriving DecidableEq

/-- Carrier `{1, 2}` for the counterexample of Remark 7.3. -/
inductive TwoElem : Type
  | posOne | posTwo
  deriving DecidableEq

/-- **Remark 7.3 (part 3)**: Explicit 4-element counterexample `{-2, -1, 1, 2} → {1, 2}` (`k ↦ |k|`)
pulled back along `{1} ↪ {1, 2}`: `p` and `α` are surjective open maps (`p` is an effective descent
morphism), whereas the pullback projection `β : {-1, 1} → {-2, -1, 1, 2}` is not an open map
(`{-1}` is open in `{-1, 1}` but not in `{-2, -1, 1, 2}`). -/
theorem remark_7_3_open_not_pullback_stable :
    ∃ (E B D A : ClosureSpaceCat.{0}) (p : E ⟶ B) (α : A ⟶ B) (β : D ⟶ E) (q : D ⟶ A),
      IsPullback β q p α ∧
      Function.Surjective (toFun p) ∧
      ClosureSpace.IsOpenMap (toFun p) ∧
      DescentCategory.HasEffectiveDescent p ∧
      ClosureSpace.IsOpenMap (toFun α) ∧
      ¬ ClosureSpace.IsOpenMap (toFun β) := by
  let strFour : ClosureSpace FourElem :=
    ClosureSpace.generateFrom
      ({∅, {FourElem.negTwo, FourElem.posTwo}, {FourElem.posOne, FourElem.posTwo}} :
        Set (Set FourElem))
  let strTwo : ClosureSpace TwoElem :=
    ClosureSpace.generateFrom ({∅, {TwoElem.posTwo}} : Set (Set TwoElem))
  let pfun : FourElem → TwoElem := fun k ↦
    match k with
    | .negTwo => .posTwo | .negOne => .posOne | .posOne => .posOne | .posTwo => .posTwo
  have hcl_map : @ClosureSpace.IsClosureMap FourElem TwoElem strFour strTwo pfun := by
    rintro s ⟨𝒮, h𝒮, rfl⟩
    rw [Set.preimage_sInter]
    refine @ClosureSpace.isClosed_biInter FourElem strFour _ _ _ fun u hu ↦ ?_
    rcases h𝒮 hu with rfl | rfl
    · exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
    · have hpre2 : pfun ⁻¹' ({TwoElem.posTwo} : Set TwoElem) =
          ({FourElem.negTwo, FourElem.posTwo} : Set FourElem) := by
        ext k; cases k <;> simp [pfun]
      rw [hpre2]; exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
  have hp_open_fn : @ClosureSpace.IsOpenMap FourElem TwoElem strFour strTwo pfun := by
    intro U hU
    obtain ⟨𝒮, h𝒮, hUc⟩ := hU
    have hsub : ∀ s ∈ 𝒮, s = (∅ : Set FourElem) ∨
        s = ({FourElem.negTwo, FourElem.posTwo} : Set FourElem) ∨
        s = ({FourElem.posOne, FourElem.posTwo} : Set FourElem) :=
      fun s hs ↦ by simpa using h𝒮 hs
    have hclosed_sets : Uᶜ = ∅ ∨ Uᶜ = {FourElem.posTwo} ∨
        Uᶜ = {FourElem.negTwo, FourElem.posTwo} ∨
        Uᶜ = {FourElem.posOne, FourElem.posTwo} ∨ Uᶜ = Set.univ := by
      by_cases h0 : (∅ : Set FourElem) ∈ 𝒮
      · left; ext k; rw [hUc, Set.mem_sInter]; exact ⟨fun h ↦ h ∅ h0, fun hk ↦ False.elim hk⟩
      · by_cases hA : ({FourElem.negTwo, FourElem.posTwo} : Set FourElem) ∈ 𝒮 <;>
          by_cases hB : ({FourElem.posOne, FourElem.posTwo} : Set FourElem) ∈ 𝒮
        · right; left; ext k; rw [hUc, Set.mem_sInter]
          refine ⟨fun h ↦ ?_, fun hk s hs ↦ by rcases hsub s hs with rfl | rfl | rfl <;> simp_all⟩
          have a := h _ hA; have b := h _ hB
          cases k <;> simp at a b ⊢
        · right; right; left; ext k; rw [hUc, Set.mem_sInter]
          refine ⟨fun h ↦ h _ hA, ?_⟩
          intro hk s hs; rcases hsub s hs with rfl | rfl | rfl <;> simp_all
        · right; right; right; left; ext k; rw [hUc, Set.mem_sInter]
          refine ⟨fun h ↦ h _ hB, ?_⟩
          intro hk s hs; rcases hsub s hs with rfl | rfl | rfl <;> simp_all
        · right; right; right; right; ext k; rw [hUc, Set.mem_sInter]
          refine ⟨fun _ ↦ trivial, fun _ s hs ↦ ?_⟩
          rcases hsub s hs with rfl | rfl | rfl <;> contradiction
    have hU_eq : U = (Uᶜ)ᶜ := (compl_compl U).symm
    rw [hU_eq, ClosureSpace.isOpen_iff]
    rcases hclosed_sets with h | h | h | h | h <;> rw [h]
    · have h1 : (pfun '' (∅ : Set FourElem)ᶜ)ᶜ = ∅ := by
        ext y; cases y
        · exact iff_of_false (fun hy ↦ hy ⟨.posOne, Set.mem_compl (Set.notMem_empty _), rfl⟩) id
        · exact iff_of_false (fun hy ↦ hy ⟨.posTwo, Set.mem_compl (Set.notMem_empty _), rfl⟩) id
      rw [h1]; exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
    · have h1 : (pfun '' ({FourElem.posTwo} : Set FourElem)ᶜ)ᶜ = ∅ := by
        ext y; cases y
        · exact iff_of_false (fun hy ↦ hy ⟨.posOne, by decide, rfl⟩) id
        · exact iff_of_false (fun hy ↦ hy ⟨.negTwo, by decide, rfl⟩) id
      rw [h1]; exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
    · have h1 :
          (pfun '' ({FourElem.negTwo, FourElem.posTwo} : Set FourElem)ᶜ)ᶜ = {TwoElem.posTwo} := by
        ext y; cases y
        · exact iff_of_false (fun hy ↦ hy ⟨.posOne, by decide, rfl⟩) (by decide)
        · exact iff_of_true (by rintro ⟨x, hx, hpx⟩; cases x <;> simp [pfun] at hx hpx) rfl
      rw [h1]; exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
    · have h1 : (pfun '' ({FourElem.posOne, FourElem.posTwo} : Set FourElem)ᶜ)ᶜ = ∅ := by
        ext y; cases y
        · exact iff_of_false (fun hy ↦ hy ⟨.negOne, by decide, rfl⟩) id
        · exact iff_of_false (fun hy ↦ hy ⟨.negTwo, by decide, rfl⟩) id
      rw [h1]; exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
    · have h1 : (pfun '' (Set.univ : Set FourElem)ᶜ)ᶜ = Set.univ := by simp
      rw [h1]; exact ClosureSpace.isClosed_univ
  let S : Set TwoElem := {TwoElem.posOne}
  have hα_open_fn : @ClosureSpace.IsOpenMap ↥S TwoElem
      (@ClosureSpace.instSubtype TwoElem strTwo S) strTwo (Subtype.val : S → TwoElem) := by
    intro U hU
    rw [ClosureSpace.isOpen_iff]
    by_cases h1 : (⟨TwoElem.posOne, rfl⟩ : ↥S) ∈ U
    · have hEq : ((Subtype.val : S → TwoElem) '' U)ᶜ = {TwoElem.posTwo} := by
        ext y
        rcases y with _ | _
        · simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_singleton_iff,
            reduceCtorEq, iff_false, not_not]
          exact ⟨⟨TwoElem.posOne, rfl⟩, h1, rfl⟩
        · simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_singleton_iff,
            iff_true, not_exists, not_and]
          rintro ⟨_ | _, hy⟩ _ hval
          · cases hval
          · cases hy
      rw [hEq]; exact ClosureSpace.isClosed_generateFrom_of_mem (by simp)
    · have hEq : ((Subtype.val : S → TwoElem) '' U)ᶜ = Set.univ := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_univ, iff_true, not_exists, not_and]
        rintro ⟨z, hz⟩ hzU _
        rcases z with _ | _
        · exact h1 hzU
        · cases hz
      rw [hEq]; exact ClosureSpace.isClosed_univ
  have hβ_not_open_fn : ¬ @ClosureSpace.IsOpenMap ↥(pfun ⁻¹' S) FourElem
      (@ClosureSpace.instSubtype FourElem strFour (pfun ⁻¹' S)) strFour
      (Subtype.val : ↥(pfun ⁻¹' S) → FourElem) := by
    intro hβ
    let U : Set ↥(pfun ⁻¹' S) := {⟨FourElem.negOne, rfl⟩}
    have hU_open : @ClosureSpace.IsOpen ↥(pfun ⁻¹' S)
        (@ClosureSpace.instSubtype FourElem strFour (pfun ⁻¹' S)) U := by
      refine ⟨{FourElem.posOne, FourElem.posTwo},
        ClosureSpace.isClosed_generateFrom_of_mem (by simp), ?_⟩
      ext ⟨k, hk⟩
      cases k <;> simp [U, S, pfun, Subtype.ext_iff] at hk ⊢
    obtain ⟨𝒮, h𝒮, hEq⟩ := ClosureSpace.isOpen_iff.mp (hβ U hU_open)
    have hpos1 : FourElem.posOne ∈ ⋂₀ 𝒮 := by
      rw [← hEq]; simp [U]
    have hneg2 : FourElem.negTwo ∈ ⋂₀ 𝒮 := by
      rw [← hEq]; simp [U]
    have hneg1 : FourElem.negOne ∈ ⋂₀ 𝒮 := by
      rw [Set.mem_sInter]
      intro s hs
      rcases h𝒮 hs with rfl | rfl | rfl
      · exact False.elim (Set.mem_sInter.mp hpos1 ∅ hs)
      · exact absurd (Set.mem_sInter.mp hpos1 {FourElem.negTwo, FourElem.posTwo} hs) (by decide)
      · exact absurd (Set.mem_sInter.mp hneg2 {FourElem.posOne, FourElem.posTwo} hs) (by decide)
    rw [← hEq] at hneg1
    exact hneg1 ⟨⟨FourElem.negOne, rfl⟩, rfl, rfl⟩
  let E : ClosureSpaceCat.{0} := @ClosureSpaceCat.of FourElem strFour
  let B : ClosureSpaceCat.{0} := @ClosureSpaceCat.of TwoElem strTwo
  let p : E ⟶ B := ⟨pfun, hcl_map⟩
  have hsurj : Function.Surjective (toFun p) := by
    rintro (_ | _)
    · exact ⟨.posOne, rfl⟩
    · exact ⟨.posTwo, rfl⟩
  exact ⟨E, B, subspaceObj E (toFun p ⁻¹' S), subspaceObj B S, p,
    subspaceInclusion B S, subspaceInclusion E (toFun p ⁻¹' S), preimageSubspaceMap p S,
    isPullback_subspace_inclusion p S, hsurj, hp_open_fn,
    HasEffectiveDescent.of_surjective_isOpenMap p hsurj hp_open_fn, hα_open_fn, hβ_not_open_fn⟩

end FinalRemarks

end Papers.arxiv_2310_16636
