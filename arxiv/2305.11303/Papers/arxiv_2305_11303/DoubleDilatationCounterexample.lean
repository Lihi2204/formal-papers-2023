module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11303.DoubleDilatation

/-!
# Double Dilatation Counterexample

Formalizes a finite four-object counterexample refuting parts (2), (3), (5), and (6) of
Proposition `\ref{indu}` (`Dil_Cat_12112024arxiv.tex:766-822`) in Arnaud Mayeux's "Dilatations
of categories" (`arXiv:2305.11303v2`), working under standard Lean axioms.

## Main declarations

* `FourObjCat`, `FourObjHom`, `fourComp`, `m1Four`, `m2Four`: four-object category with parallel
  arrows `ax, ay : .zero ⟶ .one` equalized upon inverting `ad : .one ⟶ .two` and
  `ag : .two ⟶ .three`.
* `nonvacuity_doubleDilatation_counterexample`: non-vacuity witness for Proposition `\ref{indu}`.
* `not_isRegOver_doubleDilatation_fourObj`: refutation of Proposition `\ref{indu}` (2).
* `not_exists_alpha_doubleDilatation_fourObj`: refutation of Proposition `\ref{indu}` (3).
* `not_faithful_doubleDilatationFunctor_fourObj`,
  `not_exists_left_inverse_doubleDilatationFunctor_fourObj`: refutations of `\ref{indu}` (5).
* `not_nonempty_equiv_doubleDilatation_fourObj`: refutation of Proposition `\ref{indu}` (6)
  (`IsEmpty (Dilatation (pushforwardCenter m1Four m2Four) ≌ Dilatation (m1Four.sum m2Four))`).
-/

public section

universe v u

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction

section FourObjCategory

/-- Objects of the four-object counterexample category. -/
inductive FourObjCat : Type
  | zero | one | two | three
deriving DecidableEq

/-- Morphisms of `FourObjCat`: identities on `zero..three`, parallel morphisms
`ax, ay : zero ⟶ one`, `ad : one ⟶ two`, `ag : two ⟶ three`, and their composites
`axd, ayd : zero ⟶ two`, `adg : one ⟶ three`, and `axdg : zero ⟶ three`. -/
inductive FourObjHom : FourObjCat → FourObjCat → Type
  | id (A : FourObjCat) : FourObjHom A A
  | ax : FourObjHom .zero .one
  | ay : FourObjHom .zero .one
  | ad : FourObjHom .one .two
  | ag : FourObjHom .two .three
  | axd : FourObjHom .zero .two
  | ayd : FourObjHom .zero .two
  | adg : FourObjHom .one .three
  | axdg : FourObjHom .zero .three
deriving DecidableEq

/-- Composition in `FourObjCat`: `ax ≫ ad = axd`, `ay ≫ ad = ayd`, `ad ≫ ag = adg`, and
`axd ≫ ag = ayd ≫ ag = ax ≫ adg = ay ≫ adg = axdg`. -/
@[expose] def fourComp :
    ∀ {A B D : FourObjCat}, FourObjHom A B → FourObjHom B D → FourObjHom A D
  | _, _, _, .id _, v => v
  | _, _, _, u, .id _ => u
  | _, _, _, .ax, .ad => .axd
  | _, _, _, .ay, .ad => .ayd
  | _, _, _, .ad, .ag => .adg
  | _, _, _, .axd, .ag => .axdg
  | _, _, _, .ayd, .ag => .axdg
  | _, _, _, .ax, .adg => .axdg
  | _, _, _, .ay, .adg => .axdg

instance instSmallCategoryFourObjCat : SmallCategory FourObjCat where
  Hom := FourObjHom
  id := FourObjHom.id
  comp := fourComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

theorem fourObjHom_ax_ne_ay :
    (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≠ FourObjHom.ay := by
  intro h; cases h

theorem fourObjHom_ax_comp_ad : (((FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≫
    (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two)) :
    FourObjCat.zero ⟶ FourObjCat.two) = FourObjHom.axd := rfl
theorem fourObjHom_ay_comp_ad : (((FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) ≫
    (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two)) :
    FourObjCat.zero ⟶ FourObjCat.two) = FourObjHom.ayd := rfl
theorem fourObjHom_ad_comp_ag : (((FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) ≫
    (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three)) :
    FourObjCat.one ⟶ FourObjCat.three) = FourObjHom.adg := rfl
theorem fourObjHom_ax_comp_adg : (((FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≫
    (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three)) :
    FourObjCat.zero ⟶ FourObjCat.three) = FourObjHom.axdg := rfl
theorem fourObjHom_ay_comp_adg : (((FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) ≫
    (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three)) :
    FourObjCat.zero ⟶ FourObjCat.three) = FourObjHom.axdg := rfl

/-- Minimal center on `FourObjCat` with single denominator `ad : .one ⟶ .two`. -/
def m1Four : Center.{0} FourObjCat where
  index := PUnit; dom _ := .one; cod _ := .two
  denom _ := FourObjHom.ad; sieve _ := generatedSieveOver FourObjHom.ad

/-- Minimal center on `FourObjCat` with single denominator `ag : .two ⟶ .three`. -/
def m2Four : Center.{0} FourObjCat where
  index := PUnit; dom _ := .two; cod _ := .three
  denom _ := FourObjHom.ag; sieve _ := generatedSieveOver FourObjHom.ag

/-- Non-vacuity witness verifying all standing hypotheses of Proposition `\ref{indu}` on
`FourObjCat`, `m1Four`, and `m2Four`. -/
theorem nonvacuity_doubleDilatation_counterexample :
    Nonempty m1Four.index ∧ Nonempty m2Four.index ∧
      (∀ i, m1Four.sieve i (m1Four.denom i)) ∧
      (∀ j, m2Four.sieve j (m2Four.denom j)) ∧
      m1Four.denoms (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) ∧
      ¬ m2Four.denoms (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) ∧
      m2Four.denoms (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) ∧
      ¬ m1Four.denoms (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) ∧
      (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≠ FourObjHom.ay := by
  have hm2 : ¬ m2Four.denoms (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) := by
    rintro ⟨_⟩
  have hm1 : ¬ m1Four.denoms (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) := by
    rintro ⟨_⟩
  exact ⟨⟨PUnit.unit⟩, ⟨PUnit.unit⟩, fun _ ↦ mem_generatedSieveOver_self _,
    fun _ ↦ mem_generatedSieveOver_self _, Center.denoms.mk PUnit.unit, hm2,
    Center.denoms.mk PUnit.unit, hm1, fourObjHom_ax_ne_ay⟩

end FourObjCategory

section SeparatingFunctors

private theorem lift_Q_map {D₁ : Type*} [Category D₁] {W : MorphismProperty D₁}
    {D₂ : Type*} [Category D₂] (G : D₁ ⥤ D₂) (hG : W.IsInvertedBy G)
    {X Y : D₁} (f : X ⟶ Y) :
    (Localization.Construction.lift G hG).map (W.Q.map f) = G.map f := by
  have h := Functor.congr_hom (Localization.Construction.fac G hG) f
  change (Localization.Construction.lift G hG).map (W.Q.map f) =
    eqToHom rfl ≫ G.map f ≫ eqToHom rfl at h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private inductive ThreeObj : Type
  | zero | one | two
deriving DecidableEq

private inductive ThreeObjHom : ThreeObj → ThreeObj → Type
  | id (A : ThreeObj) : ThreeObjHom A A
  | pa : ThreeObjHom .zero .one
  | pb : ThreeObjHom .zero .one
  | pc : ThreeObjHom .one .two
  | pac : ThreeObjHom .zero .two
deriving DecidableEq

private def threeComp :
    ∀ {A B D : ThreeObj}, ThreeObjHom A B → ThreeObjHom B D → ThreeObjHom A D
  | _, _, _, .id _, v => v
  | _, _, _, u, .id _ => u
  | _, _, _, .pa, .pc => .pac
  | _, _, _, .pb, .pc => .pac

private instance : SmallCategory ThreeObj where
  Hom := ThreeObjHom
  id := ThreeObjHom.id
  comp := threeComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def threeObjMapObj1 : FourObjCat → ThreeObj
  | .zero => .zero | .one => .one | .two => .one | .three => .two

private def functorF1Map :
    ∀ {A B : FourObjCat}, FourObjHom A B → ThreeObjHom (threeObjMapObj1 A) (threeObjMapObj1 B)
  | _, _, .id .zero => .id .zero | _, _, .id .one => .id .one
  | _, _, .id .two => .id .one   | _, _, .id .three => .id .two
  | _, _, .ax => .pa | _, _, .ay => .pb | _, _, .ad => .id .one | _, _, .ag => .pc
  | _, _, .axd => .pa | _, _, .ayd => .pb | _, _, .adg => .pc | _, _, .axdg => .pac

private def functorF1 : FourObjCat ⥤ ThreeObj where
  obj := threeObjMapObj1; map := functorF1Map
  map_id A := by cases A <;> rfl
  map_comp {A B D} f g := by cases f <;> cases g <;> first | rfl | (cases A <;> rfl)

private theorem functorF1_inverts_m1Four : m1Four.denoms.IsInvertedBy functorF1 := by
  intro A B f hf; rcases hf with ⟨_⟩; exact IsIso.id ThreeObj.one

private theorem functorF1_faithful : functorF1.Faithful where
  map_injective {A B} f₁ f₂ h := by
    cases f₁ <;> cases f₂ <;> first | rfl | (exfalso; cases h)

private theorem theta_full_of_le_generatedSieveOver {D : Type u} [Category.{v} D]
    (M : Center.{0, v, u} D) (hmin : ∀ i, M.sieve i ≤ generatedSieveOver (M.denom i)) :
    (Dilatation.theta M).Full where
  map_surjective {A B} f := by
    have hpre : ∀ {P Q : Dilatation M} (m : P ⟶ Q),
        ∀ (X Y : D) (hP : P = Dilatation.mkObj M X) (hQ : Q = Dilatation.mkObj M Y),
        ∃ a : X ⟶ Y, Dilatation.ofHom M a = eqToHom hP.symm ≫ m ≫ eqToHom hQ := by
      intro P Q m
      refine Dilatation.induction_hom M (P := fun {P Q} m ↦
        ∀ (X Y : D) (hP : P = Dilatation.mkObj M X) (hQ : Q = Dilatation.mkObj M Y),
        ∃ a : X ⟶ Y, Dilatation.ofHom M a = eqToHom hP.symm ≫ m ≫ eqToHom hQ)
        ?_ ?_ ?_ m
      · intro X₀ Y₀ a X Y hP hQ
        have hX : X₀ = X := congrArg (Dilatation.objEquiv M) hP
        have hY : Y₀ = Y := congrArg (Dilatation.objEquiv M) hQ
        subst hX hY; obtain rfl : hP = rfl := Subsingleton.elim _ _
        obtain rfl : hQ = rfl := Subsingleton.elim _ _
        exact ⟨a, by simp⟩
      · intro X₀ i n hn X Y hP hQ
        have hX : X₀ = X := congrArg (Dilatation.objEquiv M) hP
        have hZ : M.dom i = Y := congrArg (Dilatation.objEquiv M) hQ
        subst hX hZ; obtain rfl : hP = rfl := Subsingleton.elim _ _
        obtain rfl : hQ = rfl := Subsingleton.elim _ _
        rcases (generatedSieveOver_apply (M.denom i) n).mp (hmin i _ hn) with ⟨k, rfl⟩
        have hfrac : Dilatation.ofHom M k = Dilatation.frac M i (k ≫ M.denom i) hn :=
          Dilatation.propdil_eq_frac M i (k ≫ M.denom i) hn (by simp [Dilatation.theta_map])
        exact ⟨k, by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hfrac⟩
      · intro P Q R m₁ m₂ ih₁ ih₂ X Y hP hR
        rcases ih₁ X _ hP (Dilatation.mkObj_objEquiv M Q).symm with ⟨a₁, ha₁⟩
        rcases ih₂ _ Y (Dilatation.mkObj_objEquiv M Q).symm hR with ⟨a₂, ha₂⟩
        refine ⟨a₁ ≫ a₂, ?_⟩
        rw [Dilatation.ofHom_comp, ha₁, ha₂]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    change Dilatation.mkObj M A ⟶ Dilatation.mkObj M B at f
    rcases hpre f A B rfl rfl with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change Dilatation.ofHom M a = f
    rw [ha, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem theta_m1Four_faithful : (Dilatation.theta m1Four).Faithful := by
  let L₁ := Localization.Construction.lift functorF1 functorF1_inverts_m1Four
  have hcomp : Dilatation.theta m1Four ⋙ Dilatation.toLocalization m1Four ⋙ L₁ = functorF1 := by
    rw [← Functor.assoc, Dilatation.theta_comp_toLocalization, Localization.Construction.fac]
  have hF : (Dilatation.theta m1Four ⋙ Dilatation.toLocalization m1Four ⋙ L₁).Faithful := by
    rw [hcomp]; exact functorF1_faithful
  exact Functor.Faithful.of_comp (Dilatation.theta m1Four) (Dilatation.toLocalization m1Four ⋙ L₁)

private noncomputable def equivDilatationM1Four : FourObjCat ≌ Dilatation m1Four :=
  have : (Dilatation.theta m1Four).Faithful := theta_m1Four_faithful
  have : (Dilatation.theta m1Four).Full :=
    theta_full_of_le_generatedSieveOver m1Four (fun _ _ _ h ↦ h)
  have : (Dilatation.theta m1Four).EssSurj :=
    { mem_essImage Y := ⟨Dilatation.objEquiv m1Four Y, ⟨eqToIso (Dilatation.mkObj_objEquiv _ Y)⟩⟩ }
  have : (Dilatation.theta m1Four).IsEquivalence := {}
  (Dilatation.theta m1Four).asEquivalence

private def threeObjMapObj2 : FourObjCat → ThreeObj
  | .zero => .zero | .one => .one | .two => .two | .three => .two

private def functorF2Map :
    ∀ {A B : FourObjCat}, FourObjHom A B → ThreeObjHom (threeObjMapObj2 A) (threeObjMapObj2 B)
  | _, _, .id .zero => .id .zero | _, _, .id .one => .id .one
  | _, _, .id .two => .id .two   | _, _, .id .three => .id .two
  | _, _, .ax => .pa | _, _, .ay => .pb | _, _, .ad => .pc | _, _, .ag => .id .two
  | _, _, .axd => .pac | _, _, .ayd => .pac | _, _, .adg => .pc | _, _, .axdg => .pac

private def functorF2 : FourObjCat ⥤ ThreeObj where
  obj := threeObjMapObj2; map := functorF2Map
  map_id A := by cases A <;> rfl
  map_comp {A B D} f g := by cases f <;> cases g <;> first | rfl | (cases A <;> rfl)

private theorem functorF2_inverts_m2Four : m2Four.denoms.IsInvertedBy functorF2 := by
  intro A B f hf; rcases hf with ⟨_⟩; exact IsIso.id ThreeObj.two

private noncomputable def sepFunctorG2 : Dilatation m1Four ⥤ ThreeObj :=
  equivDilatationM1Four.inverse ⋙ functorF2

private theorem sepFunctorG2_inverts :
    (pushforwardCenter m1Four m2Four).denoms.IsInvertedBy sepFunctorG2 := by
  intro A B u hu
  rcases hu with ⟨_⟩
  have heq : equivDilatationM1Four.inverse.map
        (equivDilatationM1Four.functor.map (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three)) =
      equivDilatationM1Four.unitIso.inv.app .two ≫ FourObjHom.ag ≫
        equivDilatationM1Four.unitIso.hom.app .three := by
    have hnat := equivDilatationM1Four.unitIso.hom.naturality
      (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three)
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change IsIso (functorF2.map (equivDilatationM1Four.inverse.map
    (equivDilatationM1Four.functor.map (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three))))
  rw [heq, Functor.map_comp, Functor.map_comp]
  have := functorF2_inverts_m2Four FourObjHom.ag (Center.denoms.mk PUnit.unit)
  infer_instance

private theorem double_ofHom_ax_ne_ay :
    (Dilatation.theta m1Four ⋙ Dilatation.theta (pushforwardCenter m1Four m2Four)).map
        (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≠
      (Dilatation.theta m1Four ⋙ Dilatation.theta (pushforwardCenter m1Four m2Four)).map
        (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) := by
  intro heq
  let L₂ := Localization.Construction.lift sepFunctorG2 sepFunctorG2_inverts
  have hL := congrArg
    (fun φ ↦ L₂.map ((Dilatation.toLocalization (pushforwardCenter m1Four m2Four)).map φ)) heq
  change L₂.map ((pushforwardCenter m1Four m2Four).denoms.Q.map
      (Dilatation.ofHom m1Four (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one))) =
    L₂.map ((pushforwardCenter m1Four m2Four).denoms.Q.map
      (Dilatation.ofHom m1Four (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one))) at hL
  rw [lift_Q_map, lift_Q_map] at hL
  change functorF2.map (equivDilatationM1Four.inverse.map
      (equivDilatationM1Four.functor.map (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one))) =
    functorF2.map (equivDilatationM1Four.inverse.map
      (equivDilatationM1Four.functor.map
        (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one))) at hL
  have hnatx := equivDilatationM1Four.unitIso.hom.naturality
    (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one)
  have hnaty := equivDilatationM1Four.unitIso.hom.naturality
    (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one)
  dsimp only [Functor.id_map, Functor.comp_map] at hnatx hnaty
  have hFx := congrArg functorF2.map hnatx
  have hFy := congrArg functorF2.map hnaty
  simp only [Functor.map_comp] at hFx hFy
  rw [hL] at hFx
  have hFxy := (cancel_mono (functorF2.map (equivDilatationM1Four.unitIso.hom.app .one))).mp
    (hFx.trans hFy.symm)
  change ThreeObjHom.pa = ThreeObjHom.pb at hFxy
  cases hFxy

end SeparatingFunctors

section Refutation

private theorem sumLoc_Q_map_ax_eq_ay :
    (m1Four.sum m2Four).denoms.Q.map (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) =
      (m1Four.sum m2Four).denoms.Q.map (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) := by
  let W₁₂ := (m1Four.sum m2Four).denoms
  have had : IsIso (W₁₂.Q.map (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two)) :=
    W₁₂.Q_inverts _ (Center.denoms.mk (M := m1Four.sum m2Four) (.inl PUnit.unit))
  have hag : IsIso (W₁₂.Q.map (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three)) :=
    W₁₂.Q_inverts _ (Center.denoms.mk (M := m1Four.sum m2Four) (.inr PUnit.unit))
  have hadg : IsIso (W₁₂.Q.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three)) := by
    rw [← fourObjHom_ad_comp_ag, Functor.map_comp]; infer_instance
  have hcomp :
      W₁₂.Q.map (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≫
        W₁₂.Q.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three) =
      W₁₂.Q.map (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) ≫
        W₁₂.Q.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three) := by
    rw [← Functor.map_comp, ← Functor.map_comp, fourObjHom_ax_comp_adg, fourObjHom_ay_comp_adg]
  exact (cancel_mono (W₁₂.Q.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three))).mp hcomp

/-- Refutation of Proposition `\ref{indu}` (2) (`Dil_Cat_12112024arxiv.tex:777`):
`Dilatation.theta m1Four ⋙ Dilatation.theta (pushforwardCenter m1Four m2Four)` is not
`(m1Four.sum m2Four).denoms`-regular. -/
theorem not_isRegOver_doubleDilatation_fourObj :
    ¬ IsRegOver (m1Four.sum m2Four).denoms
      (Dilatation.theta m1Four ⋙ Dilatation.theta (pushforwardCenter m1Four m2Four)) := by
  intro hreg
  let βθ := Dilatation.theta m1Four ⋙ Dilatation.theta (pushforwardCenter m1Four m2Four)
  let W := (m1Four.sum m2Four).denoms.map βθ
  have hfaith : W.Q.Faithful := (isRegOver_iff _ _).mp hreg
  have had : IsIso (W.Q.map (βθ.map (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two))) :=
    W.Q_inverts _ (MorphismProperty.map_mem_map _ βθ _
      (Center.denoms.mk (M := m1Four.sum m2Four) (.inl PUnit.unit)))
  have hag : IsIso (W.Q.map (βθ.map (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three))) :=
    W.Q_inverts _ (MorphismProperty.map_mem_map _ βθ _
      (Center.denoms.mk (M := m1Four.sum m2Four) (.inr PUnit.unit)))
  have hadg : IsIso (W.Q.map (βθ.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three))) := by
    rw [← fourObjHom_ad_comp_ag, βθ.map_comp, W.Q.map_comp]; infer_instance
  have hcomp :
      W.Q.map (βθ.map (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one)) ≫
        W.Q.map (βθ.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three)) =
      W.Q.map (βθ.map (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one)) ≫
        W.Q.map (βθ.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three)) := by
    rw [← W.Q.map_comp, ← W.Q.map_comp, ← βθ.map_comp, ← βθ.map_comp,
      fourObjHom_ax_comp_adg, fourObjHom_ay_comp_adg]
  have hq : W.Q.map (βθ.map (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one)) =
      W.Q.map (βθ.map (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one)) :=
    (cancel_mono (W.Q.map (βθ.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three)))).mp
      hcomp
  exact double_ofHom_ax_ne_ay (hfaith.map_injective hq)

/-- Refutation of Proposition `\ref{indu}` (3) (`Dil_Cat_12112024arxiv.tex:778`): there is no
functor `α : Dilatation (m1Four.sum m2Four) ⥤ Dilatation (pushforwardCenter m1Four m2Four)`
with `Dilatation.theta (m1Four.sum m2Four) ⋙ α = Dilatation.theta m1Four ⋙ β`. -/
theorem not_exists_alpha_doubleDilatation_fourObj :
    ¬ ∃ α : Dilatation (m1Four.sum m2Four) ⥤ Dilatation (pushforwardCenter m1Four m2Four),
      Dilatation.theta (m1Four.sum m2Four) ⋙ α =
        Dilatation.theta m1Four ⋙ Dilatation.theta (pushforwardCenter m1Four m2Four) := by
  rintro ⟨α, hα⟩
  have hθ : (Dilatation.theta (m1Four.sum m2Four)).map
        (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) =
      (Dilatation.theta (m1Four.sum m2Four)).map
        (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) :=
    WideSubcategory.hom_ext _ sumLoc_Q_map_ax_eq_ay
  have hax := Functor.congr_hom hα (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one)
  have hay := Functor.congr_hom hα (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one)
  dsimp only [Functor.comp_map] at hax hay
  rw [congrArg α.map hθ] at hax
  apply double_ofHom_ax_ne_ay
  exact (cancel_mono (eqToHom (Functor.congr_obj hα .one).symm)).mp
    ((cancel_epi (eqToHom (Functor.congr_obj hα .zero))).mp (hax.symm.trans hay))

/-- Refutation of Proposition `\ref{indu}` (5) (`Dil_Cat_12112024arxiv.tex:782`):
`doubleDilatationFunctor m1Four m2Four` is not faithful. -/
theorem not_faithful_doubleDilatationFunctor_fourObj :
    ¬ (doubleDilatationFunctor m1Four m2Four).Faithful := by
  intro hfaith
  have h := theta_comp_beta_comp_doubleDilatationFunctor m1Four m2Four
  have hax := Functor.congr_hom h (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one)
  have hay := Functor.congr_hom h (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one)
  have hθ : (Dilatation.theta (m1Four.sum m2Four)).map
        (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) =
      (Dilatation.theta (m1Four.sum m2Four)).map
        (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) :=
    WideSubcategory.hom_ext _ sumLoc_Q_map_ax_eq_ay
  have heq : eqToHom (Functor.congr_obj h .zero) ≫ (Dilatation.theta (m1Four.sum m2Four)).map
        (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one) ≫
        eqToHom (Functor.congr_obj h .one).symm =
      eqToHom (Functor.congr_obj h .zero) ≫ (Dilatation.theta (m1Four.sum m2Four)).map
        (FourObjHom.ay : FourObjCat.zero ⟶ FourObjCat.one) ≫
        eqToHom (Functor.congr_obj h .one).symm := by rw [hθ]
  exact double_ofHom_ax_ne_ay (hfaith.map_injective (hax.trans (heq.trans hay.symm)))

/-- Refutation of Proposition `\ref{indu}` (5) (`Dil_Cat_12112024arxiv.tex:782`):
`doubleDilatationFunctor m1Four m2Four` admits no left inverse functor. -/
theorem not_exists_left_inverse_doubleDilatationFunctor_fourObj :
    ¬ ∃ α : Dilatation (m1Four.sum m2Four) ⥤ Dilatation (pushforwardCenter m1Four m2Four),
      doubleDilatationFunctor m1Four m2Four ⋙ α = 𝟭 _ := by
  rintro ⟨α, hα⟩
  have : (doubleDilatationFunctor m1Four m2Four ⋙ α).Faithful := by rw [hα]; infer_instance
  exact not_faithful_doubleDilatationFunctor_fourObj
    (Functor.Faithful.of_comp (doubleDilatationFunctor m1Four m2Four) α)

private inductive TwoObj : Type
  | zero | one
deriving DecidableEq

private inductive TwoObjHom : TwoObj → TwoObj → Type
  | id (A : TwoObj) : TwoObjHom A A
  | arr : TwoObjHom .zero .one
deriving DecidableEq

private def twoComp : ∀ {A B D : TwoObj}, TwoObjHom A B → TwoObjHom B D → TwoObjHom A D
  | _, _, _, .id _, v => v
  | _, _, _, u, .id _ => u

private instance : SmallCategory TwoObj where
  Hom := TwoObjHom; id := TwoObjHom.id; comp := twoComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private instance instSubsingletonTwoObjHom (A B : TwoObj) : Subsingleton (A ⟶ B) :=
  ⟨fun f g ↦ by cases f <;> cases g <;> rfl⟩

private def twoObjMapObj : FourObjCat → TwoObj
  | .zero => .zero | .one => .one | .two => .one | .three => .one

private def functorF3Map :
    ∀ {A B : FourObjCat}, FourObjHom A B → TwoObjHom (twoObjMapObj A) (twoObjMapObj B)
  | _, _, .id .zero => .id .zero | _, _, .id .one => .id .one
  | _, _, .id .two => .id .one   | _, _, .id .three => .id .one
  | _, _, .ax => .arr | _, _, .ay => .arr | _, _, .ad => .id .one | _, _, .ag => .id .one
  | _, _, .axd => .arr | _, _, .ayd => .arr | _, _, .adg => .id .one | _, _, .axdg => .arr

private def functorF3 : FourObjCat ⥤ TwoObj where
  obj := twoObjMapObj; map := functorF3Map
  map_id A := by cases A <;> rfl
  map_comp _ _ := Subsingleton.elim _ _

private theorem functorF3_inverts_sum : (m1Four.sum m2Four).denoms.IsInvertedBy functorF3 := by
  intro A B f hf; rcases hf with ⟨⟨⟩ | ⟨⟩⟩ <;> exact IsIso.id TwoObj.one

private def twoObjToSumLocObj : TwoObj → (m1Four.sum m2Four).denoms.Localization
  | .zero => (m1Four.sum m2Four).denoms.Q.obj FourObjCat.zero
  | .one => (m1Four.sum m2Four).denoms.Q.obj FourObjCat.one

private noncomputable def functorR3Map :
    ∀ {A B : TwoObj}, TwoObjHom A B → (twoObjToSumLocObj A ⟶ twoObjToSumLocObj B)
  | _, _, .id .zero => 𝟙 _
  | _, _, .id .one => 𝟙 _
  | _, _, .arr => (m1Four.sum m2Four).denoms.Q.map
      (FourObjHom.ax : FourObjCat.zero ⟶ FourObjCat.one)

private noncomputable def functorR3 : TwoObj ⥤ (m1Four.sum m2Four).denoms.Localization where
  obj := twoObjToSumLocObj; map := functorR3Map
  map_id A := by cases A <;> rfl
  map_comp {A B D} f g := by
    cases f <;> cases g
    · cases A <;> (change 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp)
    · change functorR3Map .arr = 𝟙 _ ≫ functorR3Map .arr; simp
    · change functorR3Map .arr = functorR3Map .arr ≫ 𝟙 _; simp

private theorem thin_sumLocalization :
    ∀ A B : (m1Four.sum m2Four).denoms.Localization, Subsingleton (A ⟶ B) := by
  let W₁₂ := (m1Four.sum m2Four).denoms
  let L₃ := Localization.Construction.lift functorF3 functorF3_inverts_sum
  have had : W₁₂ (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) :=
    Center.denoms.mk (M := m1Four.sum m2Four) (.inl PUnit.unit)
  have hag : W₁₂ (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) :=
    Center.denoms.mk (M := m1Four.sum m2Four) (.inr PUnit.unit)
  have had_hi : W₁₂.Q.map (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) ≫
      wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had = 𝟙 _ :=
    (wIso (W := W₁₂) (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had).hom_inv_id
  have hag_hi : W₁₂.Q.map (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) ≫
      wInv (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag = 𝟙 _ :=
    (wIso (W := W₁₂) (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag).hom_inv_id
  have hag_eq : W₁₂.Q.map (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) ≫
      (wInv (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag ≫
        wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had) =
      wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had := by
    rw [← Category.assoc, hag_hi, Category.id_comp]
  have haxd_eq : W₁₂.Q.map FourObjHom.axd ≫
      wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had = W₁₂.Q.map FourObjHom.ax := by
    rw [← fourObjHom_ax_comp_ad, Functor.map_comp, Category.assoc, had_hi, Category.comp_id]
  have hayd_eq : W₁₂.Q.map FourObjHom.ayd ≫
      wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had = W₁₂.Q.map FourObjHom.ax := by
    rw [← fourObjHom_ay_comp_ad, Functor.map_comp, Category.assoc, had_hi, Category.comp_id]
    exact sumLoc_Q_map_ax_eq_ay.symm
  have hadg_eq : W₁₂.Q.map (FourObjHom.adg : FourObjCat.one ⟶ FourObjCat.three) ≫
      (wInv (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag ≫
        wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had) = 𝟙 _ := by
    rw [← fourObjHom_ad_comp_ag, Functor.map_comp, Category.assoc, hag_eq, had_hi]
  have haxdg_eq : W₁₂.Q.map FourObjHom.axdg ≫
      (wInv (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag ≫
        wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had) = W₁₂.Q.map FourObjHom.ax := by
    rw [← fourObjHom_ax_comp_adg, Functor.map_comp, Category.assoc, hadg_eq, Category.comp_id]
  let appHom : ∀ A : FourObjCat, W₁₂.Q.obj A ⟶ (L₃ ⋙ functorR3).obj (W₁₂.Q.obj A)
    | .zero => 𝟙 _
    | .one => 𝟙 _
    | .two => wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had
    | .three => wInv (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag ≫
        wInv (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had
  let τ : W₁₂.Q ⋙ 𝟭 W₁₂.Localization ⟶ W₁₂.Q ⋙ (L₃ ⋙ functorR3) :=
    { app := appHom
      naturality := by
        intro A B f
        cases f with
        | id A =>
          cases A <;>
            (change W₁₂.Q.map (𝟙 _) ≫ _ = _ ≫ (L₃ ⋙ functorR3).map (W₁₂.Q.map (𝟙 _)); simp)
        | ax => change W₁₂.Q.map FourObjHom.ax ≫ 𝟙 _ = 𝟙 _ ≫ W₁₂.Q.map FourObjHom.ax; simp
        | ay =>
          change W₁₂.Q.map FourObjHom.ay ≫ 𝟙 _ = 𝟙 _ ≫ W₁₂.Q.map FourObjHom.ax
          simp only [Category.id_comp, Category.comp_id]; exact sumLoc_Q_map_ax_eq_ay.symm
        | ad => exact had_hi.trans (Category.id_comp _).symm
        | ag => exact hag_eq.trans (Category.comp_id _).symm
        | axd => exact haxd_eq.trans (Category.id_comp _).symm
        | ayd => exact hayd_eq.trans (Category.id_comp _).symm
        | adg => exact hadg_eq.trans (Category.id_comp _).symm
        | axdg => exact haxdg_eq.trans (Category.id_comp _).symm }
  let η : 𝟭 W₁₂.Localization ⟶ L₃ ⋙ functorR3 := Localization.Construction.natTransExtension τ
  have hiso : ∀ A : W₁₂.Localization, IsIso (η.app A) := by
    intro A; rcases A with ⟨⟨A⟩⟩
    change IsIso ((Localization.Construction.NatTransExtension.app τ) (W₁₂.Q.obj A))
    rw [Localization.Construction.NatTransExtension.app_eq]
    cases A
    · exact IsIso.id _
    · exact IsIso.id _
    · exact (wIso (W := W₁₂) (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had).isIso_inv
    · have hiso3 : IsIso (wInv (W := W₁₂) (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag ≫
          wInv (W := W₁₂) (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had) := by
        have := (wIso (W := W₁₂) (FourObjHom.ag : FourObjCat.two ⟶ FourObjCat.three) hag).isIso_inv
        have := (wIso (W := W₁₂) (FourObjHom.ad : FourObjCat.one ⟶ FourObjCat.two) had).isIso_inv
        infer_instance
      exact hiso3
  intro A B; refine ⟨fun f₁ f₂ ↦ ?_⟩
  have h1 := η.naturality f₁; have h2 := η.naturality f₂
  have hmap : (L₃ ⋙ functorR3).map f₁ = (L₃ ⋙ functorR3).map f₂ := by
    change functorR3.map (L₃.map f₁) = functorR3.map (L₃.map f₂)
    rw [Subsingleton.elim (L₃.map f₁) (L₃.map f₂)]
  dsimp only [Functor.id_map] at h1 h2
  rw [hmap, ← h2] at h1
  have := hiso B; exact (cancel_mono (η.app B)).mp h1

private theorem thin_sumDilatation_fourObj :
    ∀ A B : Dilatation (m1Four.sum m2Four), Subsingleton (A ⟶ B) := fun A B ↦
  ⟨fun _ _ ↦ (Dilatation.toLocalization (m1Four.sum m2Four)).map_injective
    ((thin_sumLocalization A.obj B.obj).elim _ _)⟩

/-- Refutation of Proposition `\ref{indu}` (6) (`Dil_Cat_12112024arxiv.tex:784-785`): there is
no equivalence of categories between `Dilatation (pushforwardCenter m1Four m2Four)` and
`Dilatation (m1Four.sum m2Four)`. -/
theorem not_nonempty_equiv_doubleDilatation_fourObj :
    IsEmpty (Dilatation (pushforwardCenter m1Four m2Four) ≌ Dilatation (m1Four.sum m2Four)) :=
  ⟨fun E ↦ double_ofHom_ax_ne_ay (E.functor.map_injective
    ((thin_sumDilatation_fourObj _ _).elim _ _))⟩

end Refutation

end Papers.arxiv_2305_11303
