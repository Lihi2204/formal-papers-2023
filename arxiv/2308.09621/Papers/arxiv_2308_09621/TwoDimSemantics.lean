module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09621.TwoDimSoundnessTmEqSteps

/-!
# Soundness of 2DTT in the Pure Groupoid Model and Consistency

Proves `groupoid_sound : Judge J → SoundProp J` for all 12 judgement forms and all 250 rules of
Two-Dimensional Type Theory (`main.tex:1057-1067`), and deduces consistency of 2DTT:
- `twoDim_consistent_eq : ¬ EqTm .empty .true .false .bool`
- `twoDim_consistent_equiv : ∀ α, ¬ WfTmEq .empty α .true .false .bool`
- `twoDim_boolCode_ne_unitCode : ¬ EqTm .empty .boolCode .unitCode .univ`
- `twoDim_no_equiv_boolCode_unitCode : ∀ α, ¬ WfTmEq .empty α .boolCode .unitCode .univ`
as well as derived 2DTT identity combinators (`reflIdTm`, `transport2D`) and non-vacuity witnesses.
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

private lemma sound_wfTmEq_of_heq {G : Grpd.{1, 1}} {Γ : RawCtx} {α : RawTmEq}
    {M₁ M₂ : RawTm} {A : RawTy} {P Q₁ Q₂ P₁ : G ⥤ Grpd.{1, 1}}
    {t₁ : DepSection G Q₁} {t₂ : DepSection G Q₂}
    {u₁ v₁ : DepSection G P₁} {β : DepHomotopy u₁ v₁}
    (hG : DenCtx Γ G) (hA : DenTy G A P)
    (hM₁ : DenTm G Q₁ M₁ t₁) (hM₂ : DenTm G Q₂ M₂ t₂)
    (hα : DenTmEq G P₁ α β)
    (hQ1 : Q₁ = P) (hQ2 : Q₂ = P) (hP1 : P₁ = P)
    (hu1 : HEq u₁ t₁) (hv1 : HEq v₁ t₂) : SoundProp (.wfTmEq Γ α M₁ M₂ A) := by
  subst hQ1; subst hQ2; subst hP1; cases hu1; cases hv1
  exact ⟨G, _, _, _, _, hG, hA, hM₁, hM₂, hα⟩

/-- **Soundness of 2DTT in the Pure Groupoid Model `𝒢` (`main.tex:1057-1067`)**:
Every derivable 2DTT judgement has a valid denotation in `𝒢`, and every derivable definitional
equality is satisfied strictly on the nose in `𝒢`. -/
theorem groupoid_sound {J : Judgement} (h : Judge J) : SoundProp J := by
  induction h with
  -- Contexts
  | wfCtx_empty => exact ⟨gEmpty, .empty⟩
  | wfCtx_ext _ _ ihΓ ihA =>
    obtain ⟨G, hG⟩ := ihΓ; obtain ⟨G', P, hG', hP⟩ := ihA
    have e := denCtx_unique hG hG'; subst e; exact ⟨gExt G P, .ext hG hP⟩
  | eqCtx_refl _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, hG, hG⟩
  | eqCtx_symm _ ih => obtain ⟨G, h1, h2⟩ := ih; exact ⟨G, h2, h1⟩
  | eqCtx_trans _ _ ih1 ih2 =>
    obtain ⟨G, h1, h2⟩ := ih1; obtain ⟨G', h2', h3⟩ := ih2
    have e := denCtx_unique h2 h2'; subst e; exact ⟨G, h1, h3⟩
  | eqCtx_ext _ _ ihΓ ihA =>
    obtain ⟨G, h1, h2⟩ := ihΓ; obtain ⟨G', P, h1', hA1, hA2⟩ := ihA
    have e := denCtx_unique h1 h1'; subst e; exact ⟨gExt G P, .ext h1 hA1, .ext h2 hA2⟩
  -- Substitutions
  | wfSub_id _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, G, 𝟭 G, hG, hG, .id hG⟩
  | wfSub_comp _ _ ih1 ih2 =>
    obtain ⟨G, D, f1, hG, hD, hf1⟩ := ih1; obtain ⟨D', X, f2, hD', hX, hf2⟩ := ih2
    have e := denCtx_unique hD hD'; subst e; exact ⟨G, X, f1 ⋙ f2, hG, hX, .comp hD hf1 hf2⟩
  | wfSub_emp _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gEmpty, gEmp G, hG, .empty, .emp hG⟩
  | wfSub_ext _ _ _ ihθ ihA ihM =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have e := denCtx_unique hD hD'; subst e
    obtain ⟨G', R, s, hG', hR, hs⟩ := ihM
    have eG := denCtx_unique hG hG'; subst eG
    have eR := denTy_unique hR (.substTy hD hP hf); subst eR
    exact ⟨G, gExt D P, gExtSub f s, hG, .ext hD hP, .ext hD hP hf hs⟩
  | wfSub_wk _ _ ihΓ ihA =>
    obtain ⟨G, hG⟩ := ihΓ; obtain ⟨G', P, hG', hP⟩ := ihA
    have e := denCtx_unique hG hG'; subst e
    exact ⟨gExt G P, G, gWk G P, .ext hG hP, hG, .wk hG hP⟩
  | wfSub_conv _ _ _ ih ihΓ ihΔ =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨D', hD1, hD2⟩ := ihΔ; have eD := denCtx_unique hD hD1; subst eD
    exact ⟨G, D, f, hG2, hD2, hf⟩
  | eqSub_refl _ ih => obtain ⟨G, D, f, hG, hD, hf⟩ := ih; exact ⟨G, D, f, hG, hD, hf, hf⟩
  | eqSub_symm _ ih => obtain ⟨G, D, f, hG, hD, h1, h2⟩ := ih; exact ⟨G, D, f, hG, hD, h2, h1⟩
  | eqSub_trans _ _ ih1 ih2 =>
    obtain ⟨G, D, f, hG, hD, h1, h2⟩ := ih1; obtain ⟨G', D', f', hG', hD', h2', h3⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eD := denCtx_unique hD hD'; subst eD
    have ef := denSub_unique h2 h2'; subst ef; exact ⟨G, D, f, hG, hD, h1, h3⟩
  | eqSub_conv _ _ _ ih ihΓ ihΔ =>
    obtain ⟨G, D, f, hG, hD, h1, h2⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨D', hD1, hD2⟩ := ihΔ; have eD := denCtx_unique hD hD1; subst eD
    exact ⟨G, D, f, hG2, hD2, h1, h2⟩
  | eqSub_id_cong _ ih =>
    obtain ⟨G, hG1, hG2⟩ := ih; exact ⟨G, G, 𝟭 G, hG1, hG1, .id hG1, .id hG2⟩
  | eqSub_wk_cong _ _ ihΓ ihA =>
    obtain ⟨G, hG1, hG2⟩ := ihΓ; obtain ⟨G', P, hG', hA1, hA2⟩ := ihA
    have eG := denCtx_unique hG1 hG'; subst eG
    exact ⟨gExt G P, G, gWk G P, .ext hG1 hA1, hG1, .wk hG1 hA1, .wk hG2 hA2⟩
  | eqSub_comp_cong _ _ _ ihΔ ih1 ih2 =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨G, D1, f1, hG, hD1', h1, h1'⟩ := ih1; have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨D2, X, f2, hD2', hX, h2, h2'⟩ := ih2; have e2 := denCtx_unique hD1 hD2'; subst e2
    exact ⟨G, X, f1 ⋙ f2, hG, hX, .comp hD1 h1 h2, .comp hD2 h1' h2'⟩
  | eqSub_ext_cong _ _ _ _ ihΔ ihA ihθ ihM =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
    obtain ⟨G, D1, f, hG, hD1', h1, h2⟩ := ihθ; have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨G', R, s, hG', hR, hm1, hm2⟩ := ihM; have eG := denCtx_unique hG hG'; subst eG
    have eR := denTy_unique hR (.substTy hD1 hA1 h1); subst eR
    exact ⟨G, gExt D P, gExtSub f s, hG, .ext hD1 hA1,
      .ext hD1 hA1 h1 hm1, .ext hD2 hA2 h2 hm2⟩
  | eqSub_id_comp _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih; exact ⟨G, D, f, hG, hD, .comp hG (.id hG) hf, hf⟩
  | eqSub_comp_id _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih; exact ⟨G, D, f, hG, hD, .comp hD hf (.id hD), hf⟩
  | eqSub_comp_assoc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨G, D, f1, hG, hD, hf1⟩ := ih1; obtain ⟨D', X, f2, hD', hX, hf2⟩ := ih2
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨X', Y, f3, hX', hY, hf3⟩ := ih3; have eX := denCtx_unique hX hX'; subst eX
    have h1 : DenSub G Y _ ((f1 ⋙ f2) ⋙ f3) := .comp hX (.comp hD hf1 hf2) hf3
    have h2 : DenSub G Y _ (f1 ⋙ (f2 ⋙ f3)) := .comp hD hf1 (.comp hX hf2 hf3)
    exact ⟨G, Y, (f1 ⋙ f2) ⋙ f3, hG, hY, h1, h2⟩
  | eqSub_emp_uniq _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih; have eD := denCtx_unique hD .empty; subst eD
    have ef := gEmp_uniq f; subst ef; exact ⟨G, gEmpty, gEmp G, hG, .empty, hf, .emp hG⟩
  | eqSub_ext_wk _ _ _ ihθ ihA ihM =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G', R, s, hG', hR, hs⟩ := ihM; have eG := denCtx_unique hG hG'; subst eG
    have eR := denTy_unique hR (.substTy hD hP hf); subst eR
    have h1 : DenSub G D (.comp (.ext _ _) (.ext _ _ _ _) (.wk _ _)) (gExtSub f s ⋙ gWk D P) :=
      .comp (.ext hD hP) (.ext hD hP hf hs) (.wk hD hP)
    rw [gExtSub_wk f s] at h1; exact ⟨G, D, f, hG, hD, h1, hf⟩
  | eqSub_ext_eta _ _ ihA ihθ =>
    obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨G, E, f, hG, hE, hf⟩ := ihθ
    have eE := denCtx_unique hE (.ext hD hP); subst eE
    have h1 : DenSub G (gExt D P) _ (gExtSub (f ⋙ gWk D P) (gSubstTm (gQ D P) f)) :=
      .ext hD hP (.comp (.ext hD hP) hf (.wk hD hP))
        (.substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hf (.q hD hP))
    rw [gExtSub_eta f] at h1; exact ⟨G, gExt D P, f, hG, .ext hD hP, h1, hf⟩
  | eqSub_ext_comp _ _ _ _ ihσ ihθ ihA ihM =>
    obtain ⟨G', G, fs, hG', hG, hσ⟩ := ihσ; obtain ⟨G2, D, f, hG2, hD, hf⟩ := ihθ
    have eG := denCtx_unique hG hG2; subst eG
    obtain ⟨D', P, hD', hP⟩ := ihA; have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G3, R, s, hG3, hR, hs⟩ := ihM; have eG3 := denCtx_unique hG hG3; subst eG3
    have eR := denTy_unique hR (.substTy hD hP hf); subst eR
    have h1 : DenSub G' (gExt D P) _ (fs ⋙ gExtSub f s) := .comp hG hσ (.ext hD hP hf hs)
    have h2 : DenSub G' (gExt D P) _ (gExtSub (fs ⋙ f) (gSubstTm s fs)) :=
      .ext hD hP (.comp hG hσ hf) (.substTm hG (.substTy hD hP hf) hσ hs)
    rw [gExtSub_comp fs f s] at h1; exact ⟨G', gExt D P, _, hG', .ext hD hP, h1, h2⟩
  -- Substitution Equivalences
  | wfSubEq_refl _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih; exact ⟨G, D, f, f, 𝟙 f, hG, hD, hf, hf, .refl hf⟩
  | wfSubEq_symm _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact ⟨G, D, f2, f1, gSubEqSymm η, hG, hD, h2, h1, .symm hη⟩
  | wfSubEq_trans _ _ ih1 ih2 =>
    obtain ⟨G, D, f1, f2, η1, hG, hD, h1, h2, hη1⟩ := ih1
    obtain ⟨G', D', f2', f3, η2, hG', hD', h2', h3, hη2⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eD := denCtx_unique hD hD'; subst eD
    have ef := denSub_unique h2 h2'; subst ef
    exact ⟨G, D, f1, f3, η1 ≫ η2, hG, hD, h1, h3, .trans h2 hη1 hη2⟩
  | wfSubEq_compEq _ _ ih1 ih2 =>
    obtain ⟨G, D, f1, f2, η1, hG, hD, h1, h2, hη1⟩ := ih1
    obtain ⟨D', X, g1, g2, η2, hD', hX, k1, k2, hη2⟩ := ih2
    have eD := denCtx_unique hD hD'; subst eD
    exact ⟨G, X, f1 ⋙ g1, f2 ⋙ g2, η1 ◫ η2, hG, hX,
      .comp hD h1 k1, .comp hD h2 k2, .compEq hD hη1 hη2⟩
  | wfSubEq_empEq _ ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨G, gEmpty, gEmp G, gEmp G, gEmpEq G, hG, .empty, .emp hG, .emp hG, .empEq hG⟩
  | wfSubEq_extEq _ _ _ _ _ ihA ihδ ihM1 ihM2 ihα =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, D', f1, f2, η, hG, hD', hθ1, hθ2, hη⟩ := ihδ
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G1, R1, s1, hG1, hR1, hs1⟩ := ihM1; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.substTy hD hP hθ1); subst eR1
    obtain ⟨G2, R2, s2, hG2, hR2, hs2⟩ := ihM2; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
    obtain ⟨G3, R3, u1, u2, β, hG3, hR3, hu1, hu2, hβ⟩ := ihα
    have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 (.substTy hD hP hθ2); subst eR3
    have eu1 := eq_of_heq (denTm_unique hu1 (.map hD hP hη hs1)).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hs2 hu2).2; subst eu2
    exact ⟨G, gExt D P, gExtSub f1 s1, gExtSub f2 s2, gExtSubEq η β, hG, .ext hD hP,
      .ext hD hP hθ1 hs1, .ext hD hP hθ2 hs2, .extEq hD hP hη hs1 hs2 hβ⟩
  | wfSubEq_conv _ _ _ _ _ ih ihΓ ihΔ ih1 ih2 =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨D', hD1, hD2⟩ := ihΔ; have eD := denCtx_unique hD hD1; subst eD
    obtain ⟨G1, D1, f1', hG1', hD1', ha1, hb1⟩ := ih1
    have eG1 := denCtx_unique hG hG1'; subst eG1; have eD1 := denCtx_unique hD hD1'; subst eD1
    have ef1 := denSub_unique h1 ha1; subst ef1
    obtain ⟨G2, D2, f2', hG2', hD2', ha2, hb2⟩ := ih2
    have eG2 := denCtx_unique hG hG2'; subst eG2; have eD2 := denCtx_unique hD hD2'; subst eD2
    have ef2 := denSub_unique h2 ha2; subst ef2
    exact ⟨G, D, f1, f2, η, hG2, hD2, hb1, hb2, hη⟩
  | eqSubEq_refl _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη, hη⟩
  | eqSubEq_symm _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη1, hη2⟩ := ih
    exact ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη2, hη1⟩
  | eqSubEq_trans _ _ ih1 ih2 =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, ha, hb⟩ := ih1
    obtain ⟨G', D', f1', f2', η', hG', hD', h1', h2', hb', hc⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨e1, e2, eη⟩ := denSubEq_unique hb hb'; subst e1; subst e2; cases eη
    exact ⟨G, D, f1, f2, η, hG, hD, h1, h2, ha, hc⟩
  | eqSubEq_conv _ _ _ _ _ ih ihΓ ihΔ ih1 ih2 =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hd1, hd2⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨D', hD1, hD2⟩ := ihΔ; have eD := denCtx_unique hD hD1; subst eD
    obtain ⟨G1, D1, f1', hG1', hD1', ha1, hb1⟩ := ih1
    have eG1 := denCtx_unique hG hG1'; subst eG1; have eD1 := denCtx_unique hD hD1'; subst eD1
    have ef1 := denSub_unique h1 ha1; subst ef1
    obtain ⟨G2, D2, f2', hG2', hD2', ha2, hb2⟩ := ih2
    have eG2 := denCtx_unique hG hG2'; subst eG2; have eD2 := denCtx_unique hD hD2'; subst eD2
    have ef2 := denSub_unique h2 ha2; subst ef2
    exact ⟨G, D, f1, f2, η, hG2, hD2, hb1, hb2, hd1, hd2⟩
  | eqSubEq_refl_cong _ ih =>
    obtain ⟨G, D, f, hG, hD, h1, h2⟩ := ih
    exact ⟨G, D, f, f, 𝟙 f, hG, hD, h1, h2, .refl h1, .refl h2⟩
  | eqSubEq_symm_cong _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hd1, hd2⟩ := ih
    exact ⟨G, D, f2, f1, gSubEqSymm η, hG, hD, h2, h1, .symm hd1, .symm hd2⟩
  | eqSubEq_trans_cong _ _ _ ihθ ih1 ih2 =>
    obtain ⟨G, D, f1, f2, η1, hG, hD, h1, h2, ha1, hb1⟩ := ih1
    obtain ⟨G0, D0, f20, hG0, hD0, k2a, k2b⟩ := ihθ
    have eG0 := denCtx_unique hG hG0; subst eG0; have eD0 := denCtx_unique hD hD0; subst eD0
    have ef0 := denSub_unique h2 k2a; subst ef0
    obtain ⟨G', D', f2', f3, η2, hG', hD', h2', h3, ha2, hb2⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eD := denCtx_unique hD hD'; subst eD
    have ef := denSub_unique h2 h2'; subst ef
    exact ⟨G, D, f1, f3, η1 ≫ η2, hG, hD, h1, h3, .trans h2 ha1 ha2, .trans k2b hb1 hb2⟩
  | eqSubEq_compEq_cong _ _ _ ihΔ ih1 ih2 =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨G, D1, f1, f2, η1, hG, hD1', h1, h2, ha1, hb1⟩ := ih1
    have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨D2, X, g1, g2, η2, hD2', hX, k1, k2, ha2, hb2⟩ := ih2
    have e2 := denCtx_unique hD1 hD2'; subst e2
    exact ⟨G, X, f1 ⋙ g1, f2 ⋙ g2, η1 ◫ η2, hG, hX,
      .comp hD1 h1 k1, .comp hD1 h2 k2, .compEq hD1 ha1 ha2, .compEq hD2 hb1 hb2⟩
  | eqSubEq_extEq_cong _ _ _ _ _ _ ihΔ ihA ihM1 ihM2 ihδ ihα =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
    obtain ⟨G, D1, f1, f2, η, hG, hD1', hθ1, hθ2, hd1, hd2⟩ := ihδ
    have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨G1, R1, s1, hG1, hR1, hs1a, hs1b⟩ := ihM1; have eG1 := denCtx_unique hG hG1; subst eG1
    have eR1 := denTy_unique hR1 (.substTy hD1 hA1 hθ1); subst eR1
    obtain ⟨G2, R2, s2, hG2, hR2, hs2a, hs2b⟩ := ihM2; have eG2 := denCtx_unique hG hG2; subst eG2
    have eR2 := denTy_unique hR2 (.substTy hD1 hA1 hθ2); subst eR2
    obtain ⟨G3, R3, u1, u2, β, hG3, hR3, hu1, hu2, hα1, hα2⟩ := ihα
    have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 (.substTy hD1 hA1 hθ2); subst eR3
    have eu1 := eq_of_heq (denTm_unique hu1 (.map hD1 hA1 hd1 hs1a)).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hs2a hu2).2; subst eu2
    exact ⟨G, gExt D P, gExtSub f1 s1, gExtSub f2 s2, gExtSubEq η β, hG, .ext hD1 hA1,
      .ext hD1 hA1 hθ1 hs1a, .ext hD1 hA1 hθ2 hs2a,
      .extEq hD1 hA1 hd1 hs1a hs2a hα1, .extEq hD2 hA2 hd2 hs1b hs2b hα2⟩
  | eqSubEq_id_trans _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact sound_eqSubEq_of_heq hG hD h1 h2 (.trans h1 (.refl h1) hη) hη rfl rfl rfl rfl
      (heq_of_eq (Category.id_comp η))
  | eqSubEq_trans_id _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact sound_eqSubEq_of_heq hG hD h1 h2 (.trans h2 hη (.refl h2)) hη rfl rfl rfl rfl
      (heq_of_eq (Category.comp_id η))
  | eqSubEq_trans_assoc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨G, D, f1, f2, η1, hG, hD, h1, h2, hη1⟩ := ih1
    obtain ⟨G2, D2, f2', f3, η2, hG2, hD2, h2', h3, hη2⟩ := ih2
    have eG2 := denCtx_unique hG hG2; subst eG2; have eD2 := denCtx_unique hD hD2; subst eD2
    have ef2 := denSub_unique h2 h2'; subst ef2
    obtain ⟨G3, D3, f3', f4, η3, hG3, hD3, h3', h4, hη3⟩ := ih3
    have eG3 := denCtx_unique hG hG3; subst eG3; have eD3 := denCtx_unique hD hD3; subst eD3
    have ef3 := denSub_unique h3 h3'; subst ef3
    exact sound_eqSubEq_of_heq hG hD h1 h4
      (.trans h3 (.trans h2 hη1 hη2) hη3) (.trans h2 hη1 (.trans h3 hη2 hη3))
      rfl rfl rfl rfl (heq_of_eq (Category.assoc η1 η2 η3))
  | eqSubEq_symm_trans _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact sound_eqSubEq_of_heq hG hD h2 h2 (.trans h1 (.symm hη) hη) (.refl h2) rfl rfl rfl rfl
      (heq_of_eq (gSubEqSymm_trans η))
  | eqSubEq_trans_symm _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact sound_eqSubEq_of_heq hG hD h1 h1 (.trans h2 hη (.symm hη)) (.refl h1) rfl rfl rfl rfl
      (heq_of_eq (gSubEq_trans_symm η))
  | eqSubEq_compEq_refl _ _ ih1 ih2 =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih1; obtain ⟨D', X, g, hD', hX, hg⟩ := ih2
    have eD := denCtx_unique hD hD'; subst eD
    exact sound_eqSubEq_of_heq hG hX (.comp hD hf hg) (.comp hD hf hg)
      (.compEq hD (.refl hf) (.refl hg)) (.refl (.comp hD hf hg)) rfl rfl rfl rfl
      (heq_of_eq (gSubEq_hcomp_refl f g))
  | eqSubEq_compEq_interchange _ _ _ _ ih1 ih1' ih2 ih2' =>
    obtain ⟨G, D, f1, f2, η1, hG, hD, h1, h2, hd1⟩ := ih1
    obtain ⟨G2, D2, f2', f3, η1', hG2, hD2, h2', h3, hd1'⟩ := ih1'
    have eG2 := denCtx_unique hG hG2; subst eG2; have eD2 := denCtx_unique hD hD2; subst eD2
    have ef2 := denSub_unique h2 h2'; subst ef2
    obtain ⟨D3, X, g1, g2, η2, hD3, hX, k1, k2, hd2⟩ := ih2
    have eD3 := denCtx_unique hD hD3; subst eD3
    obtain ⟨D4, X2, g2', g3, η2', hD4, hX2, k2', k3, hd2'⟩ := ih2'
    have eD4 := denCtx_unique hD hD4; subst eD4; have eX2 := denCtx_unique hX hX2; subst eX2
    have eg2 := denSub_unique k2 k2'; subst eg2
    exact sound_eqSubEq_of_heq hG hX (.comp hD h1 k1) (.comp hD h3 k3)
      (.compEq hD (.trans h2 hd1 hd1') (.trans k2 hd2 hd2'))
      (.trans (.comp hD h2 k2) (.compEq hD hd1 hd2) (.compEq hD hd1' hd2')) rfl rfl rfl rfl
      (heq_of_eq (gSubEq_hcomp_interchange η1 η1' η2 η2'))
  | eqSubEq_compEq_id_left _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact sound_eqSubEq_of_heq hG hD h1 h2 (.compEq hG (.refl (.id hG)) hη) hη rfl rfl rfl rfl
      (heq_of_eq (gSubEq_hcomp_id_left η))
  | eqSubEq_compEq_id_right _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    exact sound_eqSubEq_of_heq hG hD h1 h2 (.compEq hD hη (.refl (.id hD))) hη rfl rfl rfl rfl
      (heq_of_eq (gSubEq_hcomp_id_right η))
  | eqSubEq_compEq_assoc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨G, D, f1, f2, η1, hG, hD, h1, h2, hd1⟩ := ih1
    obtain ⟨D2, X, g1, g2, η2, hD2, hX, k1, k2, hd2⟩ := ih2
    have eD2 := denCtx_unique hD hD2; subst eD2
    obtain ⟨X2, Y, m1, m2, η3, hX2, hY, l1, l2, hd3⟩ := ih3
    have eX2 := denCtx_unique hX hX2; subst eX2
    exact sound_eqSubEq_of_heq hG hY
      (.comp hX (.comp hD h1 k1) l1) (.comp hX (.comp hD h2 k2) l2)
      (.compEq hX (.compEq hD hd1 hd2) hd3) (.compEq hD hd1 (.compEq hX hd2 hd3))
      rfl rfl rfl rfl (heq_of_eq (gSubEq_hcomp_assoc η1 η2 η3))
  | eqSubEq_empEq_uniq _ ih =>
    obtain ⟨G, D, f1, f2, η, hG, hD, h1, h2, hη⟩ := ih
    have eD := denCtx_unique hD .empty; subst eD
    have ef1 := gEmp_uniq f1; have ef2 := gEmp_uniq f2
    exact sound_eqSubEq_of_heq hG .empty (.emp hG) (.emp hG) hη (.empEq hG)
      ef1 ef2 rfl rfl (gEmpEq_uniq η)
  | eqSubEq_extEq_wk _ _ _ _ _ ihA ihδ ihM1 ihM2 ihα =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, D', f1, f2, η, hG, hD', hθ1, hθ2, hη⟩ := ihδ
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G1, R1, s1, hG1, hR1, hs1⟩ := ihM1; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.substTy hD hP hθ1); subst eR1
    obtain ⟨G2, R2, s2, hG2, hR2, hs2⟩ := ihM2; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
    obtain ⟨G3, R3, u1, u2, β, hG3, hR3, hu1, hu2, hβ⟩ := ihα
    have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 (.substTy hD hP hθ2); subst eR3
    have eu1 := eq_of_heq (denTm_unique hu1 (.map hD hP hη hs1)).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hs2 hu2).2; subst eu2
    exact sound_eqSubEq_of_heq hG hD hθ1 hθ2
      (denSubEq_wkEqSub hD hP (.extEq hD hP hη hs1 hs2 hβ)) hη
      (gExtSub_wk f1 s1) (gExtSub_wk f2 s2) rfl rfl (heq_of_eq (gExtSubEq_wk η β))
  | eqSubEq_extEq_eta _ _ ihA ihδ =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, E, f1, f2, η, hG, hE, hθ1, hθ2, hη⟩ := ihδ
    have eE := denCtx_unique hE (.ext hD hP); subst eE
    have hL : DenSubEq G (gExt D P) _ (gExtSubEq (η ◫ 𝟙 (gWk D P)) (gQEq η)) :=
      .extEq hD hP (denSubEq_wkEqSub hD hP hη)
        (.substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ1 (.q hD hP))
        (.substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ2 (.q hD hP))
        (.qEq hD hP hη)
    exact sound_eqSubEq_of_heq hG (.ext hD hP) hθ1 hθ2 hL hη
      (gExtSub_eta f1) (gExtSub_eta f2) rfl rfl (heq_of_eq (gExtSubEq_eta η))
  | eqSubEq_extEq_refl _ _ _ ihθ ihA ihM =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G', R, s, hG', hR, hs⟩ := ihM; have eG := denCtx_unique hG hG'; subst eG
    have eR := denTy_unique hR (.substTy hD hP hf); subst eR
    obtain ⟨r, hr, hdr⟩ := denTmEq_cast rfl (heq_of_eq (gMap_refl P f s)) HEq.rfl (.refl hs)
    exact sound_eqSubEq_of_heq hG (.ext hD hP) (.ext hD hP hf hs) (.ext hD hP hf hs)
      (.extEq hD hP (.refl hf) hs hs hdr) (.refl (.ext hD hP hf hs)) rfl rfl rfl rfl
      (heq_of_eq (gExtSubEq_refl f s r hr))
  | eqSubEq_extEq_trans _ _ _ _ _ _ _ _ ihA ihδ1 ihδ2 ihM1 ihM2 ihM3 ihα1 ihα2 =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, D1, f1, f2, η1, hG, hD1, hθ1, hθ2, hδ1⟩ := ihδ1
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G2, D2, f2', f3, η2, hG2, hD2, hθ2', hθ3, hδ2⟩ := ihδ2
    have eG2 := denCtx_unique hG hG2; subst eG2; have eD2 := denCtx_unique hD hD2; subst eD2
    have ef2 := denSub_unique hθ2' hθ2; subst ef2
    obtain ⟨G3, R1, s1, hG3, hR1, hs1⟩ := ihM1; have e3 := denCtx_unique hG hG3; subst e3
    have eR1 := denTy_unique hR1 (.substTy hD hP hθ1); subst eR1
    obtain ⟨G4, R2, s2, hG4, hR2, hs2⟩ := ihM2; have e4 := denCtx_unique hG hG4; subst e4
    have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
    obtain ⟨G5, R3, s3, hG5, hR3, hs3⟩ := ihM3; have e5 := denCtx_unique hG hG5; subst e5
    have eR3 := denTy_unique hR3 (.substTy hD hP hθ3); subst eR3
    obtain ⟨G6, R4, u1, u2, β1, hG6, hR4, hu1, hu2, hα1⟩ := ihα1
    have e6 := denCtx_unique hG hG6; subst e6
    have eR4 := denTy_unique hR4 (.substTy hD hP hθ2); subst eR4
    have eu1 := eq_of_heq (denTm_unique hu1 (.map hD hP hδ1 hs1)).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hs2 hu2).2; subst eu2
    obtain ⟨G7, R5, v1, v2, β2, hG7, hR5, hv1, hv2, hα2⟩ := ihα2
    have e7 := denCtx_unique hG hG7; subst e7
    have eR5 := denTy_unique hR5 (.substTy hD hP hθ3); subst eR5
    have ev1 := eq_of_heq (denTm_unique hv1 (.map hD hP hδ2 hs2)).2; subst ev1
    have ev2 := eq_of_heq (denTm_unique hs3 hv2).2; subst ev2
    exact sound_eqSubEq_extEq_trans hG hD hP hθ1 hθ2 hθ3 hδ1 hδ2 hs1 hs2 hs3 hα1 hα2
  | eqSubEq_extEq_comp_left _ _ _ _ _ _ ihσ ihA ihδ ihM1 ihM2 ihα =>
    obtain ⟨G', G, fs, hG', hG, hσ⟩ := ihσ; obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G1, D1, f1, f2, η, hG1, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eG1 := denCtx_unique hG hG1; subst eG1; have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G2, R1, s1, hG2, hR1, hs1⟩ := ihM1; have e2 := denCtx_unique hG hG2; subst e2
    have eR1 := denTy_unique hR1 (.substTy hD hP hθ1); subst eR1
    obtain ⟨G3, R2, s2, hG3, hR2, hs2⟩ := ihM2; have e3 := denCtx_unique hG hG3; subst e3
    have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
    obtain ⟨G4, R3, u1, u2, β, hG4, hR3, hu1, hu2, hα⟩ := ihα
    have e4 := denCtx_unique hG hG4; subst e4
    have eR3 := denTy_unique hR3 (.substTy hD hP hθ2); subst eR3
    have eu1 := eq_of_heq (denTm_unique hu1 (.map hD hP hδ hs1)).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hs2 hu2).2; subst eu2
    exact sound_eqSubEq_extEq_comp_left hG' hG hD hP hσ hθ1 hθ2 hδ hs1 hs2 hα
  | eqSubEq_ext_compEq _ _ _ _ ihδ ihθ ihA ihM =>
    obtain ⟨G', G, fs1, fs2, η, hG', hG, hσ1, hσ2, hδ⟩ := ihδ
    obtain ⟨G1, D, f, hG1, hD, hθ⟩ := ihθ; have eG1 := denCtx_unique hG hG1; subst eG1
    obtain ⟨D1, P, hD1, hP⟩ := ihA; have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G2, R, s, hG2, hR, hs⟩ := ihM; have eG2 := denCtx_unique hG hG2; subst eG2
    have eR := denTy_unique hR (.substTy hD hP hθ); subst eR
    exact sound_eqSubEq_ext_compEq hG' hG hD hP hσ1 hσ2 hδ hθ hs
  -- Types
  | wfTy_substTy _ _ ihθ ihA =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD; exact ⟨G, f ⋙ P, hG, .substTy hD hP hf⟩
  | wfTy_bool _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gBool, hG, .bool⟩
  | wfTy_unit _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gUnit, hG, .unit⟩
  | wfTy_pi _ _ ihA ihB =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE; exact ⟨G, gPi P Q, hG, .pi hP hQ⟩
  | wfTy_sigma _ _ ihA ihB =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE; exact ⟨G, gSigma P Q, hG, .sigma hP hQ⟩
  | wfTy_idTy _ _ _ ihA ihM ihN =>
    obtain ⟨G, P, hG, hP⟩ := ihA
    obtain ⟨G1, P1, sM, hG1, hP1, hsM⟩ := ihM
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨G2, P2, sN, hG2, hP2, hsN⟩ := ihN
    have e2 := denCtx_unique hG hG2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
    exact ⟨G, gIdTy P sM sN, hG, .idTy hP hsM hsN⟩
  | wfTy_univ _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gUnivGrpd, hG, .univ⟩
  | wfTy_el _ ih =>
    obtain ⟨G, P, sc, hG, hP, hsc⟩ := ih; have eP := denTy_unique hP .univ; subst eP
    exact ⟨G, gEl sc, hG, .el hsc⟩
  | wfTy_conv _ _ ih ihΓ =>
    obtain ⟨G, P, hG, hP⟩ := ih; obtain ⟨G', hG1, hG2⟩ := ihΓ
    have eG := denCtx_unique hG hG1; subst eG; exact ⟨G, P, hG2, hP⟩
  | eqTy_refl _ ih => obtain ⟨G, P, hG, hP⟩ := ih; exact ⟨G, P, hG, hP, hP⟩
  | eqTy_symm _ ih => obtain ⟨G, P, hG, h1, h2⟩ := ih; exact ⟨G, P, hG, h2, h1⟩
  | eqTy_trans _ _ ih1 ih2 =>
    obtain ⟨G, P, hG, h1, h2⟩ := ih1; obtain ⟨G', P', hG', h2', h3⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eP := denTy_unique h2 h2'; subst eP
    exact ⟨G, P, hG, h1, h3⟩
  | eqTy_conv _ _ ih ihΓ =>
    obtain ⟨G, P, hG, h1, h2⟩ := ih; obtain ⟨G', hG1, hG2⟩ := ihΓ
    have eG := denCtx_unique hG hG1; subst eG; exact ⟨G, P, hG2, h1, h2⟩
  | eqTy_substTy_cong _ _ _ ihΔ ihθ ihA =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨G, D1, f, hG, hD1', h1, h2⟩ := ihθ; have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨D2, P, hD2', hA1, hA2⟩ := ihA; have e2 := denCtx_unique hD1 hD2'; subst e2
    exact ⟨G, f ⋙ P, hG, .substTy hD1 hA1 h1, .substTy hD2 hA2 h2⟩
  | eqTy_pi_cong _ _ ihA ihB =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    exact ⟨G, gPi P Q, hG, .pi hA1 hB1, .pi hA2 hB2⟩
  | eqTy_sigma_cong _ _ ihA ihB =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    exact ⟨G, gSigma P Q, hG, .sigma hA1 hB1, .sigma hA2 hB2⟩
  | eqTy_idTy_cong _ _ _ ihA ihM ihN =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA
    obtain ⟨G1, P1, sM, hG1, hP1, hm1, hm2⟩ := ihM
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hA1 hP1; subst eP1
    obtain ⟨G2, P2, sN, hG2, hP2, hn1, hn2⟩ := ihN
    have e2 := denCtx_unique hG hG2; subst e2; have eP2 := denTy_unique hA1 hP2; subst eP2
    exact ⟨G, gIdTy P sM sN, hG, .idTy hA1 hm1 hn1, .idTy hA2 hm2 hn2⟩
  | eqTy_el_cong _ ih =>
    obtain ⟨G, P, sc, hG, hP, h1, h2⟩ := ih; have eP := denTy_unique hP .univ; subst eP
    exact ⟨G, gEl sc, hG, .el h1, .el h2⟩
  | eqTy_substTy_id _ ih =>
    obtain ⟨G, P, hG, hP⟩ := ih; exact ⟨G, P, hG, .substTy hG hP (.id hG), hP⟩
  | eqTy_substTy_comp _ _ _ ih1 ih2 ihA =>
    obtain ⟨G, D, f1, hG, hD, hf1⟩ := ih1; obtain ⟨D', X, f2, hD', hX, hf2⟩ := ih2
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨X', P, hX', hP⟩ := ihA; have eX := denCtx_unique hX hX'; subst eX
    have h1 : DenTy G _ (f1 ⋙ (f2 ⋙ P)) := .substTy hD (.substTy hX hP hf2) hf1
    have h2 : DenTy G _ ((f1 ⋙ f2) ⋙ P) := .substTy hX hP (.comp hD hf1 hf2)
    exact ⟨G, f1 ⋙ f2 ⋙ P, hG, h1, h2⟩
  | eqTy_bool_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih; exact ⟨G, gConst G gBool, hG, .substTy hD .bool hf, .bool⟩
  | eqTy_unit_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih; exact ⟨G, gConst G gUnit, hG, .substTy hD .unit hf, .unit⟩
  | eqTy_pi_subst _ _ _ ihθ ihA ihB =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    have h2 : DenTy G _ (gPi (f ⋙ P) (gLiftSub P f ⋙ Q)) :=
      .pi (.substTy hD hP hf) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hf))
    rw [gPi_subst f P Q] at h2; exact ⟨G, f ⋙ gPi P Q, hG, .substTy hD (.pi hP hQ) hf, h2⟩
  | eqTy_sigma_subst _ _ _ ihθ ihA ihB =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    have h2 : DenTy G _ (gSigma (f ⋙ P) (gLiftSub P f ⋙ Q)) :=
      .sigma (.substTy hD hP hf) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hf))
    rw [gSigma_subst f P Q] at h2; exact ⟨G, f ⋙ gSigma P Q, hG, .substTy hD (.sigma hP hQ) hf, h2⟩
  | eqTy_idTy_subst _ _ _ _ ihθ ihA ihM ihN =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨D1, P1, sM, hD1, hP1, hsM⟩ := ihM
    have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨D2, P2, sN, hD2, hP2, hsN⟩ := ihN
    have e2 := denCtx_unique hD hD2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
    have h2 : DenTy G _ (gIdTy (f ⋙ P) (gSubstTm sM f) (gSubstTm sN f)) :=
      .idTy (.substTy hD hP hf) (.substTm hD hP hf hsM) (.substTm hD hP hf hsN)
    rw [gIdTy_subst f P sM sN] at h2
    exact ⟨G, f ⋙ gIdTy P sM sN, hG, .substTy hD (.idTy hP hsM hsN) hf, h2⟩
  | eqTy_univ_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    exact ⟨G, gConst G gUnivGrpd, hG, .substTy hD .univ hf, .univ⟩
  | eqTy_el_subst _ _ ihθ ihc =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, sc, hD', hP, hsc⟩ := ihc
    have eD := denCtx_unique hD hD'; subst eD; have eP := denTy_unique hP .univ; subst eP
    have h2 : DenTy G _ (gEl (gSubstTm sc f)) := .el (.substTm hD .univ hf hsc)
    rw [gEl_subst f sc] at h2; exact ⟨G, f ⋙ gEl sc, hG, .substTy hD (.el hsc) hf, h2⟩
  | eqTy_el_boolCode _ ih =>
    obtain ⟨G, hG⟩ := ih
    have h1 : DenTy G (.el .boolCode) (gEl (gBoolCode G)) := .el .boolCode
    rw [gEl_boolCode G] at h1; exact ⟨G, gConst G gBool, hG, h1, .bool⟩
  | eqTy_el_unitCode _ ih =>
    obtain ⟨G, hG⟩ := ih
    have h1 : DenTy G (.el .unitCode) (gEl (gUnitCode G)) := .el .unitCode
    rw [gEl_unitCode G] at h1; exact ⟨G, gConst G gUnit, hG, h1, .unit⟩
  -- Terms
  | wfTm_substTm _ _ _ ihθ ihA ihM =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨D1, P1, s, hD1, hP1, hs⟩ := ihM
    have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    exact ⟨G, f ⋙ P, gSubstTm s f, hG, .substTy hD hP hf, .substTm hD hP hf hs⟩
  | wfTm_q _ _ ihΓ ihA =>
    obtain ⟨G, hG⟩ := ihΓ; obtain ⟨G', P, hG', hP⟩ := ihA
    have eG := denCtx_unique hG hG'; subst eG
    exact ⟨gExt G P, gWk G P ⋙ P, gQ G P, .ext hG hP, .substTy hG hP (.wk hG hP), .q hG hP⟩
  | wfTm_map _ _ _ ihA ihδ ihM =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, D', f1, f2, η, hG, hD', hθ1, hθ2, hη⟩ := ihδ
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G', R, s, hG', hR, hs⟩ := ihM; have eG := denCtx_unique hG hG'; subst eG
    have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
    exact ⟨G, f2 ⋙ P, gMap P η s, hG, .substTy hD hP hθ2, .map hD hP hη hs⟩
  | wfTm_true _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gBool, gTrue G, hG, .bool, .true⟩
  | wfTm_false _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gBool, gFalse G, hG, .bool, .false⟩
  | wfTm_boolInd _ _ _ _ ihC iht ihf ihb =>
    obtain ⟨E, PC, hE, hPC⟩ := ihC; obtain ⟨G, R1, st, hG, hR1, hst⟩ := iht
    have eE := denCtx_unique hE (.ext hG .bool); subst eE
    have eR1 := denTy_unique hR1 (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .true))
    subst eR1
    obtain ⟨G2, R2, sf, hG2, hR2, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .false))
    subst eR2
    obtain ⟨G3, R3, sb, hG3, hR3, hsb⟩ := ihb; have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 .bool; subst eR3
    exact ⟨G, gSubSingle sb ⋙ PC, gBoolInd PC st sf sb, hG,
      .substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool hsb), .boolInd hPC hst hsf hsb⟩
  | wfTm_tt _ ih => obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gUnit, gTt G, hG, .unit, .tt⟩
  | wfTm_lam _ _ _ ihA ihB ihb =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨E', Q', sb, hE', hQ', hsb⟩ := ihb
    have eE' := denCtx_unique hE' (.ext hG hP); subst eE'
    have eQ' := denTy_unique hQ hQ'; subst eQ'
    exact ⟨G, gPi P Q, gLam sb, hG, .pi hP hQ, .lam hP hQ hsb⟩
  | wfTm_app _ _ _ _ ihA ihB ihf iha =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sf, hG1, hR1, hsf⟩ := ihf; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
    obtain ⟨G2, R2, sa, hG2, hR2, hsa⟩ := iha; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hP hR2; subst eR2
    exact ⟨G, gSubSingle sa ⋙ Q, gApp sf sa, hG,
      .substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa), .app hP hQ hsf hsa⟩
  | wfTm_pair _ _ _ _ ihA ihB iha ihb =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sa, hG1, hR1, hsa⟩ := iha; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hP hR1; subst eR1
    obtain ⟨G2, R2, sb, hG2, hR2, hsb⟩ := ihb; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa)); subst eR2
    exact ⟨G, gSigma P Q, gPair sa sb, hG, .sigma hP hQ, .pair hP hQ hsa hsb⟩
  | wfTm_fst _ _ _ ihA ihB ihp =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    exact ⟨G, P, gFst sp, hG, hP, .fst hP hQ hsp⟩
  | wfTm_snd _ _ _ ihA ihB ihp =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    exact ⟨G, gSubSingle (gFst sp) ⋙ Q, gSnd sp, hG,
      .substTy (.ext hG hP) hQ (denSub_subSingle hG hP (.fst hP hQ hsp)), .snd hP hQ hsp⟩
  | wfTm_homIntro _ _ ihA ihα =>
    obtain ⟨G, P, hG, hP⟩ := ihA
    obtain ⟨G1, P1, s1, s2, β, hG1, hP1, hs1, hs2, hβ⟩ := ihα
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    exact ⟨G, gIdTy P s1 s2, gHomIntro β, hG, .idTy hP hs1 hs2, .homIntro hP hs1 hs2 hβ⟩
  | wfTm_boolCode _ ih =>
    obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gUnivGrpd, gBoolCode G, hG, .univ, .boolCode⟩
  | wfTm_unitCode _ ih =>
    obtain ⟨G, hG⟩ := ih; exact ⟨G, gConst G gUnivGrpd, gUnitCode G, hG, .univ, .unitCode⟩
  | wfTm_conv _ _ _ ih ihΓ ihA =>
    obtain ⟨G, P, s, hG, hP, hs⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨G2, P', hG2', hA1, hA2⟩ := ihA; have eG2 := denCtx_unique hG hG2'; subst eG2
    have eP := denTy_unique hP hA1; subst eP; exact ⟨G, P, s, hG2, hA2, hs⟩
  | eqTm_refl _ ih => obtain ⟨G, P, s, hG, hP, hs⟩ := ih; exact ⟨G, P, s, hG, hP, hs, hs⟩
  | eqTm_symm _ ih => obtain ⟨G, P, s, hG, hP, h1, h2⟩ := ih; exact ⟨G, P, s, hG, hP, h2, h1⟩
  | eqTm_trans _ _ ih1 ih2 =>
    obtain ⟨G, P, s, hG, hP, h1, h2⟩ := ih1; obtain ⟨G', P', s', hG', hP', h2', h3⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eP := denTy_unique hP hP'; subst eP
    have es := eq_of_heq (denTm_unique h2 h2').2; subst es; exact ⟨G, P, s, hG, hP, h1, h3⟩
  | eqTm_conv _ _ _ ih ihΓ ihA =>
    obtain ⟨G, P, s, hG, hP, h1, h2⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨G2, P', hG2', hA1, hA2⟩ := ihA; have eG2 := denCtx_unique hG hG2'; subst eG2
    have eP := denTy_unique hP hA1; subst eP; exact ⟨G, P, s, hG2, hA2, h1, h2⟩
  | eqTm_substTm_cong _ _ _ _ ihΔ ihA ihθ ihM =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
    obtain ⟨G, D1, f, hG, hD1', hθ1, hθ2⟩ := ihθ; have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨D2, P1, s, hD2', hP1, hm1, hm2⟩ := ihM
    have e2 := denCtx_unique hD1 hD2'; subst e2; have eP1 := denTy_unique hA1 hP1; subst eP1
    exact ⟨G, f ⋙ P, gSubstTm s f, hG, .substTy hD1 hA1 hθ1,
      .substTm hD1 hA1 hθ1 hm1, .substTm hD2 hA2 hθ2 hm2⟩
  | eqTm_q_cong _ _ ihΓ ihA =>
    obtain ⟨G, hG1, hG2⟩ := ihΓ; obtain ⟨G', P, hG', hA1, hA2⟩ := ihA
    have eG := denCtx_unique hG1 hG'; subst eG
    exact ⟨gExt G P, gWk G P ⋙ P, gQ G P, .ext hG1 hA1,
      .substTy hG1 hA1 (.wk hG1 hA1), .q hG1 hA1, .q hG2 hA2⟩
  | eqTm_map_cong _ _ _ _ ihΔ ihA ihδ ihM =>
    obtain ⟨D, hD1, hD2⟩ := ihΔ
    obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
    obtain ⟨G, D1, f1, f2, η, hG, hD1', hθ1, hθ2, hd1, hd2⟩ := ihδ
    have e1 := denCtx_unique hD1 hD1'; subst e1
    obtain ⟨G1, R, s, hG1, hR, hm1, hm2⟩ := ihM; have eG1 := denCtx_unique hG hG1; subst eG1
    have eR := denTy_unique hR (.substTy hD1 hA1 hθ1); subst eR
    exact ⟨G, f2 ⋙ P, gMap P η s, hG, .substTy hD1 hA1 hθ2,
      .map hD1 hA1 hd1 hm1, .map hD2 hA2 hd2 hm2⟩
  | eqTm_boolInd_cong _ _ _ _ ihC iht ihf ihb =>
    obtain ⟨E, PC, hE, hC1, hC2⟩ := ihC; obtain ⟨G, R1, st, hG, hR1, ht1, ht2⟩ := iht
    have eE := denCtx_unique hE (.ext hG .bool); subst eE
    have eR1 := denTy_unique hR1 (.substTy (.ext hG .bool) hC1 (denSub_subSingle hG .bool .true))
    subst eR1
    obtain ⟨G2, R2, sf, hG2, hR2, hf1, hf2⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG .bool) hC1 (denSub_subSingle hG .bool .false))
    subst eR2
    obtain ⟨G3, R3, sb, hG3, hR3, hb1, hb2⟩ := ihb; have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 .bool; subst eR3
    exact ⟨G, gSubSingle sb ⋙ PC, gBoolInd PC st sf sb, hG,
      .substTy (.ext hG .bool) hC1 (denSub_subSingle hG .bool hb1),
      .boolInd hC1 ht1 hf1 hb1, .boolInd hC2 ht2 hf2 hb2⟩
  | eqTm_lam_cong _ _ _ ihA ihB ihb =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    obtain ⟨E', Q', sb, hE', hQ', hb1, hb2⟩ := ihb
    have eE' := denCtx_unique hE' (.ext hG hA1); subst eE'
    have eQ' := denTy_unique hB1 hQ'; subst eQ'
    exact ⟨G, gPi P Q, gLam sb, hG, .pi hA1 hB1, .lam hA1 hB1 hb1, .lam hA2 hB2 hb2⟩
  | eqTm_app_cong _ _ _ _ ihA ihB ihf iha =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    obtain ⟨G1, R1, sf, hG1, hR1, hf1, hf2⟩ := ihf; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.pi hA1 hB1); subst eR1
    obtain ⟨G2, R2, sa, hG2, hR2, ha1, ha2⟩ := iha; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hA1 hR2; subst eR2
    exact ⟨G, gSubSingle sa ⋙ Q, gApp sf sa, hG,
      .substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 ha1),
      .app hA1 hB1 hf1 ha1, .app hA2 hB2 hf2 ha2⟩
  | eqTm_pair_cong _ _ _ _ ihA ihB iha ihb =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    obtain ⟨G1, R1, sa, hG1, hR1, ha1, ha2⟩ := iha; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hA1 hR1; subst eR1
    obtain ⟨G2, R2, sb, hG2, hR2, hb1, hb2⟩ := ihb; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 ha1))
    subst eR2
    exact ⟨G, gSigma P Q, gPair sa sb, hG, .sigma hA1 hB1,
      .pair hA1 hB1 ha1 hb1, .pair hA2 hB2 ha2 hb2⟩
  | eqTm_fst_cong _ _ _ ihA ihB ihp =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    obtain ⟨G1, R1, sp, hG1, hR1, hp1, hp2⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hA1 hB1); subst eR1
    exact ⟨G, P, gFst sp, hG, hA1, .fst hA1 hB1 hp1, .fst hA2 hB2 hp2⟩
  | eqTm_snd_cong _ _ _ ihA ihB ihp =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hA1); subst eE
    obtain ⟨G1, R1, sp, hG1, hR1, hp1, hp2⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hA1 hB1); subst eR1
    exact ⟨G, gSubSingle (gFst sp) ⋙ Q, gSnd sp, hG,
      .substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 (.fst hA1 hB1 hp1)),
      .snd hA1 hB1 hp1, .snd hA2 hB2 hp2⟩
  | eqTm_homIntro_cong _ _ _ _ ihA ihM ihN ihα =>
    obtain ⟨G, P, hG, hA1, hA2⟩ := ihA
    obtain ⟨G1, P1, s1, hG1, hP1, hm1, hm2⟩ := ihM
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hA1 hP1; subst eP1
    obtain ⟨G2, P2, s2, hG2, hP2, hn1, hn2⟩ := ihN
    have e2 := denCtx_unique hG hG2; subst e2; have eP2 := denTy_unique hA1 hP2; subst eP2
    obtain ⟨G3, P3, u1, u2, β, hG3, hP3, hu1, hu2, hα1, hα2⟩ := ihα
    have e3 := denCtx_unique hG hG3; subst e3; have eP3 := denTy_unique hA1 hP3; subst eP3
    have eu1 := eq_of_heq (denTm_unique hm1 hu1).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hn1 hu2).2; subst eu2
    exact ⟨G, gIdTy P s1 s2, gHomIntro β, hG, .idTy hA1 hm1 hn1,
      .homIntro hA1 hm1 hn1 hα1, .homIntro hA2 hm2 hn2 hα2⟩
  | eqTm_substTm_id _ _ ihA ihM =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨G1, P1, s, hG1, hP1, hs⟩ := ihM
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    exact ⟨G, P, s, hG, hP, .substTm hG hP (.id hG) hs, hs⟩
  | eqTm_substTm_comp _ _ _ _ ih1 ih2 ihA ihM =>
    obtain ⟨G, D, f1, hG, hD, hf1⟩ := ih1; obtain ⟨D', X, f2, hD', hX, hf2⟩ := ih2
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨X', P, hX', hP⟩ := ihA; have eX := denCtx_unique hX hX'; subst eX
    obtain ⟨X1, P1, s, hX1, hP1, hs⟩ := ihM
    have e1 := denCtx_unique hX hX1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    have h1 : DenTm G (f1 ⋙ (f2 ⋙ P)) _ (gSubstTm (gSubstTm s f2) f1) :=
      .substTm hD (.substTy hX hP hf2) hf1 (.substTm hX hP hf2 hs)
    have h2 : DenTm G ((f1 ⋙ f2) ⋙ P) _ (gSubstTm s (f1 ⋙ f2)) :=
      .substTm hX hP (.comp hD hf1 hf2) hs
    exact ⟨G, (f1 ⋙ f2) ⋙ P, gSubstTm s (f1 ⋙ f2), hG, .substTy hX hP (.comp hD hf1 hf2), h1, h2⟩
  | eqTm_q_ext _ _ _ ihθ ihA ihM =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR (.substTy hD hP hf); subst eR
    exact sound_eqTm_of_heq hG (.substTy hD hP hf)
      (.substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) (.ext hD hP hf hs) (.q hD hP)) hs
      (congrArg (· ⋙ P) (gExtSub_wk f s)) rfl (gQ_gExtSub f s)
  | eqTm_map_subst _ _ _ _ ihσ ihA ihδ ihM =>
    obtain ⟨G', G, fs, hG', hG, hσ⟩ := ihσ; obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G1, D1, f1, f2, η, hG1, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eG1 := denCtx_unique hG hG1; subst eG1; have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G2, R, s, hG2, hR, hs⟩ := ihM; have eG2 := denCtx_unique hG hG2; subst eG2
    have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
    have hL : DenTm G' (fs ⋙ (f2 ⋙ P)) _ (gSubstTm (gMap P η s) fs) :=
      .substTm hG (.substTy hD hP hθ2) hσ (.map hD hP hδ hs)
    have hsub : DenTm G' ((fs ⋙ f1) ⋙ P) _ (gSubstTm s fs) :=
      .substTm hG (.substTy hD hP hθ1) hσ hs
    have hR : DenTm G' ((fs ⋙ f2) ⋙ P) _ (gMap P (𝟙 fs ◫ η) (gSubstTm s fs)) :=
      .map hD hP (.compEq hG (.refl hσ) hδ) hsub
    exact sound_eqTm_of_heq hG' (.substTy hD hP (.comp hG hσ hθ2)) hL hR rfl rfl
      (heq_of_eq (gMap_subst fs P η s))
  | eqTm_true_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    exact ⟨G, gConst G gBool, gTrue G, hG, .bool, .substTm hD .bool hf .true, .true⟩
  | eqTm_false_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    exact ⟨G, gConst G gBool, gFalse G, hG, .bool, .substTm hD .bool hf .false, .false⟩
  | eqTm_boolInd_subst _ _ _ _ _ ihθ ihC iht ihf ihb =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨E, PC, hE, hPC⟩ := ihC
    have eE := denCtx_unique hE (.ext hD .bool); subst eE
    obtain ⟨D1, R1, st, hD1, hR1, hst⟩ := iht; have e1 := denCtx_unique hD hD1; subst e1
    have eR1 := denTy_unique hR1 (.substTy (.ext hD .bool) hPC (denSub_subSingle hD .bool .true))
    subst eR1
    obtain ⟨D2, R2, sf, hD2, hR2, hsf⟩ := ihf; have e2 := denCtx_unique hD hD2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hD .bool) hPC (denSub_subSingle hD .bool .false))
    subst eR2
    obtain ⟨D3, R3, sb, hD3, hR3, hsb⟩ := ihb; have e3 := denCtx_unique hD hD3; subst e3
    have eR3 := denTy_unique hR3 .bool; subst eR3
    exact sound_eqTm_boolInd_subst hG hD hθ hPC hst hsf hsb
  | eqTm_tt_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    exact ⟨G, gConst G gUnit, gTt G, hG, .unit, .substTm hD .unit hf .tt, .tt⟩
  | eqTm_lam_subst _ _ _ _ ihθ ihA ihB ihb =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨E', Q', sb, hE', hQ', hsb⟩ := ihb
    have eE' := denCtx_unique hE' (.ext hD hP); subst eE'
    have eQ' := denTy_unique hQ hQ'; subst eQ'
    exact sound_eqTm_of_heq hG (.substTy hD (.pi hP hQ) hθ)
      (.substTm hD (.pi hP hQ) hθ (.lam hP hQ hsb))
      (.lam (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
        (.substTm (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ) hsb))
      rfl (gPi_subst fθ P Q) (gLam_subst fθ sb)
  | eqTm_app_subst _ _ _ _ _ ihθ ihA ihB ihf iha =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨D1, R1, sf, hD1, hR1, hsf⟩ := ihf; have e1 := denCtx_unique hD hD1; subst e1
    have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
    obtain ⟨D2, R2, sa, hD2, hR2, hsa⟩ := iha; have e2 := denCtx_unique hD hD2; subst e2
    have eR2 := denTy_unique hP hR2; subst eR2
    exact sound_eqTm_app_subst hG hD hθ hP hQ hsf hsa
  | eqTm_pair_subst _ _ _ _ _ ihθ ihA ihB iha ihb =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨D1, R1, sa, hD1, hR1, hsa⟩ := iha; have e1 := denCtx_unique hD hD1; subst e1
    have eR1 := denTy_unique hP hR1; subst eR1
    obtain ⟨D2, R2, sb, hD2, hR2, hsb⟩ := ihb; have e2 := denCtx_unique hD hD2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP hsa)); subst eR2
    exact sound_eqTm_pair_subst hG hD hθ hP hQ hsa hsb
  | eqTm_fst_subst _ _ _ _ ihθ ihA ihB ihp =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨D1, R1, sp, hD1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hD hD1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    obtain ⟨sp', hsp', hdp'⟩ := denTm_cast (gSigma_subst fθ P Q).symm
      (.substTm hD (.sigma hP hQ) hθ hsp)
    exact sound_eqTm_of_heq hG (.substTy hD hP hθ)
      (.substTm hD hP hθ (.fst hP hQ hsp))
      (.fst (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ)) hdp')
      rfl rfl (heq_of_eq (gFst_subst fθ sp sp' hsp'))
  | eqTm_snd_subst _ _ _ _ ihθ ihA ihB ihp =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨D1, R1, sp, hD1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hD hD1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    exact sound_eqTm_snd_subst hG hD hθ hP hQ hsp
  | eqTm_homIntro_subst _ _ _ ihθ ihA ihα =>
    obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨D1, P1, s1, s2, β, hD1, hP1, hs1, hs2, hβ⟩ := ihα
    have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    exact sound_eqTm_of_heq hG (.substTy hD (.idTy hP hs1 hs2) hθ)
      (.substTm hD (.idTy hP hs1 hs2) hθ (.homIntro hP hs1 hs2 hβ))
      (.homIntro (.substTy hD hP hθ) (.substTm hD hP hθ hs1) (.substTm hD hP hθ hs2)
        (.substTmEq hD hP hθ hs1 hs2 hβ))
      rfl (gIdTy_subst fθ P s1 s2) (gHomIntro_subst fθ β)
  | eqTm_boolCode_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    exact ⟨G, gConst G gUnivGrpd, gBoolCode G, hG, .univ, .substTm hD .univ hf .boolCode, .boolCode⟩
  | eqTm_unitCode_subst _ ih =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ih
    exact ⟨G, gConst G gUnivGrpd, gUnitCode G, hG, .univ, .substTm hD .univ hf .unitCode, .unitCode⟩
  | eqTm_map_refl _ _ _ ihθ ihA ihM =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR (.substTy hD hP hf); subst eR
    exact sound_eqTm_of_heq hG (.substTy hD hP hf) (.map hD hP (.refl hf) hs) hs rfl rfl
      (heq_of_eq (gMap_refl P f s))
  | eqTm_map_trans _ _ _ _ ihA ihδ1 ihδ2 ihM =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, D1, f1, f2, η1, hG, hD1, hθ1, hθ2, hδ1⟩ := ihδ1
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G2, D2, f2', f3, η2, hG2, hD2, hθ2', hθ3, hδ2⟩ := ihδ2
    have eG2 := denCtx_unique hG hG2; subst eG2; have eD2 := denCtx_unique hD hD2; subst eD2
    have ef2 := denSub_unique hθ2' hθ2; subst ef2
    obtain ⟨G3, R, s, hG3, hR, hs⟩ := ihM; have e3 := denCtx_unique hG hG3; subst e3
    have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
    exact sound_eqTm_of_heq hG (.substTy hD hP hθ3)
      (.map hD hP (.trans hθ2 hδ1 hδ2) hs) (.map hD hP hδ2 (.map hD hP hδ1 hs)) rfl rfl
      (heq_of_eq (gMap_trans P η1 η2 s))
  | eqTm_map_substTy _ _ _ _ ihσ ihA ihδ ihM =>
    obtain ⟨D, X, fs, hD, hX, hσ⟩ := ihσ; obtain ⟨X', P, hX', hP⟩ := ihA
    have eX := denCtx_unique hX hX'; subst eX
    obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR (.substTy hX hP (.comp hD hθ1 hσ)); subst eR
    exact sound_eqTm_of_heq hG (.substTy hX hP (.comp hD hθ2 hσ))
      (.map hD (.substTy hX hP hσ) hδ hs) (.map hX hP (.compEq hD hδ (.refl hσ)) hs) rfl rfl
      (heq_of_eq (gMap_substTy fs P η s))
  | eqTm_map_bool _ _ ihδ ihM =>
    obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ihδ
    obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR .bool; subst eR
    exact sound_eqTm_of_heq hG .bool (.map hD .bool hδ hs) hs rfl rfl
      (heq_of_eq (gMap_const gBool η s))
  | eqTm_map_unit _ _ ihδ ihM =>
    obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ihδ
    obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR .unit; subst eR
    exact sound_eqTm_of_heq hG .unit (.map hD .unit hδ hs) hs rfl rfl
      (heq_of_eq (gMap_const gUnit η s))
  | eqTm_map_univ _ _ ihδ ihM =>
    obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ihδ
    obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR .univ; subst eR
    exact sound_eqTm_of_heq hG .univ (.map hD .univ hδ hs) hs rfl rfl
      (heq_of_eq (gMap_const gUnivGrpd η s))
  | eqTm_map_pi_app _ _ _ _ _ ihA ihB ihδ ihf iha =>
    obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G1, R1, sf, hG1, hR1, hsf⟩ := ihf; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.substTy hD (.pi hP hQ) hθ1); subst eR1
    obtain ⟨G2, R2, sa, hG2, hR2, hsa⟩ := iha; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
    exact sound_eqTm_map_pi_app hG hD hP hQ hθ1 hθ2 hδ hsf hsa
  | eqTm_map_sigma_fst _ _ _ _ ihA ihB ihδ ihp =>
    obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.substTy hD (.sigma hP hQ) hθ1); subst eR1
    obtain ⟨sp1, hsp1, hdp1⟩ := denTm_cast (gSigma_subst f1 P Q).symm hsp
    obtain ⟨sp2, hsp2, hdp2⟩ := denTm_cast (gSigma_subst f2 P Q).symm
      (.map hD (.sigma hP hQ) hδ hsp)
    exact sound_eqTm_of_heq hG (.substTy hD hP hθ2)
      (.fst (.substTy hD hP hθ2) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ2)) hdp2)
      (.map hD hP hδ
        (.fst (.substTy hD hP hθ1) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ1)) hdp1))
      rfl rfl (heq_of_eq (gMap_sigma_fst η sp sp1 hsp1 sp2 hsp2))
  | eqTm_map_sigma_snd _ _ _ _ ihA ihB ihδ ihp =>
    obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hD hP); subst eE
    obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.substTy hD (.sigma hP hQ) hθ1); subst eR1
    exact sound_eqTm_map_sigma_snd hG hD hP hQ hθ1 hθ2 hδ hsp
  | eqTm_map_idTy _ _ _ _ _ ihA ihM ihN ihδ ihp =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨D1, P1, sM, hD1, hP1, hsM⟩ := ihM
    have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨D2, P2, sN, hD2, hP2, hsN⟩ := ihN
    have e2 := denCtx_unique hD hD2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
    obtain ⟨G, D3, f1, f2, η, hG, hD3, hθ1, hθ2, hδ⟩ := ihδ
    have e3 := denCtx_unique hD hD3; subst e3
    obtain ⟨G1, R, sp, hG1, hR, hsp⟩ := ihp; have eG1 := denCtx_unique hG hG1; subst eG1
    have eR := denTy_unique hR (.substTy hD (.idTy hP hsM hsN) hθ1); subst eR
    exact sound_eqTm_map_idTy hG hD hP hsM hsN hθ1 hθ2 hδ hsp
  | eqTm_map_el _ _ _ ihc ihδ ihM =>
    obtain ⟨D, P, sc, hD, hP, hsc⟩ := ihc; have eP := denTy_unique hP .univ; subst eP
    obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G1, R, sM, hG1, hR, hsM⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR (.el (.substTm hD .univ hθ1 hsc)); subst eR
    exact sound_eqTm_map_el hG hD hsc hθ1 hθ2 hδ hsM
  | eqTm_coeU_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihM =>
    obtain ⟨G, Pa, sa, hG, hPa, hsa⟩ := iha; have ePa := denTy_unique hPa .univ; subst ePa
    obtain ⟨G1, Pb, sb, hG1, hPb, hsb⟩ := ihb
    have e1 := denCtx_unique hG hG1; subst e1; have ePb := denTy_unique hPb .univ; subst ePb
    obtain ⟨G2, Pf, sf, hG2, hPf, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have ePf := denTy_unique hPf (denTy_arrTy hG (.el hsa) (.el hsb)); subst ePf
    obtain ⟨G3, Pg, sg, hG3, hPg, hsg⟩ := ihg; have e3 := denCtx_unique hG hG3; subst e3
    have ePg := denTy_unique hPg (denTy_arrTy hG (.el hsb) (.el hsa)); subst ePg
    obtain ⟨G4, R1, sfg, hG4, hR1, hsfg⟩ := ihfg; have e4 := denCtx_unique hG hG4; subst e4
    obtain ⟨G5, R2, sgf, hG5, hR2, hsgf⟩ := ihgf; have e5 := denCtx_unique hG hG5; subst e5
    obtain ⟨G6, PM, sM, hG6, hPM, hsM⟩ := ihM; have e6 := denCtx_unique hG hG6; subst e6
    have ePM := denTy_unique hPM (.el hsa); subst ePM
    exact sound_eqTm_coeU_ua hG hsa hsb hsf hsg hR1 hsfg hR2 hsgf hsM
  | eqTm_coeU_symm_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihN =>
    obtain ⟨G, Pa, sa, hG, hPa, hsa⟩ := iha; have ePa := denTy_unique hPa .univ; subst ePa
    obtain ⟨G1, Pb, sb, hG1, hPb, hsb⟩ := ihb
    have e1 := denCtx_unique hG hG1; subst e1; have ePb := denTy_unique hPb .univ; subst ePb
    obtain ⟨G2, Pf, sf, hG2, hPf, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have ePf := denTy_unique hPf (denTy_arrTy hG (.el hsa) (.el hsb)); subst ePf
    obtain ⟨G3, Pg, sg, hG3, hPg, hsg⟩ := ihg; have e3 := denCtx_unique hG hG3; subst e3
    have ePg := denTy_unique hPg (denTy_arrTy hG (.el hsb) (.el hsa)); subst ePg
    obtain ⟨G4, R1, sfg, hG4, hR1, hsfg⟩ := ihfg; have e4 := denCtx_unique hG hG4; subst e4
    obtain ⟨G5, R2, sgf, hG5, hR2, hsgf⟩ := ihgf; have e5 := denCtx_unique hG hG5; subst e5
    obtain ⟨G6, PN, sN, hG6, hPN, hsN⟩ := ihN; have e6 := denCtx_unique hG hG6; subst e6
    have ePN := denTy_unique hPN (.el hsb); subst ePN
    exact sound_eqTm_coeU_symm_ua hG hsa hsb hsf hsg hR1 hsfg hR2 hsgf hsN
  | eqTm_boolInd_true _ _ _ ihC iht ihf =>
    obtain ⟨E, PC, hE, hPC⟩ := ihC; obtain ⟨G, R1, st, hG, hR1, hst⟩ := iht
    have eE := denCtx_unique hE (.ext hG .bool); subst eE
    have eR1 := denTy_unique hR1 (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .true))
    subst eR1
    obtain ⟨G2, R2, sf, hG2, hR2, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .false))
    subst eR2
    exact sound_eqTm_of_heq hG (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .true))
      (.boolInd hPC hst hsf .true) hst rfl rfl (heq_of_eq (gBoolInd_true PC st sf))
  | eqTm_boolInd_false _ _ _ ihC iht ihf =>
    obtain ⟨E, PC, hE, hPC⟩ := ihC; obtain ⟨G, R1, st, hG, hR1, hst⟩ := iht
    have eE := denCtx_unique hE (.ext hG .bool); subst eE
    have eR1 := denTy_unique hR1 (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .true))
    subst eR1
    obtain ⟨G2, R2, sf, hG2, hR2, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .false))
    subst eR2
    exact sound_eqTm_of_heq hG (.substTy (.ext hG .bool) hPC (denSub_subSingle hG .bool .false))
      (.boolInd hPC hst hsf .false) hsf rfl rfl (heq_of_eq (gBoolInd_false PC st sf))
  | eqTm_unit_eta _ ih =>
    obtain ⟨G, P, s, hG, hP, hs⟩ := ih; have eP := denTy_unique hP .unit; subst eP
    exact sound_eqTm_of_heq hG .unit hs .tt rfl rfl (heq_of_eq (gUnit_eta s))
  | eqTm_pi_beta _ _ _ _ ihA ihB ihb iha =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨E', Q', sb, hE', hQ', hsb⟩ := ihb
    have eE' := denCtx_unique hE' (.ext hG hP); subst eE'
    have eQ' := denTy_unique hQ hQ'; subst eQ'
    obtain ⟨G1, P1, sa, hG1, hP1, hsa⟩ := iha
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    exact sound_eqTm_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa))
      (.app hP hQ (.lam hP hQ hsb) hsa) (.substTm (.ext hG hP) hQ (denSub_subSingle hG hP hsa) hsb)
      rfl rfl (heq_of_eq (gApp_gLam sb sa))
  | eqTm_pi_eta _ _ _ ihA ihB ihf =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sf, hG1, hR1, hsf⟩ := ihf; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
    exact sound_eqTm_of_heq hG (.pi hP hQ) (.lam hP hQ (denTm_wkApp hG hP hQ hsf)) hsf rfl rfl
      (heq_of_eq (gLam_gWkApp sf))
  | eqTm_sigma_beta1 _ _ _ _ ihA ihB iha ihb =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, P1, sa, hG1, hP1, hsa⟩ := iha
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨G2, R2, sb, hG2, hR2, hsb⟩ := ihb; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa)); subst eR2
    exact sound_eqTm_of_heq hG hP (.fst hP hQ (.pair hP hQ hsa hsb)) hsa rfl rfl
      (heq_of_eq (gFst_gPair sa sb))
  | eqTm_sigma_beta2 _ _ _ _ ihA ihB iha ihb =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, P1, sa, hG1, hP1, hsa⟩ := iha
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨G2, R2, sb, hG2, hR2, hsb⟩ := ihb; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa)); subst eR2
    exact sound_eqTm_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa))
      (.snd hP hQ (.pair hP hQ hsa hsb)) hsb rfl rfl (heq_of_eq (gSnd_gPair sa sb))
  | eqTm_sigma_eta _ _ _ ihA ihB ihp =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    exact sound_eqTm_of_heq hG (.sigma hP hQ)
      (.pair hP hQ (.fst hP hQ hsp) (.snd hP hQ hsp)) hsp rfl rfl
      (heq_of_eq (gPair_gFst_gSnd sp))
  | eqTm_id_eta _ _ _ _ ihA ihM ihN ihp =>
    obtain ⟨G, P, hG, hP⟩ := ihA
    obtain ⟨G1, P1, sM, hG1, hP1, hsM⟩ := ihM
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨G2, P2, sN, hG2, hP2, hsN⟩ := ihN
    have e2 := denCtx_unique hG hG2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
    obtain ⟨G3, R3, sp, hG3, hR3, hsp⟩ := ihp; have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 (.idTy hP hsM hsN); subst eR3
    exact sound_eqTm_of_heq hG (.idTy hP hsM hsN)
      (.homIntro hP hsM hsN (.homElim hP hsM hsN hsp)) hsp rfl rfl
      (heq_of_eq (gHomIntro_gHomElim sp))
  -- Term Equivalences
  | wfTmEq_refl _ ih =>
    obtain ⟨G, P, s, hG, hP, hs⟩ := ih; exact ⟨G, P, s, s, gRefl s, hG, hP, hs, hs, .refl hs⟩
  | wfTmEq_symm _ ih =>
    obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
    exact ⟨G, P, s2, s1, gSymm β, hG, hP, h2, h1, .symm hβ⟩
  | wfTmEq_trans _ _ ih1 ih2 =>
    obtain ⟨G, P, s1, s2, β1, hG, hP, h1, h2, hβ1⟩ := ih1
    obtain ⟨G', P', s2', s3, β2, hG', hP', h2', h3, hβ2⟩ := ih2
    have eG := denCtx_unique hG hG'; subst eG; have eP := denTy_unique hP hP'; subst eP
    have es := eq_of_heq (denTm_unique h2 h2').2; subst es
    exact ⟨G, P, s1, s3, gTrans β1 β2, hG, hP, h1, h3, .trans h2 hβ1 hβ2⟩
  | wfTmEq_substTmEq _ _ _ ihθ ihA ihα =>
    obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
    have eD := denCtx_unique hD hD'; subst eD
    obtain ⟨D1, P1, s1, s2, β, hD1, hP1, hs1, hs2, hβ⟩ := ihα
    have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    exact ⟨G, f ⋙ P, gSubstTm s1 f, gSubstTm s2 f, gSubstTmEq β f, hG, .substTy hD hP hf,
      .substTm hD hP hf hs1, .substTm hD hP hf hs2, .substTmEq hD hP hf hs1 hs2 hβ⟩
  | wfTmEq_resp _ _ _ ihA ihM ihδ =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨D1, P1, s, hD1, hP1, hs⟩ := ihM
    have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨G, D2, f1, f2, η, hG, hD2, hθ1, hθ2, hδ⟩ := ihδ
    have e2 := denCtx_unique hD hD2; subst e2
    exact ⟨G, f2 ⋙ P, gMap P η (gSubstTm s f1), gSubstTm s f2, gResp P s η, hG,
      .substTy hD hP hθ2, .map hD hP hδ (.substTm hD hP hθ1 hs), .substTm hD hP hθ2 hs,
      .resp hD hP hs hδ⟩
  | wfTmEq_mapEq _ _ _ ihA ihδ ihα =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
    have eD1 := denCtx_unique hD hD1; subst eD1
    obtain ⟨G1, R, s1, s2, β, hG1, hR, hs1, hs2, hβ⟩ := ihα
    have e1 := denCtx_unique hG hG1; subst e1
    have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
    exact ⟨G, f2 ⋙ P, gMap P η s1, gMap P η s2, gMapEq P η β, hG, .substTy hD hP hθ2,
      .map hD hP hδ hs1, .map hD hP hδ hs2, .mapEq hD hP hδ hs1 hs2 hβ⟩
  | wfTmEq_qEq _ _ ihA ihδ =>
    obtain ⟨D, P, hD, hP⟩ := ihA
    obtain ⟨G, E, f1, f2, η, hG, hE, hθ1, hθ2, hδ⟩ := ihδ
    have eE := denCtx_unique hE (.ext hD hP); subst eE
    have hq1 : DenTm G ((f1 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f1) :=
      .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ1 (.q hD hP)
    have hq2 : DenTm G ((f2 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f2) :=
      .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ2 (.q hD hP)
    exact sound_wfTmEq_of_heq hG (.substTy hD hP (.comp (.ext hD hP) hθ2 (.wk hD hP)))
      (.map hD hP (denSubEq_wkEqSub hD hP hδ) hq1) hq2
      (.qEq hD hP hδ) rfl rfl rfl HEq.rfl HEq.rfl
  | wfTmEq_funext _ _ _ _ _ ihA ihB ihf1 ihf2 ihα =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sf1, hG1, hR1, hsf1⟩ := ihf1; have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
    obtain ⟨G2, R2, sf2, hG2, hR2, hsf2⟩ := ihf2; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.pi hP hQ); subst eR2
    obtain ⟨E1, Q1, w1, w2, β, hE1, hQ1, hw1, hw2, hβ⟩ := ihα
    have eE1 := denCtx_unique hE1 (.ext hG hP); subst eE1
    have eQ1 := denTy_unique hQ hQ1; subst eQ1
    have ew1 := eq_of_heq (denTm_unique hw1 (denTm_wkApp hG hP hQ hsf1)).2; subst ew1
    have ew2 := eq_of_heq (denTm_unique hw2 (denTm_wkApp hG hP hQ hsf2)).2; subst ew2
    exact ⟨G, gPi P Q, sf1, sf2, gFunext β, hG, .pi hP hQ, hsf1, hsf2,
      .funext hP hQ hsf1 hsf2 hβ⟩
  | wfTmEq_appEq _ _ _ _ ihA ihB ihα ihβ =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sf1, sf2, hα, hG1, hR1, hsf1, hsf2, hαd⟩ := ihα
    have e1 := denCtx_unique hG hG1; subst e1; have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
    obtain ⟨G2, R2, sa1, sa2, hβ, hG2, hR2, hsa1, hsa2, hβd⟩ := ihβ
    have e2 := denCtx_unique hG hG2; subst e2; have eR2 := denTy_unique hP hR2; subst eR2
    exact ⟨G, gSubSingle sa2 ⋙ Q, gMap Q (gSubEqSingle hβ) (gApp sf1 sa1), gApp sf2 sa2,
      gAppEq hα hβ, hG, .substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa2),
      .map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP hsa1 hsa2 hβd) (.app hP hQ hsf1 hsa1),
      .app hP hQ hsf2 hsa2, .appEq hP hQ hsf1 hsf2 hsa1 hsa2 hαd hβd⟩
  | wfTmEq_pairEq _ _ _ _ _ _ ihA ihB ihα ihb1 ihb2 ihβ =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sa1, sa2, hα, hG1, hR1, hsa1, hsa2, hαd⟩ := ihα
    have e1 := denCtx_unique hG hG1; subst e1; have eR1 := denTy_unique hP hR1; subst eR1
    obtain ⟨G2, R2, sb1, hG2, hR2, hsb1⟩ := ihb1; have e2 := denCtx_unique hG hG2; subst e2
    have eR2 := denTy_unique hR2 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa1)); subst eR2
    obtain ⟨G3, R3, sb2, hG3, hR3, hsb2⟩ := ihb2; have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa2)); subst eR3
    obtain ⟨G4, R4, u1, u2, hβ, hG4, hR4, hu1, hu2, hβd⟩ := ihβ
    have e4 := denCtx_unique hG hG4; subst e4
    have eR4 := denTy_unique hR4 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa2)); subst eR4
    have eu1 := eq_of_heq (denTm_unique hu1
      (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP hsa1 hsa2 hαd) hsb1)).2; subst eu1
    have eu2 := eq_of_heq (denTm_unique hsb2 hu2).2; subst eu2
    exact ⟨G, gSigma P Q, gPair sa1 sb1, gPair sa2 sb2, gPairEq hα hβ, hG, .sigma hP hQ,
      .pair hP hQ hsa1 hsb1, .pair hP hQ hsa2 hsb2, .pairEq hP hQ hsa1 hsa2 hsb1 hsb2 hαd hβd⟩
  | wfTmEq_fstEq _ _ _ ihA ihB ihα =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sp1, sp2, hα, hG1, hR1, hsp1, hsp2, hαd⟩ := ihα
    have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    exact ⟨G, P, gFst sp1, gFst sp2, gFstEq hα, hG, hP, .fst hP hQ hsp1, .fst hP hQ hsp2,
      .fstEq hP hQ hsp1 hsp2 hαd⟩
  | wfTmEq_sndEq _ _ _ ihA ihB ihα =>
    obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
    have eE := denCtx_unique hE (.ext hG hP); subst eE
    obtain ⟨G1, R1, sp1, sp2, hα, hG1, hR1, hsp1, hsp2, hαd⟩ := ihα
    have e1 := denCtx_unique hG hG1; subst e1
    have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
    exact ⟨G, gSubSingle (gFst sp2) ⋙ Q, gMap Q (gSubEqSingle (gFstEq hα)) (gSnd sp1), gSnd sp2,
      gSndEq hα, hG, .substTy (.ext hG hP) hQ (denSub_subSingle hG hP (.fst hP hQ hsp2)),
      .map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP (.fst hP hQ hsp1) (.fst hP hQ hsp2)
        (.fstEq hP hQ hsp1 hsp2 hαd)) (.snd hP hQ hsp1),
      .snd hP hQ hsp2, .sndEq hP hQ hsp1 hsp2 hαd⟩
  | wfTmEq_homElim _ _ _ _ ihA ihM ihN ihp =>
    obtain ⟨G, P, hG, hP⟩ := ihA
    obtain ⟨G1, P1, sM, hG1, hP1, hsM⟩ := ihM
    have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
    obtain ⟨G2, P2, sN, hG2, hP2, hsN⟩ := ihN
    have e2 := denCtx_unique hG hG2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
    obtain ⟨G3, R3, sp, hG3, hR3, hsp⟩ := ihp; have e3 := denCtx_unique hG hG3; subst e3
    have eR3 := denTy_unique hR3 (.idTy hP hsM hsN); subst eR3
    exact ⟨G, P, sM, sN, gHomElim sp, hG, hP, hsM, hsN, .homElim hP hsM hsN hsp⟩
  | wfTmEq_ua _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf =>
    obtain ⟨G, Pa, sa, hG, hPa, hsa⟩ := iha; have ePa := denTy_unique hPa .univ; subst ePa
    obtain ⟨G1, Pb, sb, hG1, hPb, hsb⟩ := ihb
    have e1 := denCtx_unique hG hG1; subst e1; have ePb := denTy_unique hPb .univ; subst ePb
    obtain ⟨G2, Pf, sf, hG2, hPf, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
    have ePf := denTy_unique hPf (denTy_arrTy hG (.el hsa) (.el hsb)); subst ePf
    obtain ⟨G3, Pg, sg, hG3, hPg, hsg⟩ := ihg; have e3 := denCtx_unique hG hG3; subst e3
    have ePg := denTy_unique hPg (denTy_arrTy hG (.el hsb) (.el hsa)); subst ePg
    obtain ⟨G4, R1, sfg, hG4, hR1, hsfg⟩ := ihfg; have e4 := denCtx_unique hG hG4; subst e4
    obtain ⟨G5, R2, sgf, hG5, hR2, hsgf⟩ := ihgf; have e5 := denCtx_unique hG hG5; subst e5
    have h1 := uaRightInv_extract hG hsa hsb hsf hsg hR1 hsfg
    have h2 := uaRightInv_extract hG hsb hsa hsg hsf hR2 hsgf
    exact ⟨G, gConst G gUnivGrpd, sa, sb, gUa sf sg h1 h2, hG, .univ, hsa, hsb,
      .ua hsa hsb hsf hsg h1 h2⟩
  | wfTmEq_conv _ _ _ _ _ ih ihΓ ihA ih1 ih2 =>
    obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
    obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
    obtain ⟨G2, P', hG2', hA1, hA2⟩ := ihA; have eG2 := denCtx_unique hG hG2'; subst eG2
    have eP := denTy_unique hP hA1; subst eP
    obtain ⟨G3, P3, s1', hG3, hP3, ha1, hb1⟩ := ih1
    have e3 := denCtx_unique hG hG3; subst e3; have eP3 := denTy_unique hP hP3; subst eP3
    have es1 := eq_of_heq (denTm_unique h1 ha1).2; subst es1
    obtain ⟨G4, P4, s2', hG4, hP4, ha2, hb2⟩ := ih2
    have e4 := denCtx_unique hG hG4; subst e4; have eP4 := denTy_unique hP hP4; subst eP4
    have es2 := eq_of_heq (denTm_unique h2 ha2).2; subst es2
    exact ⟨G, P, s1, s2, β, hG2, hA2, hb1, hb2, hβ⟩
  -- Term Equivalence Equalities
  | eqTmEq_refl _ ih => exact sound_rule_eqTmEq_refl ih
  | eqTmEq_symm _ ih => exact sound_rule_eqTmEq_symm ih
  | eqTmEq_trans _ _ ih1 ih2 => exact sound_rule_eqTmEq_trans ih1 ih2
  | eqTmEq_conv _ _ _ _ _ ih ihΓ ihA ih1 ih2 => exact sound_rule_eqTmEq_conv ih ihΓ ihA ih1 ih2
  | eqTmEq_refl_cong _ ih => exact sound_rule_eqTmEq_refl_cong ih
  | eqTmEq_symm_cong _ ih => exact sound_rule_eqTmEq_symm_cong ih
  | eqTmEq_trans_cong _ _ _ ihM ih1 ih2 => exact sound_rule_eqTmEq_trans_cong ihM ih1 ih2
  | eqTmEq_substTmEq_cong _ _ _ _ _ _ ihΔ ihA ihM1 ihM2 ihθ ihα =>
    exact sound_rule_eqTmEq_substTmEq_cong ihΔ ihA ihM1 ihM2 ihθ ihα
  | eqTmEq_resp_cong _ _ _ _ ihΔ ihA ihM ihδ => exact sound_rule_eqTmEq_resp_cong ihΔ ihA ihM ihδ
  | eqTmEq_mapEq_cong _ _ _ _ _ _ ihΔ ihA ihδ ihM1 ihM2 ihα =>
    exact sound_rule_eqTmEq_mapEq_cong ihΔ ihA ihδ ihM1 ihM2 ihα
  | eqTmEq_qEq_cong _ _ _ ihΔ ihA ihδ => exact sound_rule_eqTmEq_qEq_cong ihΔ ihA ihδ
  | eqTmEq_funext_cong _ _ _ _ _ ihA ihB ihf1 ihf2 ihα =>
    exact sound_rule_eqTmEq_funext_cong ihA ihB ihf1 ihf2 ihα
  | eqTmEq_appEq_cong _ _ _ _ _ _ _ _ ihA ihB ihf1 ihf2 iha1 iha2 ihα ihβ =>
    exact sound_rule_eqTmEq_appEq_cong ihA ihB ihf1 ihf2 iha1 iha2 ihα ihβ
  | eqTmEq_pairEq_cong _ _ _ _ _ _ _ _ ihA ihB iha1 iha2 ihα ihb1 ihb2 ihβ =>
    exact sound_rule_eqTmEq_pairEq_cong ihA ihB iha1 iha2 ihα ihb1 ihb2 ihβ
  | eqTmEq_fstEq_cong _ _ _ _ _ ihA ihB ihp1 ihp2 ihα =>
    exact sound_rule_eqTmEq_fstEq_cong ihA ihB ihp1 ihp2 ihα
  | eqTmEq_sndEq_cong _ _ _ _ _ ihA ihB ihp1 ihp2 ihα =>
    exact sound_rule_eqTmEq_sndEq_cong ihA ihB ihp1 ihp2 ihα
  | eqTmEq_homElim_cong _ _ _ _ ihA ihM ihN ihp =>
    exact sound_rule_eqTmEq_homElim_cong ihA ihM ihN ihp
  | eqTmEq_id_trans _ ih => exact sound_rule_eqTmEq_id_trans ih
  | eqTmEq_trans_id _ ih => exact sound_rule_eqTmEq_trans_id ih
  | eqTmEq_trans_assoc _ _ _ ih1 ih2 ih3 => exact sound_rule_eqTmEq_trans_assoc ih1 ih2 ih3
  | eqTmEq_symm_trans _ ih => exact sound_rule_eqTmEq_symm_trans ih
  | eqTmEq_trans_symm _ ih => exact sound_rule_eqTmEq_trans_symm ih
  | eqTmEq_substTmEq_id _ _ ihA ihα => exact sound_rule_eqTmEq_substTmEq_id ihA ihα
  | eqTmEq_substTmEq_comp _ _ _ _ ih1 ih2 ihA ihα =>
    exact sound_rule_eqTmEq_substTmEq_comp ih1 ih2 ihA ihα
  | eqTmEq_substTmEq_refl _ _ _ ihθ ihA ihM => exact sound_rule_eqTmEq_substTmEq_refl ihθ ihA ihM
  | eqTmEq_substTmEq_trans _ _ _ _ ihθ ihA ih1 ih2 =>
    exact sound_rule_eqTmEq_substTmEq_trans ihθ ihA ih1 ih2
  | eqTmEq_mapEq_refl_sub _ _ _ ihθ ihA ihα => exact sound_rule_eqTmEq_mapEq_refl_sub ihθ ihA ihα
  | eqTmEq_mapEq_refl_tm _ _ _ ihA ihδ ihM => exact sound_rule_eqTmEq_mapEq_refl_tm ihA ihδ ihM
  | eqTmEq_mapEq_trans_tm _ _ _ _ ihA ihδ ih1 ih2 =>
    exact sound_rule_eqTmEq_mapEq_trans_tm ihA ihδ ih1 ih2
  | eqTmEq_mapEq_trans_sub _ _ _ _ ihA ihδ1 ihδ2 ihα =>
    exact sound_rule_eqTmEq_mapEq_trans_sub ihA ihδ1 ihδ2 ihα
  | eqTmEq_mapEq_bool _ _ ihδ ihα => exact sound_rule_eqTmEq_mapEq_bool ihδ ihα
  | eqTmEq_mapEq_unit _ _ ihδ ihα => exact sound_rule_eqTmEq_mapEq_unit ihδ ihα
  | eqTmEq_mapEq_univ _ _ ihδ ihα => exact sound_rule_eqTmEq_mapEq_univ ihδ ihα
  | eqTmEq_mapEq_el _ _ _ ihc ihδ ihα => exact sound_rule_eqTmEq_mapEq_el ihc ihδ ihα
  | eqTmEq_coeUEq_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihβ =>
    exact sound_rule_eqTmEq_coeUEq_ua iha ihb ihf ihg ihfg ihgf ihβ
  | eqTmEq_coeUEq_symm_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihβ =>
    exact sound_rule_eqTmEq_coeUEq_symm_ua iha ihb ihf ihg ihfg ihgf ihβ
  | eqTmEq_resp_refl _ _ _ ihθ ihA ihM => exact sound_rule_eqTmEq_resp_refl ihθ ihA ihM
  | eqTmEq_resp_trans _ _ _ _ ihA ihM ihδ1 ihδ2 =>
    exact sound_rule_eqTmEq_resp_trans ihA ihM ihδ1 ihδ2
  | eqTmEq_resp_subst _ _ _ _ ihσ ihA ihM ihδ => exact sound_rule_eqTmEq_resp_subst ihσ ihA ihM ihδ
  | eqTmEq_resp_q _ _ ihA ihδ => exact sound_rule_eqTmEq_resp_q ihA ihδ
  | eqTmEq_resp_nat _ _ _ ihA ihα ihδ => exact sound_rule_eqTmEq_resp_nat ihA ihα ihδ
  | eqTmEq_qEq_extEq _ _ _ _ _ ihA ihδ ihM1 ihM2 ihα =>
    exact sound_rule_eqTmEq_qEq_extEq ihA ihδ ihM1 ihM2 ihα
  | eqTmEq_appEq_funext _ _ _ _ _ _ ihA ihB ihf1 ihf2 ihα iha =>
    exact sound_rule_eqTmEq_appEq_funext ihA ihB ihf1 ihf2 ihα iha
  | eqTmEq_appEq_refl_lam _ _ _ _ ihA ihB ihb ihβ =>
    exact sound_rule_eqTmEq_appEq_refl_lam ihA ihB ihb ihβ
  | eqTmEq_fstEq_pairEq _ _ _ _ _ _ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact sound_rule_eqTmEq_fstEq_pairEq ihA ihB ihα ihb1 ihb2 ihβ
  | eqTmEq_sndEq_pairEq _ _ _ _ _ _ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact sound_rule_eqTmEq_sndEq_pairEq ihA ihB ihα ihb1 ihb2 ihβ
  | eqTmEq_homElim_homIntro _ _ ihA ihα => exact sound_rule_eqTmEq_homElim_homIntro ihA ihα
  | eqTmEq_unit_uniq _ ih => exact sound_rule_eqTmEq_unit_uniq ih
  | eqTmEq_substTmEq_symm _ _ _ ihθ ihA ihα => exact sound_rule_eqTmEq_substTmEq_symm ihθ ihA ihα
  | eqTmEq_mapEq_substTy _ _ _ _ ihσ ihA ihδ ihα =>
    exact sound_rule_eqTmEq_mapEq_substTy ihσ ihA ihδ ihα
  | eqTmEq_resp_subst_left _ _ _ _ ihσ ihA ihM ihδ =>
    exact sound_rule_eqTmEq_resp_subst_left ihσ ihA ihM ihδ
  | eqTmEq_mapEq_subst _ _ _ _ ihσ ihA ihδ ihα =>
    exact sound_rule_eqTmEq_mapEq_subst ihσ ihA ihδ ihα
  | eqTmEq_qEq_subst _ _ _ ihσ ihA ihδ => exact sound_rule_eqTmEq_qEq_subst ihσ ihA ihδ
  | eqTmEq_funext_subst _ _ _ _ _ _ ihθ ihA ihB ihf1 ihf2 ihα =>
    exact sound_rule_eqTmEq_funext_subst ihθ ihA ihB ihf1 ihf2 ihα
  | eqTmEq_appEq_subst _ _ _ _ _ ihθ ihA ihB ihα ihβ =>
    exact sound_rule_eqTmEq_appEq_subst ihθ ihA ihB ihα ihβ
  | eqTmEq_pairEq_subst _ _ _ _ _ _ _ ihθ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact sound_rule_eqTmEq_pairEq_subst ihθ ihA ihB ihα ihb1 ihb2 ihβ
  | eqTmEq_fstEq_subst _ _ _ _ ihθ ihA ihB ihα =>
    exact sound_rule_eqTmEq_fstEq_subst ihθ ihA ihB ihα
  | eqTmEq_sndEq_subst _ _ _ _ ihθ ihA ihB ihα =>
    exact sound_rule_eqTmEq_sndEq_subst ihθ ihA ihB ihα
  | eqTmEq_homElim_subst _ _ _ _ _ ihθ ihA ihM ihN ihp =>
    exact sound_rule_eqTmEq_homElim_subst ihθ ihA ihM ihN ihp
  | eqTmEq_ua_subst _ _ _ _ _ _ _ ihθ iha ihb ihf ihg ihfg ihgf =>
    exact sound_rule_eqTmEq_ua_subst ihθ iha ihb ihf ihg ihfg ihgf
  | eqTmEq_resp_map _ _ _ _ ihγ ihA ihδ ihM => exact sound_rule_eqTmEq_resp_map ihγ ihA ihδ ihM
  | eqTmEq_resp_true _ ih => exact sound_rule_eqTmEq_resp_true ih
  | eqTmEq_resp_false _ ih => exact sound_rule_eqTmEq_resp_false ih
  | eqTmEq_resp_boolCode _ ih => exact sound_rule_eqTmEq_resp_boolCode ih
  | eqTmEq_resp_unitCode _ ih => exact sound_rule_eqTmEq_resp_unitCode ih
  | eqTmEq_resp_boolInd_true _ _ _ _ _ _ _ _ ihδ ihC iht ihf ihb ihb1 ihb2 ihu7 =>
    exact sound_rule_eqTmEq_resp_boolInd_true ihδ ihC iht ihf ihb ihb1 ihb2 ihu7
  | eqTmEq_resp_boolInd_false _ _ _ _ _ _ _ _ ihδ ihC iht ihf ihb ihb1 ihb2 ihu7 =>
    exact sound_rule_eqTmEq_resp_boolInd_false ihδ ihC iht ihf ihb ihb1 ihb2 ihu7
  | eqTmEq_resp_homIntro _ _ _ ihA ihα ihδ => exact sound_rule_eqTmEq_resp_homIntro ihA ihα ihδ
  | eqTmEq_appEq_refl _ _ _ _ ihA ihB ihf iha => exact sound_rule_eqTmEq_appEq_refl ihA ihB ihf iha
  | eqTmEq_appEq_trans _ _ _ _ _ _ ihA ihB ihα1 ihα2 ihβ1 ihβ2 =>
    exact sound_rule_eqTmEq_appEq_trans ihA ihB ihα1 ihα2 ihβ1 ihβ2
  | eqTmEq_appEq_mapEq_pi _ _ _ _ _ ihA ihB ihδ ihα ihβ =>
    exact sound_rule_eqTmEq_appEq_mapEq_pi ihA ihB ihδ ihα ihβ
  | eqTmEq_appEq_resp_lam _ _ _ _ _ ihA ihB ihb ihδ iha =>
    exact sound_rule_eqTmEq_appEq_resp_lam ihA ihB ihb ihδ iha
  | eqTmEq_fstEq_refl _ _ _ ihA ihB ihp => exact sound_rule_eqTmEq_fstEq_refl ihA ihB ihp
  | eqTmEq_fstEq_trans _ _ _ _ ihA ihB ih1 ih2 =>
    exact sound_rule_eqTmEq_fstEq_trans ihA ihB ih1 ih2
  | eqTmEq_sndEq_refl _ _ _ ihA ihB ihp => exact sound_rule_eqTmEq_sndEq_refl ihA ihB ihp
  | eqTmEq_sndEq_trans _ _ _ _ ihA ihB ih1 ih2 =>
    exact sound_rule_eqTmEq_sndEq_trans ihA ihB ih1 ih2
  | eqTmEq_fstEq_mapEq_sigma _ _ _ _ ihA ihB ihδ ihα =>
    exact sound_rule_eqTmEq_fstEq_mapEq_sigma ihA ihB ihδ ihα
  | eqTmEq_sndEq_mapEq_sigma _ _ _ _ ihA ihB ihδ ihα =>
    exact sound_rule_eqTmEq_sndEq_mapEq_sigma ihA ihB ihδ ihα
  | eqTmEq_resp_app _ _ _ _ _ ihA ihB ihf iha ihδ =>
    exact sound_rule_eqTmEq_resp_app ihA ihB ihf iha ihδ
  | eqTmEq_resp_fst _ _ _ _ ihA ihB ihp ihδ => exact sound_rule_eqTmEq_resp_fst ihA ihB ihp ihδ
  | eqTmEq_resp_snd _ _ _ _ ihA ihB ihp ihδ => exact sound_rule_eqTmEq_resp_snd ihA ihB ihp ihδ

/-! ### Consistency of 2DTT (`main.tex:1065-1067`) -/

/-- **Consistency of 2DTT (Definitional Equality, `main.tex:1065-1067`)**:
The judgement `• ⊢ true ≡ false : Bool` is not derivable in 2DTT. -/
theorem twoDim_consistent_eq : ¬ EqTm .empty .true .false .bool := by
  intro h
  obtain ⟨G, P, s, hG, hP, h1, h2⟩ := groupoid_sound h
  have eG := denCtx_unique hG .empty; subst eG
  have eP := denTy_unique hP .bool; subst eP
  have ht := eq_of_heq (denTm_unique h1 .true).2
  have hf := eq_of_heq (denTm_unique h2 .false).2
  exact gTrue_ne_gFalse (ht.symm.trans hf)

/-- **Consistency of 2DTT (Equivalence / Identity Type, `main.tex:1065-1067`)**:
No closed equivalence `• ⊢ α : true ≃_Bool false` (and hence no closed inhabitant of
`Id Bool true false`) is derivable in 2DTT. -/
theorem twoDim_consistent_equiv (α : RawTmEq) : ¬ WfTmEq .empty α .true .false .bool := by
  intro h
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, _⟩ := groupoid_sound h
  have eG := denCtx_unique hG .empty; subst eG
  have eP := denTy_unique hP .bool; subst eP
  have ht := eq_of_heq (denTm_unique h1 .true).2; subst ht
  have hf := eq_of_heq (denTm_unique h2 .false).2; subst hf
  exact gNoHom_true_false.elim β

/-- **Distinct Universe Codes in 2DTT**: `• ⊢ boolCode ≡ unitCode : U` is not derivable. -/
theorem twoDim_boolCode_ne_unitCode : ¬ EqTm .empty .boolCode .unitCode .univ := by
  intro h
  obtain ⟨G, P, s, hG, hP, h1, h2⟩ := groupoid_sound h
  have eG := denCtx_unique hG .empty; subst eG
  have eP := denTy_unique hP .univ; subst eP
  have hb := eq_of_heq (denTm_unique h1 .boolCode).2
  have hu := eq_of_heq (denTm_unique h2 .unitCode).2
  exact gBoolCode_ne_gUnitCode (hb.symm.trans hu)

/-- **No Closed Equivalence Between `boolCode` and `unitCode` in 2DTT**:
No `• ⊢ α : boolCode ≃_U unitCode` is derivable in 2DTT (since `Bool ≇ Unit`). -/
theorem twoDim_no_equiv_boolCode_unitCode (α : RawTmEq) :
    ¬ WfTmEq .empty α .boolCode .unitCode .univ := by
  intro h
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, _⟩ := groupoid_sound h
  have eG := denCtx_unique hG .empty; subst eG
  have eP := denTy_unique hP .univ; subst eP
  have hb := eq_of_heq (denTm_unique h1 .boolCode).2; subst hb
  have hu := eq_of_heq (denTm_unique h2 .unitCode).2; subst hu
  exact gNoHom_boolCode_unitCode.elim β

/-! ### Derived 2DTT Identity Combinators and Non-Vacuity Witnesses -/

/-- Reflexivity inhabitant `reflIdTm A M : Id A M M` in 2DTT. -/
@[expose]
def reflIdTm (A : RawTy) (M : RawTm) : RawTm :=
  .homIntro A M M (.refl M)

/-- Typing of `reflIdTm A M : Id A M M`. -/
theorem wfTm_reflId {Γ A M} (hA : WfTy Γ A) (hM : WfTm Γ M A) :
    WfTm Γ (reflIdTm A M) (.idTy A M M) :=
  .wfTm_homIntro hA (.wfTmEq_refl hM)

/-- Propositional transport `transport2D Γ A B M N p t` along `p : Id A M N` in 2DTT. -/
@[expose]
def transport2D (Γ : RawCtx) (A B : RawTy) (M N p t : RawTm) : RawTm :=
  .map (.ext Γ A) B (subEqSingle Γ A M N (.homElim A M N p)) t

/-- Typing of `transport2D` along `p : Id A M N`. -/
theorem wfTm_transport2D {Γ A B M N p t}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hM : WfTm Γ M A) (hN : WfTm Γ N A) (hp : WfTm Γ p (.idTy A M N))
    (ht : WfTm Γ t (.substTy (.ext Γ A) B (subSingle Γ A M))) :
    WfTm Γ (transport2D Γ A B M N p t) (.substTy (.ext Γ A) B (subSingle Γ A N)) := by
  have hα : WfTmEq Γ (.homElim A M N p) M N A := .wfTmEq_homElim hA hM hN hp
  have hsubEq : WfSubEq Γ (subEqSingle Γ A M N (.homElim A M N p))
      (subSingle Γ A M) (subSingle Γ A N) (.ext Γ A) := by
    have hM' : WfTm Γ M (.substTy Γ A (.id Γ)) :=
      .wfTm_conv hM (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
    have hN' : WfTm Γ N (.substTy Γ A (.id Γ)) :=
      .wfTm_conv hN (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
    have hm : EqTm Γ (.map Γ A (.refl (.id Γ)) M) M A :=
      .eqTm_conv (.eqTm_map_refl (.wfSub_id hΓ) hA hM') (.eqCtx_refl hΓ) (.eqTy_substTy_id hA)
    have hα' : WfTmEq Γ (.homElim A M N p) (.map Γ A (.refl (.id Γ)) M) N (.substTy Γ A (.id Γ)) :=
      .wfTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
        (.eqTm_symm hm) (.eqTm_refl hN)
    exact .wfSubEq_extEq hA (.wfSubEq_refl (.wfSub_id hΓ)) hM' hN' hα'
  exact .wfTm_map hB hsubEq ht

/-- Unconditional non-vacuity witness: closed well-typed terms in `Bool`, `Π`, and `Id` exist and
satisfy non-trivial definitional equalities, while `true ≢ false`. -/
theorem twoDim_nonvacuity_witness :
    WfTm .empty (.app .bool .bool (.lam .bool .bool (.boolInd .bool .false .true (.q .empty .bool)))
      .true) (.substTy (.ext .empty .bool) .bool (subSingle .empty .bool .true)) ∧
    EqTm .empty (.boolInd .bool .false .true .true) .false .bool ∧
    ¬ EqTm .empty .true .false .bool := by
  have hE : WfCtx .empty := .wfCtx_empty
  have hB : WfTy .empty .bool := .wfTy_bool hE
  have hEB : WfCtx (.ext .empty .bool) := .wfCtx_ext hE hB
  have hB1 : WfTy (.ext .empty .bool) .bool := .wfTy_bool hEB
  have hB2 : WfTy (.ext (.ext .empty .bool) .bool) .bool := .wfTy_bool (.wfCtx_ext hEB hB1)
  have hsubT : WfSub .empty (subSingle .empty .bool .true) (.ext .empty .bool) :=
    .wfSub_ext (.wfSub_id hE) hB (.wfTm_conv (.wfTm_true hE) (.eqCtx_refl hE)
      (.eqTy_symm (.eqTy_bool_subst (.wfSub_id hE))))
  have hsubF : WfSub .empty (subSingle .empty .bool .false) (.ext .empty .bool) :=
    .wfSub_ext (.wfSub_id hE) hB (.wfTm_conv (.wfTm_false hE) (.eqCtx_refl hE)
      (.eqTy_symm (.eqTy_bool_subst (.wfSub_id hE))))
  have hsubT1 : WfSub (.ext .empty .bool) (subSingle (.ext .empty .bool) .bool .true)
      (.ext (.ext .empty .bool) .bool) :=
    .wfSub_ext (.wfSub_id hEB) hB1 (.wfTm_conv (.wfTm_true hEB) (.eqCtx_refl hEB)
      (.eqTy_symm (.eqTy_bool_subst (.wfSub_id hEB))))
  have hsubF1 : WfSub (.ext .empty .bool) (subSingle (.ext .empty .bool) .bool .false)
      (.ext (.ext .empty .bool) .bool) :=
    .wfSub_ext (.wfSub_id hEB) hB1 (.wfTm_conv (.wfTm_false hEB) (.eqCtx_refl hEB)
      (.eqTy_symm (.eqTy_bool_subst (.wfSub_id hEB))))
  have hq : WfTm (.ext .empty .bool) (.q .empty .bool) .bool :=
    .wfTm_conv (.wfTm_q hE hB) (.eqCtx_refl hEB) (.eqTy_bool_subst (.wfSub_wk hE hB))
  have hsubQ1 : WfSub (.ext .empty .bool) (subSingle (.ext .empty .bool) .bool (.q .empty .bool))
      (.ext (.ext .empty .bool) .bool) :=
    .wfSub_ext (.wfSub_id hEB) hB1 (.wfTm_conv hq (.eqCtx_refl hEB)
      (.eqTy_symm (.eqTy_bool_subst (.wfSub_id hEB))))
  have hnotBody : WfTm (.ext .empty .bool) (.boolInd .bool .false .true (.q .empty .bool)) .bool :=
    .wfTm_conv (.wfTm_boolInd hB2
      (.wfTm_conv (.wfTm_false hEB) (.eqCtx_refl hEB) (.eqTy_symm (.eqTy_bool_subst hsubT1)))
      (.wfTm_conv (.wfTm_true hEB) (.eqCtx_refl hEB) (.eqTy_symm (.eqTy_bool_subst hsubF1)))
      hq)
      (.eqCtx_refl hEB) (.eqTy_bool_subst hsubQ1)
  refine ⟨.wfTm_app hB hB1 (.wfTm_lam hB hB1 hnotBody) (.wfTm_true hE), ?_, twoDim_consistent_eq⟩
  exact .eqTm_conv (.eqTm_boolInd_true hB1
    (.wfTm_conv (.wfTm_false hE) (.eqCtx_refl hE) (.eqTy_symm (.eqTy_bool_subst hsubT)))
    (.wfTm_conv (.wfTm_true hE) (.eqCtx_refl hE) (.eqTy_symm (.eqTy_bool_subst hsubF))))
    (.eqCtx_refl hE) (.eqTy_bool_subst hsubT)

end

end Papers.arxiv_2308_09621
