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

public import Papers.arxiv_2308_09621.TwoDimSoundnessEqSteps

/-!
# Soundness Step Lemmas for Term-Equivalence Equalities in `𝒢`

Proves the individual `SoundProp` preservation lemmas for all `eqTmEq_*` rules of 2DTT, keeping
`TwoDimSemantics.lean` modular and within file-length limits.
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_cong`. -/
theorem sound_rule_eqTmEq_resp_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₂ θ₁ θ₂ δ₁ δ₂}
    (ihΔ : SoundProp (.eqCtx Δ₁ Δ₂)) (ihA : SoundProp (.eqTy Δ₁ A₁ A₂))
    (ihM : SoundProp (.eqTm Δ₁ M₁ M₂ A₁)) (ihδ : SoundProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁)) :
    SoundProp (.eqTmEq Γ (.resp Δ₁ A₁ M₁ δ₁) (.resp Δ₂ A₂ M₂ δ₂)
      (.map Δ₁ A₁ δ₁ (.substTm Δ₁ A₁ M₁ θ₁)) (.substTm Δ₁ A₁ M₁ θ₂) (.substTy Δ₁ A₁ θ₂)) := by
  obtain ⟨D, hD1, hD2⟩ := ihΔ
  obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
  obtain ⟨D1, P1, s, hD1', hP1, hm1, hm2⟩ := ihM
  have e1 := denCtx_unique hD1 hD1'; subst e1; have eP1 := denTy_unique hA1 hP1; subst eP1
  obtain ⟨G, D2, f1, f2, η, hG, hD2', hθ1, hθ2, hd1, hd2⟩ := ihδ
  have e2 := denCtx_unique hD1 hD2'; subst e2
  exact ⟨G, f2 ⋙ P, gMap P η (gSubstTm s f1), gSubstTm s f2, gResp P s η, hG,
    .substTy hD1 hA1 hθ2, .map hD1 hA1 hd1 (.substTm hD1 hA1 hθ1 hm1), .substTm hD1 hA1 hθ2 hm1,
    .resp hD1 hA1 hm1 hd1, .resp hD2 hA2 hm2 hd2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_cong`. -/
theorem sound_rule_eqTmEq_mapEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂ M₁ M₁' M₂ M₂' α₁ α₂}
    (ihΔ : SoundProp (.eqCtx Δ₁ Δ₂)) (ihA : SoundProp (.eqTy Δ₁ A₁ A₂))
    (ihδ : SoundProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (ihM1 : SoundProp (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)))
    (ihM2 : SoundProp (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₁)))
    (ihα : SoundProp (.eqTmEq Γ α₁ α₂ M₁ M₂ (.substTy Δ₁ A₁ θ₁))) :
    SoundProp (.eqTmEq Γ (.mapEq Δ₁ A₁ δ₁ M₁ M₂ α₁) (.mapEq Δ₂ A₂ δ₂ M₁' M₂' α₂)
      (.map Δ₁ A₁ δ₁ M₁) (.map Δ₁ A₁ δ₁ M₂) (.substTy Δ₁ A₁ θ₂)) := by
  obtain ⟨D, hD1, hD2⟩ := ihΔ
  obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
  obtain ⟨G, D1, f1, f2, η, hG, hD1', hθ1, hθ2, hd1, hd2⟩ := ihδ
  have eD1 := denCtx_unique hD1 hD1'; subst eD1
  obtain ⟨G1, R1, s1, hG1, hR1, hm1a, hm1b⟩ := ihM1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.substTy hD1 hA1 hθ1); subst eR1
  obtain ⟨G2, R2, s2, hG2, hR2, hm2a, hm2b⟩ := ihM2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.substTy hD1 hA1 hθ1); subst eR2
  obtain ⟨G3, R3, u1, u2, β, hG3, hR3, hu1, hu2, hα1, hα2⟩ := ihα
  have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.substTy hD1 hA1 hθ1); subst eR3
  have eu1 := eq_of_heq (denTm_unique hm1a hu1).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hm2a hu2).2; subst eu2
  exact ⟨G, f2 ⋙ P, gMap P η s1, gMap P η s2, gMapEq P η β, hG, .substTy hD1 hA1 hθ2,
    .map hD1 hA1 hd1 hm1a, .map hD1 hA1 hd1 hm2a,
    .mapEq hD1 hA1 hd1 hm1a hm2a hα1, .mapEq hD2 hA2 hd2 hm1b hm2b hα2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_qEq_cong`. -/
theorem sound_rule_eqTmEq_qEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂}
    (ihΔ : SoundProp (.eqCtx Δ₁ Δ₂)) (ihA : SoundProp (.eqTy Δ₁ A₁ A₂))
    (ihδ : SoundProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ (.ext Δ₁ A₁))) :
    SoundProp (.eqTmEq Γ (.qEq Δ₁ A₁ δ₁) (.qEq Δ₂ A₂ δ₂)
      (.map Δ₁ A₁ (wkEqSub Δ₁ A₁ δ₁)
        (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₁))
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₂)
      (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁)))) := by
  obtain ⟨D, hD1, hD2⟩ := ihΔ
  obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
  obtain ⟨G, E, f1, f2, η, hG, hE, hθ1, hθ2, hd1, hd2⟩ := ihδ
  have eE := denCtx_unique hE (.ext hD1 hA1); subst eE
  have hq1 : DenTm G ((f1 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f1) :=
    .substTm (.ext hD1 hA1) (.substTy hD1 hA1 (.wk hD1 hA1)) hθ1 (.q hD1 hA1)
  have hq2 : DenTm G ((f2 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f2) :=
    .substTm (.ext hD1 hA1) (.substTy hD1 hA1 (.wk hD1 hA1)) hθ2 (.q hD1 hA1)
  exact sound_eqTmEq_of_heq hG (.substTy hD1 hA1 (.comp (.ext hD1 hA1) hθ2 (.wk hD1 hA1)))
    (.map hD1 hA1 (denSubEq_wkEqSub hD1 hA1 hd1) hq1) hq2
    (.qEq hD1 hA1 hd1) (.qEq hD2 hA2 hd2) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Groupoid soundness rule for `Judge.eqTmEq_funext_cong`. -/
theorem sound_rule_eqTmEq_funext_cong {Γ A₁ A₂ B₁ B₂ f₁ f₁' f₂ f₂' α₁ α₂}
    (ihA : SoundProp (.eqTy Γ A₁ A₂)) (ihB : SoundProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihf1 : SoundProp (.eqTm Γ f₁ f₁' (.pi A₁ B₁)))
    (ihf2 : SoundProp (.eqTm Γ f₂ f₂' (.pi A₁ B₁)))
    (ihα : SoundProp (.eqTmEq (.ext Γ A₁) α₁ α₂ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂) B₁)) :
    SoundProp (.eqTmEq Γ (.funext A₁ B₁ f₁ f₂ α₁) (.funext A₂ B₂ f₁' f₂' α₂) f₁ f₂ (.pi A₁ B₁))
    := by
  obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hA1); subst eE
  obtain ⟨G1, R1, sf1, hG1, hR1, hf1a, hf1b⟩ := ihf1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.pi hA1 hB1); subst eR1
  obtain ⟨G2, R2, sf2, hG2, hR2, hf2a, hf2b⟩ := ihf2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.pi hA1 hB1); subst eR2
  obtain ⟨E1, Q1, w1, w2, β, hE1, hQ1, hw1, hw2, hα1, hα2⟩ := ihα
  have eE1 := denCtx_unique hE1 (.ext hG hA1); subst eE1
  have eQ1 := denTy_unique hB1 hQ1; subst eQ1
  have ew1 := eq_of_heq (denTm_unique hw1 (denTm_wkApp hG hA1 hB1 hf1a)).2; subst ew1
  have ew2 := eq_of_heq (denTm_unique hw2 (denTm_wkApp hG hA1 hB1 hf2a)).2; subst ew2
  exact ⟨G, gPi P Q, sf1, sf2, gFunext β, hG, .pi hA1 hB1, hf1a, hf2a,
    .funext hA1 hB1 hf1a hf2a hα1, .funext hA2 hB2 hf1b hf2b hα2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_cong`. -/
theorem sound_rule_eqTmEq_appEq_cong {Γ A₁ A₂ B₁ B₂ f₁ f₁' f₂ f₂' a₁ a₁' a₂ a₂' α₁ α₂ β₁ β₂}
    (ihA : SoundProp (.eqTy Γ A₁ A₂)) (ihB : SoundProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihf1 : SoundProp (.eqTm Γ f₁ f₁' (.pi A₁ B₁)))
    (ihf2 : SoundProp (.eqTm Γ f₂ f₂' (.pi A₁ B₁)))
    (iha1 : SoundProp (.eqTm Γ a₁ a₁' A₁)) (iha2 : SoundProp (.eqTm Γ a₂ a₂' A₁))
    (ihα : SoundProp (.eqTmEq Γ α₁ α₂ f₁ f₂ (.pi A₁ B₁)))
    (ihβ : SoundProp (.eqTmEq Γ β₁ β₂ a₁ a₂ A₁)) :
    SoundProp (.eqTmEq Γ (.appEq A₁ B₁ f₁ f₂ a₁ a₂ α₁ β₁) (.appEq A₂ B₂ f₁' f₂' a₁' a₂' α₂ β₂)
      (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ β₁) (.app A₁ B₁ f₁ a₁))
      (.app A₁ B₁ f₂ a₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))) := by
  obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hA1); subst eE
  obtain ⟨G1, R1, sf1, hG1, hR1, hf1a, hf1b⟩ := ihf1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.pi hA1 hB1); subst eR1
  obtain ⟨G2, R2, sf2, hG2, hR2, hf2a, hf2b⟩ := ihf2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.pi hA1 hB1); subst eR2
  obtain ⟨G3, R3, sa1, hG3, hR3, ha1a, ha1b⟩ := iha1; have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hA1 hR3; subst eR3
  obtain ⟨G4, R4, sa2, hG4, hR4, ha2a, ha2b⟩ := iha2; have e4 := denCtx_unique hG hG4; subst e4
  have eR4 := denTy_unique hA1 hR4; subst eR4
  obtain ⟨G5, R5, uf1, uf2, hα, hG5, hR5, huf1, huf2, hα1, hα2⟩ := ihα
  have e5 := denCtx_unique hG hG5; subst e5; have eR5 := denTy_unique hR5 (.pi hA1 hB1); subst eR5
  have ef1 := eq_of_heq (denTm_unique hf1a huf1).2; subst ef1
  have ef2 := eq_of_heq (denTm_unique hf2a huf2).2; subst ef2
  obtain ⟨G6, R6, ua1, ua2, hβ, hG6, hR6, hua1, hua2, hβ1, hβ2⟩ := ihβ
  have e6 := denCtx_unique hG hG6; subst e6; have eR6 := denTy_unique hA1 hR6; subst eR6
  have ea1 := eq_of_heq (denTm_unique ha1a hua1).2; subst ea1
  have ea2 := eq_of_heq (denTm_unique ha2a hua2).2; subst ea2
  exact ⟨G, gSubSingle sa2 ⋙ Q, gMap Q (gSubEqSingle hβ) (gApp sf1 sa1), gApp sf2 sa2,
    gAppEq hα hβ, hG, .substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 ha2a),
    .map (.ext hG hA1) hB1 (denSubEq_subEqSingle hG hA1 ha1a ha2a hβ1) (.app hA1 hB1 hf1a ha1a),
    .app hA1 hB1 hf2a ha2a,
    .appEq hA1 hB1 hf1a hf2a ha1a ha2a hα1 hβ1, .appEq hA2 hB2 hf1b hf2b ha1b ha2b hα2 hβ2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_pairEq_cong`. -/
theorem sound_rule_eqTmEq_pairEq_cong {Γ A₁ A₂ B₁ B₂ a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' α₁ α₂ β₁ β₂}
    (ihA : SoundProp (.eqTy Γ A₁ A₂)) (ihB : SoundProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (iha1 : SoundProp (.eqTm Γ a₁ a₁' A₁)) (iha2 : SoundProp (.eqTm Γ a₂ a₂' A₁))
    (ihα : SoundProp (.eqTmEq Γ α₁ α₂ a₁ a₂ A₁))
    (ihb1 : SoundProp (.eqTm Γ b₁ b₁' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))))
    (ihb2 : SoundProp (.eqTm Γ b₂ b₂' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))))
    (ihβ : SoundProp (.eqTmEq Γ β₁ β₂ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)))) :
    SoundProp (.eqTmEq Γ (.pairEq A₁ B₁ a₁ a₂ b₁ b₂ α₁ β₁) (.pairEq A₂ B₂ a₁' a₂' b₁' b₂' α₂ β₂)
      (.pair A₁ B₁ a₁ b₁) (.pair A₁ B₁ a₂ b₂) (.sigma A₁ B₁)) := by
  obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hA1); subst eE
  obtain ⟨G1, R1, sa1, hG1, hR1, ha1a, ha1b⟩ := iha1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hA1 hR1; subst eR1
  obtain ⟨G2, R2, sa2, hG2, hR2, ha2a, ha2b⟩ := iha2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hA1 hR2; subst eR2
  obtain ⟨G3, R3, ua1, ua2, hα, hG3, hR3, hua1, hua2, hα1, hα2⟩ := ihα
  have e3 := denCtx_unique hG hG3; subst e3; have eR3 := denTy_unique hA1 hR3; subst eR3
  have ea1 := eq_of_heq (denTm_unique ha1a hua1).2; subst ea1
  have ea2 := eq_of_heq (denTm_unique ha2a hua2).2; subst ea2
  obtain ⟨G4, R4, sb1, hG4, hR4, hb1a, hb1b⟩ := ihb1; have e4 := denCtx_unique hG hG4; subst e4
  have eR4 := denTy_unique hR4 (.substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 ha1a))
  subst eR4
  obtain ⟨G5, R5, sb2, hG5, hR5, hb2a, hb2b⟩ := ihb2; have e5 := denCtx_unique hG hG5; subst e5
  have eR5 := denTy_unique hR5 (.substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 ha2a))
  subst eR5
  obtain ⟨G6, R6, u1, u2, hβ, hG6, hR6, hu1, hu2, hβ1, hβ2⟩ := ihβ
  have e6 := denCtx_unique hG hG6; subst e6
  have eR6 := denTy_unique hR6 (.substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 ha2a))
  subst eR6
  have eu1 := eq_of_heq (denTm_unique hu1
    (.map (.ext hG hA1) hB1 (denSubEq_subEqSingle hG hA1 ha1a ha2a hα1) hb1a)).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hb2a hu2).2; subst eu2
  exact ⟨G, gSigma P Q, gPair sa1 sb1, gPair sa2 sb2, gPairEq hα hβ, hG, .sigma hA1 hB1,
    .pair hA1 hB1 ha1a hb1a, .pair hA1 hB1 ha2a hb2a,
    .pairEq hA1 hB1 ha1a ha2a hb1a hb2a hα1 hβ1, .pairEq hA2 hB2 ha1b ha2b hb1b hb2b hα2 hβ2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_fstEq_cong`. -/
theorem sound_rule_eqTmEq_fstEq_cong {Γ A₁ A₂ B₁ B₂ p₁ p₁' p₂ p₂' α₁ α₂}
    (ihA : SoundProp (.eqTy Γ A₁ A₂)) (ihB : SoundProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihp1 : SoundProp (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)))
    (ihp2 : SoundProp (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)))
    (ihα : SoundProp (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁))) :
    SoundProp (.eqTmEq Γ (.fstEq A₁ B₁ p₁ p₂ α₁) (.fstEq A₂ B₂ p₁' p₂' α₂)
      (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) A₁) := by
  obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hA1); subst eE
  obtain ⟨G1, R1, sp1, hG1, hR1, hp1a, hp1b⟩ := ihp1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.sigma hA1 hB1); subst eR1
  obtain ⟨G2, R2, sp2, hG2, hR2, hp2a, hp2b⟩ := ihp2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.sigma hA1 hB1); subst eR2
  obtain ⟨G3, R3, up1, up2, hα, hG3, hR3, hup1, hup2, hα1, hα2⟩ := ihα
  have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.sigma hA1 hB1); subst eR3
  have ep1 := eq_of_heq (denTm_unique hp1a hup1).2; subst ep1
  have ep2 := eq_of_heq (denTm_unique hp2a hup2).2; subst ep2
  exact ⟨G, P, gFst sp1, gFst sp2, gFstEq hα, hG, hA1, .fst hA1 hB1 hp1a, .fst hA1 hB1 hp2a,
    .fstEq hA1 hB1 hp1a hp2a hα1, .fstEq hA2 hB2 hp1b hp2b hα2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_sndEq_cong`. -/
theorem sound_rule_eqTmEq_sndEq_cong {Γ A₁ A₂ B₁ B₂ p₁ p₁' p₂ p₂' α₁ α₂}
    (ihA : SoundProp (.eqTy Γ A₁ A₂)) (ihB : SoundProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihp1 : SoundProp (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)))
    (ihp2 : SoundProp (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)))
    (ihα : SoundProp (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁))) :
    SoundProp (.eqTmEq Γ (.sndEq A₁ B₁ p₁ p₂ α₁) (.sndEq A₂ B₂ p₁' p₂' α₂)
      (.map (.ext Γ A₁) B₁
        (subEqSingle Γ A₁ (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) (.fstEq A₁ B₁ p₁ p₂ α₁))
        (.snd A₁ B₁ p₁))
      (.snd A₁ B₁ p₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ (.fst A₁ B₁ p₂)))) := by
  obtain ⟨G, P, hG, hA1, hA2⟩ := ihA; obtain ⟨E, Q, hE, hB1, hB2⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hA1); subst eE
  obtain ⟨G1, R1, sp1, hG1, hR1, hp1a, hp1b⟩ := ihp1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.sigma hA1 hB1); subst eR1
  obtain ⟨G2, R2, sp2, hG2, hR2, hp2a, hp2b⟩ := ihp2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.sigma hA1 hB1); subst eR2
  obtain ⟨G3, R3, up1, up2, hα, hG3, hR3, hup1, hup2, hα1, hα2⟩ := ihα
  have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.sigma hA1 hB1); subst eR3
  have ep1 := eq_of_heq (denTm_unique hp1a hup1).2; subst ep1
  have ep2 := eq_of_heq (denTm_unique hp2a hup2).2; subst ep2
  exact ⟨G, gSubSingle (gFst sp2) ⋙ Q, gMap Q (gSubEqSingle (gFstEq hα)) (gSnd sp1), gSnd sp2,
    gSndEq hα, hG, .substTy (.ext hG hA1) hB1 (denSub_subSingle hG hA1 (.fst hA1 hB1 hp2a)),
    .map (.ext hG hA1) hB1 (denSubEq_subEqSingle hG hA1 (.fst hA1 hB1 hp1a) (.fst hA1 hB1 hp2a)
      (.fstEq hA1 hB1 hp1a hp2a hα1)) (.snd hA1 hB1 hp1a),
    .snd hA1 hB1 hp2a, .sndEq hA1 hB1 hp1a hp2a hα1, .sndEq hA2 hB2 hp1b hp2b hα2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_homElim_cong`. -/
theorem sound_rule_eqTmEq_homElim_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂ p₁ p₂}
    (ihA : SoundProp (.eqTy Γ A₁ A₂)) (ihM : SoundProp (.eqTm Γ M₁ M₂ A₁))
    (ihN : SoundProp (.eqTm Γ N₁ N₂ A₁)) (ihp : SoundProp (.eqTm Γ p₁ p₂ (.idTy A₁ M₁ N₁))) :
    SoundProp (.eqTmEq Γ (.homElim A₁ M₁ N₁ p₁) (.homElim A₂ M₂ N₂ p₂) M₁ N₁ A₁) := by
  obtain ⟨G, P, hG, hA1, hA2⟩ := ihA
  obtain ⟨G1, P1, sM, hG1, hP1, hm1, hm2⟩ := ihM
  have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hA1 hP1; subst eP1
  obtain ⟨G2, P2, sN, hG2, hP2, hn1, hn2⟩ := ihN
  have e2 := denCtx_unique hG hG2; subst e2; have eP2 := denTy_unique hA1 hP2; subst eP2
  obtain ⟨G3, R3, sp, hG3, hR3, hp1, hp2⟩ := ihp; have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.idTy hA1 hm1 hn1); subst eR3
  exact ⟨G, P, sM, sN, gHomElim sp, hG, hA1, hm1, hn1,
    .homElim hA1 hm1 hn1 hp1, .homElim hA2 hm2 hn2 hp2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_id_trans`. -/
theorem sound_rule_eqTmEq_id_trans {Γ A M₁ M₂ α} (ih : SoundProp (.wfTmEq Γ α M₁ M₂ A)) : SoundProp
    (.eqTmEq Γ (.trans M₁ (.refl M₁) α) α M₁ M₂ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
  exact sound_eqTmEq_of_heq hG hP h1 h2 (.trans h1 (.refl h1) hβ) hβ
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gRefl_trans β))

/-- Groupoid soundness rule for `Judge.eqTmEq_trans_id`. -/
theorem sound_rule_eqTmEq_trans_id {Γ A M₁ M₂ α} (ih : SoundProp (.wfTmEq Γ α M₁ M₂ A)) : SoundProp
    (.eqTmEq Γ (.trans M₂ α (.refl M₂)) α M₁ M₂ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
  exact sound_eqTmEq_of_heq hG hP h1 h2 (.trans h2 hβ (.refl h2)) hβ
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gTrans_refl β))

/-- Groupoid soundness rule for `Judge.eqTmEq_trans_assoc`. -/
theorem sound_rule_eqTmEq_trans_assoc {Γ A M₁ M₂ M₃ M₄ α₁ α₂ α₃} (ih1 : SoundProp (.wfTmEq Γ α₁ M₁
    M₂ A)) (ih2 : SoundProp (.wfTmEq Γ α₂ M₂ M₃ A)) (ih3 : SoundProp (.wfTmEq Γ α₃ M₃ M₄ A)) :
    SoundProp (.eqTmEq Γ (.trans M₃ (.trans M₂ α₁ α₂) α₃) (.trans M₂ α₁ (.trans M₃ α₂ α₃)) M₁ M₄ A)
    := by
  obtain ⟨G, P, s1, s2, β1, hG, hP, h1, h2, hd1⟩ := ih1
  obtain ⟨G2, P2, s2', s3, β2, hG2, hP2, h2', h3, hd2⟩ := ih2
  have eG2 := denCtx_unique hG hG2; subst eG2; have eP2 := denTy_unique hP hP2; subst eP2
  have es2 := eq_of_heq (denTm_unique h2 h2').2; subst es2
  obtain ⟨G3, P3, s3', s4, β3, hG3, hP3, h3', h4, hd3⟩ := ih3
  have eG3 := denCtx_unique hG hG3; subst eG3; have eP3 := denTy_unique hP hP3; subst eP3
  have es3 := eq_of_heq (denTm_unique h3 h3').2; subst es3
  exact sound_eqTmEq_of_heq hG hP h1 h4
    (.trans h3 (.trans h2 hd1 hd2) hd3) (.trans h2 hd1 (.trans h3 hd2 hd3))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gTrans_assoc β1 β2 β3))

/-- Groupoid soundness rule for `Judge.eqTmEq_symm_trans`. -/
theorem sound_rule_eqTmEq_symm_trans {Γ A M₁ M₂ α} (ih : SoundProp (.wfTmEq Γ α M₁ M₂ A)) :
    SoundProp (.eqTmEq Γ (.trans M₁ (.symm α) α) (.refl M₂) M₂ M₂ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
  exact sound_eqTmEq_of_heq hG hP h2 h2 (.trans h1 (.symm hβ) hβ) (.refl h2)
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gSymm_trans β))

/-- Groupoid soundness rule for `Judge.eqTmEq_trans_symm`. -/
theorem sound_rule_eqTmEq_trans_symm {Γ A M₁ M₂ α} (ih : SoundProp (.wfTmEq Γ α M₁ M₂ A)) :
    SoundProp (.eqTmEq Γ (.trans M₂ α (.symm α)) (.refl M₁) M₁ M₁ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
  exact sound_eqTmEq_of_heq hG hP h1 h1 (.trans h2 hβ (.symm hβ)) (.refl h1)
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gTrans_symm β))

/-- Groupoid soundness rule for `Judge.eqTmEq_substTmEq_id`. -/
theorem sound_rule_eqTmEq_substTmEq_id {Γ A M₁ M₂ α} (ihA : SoundProp (.wfTy Γ A)) (ihα : SoundProp
    (.wfTmEq Γ α M₁ M₂ A)) : SoundProp (.eqTmEq Γ (.substTmEq Γ A M₁ M₂ α (.id Γ)) α M₁ M₂ A) := by
  obtain ⟨G, P, hG, hP⟩ := ihA
  obtain ⟨G1, P1, s1, s2, β, hG1, hP1, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG hP h1 h2 (.substTmEq hG hP (.id hG) h1 h2 hβ) hβ
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gSubstTmEq_id β))

/-- Groupoid soundness rule for `Judge.eqTmEq_substTmEq_comp`. -/
theorem sound_rule_eqTmEq_substTmEq_comp {Γ Δ Ξ A M₁ M₂ α θ₁ θ₂} (ih1 : SoundProp (.wfSub Γ θ₁ Δ))
    (ih2 : SoundProp (.wfSub Δ θ₂ Ξ)) (ihA : SoundProp (.wfTy Ξ A)) (ihα : SoundProp (.wfTmEq Ξ α
    M₁ M₂ A)) : SoundProp (.eqTmEq Γ (.substTmEq Δ (.substTy Ξ A θ₂) (.substTm Ξ A M₁ θ₂) (.substTm
    Ξ A M₂ θ₂) (.substTmEq Ξ A M₁ M₂ α θ₂) θ₁) (.substTmEq Ξ A M₁ M₂ α (.comp Δ θ₁ θ₂)) (.substTm Ξ
    A M₁ (.comp Δ θ₁ θ₂)) (.substTm Ξ A M₂ (.comp Δ θ₁ θ₂)) (.substTy Ξ A (.comp Δ θ₁ θ₂))) := by
  obtain ⟨G, D, f1, hG, hD, hf1⟩ := ih1; obtain ⟨D', X, f2, hD', hX, hf2⟩ := ih2
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨X', P, hX', hP⟩ := ihA; have eX := denCtx_unique hX hX'; subst eX
  obtain ⟨X1, P1, s1, s2, β, hX1, hP1, hs1, hs2, hβ⟩ := ihα
  have e1 := denCtx_unique hX hX1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG (.substTy hX hP (.comp hD hf1 hf2))
    (.substTm hX hP (.comp hD hf1 hf2) hs1) (.substTm hX hP (.comp hD hf1 hf2) hs2)
    (.substTmEq hD (.substTy hX hP hf2) hf1 (.substTm hX hP hf2 hs1) (.substTm hX hP hf2 hs2)
      (.substTmEq hX hP hf2 hs1 hs2 hβ))
    (.substTmEq hX hP (.comp hD hf1 hf2) hs1 hs2 hβ)
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gSubstTmEq_comp β f1 f2))

/-- Groupoid soundness rule for `Judge.eqTmEq_substTmEq_refl`. -/
theorem sound_rule_eqTmEq_substTmEq_refl {Γ Δ A M θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihM : SoundProp (.wfTm Δ M A)) : SoundProp (.eqTmEq Γ (.substTmEq Δ A M
    M (.refl M) θ) (.refl (.substTm Δ A M θ)) (.substTm Δ A M θ) (.substTm Δ A M θ) (.substTy Δ A
    θ)) := by
  obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨D1, P1, s, hD1, hP1, hs⟩ := ihM
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hf)
    (.substTm hD hP hf hs) (.substTm hD hP hf hs)
    (.substTmEq hD hP hf hs hs (.refl hs)) (.refl (.substTm hD hP hf hs))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gSubstTmEq_refl s f))

/-- Groupoid soundness rule for `Judge.eqTmEq_substTmEq_trans`. -/
theorem sound_rule_eqTmEq_substTmEq_trans {Γ Δ A M₁ M₂ M₃ α₁ α₂ θ} (ihθ : SoundProp (.wfSub Γ θ Δ))
    (ihA : SoundProp (.wfTy Δ A)) (ih1 : SoundProp (.wfTmEq Δ α₁ M₁ M₂ A)) (ih2 : SoundProp
    (.wfTmEq Δ α₂ M₂ M₃ A)) : SoundProp (.eqTmEq Γ (.substTmEq Δ A M₁ M₃ (.trans M₂ α₁ α₂) θ)
    (.trans (.substTm Δ A M₂ θ) (.substTmEq Δ A M₁ M₂ α₁ θ) (.substTmEq Δ A M₂ M₃ α₂ θ)) (.substTm
    Δ A M₁ θ) (.substTm Δ A M₃ θ) (.substTy Δ A θ)) := by
  obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨D1, P1, s1, s2, β1, hD1, hP1, h1, h2, hd1⟩ := ih1
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨D2, P2, s2', s3, β2, hD2, hP2, h2', h3, hd2⟩ := ih2
  have e2 := denCtx_unique hD hD2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
  have es2 := eq_of_heq (denTm_unique h2 h2').2; subst es2
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hf)
    (.substTm hD hP hf h1) (.substTm hD hP hf h3)
    (.substTmEq hD hP hf h1 h3 (.trans h2 hd1 hd2))
    (.trans (.substTm hD hP hf h2) (.substTmEq hD hP hf h1 h2 hd1)
      (.substTmEq hD hP hf h2 h3 hd2))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gSubstTmEq_trans β1 β2 f))

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_refl_sub`. -/
theorem sound_rule_eqTmEq_mapEq_refl_sub {Γ Δ A θ M₁ M₂ α} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihα : SoundProp (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ))) : SoundProp
    (.eqTmEq Γ (.mapEq Δ A (.refl θ) M₁ M₂ α) α M₁ M₂ (.substTy Δ A θ)) := by
  obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨G1, R, s1, s2, β, hG1, hR, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eR := denTy_unique hR (.substTy hD hP hf)
  subst eR
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hf) h1 h2
    (.mapEq hD hP (.refl hf) h1 h2 hβ) hβ rfl rfl rfl rfl
    (heq_of_eq (gMap_refl P f s1)) (heq_of_eq (gMap_refl P f s2)) HEq.rfl HEq.rfl
    (gMapEq_refl_sub P f β)

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_refl_tm`. -/
theorem sound_rule_eqTmEq_mapEq_refl_tm {Γ Δ A θ₁ θ₂ δ M} (ihA : SoundProp (.wfTy Δ A)) (ihδ :
    SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihM : SoundProp (.wfTm Γ M (.substTy Δ A θ₁))) : SoundProp
    (.eqTmEq Γ (.mapEq Δ A δ M M (.refl M)) (.refl (.map Δ A δ M)) (.map Δ A δ M) (.map Δ A δ M)
    (.substTy Δ A θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R, s, hG1, hR, hs⟩ := ihM; have e1 := denCtx_unique hG hG1; subst e1
  have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ2) (.map hD hP hδ hs) (.map hD hP hδ hs)
    (.mapEq hD hP hδ hs hs (.refl hs)) (.refl (.map hD hP hδ hs))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gMapEq_refl_tm P η s))

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_trans_tm`. -/
theorem sound_rule_eqTmEq_mapEq_trans_tm {Γ Δ A θ₁ θ₂ δ M₁ M₂ M₃ α₁ α₂} (ihA : SoundProp (.wfTy Δ
    A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ih1 : SoundProp (.wfTmEq Γ α₁ M₁ M₂ (.substTy Δ A
    θ₁))) (ih2 : SoundProp (.wfTmEq Γ α₂ M₂ M₃ (.substTy Δ A θ₁))) : SoundProp (.eqTmEq Γ (.mapEq Δ
    A δ M₁ M₃ (.trans M₂ α₁ α₂)) (.trans (.map Δ A δ M₂) (.mapEq Δ A δ M₁ M₂ α₁) (.mapEq Δ A δ M₂
    M₃ α₂)) (.map Δ A δ M₁) (.map Δ A δ M₃) (.substTy Δ A θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R1, s1, s2, β1, hG1, hR1, h1, h2, hd1⟩ := ih1
  have e1 := denCtx_unique hG hG1; subst e1; have eR1 := denTy_unique hR1 (.substTy hD hP hθ1)
  subst eR1
  obtain ⟨G2, R2, s2', s3, β2, hG2, hR2, h2', h3, hd2⟩ := ih2
  have e2 := denCtx_unique hG hG2; subst e2; have eR2 := denTy_unique hR2 (.substTy hD hP hθ1)
  subst eR2; have es2 := eq_of_heq (denTm_unique h2 h2').2; subst es2
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ2) (.map hD hP hδ h1) (.map hD hP hδ h3)
    (.mapEq hD hP hδ h1 h3 (.trans h2 hd1 hd2))
    (.trans (.map hD hP hδ h2) (.mapEq hD hP hδ h1 h2 hd1) (.mapEq hD hP hδ h2 h3 hd2))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gMapEq_trans_tm P η β1 β2))

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_trans_sub`. -/
theorem sound_rule_eqTmEq_mapEq_trans_sub {Γ Δ A θ₁ θ₂ θ₃ δ₁ δ₂ M₁ M₂ α} (ihA : SoundProp (.wfTy Δ
    A)) (ihδ1 : SoundProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ)) (ihδ2 : SoundProp (.wfSubEq Γ δ₂ θ₂ θ₃ Δ)) (ihα
    : SoundProp (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁))) : SoundProp (.eqTmEq Γ (.mapEq Δ A (.trans
    θ₂ δ₁ δ₂) M₁ M₂ α) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) (.map Δ A δ₁ M₂) (.mapEq Δ A δ₁ M₁ M₂ α))
    (.map Δ A (.trans θ₂ δ₁ δ₂) M₁) (.map Δ A (.trans θ₂ δ₁ δ₂) M₂) (.substTy Δ A θ₃)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G, D1, f1, f2, η1, hG, hD1, hθ1, hθ2, hδ1⟩ := ihδ1
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G2, D2, f2', f3, η2, hG2, hD2, hθ2', hθ3, hδ2⟩ := ihδ2
  have eG2 := denCtx_unique hG hG2; subst eG2; have eD2 := denCtx_unique hD hD2; subst eD2
  have ef2 := denSub_unique hθ2' hθ2; subst ef2
  obtain ⟨G3, R, s1, s2, β, hG3, hR, h1, h2, hβ⟩ := ihα
  have e3 := denCtx_unique hG hG3; subst e3; have eR := denTy_unique hR (.substTy hD hP hθ1)
  subst eR
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ3)
    (.map hD hP (.trans hθ2 hδ1 hδ2) h1) (.map hD hP (.trans hθ2 hδ1 hδ2) h2)
    (.mapEq hD hP (.trans hθ2 hδ1 hδ2) h1 h2 hβ)
    (.mapEq hD hP hδ2 (.map hD hP hδ1 h1) (.map hD hP hδ1 h2) (.mapEq hD hP hδ1 h1 h2 hβ))
    rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (gMap_trans P η1 η2 s1).symm) (heq_of_eq (gMap_trans P η1 η2 s2).symm)
    (gMapEq_trans_sub P η1 η2 β)

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_bool`. -/
theorem sound_rule_eqTmEq_mapEq_bool {Γ Δ θ₁ θ₂ δ M₁ M₂ α} (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : SoundProp (.wfTmEq Γ α M₁ M₂ .bool)) : SoundProp (.eqTmEq Γ (.mapEq Δ .bool δ M₁ M₂ α) α
    M₁ M₂ .bool) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ihδ
  obtain ⟨G1, R, s1, s2, β, hG1, hR, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eR := denTy_unique hR .bool; subst eR
  exact sound_eqTmEq_of_heq hG .bool h1 h2 (.mapEq hD .bool hδ h1 h2 hβ) hβ rfl rfl rfl rfl
    (heq_of_eq (gMap_const gBool η s1)) (heq_of_eq (gMap_const gBool η s2)) HEq.rfl HEq.rfl
    (gMapEq_const gBool η β)

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_unit`. -/
theorem sound_rule_eqTmEq_mapEq_unit {Γ Δ θ₁ θ₂ δ M₁ M₂ α} (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : SoundProp (.wfTmEq Γ α M₁ M₂ .unit)) : SoundProp (.eqTmEq Γ (.mapEq Δ .unit δ M₁ M₂ α) α
    M₁ M₂ .unit) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ihδ
  obtain ⟨G1, R, s1, s2, β, hG1, hR, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eR := denTy_unique hR .unit; subst eR
  exact sound_eqTmEq_of_heq hG .unit h1 h2 (.mapEq hD .unit hδ h1 h2 hβ) hβ rfl rfl rfl rfl
    (heq_of_eq (gMap_const gUnit η s1)) (heq_of_eq (gMap_const gUnit η s2)) HEq.rfl HEq.rfl
    (gMapEq_const gUnit η β)

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_univ`. -/
theorem sound_rule_eqTmEq_mapEq_univ {Γ Δ θ₁ θ₂ δ M₁ M₂ α} (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : SoundProp (.wfTmEq Γ α M₁ M₂ .univ)) : SoundProp (.eqTmEq Γ (.mapEq Δ .univ δ M₁ M₂ α) α
    M₁ M₂ .univ) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ihδ
  obtain ⟨G1, R, s1, s2, β, hG1, hR, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eR := denTy_unique hR .univ; subst eR
  exact sound_eqTmEq_of_heq hG .univ h1 h2 (.mapEq hD .univ hδ h1 h2 hβ) hβ rfl rfl rfl rfl
    (heq_of_eq (gMap_const gUnivGrpd η s1)) (heq_of_eq (gMap_const gUnivGrpd η s2))
    HEq.rfl HEq.rfl (gMapEq_const gUnivGrpd η β)

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_el`. -/
theorem sound_rule_eqTmEq_mapEq_el {Γ Δ c θ₁ θ₂ δ M₁ M₂ α} (ihc : SoundProp (.wfTm Δ c .univ)) (ihδ
    : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihα : SoundProp (.wfTmEq Γ α M₁ M₂ (.el (.substTm Δ .univ
    c θ₁)))) : SoundProp (.eqTmEq Γ (.mapEq Δ (.el c) δ M₁ M₂ α) (coeUEq Γ (.substTm Δ .univ c θ₁)
    (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M₁ M₂ α) (.map Δ (.el c) δ M₁) (.map Δ (.el c) δ
    M₂) (.el (.substTm Δ .univ c θ₂))) := by
  obtain ⟨D, P, sc, hD, hP, hsc⟩ := ihc; have eP := denTy_unique hP .univ; subst eP
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R, s1, s2, β, hG1, hR, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1
  have eR := denTy_unique hR (.el (.substTm hD .univ hθ1 hsc)); subst eR
  exact sound_eqTmEq_mapEq_el hG hD hsc hθ1 hθ2 hδ h1 h2 hβ

/-- Groupoid soundness rule for `Judge.eqTmEq_coeUEq_ua`. -/
theorem sound_rule_eqTmEq_coeUEq_ua {Γ a b f g fg gf M₁ M₂ β} (iha : SoundProp (.wfTm Γ a .univ))
    (ihb : SoundProp (.wfTm Γ b .univ)) (ihf : SoundProp (.wfTm Γ f (arrTy Γ (.el a) (.el b))))
    (ihg : SoundProp (.wfTm Γ g (arrTy Γ (.el b) (.el a)))) (ihfg : SoundProp (.wfTm Γ fg
    (uaRightInvTy Γ a b f g))) (ihgf : SoundProp (.wfTm Γ gf (uaLeftInvTy Γ a b f g))) (ihβ :
    SoundProp (.wfTmEq Γ β M₁ M₂ (.el a))) : SoundProp (.eqTmEq Γ (coeUEq Γ a b (.ua a b f g fg gf)
    M₁ M₂ β) (.appEq (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f f M₁ M₂ (.refl f) β) (coeU Γ a
    b (.ua a b f g fg gf) M₁) (coeU Γ a b (.ua a b f g fg gf) M₂) (.el b)) := by
  obtain ⟨G, Pa, sa, hG, hPa, hsa⟩ := iha; have ePa := denTy_unique hPa .univ; subst ePa
  obtain ⟨G1, Pb, sb, hG1, hPb, hsb⟩ := ihb
  have e1 := denCtx_unique hG hG1; subst e1; have ePb := denTy_unique hPb .univ; subst ePb
  obtain ⟨G2, Pf, sf, hG2, hPf, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
  have ePf := denTy_unique hPf (denTy_arrTy hG (.el hsa) (.el hsb)); subst ePf
  obtain ⟨G3, Pg, sg, hG3, hPg, hsg⟩ := ihg; have e3 := denCtx_unique hG hG3; subst e3
  have ePg := denTy_unique hPg (denTy_arrTy hG (.el hsb) (.el hsa)); subst ePg
  obtain ⟨G4, R1, sfg, hG4, hR1, hsfg⟩ := ihfg; have e4 := denCtx_unique hG hG4; subst e4
  obtain ⟨G5, R2, sgf, hG5, hR2, hsgf⟩ := ihgf; have e5 := denCtx_unique hG hG5; subst e5
  obtain ⟨G6, R6, s1, s2, hβ, hG6, hR6, h1, h2, hβd⟩ := ihβ
  have e6 := denCtx_unique hG hG6; subst e6; have eR6 := denTy_unique hR6 (.el hsa); subst eR6
  exact sound_eqTmEq_coeUEq_ua hG hsa hsb hsf hsg hR1 hsfg hR2 hsgf h1 h2 hβd

/-- Groupoid soundness rule for `Judge.eqTmEq_coeUEq_symm_ua`. -/
theorem sound_rule_eqTmEq_coeUEq_symm_ua {Γ a b f g fg gf N₁ N₂ β} (iha : SoundProp (.wfTm Γ a
    .univ)) (ihb : SoundProp (.wfTm Γ b .univ)) (ihf : SoundProp (.wfTm Γ f (arrTy Γ (.el a) (.el
    b)))) (ihg : SoundProp (.wfTm Γ g (arrTy Γ (.el b) (.el a)))) (ihfg : SoundProp (.wfTm Γ fg
    (uaRightInvTy Γ a b f g))) (ihgf : SoundProp (.wfTm Γ gf (uaLeftInvTy Γ a b f g))) (ihβ :
    SoundProp (.wfTmEq Γ β N₁ N₂ (.el b))) : SoundProp (.eqTmEq Γ (coeUEq Γ b a (.symm (.ua a b f g
    fg gf)) N₁ N₂ β) (.appEq (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g g N₁ N₂ (.refl g) β)
    (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁) (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) (.el
    a)) := by
  obtain ⟨G, Pa, sa, hG, hPa, hsa⟩ := iha; have ePa := denTy_unique hPa .univ; subst ePa
  obtain ⟨G1, Pb, sb, hG1, hPb, hsb⟩ := ihb
  have e1 := denCtx_unique hG hG1; subst e1; have ePb := denTy_unique hPb .univ; subst ePb
  obtain ⟨G2, Pf, sf, hG2, hPf, hsf⟩ := ihf; have e2 := denCtx_unique hG hG2; subst e2
  have ePf := denTy_unique hPf (denTy_arrTy hG (.el hsa) (.el hsb)); subst ePf
  obtain ⟨G3, Pg, sg, hG3, hPg, hsg⟩ := ihg; have e3 := denCtx_unique hG hG3; subst e3
  have ePg := denTy_unique hPg (denTy_arrTy hG (.el hsb) (.el hsa)); subst ePg
  obtain ⟨G4, R1, sfg, hG4, hR1, hsfg⟩ := ihfg; have e4 := denCtx_unique hG hG4; subst e4
  obtain ⟨G5, R2, sgf, hG5, hR2, hsgf⟩ := ihgf; have e5 := denCtx_unique hG hG5; subst e5
  obtain ⟨G6, R6, s1, s2, hβ, hG6, hR6, h1, h2, hβd⟩ := ihβ
  have e6 := denCtx_unique hG hG6; subst e6; have eR6 := denTy_unique hR6 (.el hsb); subst eR6
  exact sound_eqTmEq_coeUEq_symm_ua hG hsa hsb hsf hsg hR1 hsfg hR2 hsgf h1 h2 hβd

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_refl`. -/
theorem sound_rule_eqTmEq_resp_refl {Γ Δ A M θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA : SoundProp
    (.wfTy Δ A)) (ihM : SoundProp (.wfTm Δ M A)) : SoundProp (.eqTmEq Γ (.resp Δ A M (.refl θ))
    (.refl (.substTm Δ A M θ)) (.substTm Δ A M θ) (.substTm Δ A M θ) (.substTy Δ A θ)) := by
  obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨D1, P1, s, hD1, hP1, hs⟩ := ihM
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hf)
    (.substTm hD hP hf hs) (.substTm hD hP hf hs)
    (.resp hD hP hs (.refl hf)) (.refl (.substTm hD hP hf hs)) rfl rfl rfl rfl
    (heq_of_eq (gMap_refl P f (gSubstTm s f))) HEq.rfl HEq.rfl HEq.rfl (gResp_refl P s f)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_trans`. -/
theorem sound_rule_eqTmEq_resp_trans {Γ Δ A M θ₁ θ₂ θ₃ δ₁ δ₂} (ihA : SoundProp (.wfTy Δ A)) (ihM :
    SoundProp (.wfTm Δ M A)) (ihδ1 : SoundProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ)) (ihδ2 : SoundProp (.wfSubEq
    Γ δ₂ θ₂ θ₃ Δ)) : SoundProp (.eqTmEq Γ (.resp Δ A M (.trans θ₂ δ₁ δ₂)) (.trans (.map Δ A δ₂
    (.substTm Δ A M θ₂)) (.mapEq Δ A δ₂ (.map Δ A δ₁ (.substTm Δ A M θ₁)) (.substTm Δ A M θ₂)
    (.resp Δ A M δ₁)) (.resp Δ A M δ₂)) (.map Δ A (.trans θ₂ δ₁ δ₂) (.substTm Δ A M θ₁)) (.substTm
    Δ A M θ₃) (.substTy Δ A θ₃)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨D1, P1, s, hD1, hP1, hs⟩ := ihM
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G, D2, f1, f2, η1, hG, hD2, hθ1, hθ2, hδ1⟩ := ihδ1
  have e2 := denCtx_unique hD hD2; subst e2
  obtain ⟨G3, D3, f2', f3, η2, hG3, hD3, hθ2', hθ3, hδ2⟩ := ihδ2
  have eG3 := denCtx_unique hG hG3; subst eG3; have eD3 := denCtx_unique hD hD3; subst eD3
  have ef2 := denSub_unique hθ2' hθ2; subst ef2
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ3)
    (.map hD hP (.trans hθ2 hδ1 hδ2) (.substTm hD hP hθ1 hs)) (.substTm hD hP hθ3 hs)
    (.resp hD hP hs (.trans hθ2 hδ1 hδ2))
    (.trans (.map hD hP hδ2 (.substTm hD hP hθ2 hs))
      (.mapEq hD hP hδ2 (.map hD hP hδ1 (.substTm hD hP hθ1 hs)) (.substTm hD hP hθ2 hs)
        (.resp hD hP hs hδ1))
      (.resp hD hP hs hδ2))
    rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (gMap_trans P η1 η2 (gSubstTm s f1)).symm) HEq.rfl (gResp_trans P s η1 η2)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_subst`. -/
theorem sound_rule_eqTmEq_resp_subst {Γ Δ Ξ A M θ₁ θ₂ σ δ} (ihσ : SoundProp (.wfSub Δ σ Ξ)) (ihA :
    SoundProp (.wfTy Ξ A)) (ihM : SoundProp (.wfTm Ξ M A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : SoundProp (.eqTmEq Γ (.resp Δ (.substTy Ξ A σ) (.substTm Ξ A M σ) δ) (.resp Ξ A M (.compEq Δ
    δ (.refl σ))) (.map Ξ A (.compEq Δ δ (.refl σ)) (.substTm Ξ A M (.comp Δ θ₁ σ))) (.substTm Ξ A
    M (.comp Δ θ₂ σ)) (.substTy Ξ A (.comp Δ θ₂ σ))) := by
  obtain ⟨D, X, fs, hD, hX, hσ⟩ := ihσ; obtain ⟨X', P, hX', hP⟩ := ihA
  have eX := denCtx_unique hX hX'; subst eX
  obtain ⟨X1, P1, s, hX1, hP1, hs⟩ := ihM
  have e1 := denCtx_unique hX hX1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  exact sound_eqTmEq_of_heq hG (.substTy hX hP (.comp hD hθ2 hσ))
    (.map hX hP (.compEq hD hδ (.refl hσ)) (.substTm hX hP (.comp hD hθ1 hσ) hs))
    (.substTm hX hP (.comp hD hθ2 hσ) hs)
    (.resp hD (.substTy hX hP hσ) (.substTm hX hP hσ hs) hδ)
    (.resp hX hP hs (.compEq hD hδ (.refl hσ)))
    rfl rfl rfl rfl (heq_of_eq (gMap_substTy fs P η (gSubstTm s (f1 ⋙ fs)))) HEq.rfl
    HEq.rfl HEq.rfl (gResp_subst fs P s η)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_q`. -/
theorem sound_rule_eqTmEq_resp_q {Γ Δ A θ₁ θ₂ δ} (ihA : SoundProp (.wfTy Δ A)) (ihδ : SoundProp
    (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A))) : SoundProp (.eqTmEq Γ (.resp (.ext Δ A) (.substTy Δ A (.wk Δ
    A)) (.q Δ A) δ) (.qEq Δ A δ) (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk
    Δ A)) (.q Δ A) θ₁)) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.substTy Δ A
    (.comp (.ext Δ A) θ₂ (.wk Δ A)))) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G, E, f1, f2, η, hG, hE, hθ1, hθ2, hδ⟩ := ihδ
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  have hq1 : DenTm G ((f1 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f1) :=
    .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ1 (.q hD hP)
  have hq2 : DenTm G ((f2 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f2) :=
    .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ2 (.q hD hP)
  exact sound_eqTmEq_of_heq hG (.substTy hD hP (.comp (.ext hD hP) hθ2 (.wk hD hP)))
    (.map hD hP (denSubEq_wkEqSub hD hP hδ) hq1) hq2
    (.resp (.ext hD hP) (.substTy hD hP (.wk hD hP)) (.q hD hP) hδ) (.qEq hD hP hδ)
    rfl rfl rfl rfl
    (heq_of_eq (gMap_substTy (gWk D P) P η (gSubstTm (gQ D P) f1))) HEq.rfl HEq.rfl HEq.rfl
    (gResp_q P η)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_nat`. -/
theorem sound_rule_eqTmEq_resp_nat {Γ Δ A M₁ M₂ α θ₁ θ₂ δ} (ihA : SoundProp (.wfTy Δ A)) (ihα :
    SoundProp (.wfTmEq Δ α M₁ M₂ A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) : SoundProp (.eqTmEq
    Γ (.trans (.map Δ A δ (.substTm Δ A M₂ θ₁)) (.mapEq Δ A δ (.substTm Δ A M₁ θ₁) (.substTm Δ A M₂
    θ₁) (.substTmEq Δ A M₁ M₂ α θ₁)) (.resp Δ A M₂ δ)) (.trans (.substTm Δ A M₁ θ₂) (.resp Δ A M₁
    δ) (.substTmEq Δ A M₁ M₂ α θ₂)) (.map Δ A δ (.substTm Δ A M₁ θ₁)) (.substTm Δ A M₂ θ₂)
    (.substTy Δ A θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨D1, P1, s1, s2, β, hD1, hP1, hs1, hs2, hβ⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G, D2, f1, f2, η, hG, hD2, hθ1, hθ2, hδ⟩ := ihδ
  have e2 := denCtx_unique hD hD2; subst e2
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ2)
    (.map hD hP hδ (.substTm hD hP hθ1 hs1)) (.substTm hD hP hθ2 hs2)
    (.trans (.map hD hP hδ (.substTm hD hP hθ1 hs2))
      (.mapEq hD hP hδ (.substTm hD hP hθ1 hs1) (.substTm hD hP hθ1 hs2)
        (.substTmEq hD hP hθ1 hs1 hs2 hβ))
      (.resp hD hP hs2 hδ))
    (.trans (.substTm hD hP hθ2 hs1) (.resp hD hP hs1 hδ) (.substTmEq hD hP hθ2 hs1 hs2 hβ))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gResp_nat P β η))

/-- Groupoid soundness rule for `Judge.eqTmEq_qEq_extEq`. -/
theorem sound_rule_eqTmEq_qEq_extEq {Γ Δ A θ₁ θ₂ M₁ M₂ δ α} (ihA : SoundProp (.wfTy Δ A)) (ihδ :
    SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihM1 : SoundProp (.wfTm Γ M₁ (.substTy Δ A θ₁))) (ihM2 :
    SoundProp (.wfTm Γ M₂ (.substTy Δ A θ₂))) (ihα : SoundProp (.wfTmEq Γ α (.map Δ A δ M₁) M₂
    (.substTy Δ A θ₂))) : SoundProp (.eqTmEq Γ (.qEq Δ A (.extEq Δ A M₁ M₂ δ α)) α (.map Δ A δ M₁)
    M₂ (.substTy Δ A θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R1, s1, hG1, hR1, hs1⟩ := ihM1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.substTy hD hP hθ1); subst eR1
  obtain ⟨G2, R2, s2, hG2, hR2, hs2⟩ := ihM2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
  obtain ⟨G3, R3, u1, u2, β, hG3, hR3, hu1, hu2, hβ⟩ := ihα
  have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.substTy hD hP hθ2); subst eR3
  have eu1 := eq_of_heq (denTm_unique hu1 (.map hD hP hδ hs1)).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hs2 hu2).2; subst eu2
  have hP1 : gExtSub f2 s2 ⋙ gWk D P ⋙ P = f2 ⋙ P := congrArg (· ⋙ P) (gExtSub_wk f2 s2)
  have hq1 : HEq (gMap P (gExtSubEq η β ◫ 𝟙 (gWk D P)) (gSubstTm (gQ D P) (gExtSub f1 s1)))
      (gMap P η s1) := by
    have haux : ∀ {u1 u2 : G ⥤ D} (h1 : u1 = f1) (h2 : u2 = f2)
        {e : u1 ⟶ u2} (he : HEq e η) {m : DepSection G (u1 ⋙ P)} (hm : HEq m s1),
        HEq (gMap P e m) (gMap P η s1) := by
      intro _ _ h1 h2 _ he _ hm; subst h1; subst h2; cases he; cases hm; rfl
    exact haux (gExtSub_wk f1 s1) (gExtSub_wk f2 s2) (heq_of_eq (gExtSubEq_wk η β))
      (gQ_gExtSub f1 s1)
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ2) (.map hD hP hδ hs1) hs2
    (.qEq hD hP (.extEq hD hP hδ hs1 hs2 hβ)) hβ rfl rfl hP1 rfl
    hq1 (gQ_gExtSub f2 s2) HEq.rfl HEq.rfl (gQEq_gExtSubEq η β)

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_funext`. -/
theorem sound_rule_eqTmEq_appEq_funext {Γ A B f₁ f₂ a α} (ihA : SoundProp (.wfTy Γ A)) (ihB :
    SoundProp (.wfTy (.ext Γ A) B)) (ihf1 : SoundProp (.wfTm Γ f₁ (.pi A B))) (ihf2 : SoundProp
    (.wfTm Γ f₂ (.pi A B))) (ihα : SoundProp (.wfTmEq (.ext Γ A) α (wkApp Γ A B f₁) (wkApp Γ A B
    f₂) B)) (iha : SoundProp (.wfTm Γ a A)) : SoundProp (.eqTmEq Γ (.appEq A B f₁ f₂ a a (.funext A
    B f₁ f₂ α) (.refl a)) (.substTmEq (.ext Γ A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α (subSingle Γ
    A a)) (.app A B f₁ a) (.app A B f₂ a) (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sf1, hG1, hR1, hsf1⟩ := ihf1; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
  obtain ⟨G2, R2, sf2, hG2, hR2, hsf2⟩ := ihf2; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.pi hP hQ); subst eR2
  obtain ⟨E1, Q1, w1, w2, β, hE1, hQ1, hw1, hw2, hβ⟩ := ihα
  have eE1 := denCtx_unique hE1 (.ext hG hP); subst eE1; have eQ1 := denTy_unique hQ hQ1
  subst eQ1
  have ew1 := eq_of_heq (denTm_unique hw1 (denTm_wkApp hG hP hQ hsf1)).2; subst ew1
  have ew2 := eq_of_heq (denTm_unique hw2 (denTm_wkApp hG hP hQ hsf2)).2; subst ew2
  obtain ⟨G3, R3, sa, hG3, hR3, hsa⟩ := iha; have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hP hR3; subst eR3
  have hL : DenTmEq G (gSubSingle sa ⋙ Q) _ (gAppEq (gFunext β) (gRefl sa)) :=
    .appEq hP hQ hsf1 hsf2 hsa hsa (.funext hP hQ hsf1 hsf2 hβ) (.refl hsa)
  have hR : DenTmEq G (gSubSingle sa ⋙ Q) _ (gSubstTmEq β (gSubSingle sa)) :=
    .substTmEq (.ext hG hP) hQ (denSub_subSingle hG hP hsa)
      (denTm_wkApp hG hP hQ hsf1) (denTm_wkApp hG hP hQ hsf2) hβ
  have hm_r : gMap Q (gSubEqSingle (gRefl sa)) (gApp sf1 sa) = gApp sf1 sa := by
    rw [gSubEqSingle_refl sa]; exact gMap_refl Q (gSubSingle sa) (gApp sf1 sa)
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa))
    (.app hP hQ hsf1 hsa) (.app hP hQ hsf2 hsa) hL hR rfl rfl rfl rfl
    (heq_of_eq hm_r) HEq.rfl HEq.rfl HEq.rfl
    (gAppEq_gFunext β sa HEq.rfl HEq.rfl β HEq.rfl)

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_refl_lam`. -/
theorem sound_rule_eqTmEq_appEq_refl_lam {Γ A B b a₁ a₂ β} (ihA : SoundProp (.wfTy Γ A)) (ihB :
    SoundProp (.wfTy (.ext Γ A) B)) (ihb : SoundProp (.wfTm (.ext Γ A) b B)) (ihβ : SoundProp
    (.wfTmEq Γ β a₁ a₂ A)) : SoundProp (.eqTmEq Γ (.appEq A B (.lam A B b) (.lam A B b) a₁ a₂
    (.refl (.lam A B b)) β) (.resp (.ext Γ A) B b (subEqSingle Γ A a₁ a₂ β)) (.map (.ext Γ A) B
    (subEqSingle Γ A a₁ a₂ β) (.app A B (.lam A B b) a₁)) (.app A B (.lam A B b) a₂) (.substTy
    (.ext Γ A) B (subSingle Γ A a₂))) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨E1, Q1, sb, hE1, hQ1, hsb⟩ := ihb
  have eE1 := denCtx_unique hE1 (.ext hG hP); subst eE1; have eQ1 := denTy_unique hQ hQ1
  subst eQ1
  obtain ⟨G1, P1, sa1, sa2, hβ, hG1, hP1, ha1, ha2, hβd⟩ := ihβ
  have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha2))
    (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha1 ha2 hβd)
      (.app hP hQ (.lam hP hQ hsb) ha1))
    (.app hP hQ (.lam hP hQ hsb) ha2)
    (.appEq hP hQ (.lam hP hQ hsb) (.lam hP hQ hsb) ha1 ha2 (.refl (.lam hP hQ hsb)) hβd)
    (.resp (.ext hG hP) hQ hsb (denSubEq_subEqSingle hG hP ha1 ha2 hβd))
    rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (congrArg (gMap Q (gSubEqSingle hβ)) (gApp_gLam sb sa1).symm))
    (heq_of_eq (gApp_gLam sb sa2).symm)
    (gAppEq_refl_gLam sb hβ)

/-- Groupoid soundness rule for `Judge.eqTmEq_fstEq_pairEq`. -/
theorem sound_rule_eqTmEq_fstEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β} (ihA : SoundProp (.wfTy Γ A)) (ihB :
    SoundProp (.wfTy (.ext Γ A) B)) (ihα : SoundProp (.wfTmEq Γ α a₁ a₂ A)) (ihb1 : SoundProp
    (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁)))) (ihb2 : SoundProp (.wfTm Γ b₂
    (.substTy (.ext Γ A) B (subSingle Γ A a₂)))) (ihβ : SoundProp (.wfTmEq Γ β (.map (.ext Γ A) B
    (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂)))) : SoundProp
    (.eqTmEq Γ (.fstEq A B (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.pairEq A B a₁ a₂ b₁ b₂ α β)) α a₁
    a₂ A) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, P1, sa1, sa2, hα, hG1, hP1, ha1, ha2, hαd⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G2, R2, sb1, hG2, hR2, hb1⟩ := ihb1; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha1)); subst eR2
  obtain ⟨G3, R3, sb2, hG3, hR3, hb2⟩ := ihb2; have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha2)); subst eR3
  obtain ⟨G4, R4, u1, u2, hβ, hG4, hR4, hu1, hu2, hβd⟩ := ihβ
  have e4 := denCtx_unique hG hG4; subst e4
  have eR4 := denTy_unique hR4 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha2)); subst eR4
  have eu1 := eq_of_heq (denTm_unique hu1
    (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha1 ha2 hαd) hb1)).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hb2 hu2).2; subst eu2
  exact sound_eqTmEq_of_heq hG hP ha1 ha2
    (.fstEq hP hQ (.pair hP hQ ha1 hb1) (.pair hP hQ ha2 hb2)
      (.pairEq hP hQ ha1 ha2 hb1 hb2 hαd hβd))
    hαd rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gFstEq_gPairEq hα hβ))

/-- Groupoid soundness rule for `Judge.eqTmEq_sndEq_pairEq`. -/
theorem sound_rule_eqTmEq_sndEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β} (ihA : SoundProp (.wfTy Γ A)) (ihB :
    SoundProp (.wfTy (.ext Γ A) B)) (ihα : SoundProp (.wfTmEq Γ α a₁ a₂ A)) (ihb1 : SoundProp
    (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁)))) (ihb2 : SoundProp (.wfTm Γ b₂
    (.substTy (.ext Γ A) B (subSingle Γ A a₂)))) (ihβ : SoundProp (.wfTmEq Γ β (.map (.ext Γ A) B
    (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂)))) : SoundProp
    (.eqTmEq Γ (.sndEq A B (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.pairEq A B a₁ a₂ b₁ b₂ α β)) β
    (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂)))
    := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, P1, sa1, sa2, hα, hG1, hP1, ha1, ha2, hαd⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G2, R2, sb1, hG2, hR2, hb1⟩ := ihb1; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha1)); subst eR2
  obtain ⟨G3, R3, sb2, hG3, hR3, hb2⟩ := ihb2; have e3 := denCtx_unique hG hG3; subst e3
  have eR3 := denTy_unique hR3 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha2)); subst eR3
  obtain ⟨G4, R4, u1, u2, hβ, hG4, hR4, hu1, hu2, hβd⟩ := ihβ
  have e4 := denCtx_unique hG hG4; subst e4
  have eR4 := denTy_unique hR4 (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha2)); subst eR4
  have eu1 := eq_of_heq (denTm_unique hu1
    (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha1 ha2 hαd) hb1)).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hb2 hu2).2; subst eu2
  have hm1 : HEq (gMap Q (gSubEqSingle (gFstEq (gPairEq hα hβ))) (gSnd (gPair sa1 sb1)))
      (gMap Q (gSubEqSingle hα) sb1) := by
    have haux : ∀ {a₁' a₂' : DepSection G P} (e1 : a₁' = sa1) (e2 : a₂' = sa2)
        {m : DepHomotopy a₁' a₂'} (em : HEq m hα)
        {b : DepSection G (gSubSingle a₁' ⋙ Q)} (eb : HEq b sb1),
        HEq (gMap Q (gSubEqSingle m) b) (gMap Q (gSubEqSingle hα) sb1) := by
      intro _ _ e1 e2 _ em _ eb; subst e1; subst e2; cases em; cases eb; rfl
    exact haux (gFst_gPair sa1 sb1) (gFst_gPair sa2 sb2) (heq_of_eq (gFstEq_gPairEq hα hβ))
      (heq_of_eq (gSnd_gPair sa1 sb1))
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha2))
    (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha1 ha2 hαd) hb1) hb2
    (.sndEq hP hQ (.pair hP hQ ha1 hb1) (.pair hP hQ ha2 hb2)
      (.pairEq hP hQ ha1 ha2 hb1 hb2 hαd hβd))
    hβd rfl rfl rfl rfl hm1
    (heq_of_eq (gSnd_gPair sa2 sb2)) HEq.rfl HEq.rfl (gSndEq_gPairEq hα hβ)

/-- Groupoid soundness rule for `Judge.eqTmEq_homElim_homIntro`. -/
theorem sound_rule_eqTmEq_homElim_homIntro {Γ A M N α} (ihA : SoundProp (.wfTy Γ A)) (ihα :
    SoundProp (.wfTmEq Γ α M N A)) : SoundProp (.eqTmEq Γ (.homElim A M N (.homIntro A M N α)) α M
    N A) := by
  obtain ⟨G, P, hG, hP⟩ := ihA
  obtain ⟨G1, P1, s1, s2, β, hG1, hP1, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG hP h1 h2
    (.homElim hP h1 h2 (.homIntro hP h1 h2 hβ)) hβ rfl rfl rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gHomElim_gHomIntro β))

/-- Groupoid soundness rule for `Judge.eqTmEq_unit_uniq`. -/
theorem sound_rule_eqTmEq_unit_uniq {Γ M₁ M₂ α} (ih : SoundProp (.wfTmEq Γ α M₁ M₂ .unit)) :
    SoundProp (.eqTmEq Γ α (.refl .tt) .tt .tt .unit) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih; have eP := denTy_unique hP .unit; subst eP
  exact sound_eqTmEq_of_heq hG .unit .tt .tt hβ (.refl .tt) rfl rfl rfl rfl
    (heq_of_eq (gUnit_eta s1)) (heq_of_eq (gUnit_eta s2)) HEq.rfl HEq.rfl (gUnit_hom_uniq β)

/-- Groupoid soundness rule for `Judge.eqTmEq_substTmEq_symm`. -/
theorem sound_rule_eqTmEq_substTmEq_symm {Γ Δ A M₁ M₂ α θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihα : SoundProp (.wfTmEq Δ α M₁ M₂ A)) : SoundProp (.eqTmEq Γ
    (.substTmEq Δ A M₂ M₁ (.symm α) θ) (.symm (.substTmEq Δ A M₁ M₂ α θ)) (.substTm Δ A M₂ θ)
    (.substTm Δ A M₁ θ) (.substTy Δ A θ)) := by
  obtain ⟨G, D, f, hG, hD, hf⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨D1, P1, s1, s2, β, hD1, hP1, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hf)
    (.substTm hD hP hf h2) (.substTm hD hP hf h1)
    (.substTmEq hD hP hf h2 h1 (.symm hβ)) (.symm (.substTmEq hD hP hf h1 h2 hβ))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gSubstTmEq_symm β f))

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_substTy`. -/
theorem sound_rule_eqTmEq_mapEq_substTy {Γ Δ Ξ A θ₁ θ₂ σ δ M₁ M₂ α} (ihσ : SoundProp (.wfSub Δ σ
    Ξ)) (ihA : SoundProp (.wfTy Ξ A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihα : SoundProp
    (.wfTmEq Γ α M₁ M₂ (.substTy Ξ A (.comp Δ θ₁ σ)))) : SoundProp (.eqTmEq Γ (.mapEq Δ (.substTy Ξ
    A σ) δ M₁ M₂ α) (.mapEq Ξ A (.compEq Δ δ (.refl σ)) M₁ M₂ α) (.map Ξ A (.compEq Δ δ (.refl σ))
    M₁) (.map Ξ A (.compEq Δ δ (.refl σ)) M₂) (.substTy Ξ A (.comp Δ θ₂ σ))) := by
  obtain ⟨D, X, fs, hD, hX, hσ⟩ := ihσ; obtain ⟨X', P, hX', hP⟩ := ihA
  have eX := denCtx_unique hX hX'; subst eX
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R, s1, s2, β, hG1, hR, h1, h2, hβ⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1
  have eR := denTy_unique hR (.substTy hX hP (.comp hD hθ1 hσ)); subst eR
  exact sound_eqTmEq_of_heq hG (.substTy hX hP (.comp hD hθ2 hσ))
    (.map hX hP (.compEq hD hδ (.refl hσ)) h1) (.map hX hP (.compEq hD hδ (.refl hσ)) h2)
    (.mapEq hD (.substTy hX hP hσ) hδ h1 h2 hβ)
    (.mapEq hX hP (.compEq hD hδ (.refl hσ)) h1 h2 hβ)
    rfl rfl rfl rfl (heq_of_eq (gMap_substTy fs P η s1)) (heq_of_eq (gMap_substTy fs P η s2))
    HEq.rfl HEq.rfl (gMapEq_substTy fs P η β)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_subst_left`. -/
theorem sound_rule_eqTmEq_resp_subst_left {Γ' Γ Δ A M θ₁ θ₂ σ δ} (ihσ : SoundProp (.wfSub Γ' σ Γ))
    (ihA : SoundProp (.wfTy Δ A)) (ihM : SoundProp (.wfTm Δ M A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁
    θ₂ Δ)) : SoundProp (.eqTmEq Γ' (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ (.substTm Δ A M θ₁))
    (.substTm Δ A M θ₂) (.resp Δ A M δ) σ) (.resp Δ A M (.compEq Γ (.refl σ) δ)) (.map Δ A (.compEq
    Γ (.refl σ) δ) (.substTm Δ A M (.comp Γ σ θ₁))) (.substTm Δ A M (.comp Γ σ θ₂)) (.substTy Δ A
    (.comp Γ σ θ₂))) := by
  obtain ⟨G', G, fs, hG', hG, hσ⟩ := ihσ; obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨D1, P1, s, hD1, hP1, hs⟩ := ihM
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G1, D2, f1, f2, η, hG1, hD2, hθ1, hθ2, hδ⟩ := ihδ
  have eG1 := denCtx_unique hG hG1; subst eG1; have eD2 := denCtx_unique hD hD2; subst eD2
  exact sound_eqTmEq_of_heq hG' (.substTy hD hP (.comp hG hσ hθ2))
    (.map hD hP (.compEq hG (.refl hσ) hδ) (.substTm hD hP (.comp hG hσ hθ1) hs))
    (.substTm hD hP (.comp hG hσ hθ2) hs)
    (.substTmEq hG (.substTy hD hP hθ2) hσ (.map hD hP hδ (.substTm hD hP hθ1 hs))
      (.substTm hD hP hθ2 hs) (.resp hD hP hs hδ))
    (.resp hD hP hs (.compEq hG (.refl hσ) hδ))
    rfl rfl rfl rfl (heq_of_eq (gMap_subst fs P η (gSubstTm s f1))) HEq.rfl
    HEq.rfl HEq.rfl (gResp_subst_left fs P s η)

/-- Groupoid soundness rule for `Judge.eqTmEq_mapEq_subst`. -/
theorem sound_rule_eqTmEq_mapEq_subst {Γ' Γ Δ A θ₁ θ₂ σ δ M₁ M₂ α} (ihσ : SoundProp (.wfSub Γ' σ
    Γ)) (ihA : SoundProp (.wfTy Δ A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihα : SoundProp
    (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁))) : SoundProp (.eqTmEq Γ' (.substTmEq Γ (.substTy Δ A θ₂)
    (.map Δ A δ M₁) (.map Δ A δ M₂) (.mapEq Δ A δ M₁ M₂ α) σ) (.mapEq Δ A (.compEq Γ (.refl σ) δ)
    (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ) (.substTmEq Γ (.substTy
    Δ A θ₁) M₁ M₂ α σ)) (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₁ σ))
    (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ)) (.substTy Δ A (.comp Γ σ
    θ₂))) := by
  obtain ⟨G', G, fs, hG', hG, hσ⟩ := ihσ; obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G1, D1, f1, f2, η, hG1, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eG1 := denCtx_unique hG hG1; subst eG1; have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G2, R, s1, s2, β, hG2, hR, h1, h2, hβ⟩ := ihα
  have eG2 := denCtx_unique hG hG2; subst eG2
  have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
  have h1' : DenTm G' ((fs ⋙ f1) ⋙ P) _ (gSubstTm s1 fs) :=
    .substTm hG (.substTy hD hP hθ1) hσ h1
  have h2' : DenTm G' ((fs ⋙ f1) ⋙ P) _ (gSubstTm s2 fs) :=
    .substTm hG (.substTy hD hP hθ1) hσ h2
  have hβ' : DenTmEq G' ((fs ⋙ f1) ⋙ P) _ (gSubstTmEq β fs) :=
    .substTmEq hG (.substTy hD hP hθ1) hσ h1 h2 hβ
  have hL : DenTmEq G' (fs ⋙ (f2 ⋙ P)) _ (gSubstTmEq (gMapEq P η β) fs) :=
    .substTmEq hG (.substTy hD hP hθ2) hσ (.map hD hP hδ h1) (.map hD hP hδ h2)
      (.mapEq hD hP hδ h1 h2 hβ)
  exact sound_eqTmEq_of_heq hG' (.substTy hD hP (.comp hG hσ hθ2))
    (.map hD hP (.compEq hG (.refl hσ) hδ) h1') (.map hD hP (.compEq hG (.refl hσ) hδ) h2')
    hL (.mapEq hD hP (.compEq hG (.refl hσ) hδ) h1' h2' hβ')
    rfl rfl rfl rfl (heq_of_eq (gMap_subst fs P η s1)) (heq_of_eq (gMap_subst fs P η s2))
    HEq.rfl HEq.rfl (gMapEq_subst fs P η β)

/-- Groupoid soundness rule for `Judge.eqTmEq_qEq_subst`. -/
theorem sound_rule_eqTmEq_qEq_subst {Γ' Γ Δ A θ₁ θ₂ σ δ} (ihσ : SoundProp (.wfSub Γ' σ Γ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A))) : SoundProp (.eqTmEq
    Γ' (.substTmEq Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) (.map Δ A (wkEqSub Δ A δ)
    (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)) (.substTm (.ext Δ A) (.substTy Δ A
    (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ) σ) (.qEq Δ A (.compEq Γ (.refl σ) δ)) (.map Δ A (wkEqSub Δ
    A (.compEq Γ (.refl σ) δ)) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ
    θ₁))) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂)) (.substTy Δ A
    (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A)))) := by
  obtain ⟨G', G, fs, hG', hG, hσ⟩ := ihσ; obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G1, E, f1, f2, η, hG1, hE, hθ1, hθ2, hδ⟩ := ihδ
  have eG1 := denCtx_unique hG hG1; subst eG1; have eE := denCtx_unique hE (.ext hD hP); subst eE
  have hq1 : DenTm G ((f1 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f1) :=
    .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ1 (.q hD hP)
  have hq2 : DenTm G ((f2 ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) f2) :=
    .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) hθ2 (.q hD hP)
  have hty2 : DenTy G _ ((f2 ⋙ gWk D P) ⋙ P) :=
    .substTy hD hP (.comp (.ext hD hP) hθ2 (.wk hD hP))
  have hL : DenTmEq G' (fs ⋙ ((f2 ⋙ gWk D P) ⋙ P)) _ (gSubstTmEq (gQEq η) fs) :=
    .substTmEq hG hty2 hσ (.map hD hP (denSubEq_wkEqSub hD hP hδ) hq1) hq2 (.qEq hD hP hδ)
  have hR : DenTmEq G' (((fs ⋙ f2) ⋙ gWk D P) ⋙ P) _ (gQEq (𝟙 fs ◫ η)) :=
    .qEq hD hP (.compEq hG (.refl hσ) hδ)
  have hq1' : DenTm G' (((fs ⋙ f1) ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) (fs ⋙ f1)) :=
    .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) (.comp hG hσ hθ1) (.q hD hP)
  have hq2' : DenTm G' (((fs ⋙ f2) ⋙ gWk D P) ⋙ P) _ (gSubstTm (gQ D P) (fs ⋙ f2)) :=
    .substTm (.ext hD hP) (.substTy hD hP (.wk hD hP)) (.comp hG hσ hθ2) (.q hD hP)
  have hu1 : gSubstTm (gMap P (η ◫ 𝟙 (gWk D P)) (gSubstTm (gQ D P) f1)) fs =
      gMap P ((𝟙 fs ◫ η) ◫ 𝟙 (gWk D P)) (gSubstTm (gQ D P) (fs ⋙ f1)) := by
    rw [gMap_subst fs P (η ◫ 𝟙 (gWk D P)) (gSubstTm (gQ D P) f1),
      ← gSubEq_hcomp_assoc (𝟙 fs) η (𝟙 (gWk D P))]
    rfl
  exact sound_eqTmEq_of_heq hG'
    (.substTy hD hP (.comp (.ext hD hP) (.comp hG hσ hθ2) (.wk hD hP)))
    (.map hD hP (denSubEq_wkEqSub hD hP (.compEq hG (.refl hσ) hδ)) hq1') hq2'
    hL hR rfl rfl rfl rfl (heq_of_eq hu1) HEq.rfl HEq.rfl HEq.rfl (gQEq_subst fs P η)

/-- Groupoid soundness rule for `Judge.eqTmEq_funext_subst`. -/
theorem sound_rule_eqTmEq_funext_subst {Γ Δ A B f₁ f₂ α θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihf1 : SoundProp (.wfTm Δ f₁
    (.pi A B))) (ihf2 : SoundProp (.wfTm Δ f₂ (.pi A B))) (ihα : SoundProp (.wfTmEq (.ext Δ A) α
    (wkApp Δ A B f₁) (wkApp Δ A B f₂) B)) : SoundProp (.eqTmEq Γ (.substTmEq Δ (.pi A B) f₁ f₂
    (.funext A B f₁ f₂ α) θ) (.funext (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
    (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTmEq (.ext Δ A) B (wkApp Δ A B
    f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ))) (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂
    θ) (.substTy Δ (.pi A B) θ)) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sf1, hD1, hR1, hsf1⟩ := ihf1; have e1 := denCtx_unique hD hD1; subst e1
  have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
  obtain ⟨D2, R2, sf2, hD2, hR2, hsf2⟩ := ihf2; have e2 := denCtx_unique hD hD2; subst e2
  have eR2 := denTy_unique hR2 (.pi hP hQ); subst eR2
  obtain ⟨E1, Q1, w1, w2, β, hE1, hQ1, hw1, hw2, hβ⟩ := ihα
  have eE1 := denCtx_unique hE1 (.ext hD hP); subst eE1; have eQ1 := denTy_unique hQ hQ1
  subst eQ1
  have ew1 := eq_of_heq (denTm_unique hw1 (denTm_wkApp hD hP hQ hsf1)).2; subst ew1
  have ew2 := eq_of_heq (denTm_unique hw2 (denTm_wkApp hD hP hQ hsf2)).2; subst ew2
  exact sound_eqTmEq_funext_subst hG hD hθ hP hQ hsf1 hsf2 hβ

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_subst`. -/
theorem sound_rule_eqTmEq_appEq_subst {Γ Δ A B f₁ f₂ a₁ a₂ α β θ} (ihθ : SoundProp (.wfSub Γ θ Δ))
    (ihA : SoundProp (.wfTy Δ A)) (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihα : SoundProp (.wfTmEq
    Δ α f₁ f₂ (.pi A B))) (ihβ : SoundProp (.wfTmEq Δ β a₁ a₂ A)) : SoundProp (.eqTmEq Γ
    (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.map (.ext Δ A) B (subEqSingle Δ A a₁
    a₂ β) (.app A B f₁ a₁)) (.app A B f₂ a₂) (.appEq A B f₁ f₂ a₁ a₂ α β) θ) (.appEq (.substTy Δ A
    θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ)) (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B)
    f₂ θ) (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.substTmEq Δ (.pi A B) f₁ f₂ α θ) (.substTmEq Δ
    A a₁ a₂ β θ)) (.map (.ext Δ A) B (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
    (.substTmEq Δ A a₁ a₂ β θ)) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁
    a₁) θ)) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.app A B f₂ a₂) θ) (.substTy
    (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ)))) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sf1, sf2, hα, hD1, hR1, hsf1, hsf2, hαd⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
  obtain ⟨D2, R2, sa1, sa2, hβ, hD2, hR2, hsa1, hsa2, hβd⟩ := ihβ
  have e2 := denCtx_unique hD hD2; subst e2; have eR2 := denTy_unique hP hR2; subst eR2
  exact sound_eqTmEq_appEq_subst hG hD hθ hP hQ hsf1 hsf2 hsa1 hsa2 hαd hβd

/-- Groupoid soundness rule for `Judge.eqTmEq_pairEq_subst`. -/
theorem sound_rule_eqTmEq_pairEq_subst {Γ Δ A B a₁ a₂ b₁ b₂ α β θ} (ihθ : SoundProp (.wfSub Γ θ Δ))
    (ihA : SoundProp (.wfTy Δ A)) (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihα : SoundProp (.wfTmEq
    Δ α a₁ a₂ A)) (ihb1 : SoundProp (.wfTm Δ b₁ (.substTy (.ext Δ A) B (subSingle Δ A a₁)))) (ihb2
    : SoundProp (.wfTm Δ b₂ (.substTy (.ext Δ A) B (subSingle Δ A a₂)))) (ihβ : SoundProp (.wfTmEq
    Δ β (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ (.substTy (.ext Δ A) B (subSingle Δ A
    a₂)))) : SoundProp (.eqTmEq Γ (.substTmEq Δ (.sigma A B) (.pair A B a₁ b₁) (.pair A B a₂ b₂)
    (.pairEq A B a₁ a₂ b₁ b₂ α β) θ) (.pairEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ
    A θ)) (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A
    a₁)) b₁ θ) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ) (.substTmEq Δ A a₁ a₂ α
    θ) (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.map (.ext Δ A) B (subEqSingle Δ A
    a₁ a₂ α) b₁) b₂ β θ)) (.substTm Δ (.sigma A B) (.pair A B a₁ b₁) θ) (.substTm Δ (.sigma A B)
    (.pair A B a₂ b₂) θ) (.substTy Δ (.sigma A B) θ)) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sa1, sa2, hα, hD1, hR1, hsa1, hsa2, hαd⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eR1 := denTy_unique hP hR1; subst eR1
  obtain ⟨D2, R2, sb1, hD2, hR2, hsb1⟩ := ihb1; have e2 := denCtx_unique hD hD2; subst e2
  have eR2 := denTy_unique hR2 (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP hsa1)); subst eR2
  obtain ⟨D3, R3, sb2, hD3, hR3, hsb2⟩ := ihb2; have e3 := denCtx_unique hD hD3; subst e3
  have eR3 := denTy_unique hR3 (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP hsa2)); subst eR3
  obtain ⟨D4, R4, u1, u2, hβ, hD4, hR4, hu1, hu2, hβd⟩ := ihβ
  have e4 := denCtx_unique hD hD4; subst e4
  have eR4 := denTy_unique hR4 (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP hsa2)); subst eR4
  have eu1 := eq_of_heq (denTm_unique hu1
    (.map (.ext hD hP) hQ (denSubEq_subEqSingle hD hP hsa1 hsa2 hαd) hsb1)).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hsb2 hu2).2; subst eu2
  exact sound_eqTmEq_pairEq_subst hG hD hθ hP hQ hsa1 hsa2 hsb1 hsb2 hαd hβd

/-- Groupoid soundness rule for `Judge.eqTmEq_fstEq_subst`. -/
theorem sound_rule_eqTmEq_fstEq_subst {Γ Δ A B p₁ p₂ α θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihα : SoundProp (.wfTmEq Δ α p₁
    p₂ (.sigma A B))) : SoundProp (.eqTmEq Γ (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A
    B p₁ p₂ α) θ) (.fstEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ)) (.substTm Δ
    (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ) (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
    (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.substTy Δ A θ)) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sp1, sp2, hα, hD1, hR1, hsp1, hsp2, hαd⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  exact sound_eqTmEq_fstEq_subst hG hD hθ hP hQ hsp1 hsp2 hαd

/-- Groupoid soundness rule for `Judge.eqTmEq_sndEq_subst`. -/
theorem sound_rule_eqTmEq_sndEq_subst {Γ Δ A B p₁ p₂ α θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihα : SoundProp (.wfTmEq Δ α p₁
    p₂ (.sigma A B))) : SoundProp (.eqTmEq Γ (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A
    (.fst A B p₂))) (.map (.ext Δ A) B (subEqSingle Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁
    p₂ α)) (.snd A B p₁)) (.snd A B p₂) (.sndEq A B p₁ p₂ α) θ) (.sndEq (.substTy Δ A θ) (.substTy
    (.ext Δ A) B (liftSub Γ Δ A θ)) (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
    (.substTmEq Δ (.sigma A B) p₁ p₂ α θ)) (.map (.ext Δ A) B (.extEq Δ A (.substTm Δ A (.fst A B
    p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ) (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂)
    (.fstEq A B p₁ p₂ α) θ)) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁)))
    (.snd A B p₁) θ)) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) (.snd A B
    p₂) θ) (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ)))) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨E, Q, hE, hQ⟩ := ihB; have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sp1, sp2, hα, hD1, hR1, hsp1, hsp2, hαd⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  exact sound_eqTmEq_sndEq_subst hG hD hθ hP hQ hsp1 hsp2 hαd

/-- Groupoid soundness rule for `Judge.eqTmEq_homElim_subst`. -/
theorem sound_rule_eqTmEq_homElim_subst {Γ Δ A M N p θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (ihA :
    SoundProp (.wfTy Δ A)) (ihM : SoundProp (.wfTm Δ M A)) (ihN : SoundProp (.wfTm Δ N A)) (ihp :
    SoundProp (.wfTm Δ p (.idTy A M N))) : SoundProp (.eqTmEq Γ (.substTmEq Δ A M N (.homElim A M N
    p) θ) (.homElim (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ) (.substTm Δ (.idTy A M
    N) p θ)) (.substTm Δ A M θ) (.substTm Δ A N θ) (.substTy Δ A θ)) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ; obtain ⟨D', P, hD', hP⟩ := ihA
  have eD := denCtx_unique hD hD'; subst eD
  obtain ⟨D1, P1, sM, hD1, hP1, hsM⟩ := ihM
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨D2, P2, sN, hD2, hP2, hsN⟩ := ihN
  have e2 := denCtx_unique hD hD2; subst e2; have eP2 := denTy_unique hP hP2; subst eP2
  obtain ⟨D3, R3, sp, hD3, hR3, hsp⟩ := ihp; have e3 := denCtx_unique hD hD3; subst e3
  have eR3 := denTy_unique hR3 (.idTy hP hsM hsN); subst eR3
  obtain ⟨sp', hsp', hdp'⟩ := denTm_cast (gIdTy_subst fθ P sM sN).symm
    (.substTm hD (.idTy hP hsM hsN) hθ hsp)
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ)
    (.substTm hD hP hθ hsM) (.substTm hD hP hθ hsN)
    (.substTmEq hD hP hθ hsM hsN (.homElim hP hsM hsN hsp))
    (.homElim (.substTy hD hP hθ) (.substTm hD hP hθ hsM) (.substTm hD hP hθ hsN) hdp')
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq (gHomElim_subst fθ sp sp' hsp'))

/-- Groupoid soundness rule for `Judge.eqTmEq_ua_subst`. -/
theorem sound_rule_eqTmEq_ua_subst {Γ Δ a b f g fg gf θ} (ihθ : SoundProp (.wfSub Γ θ Δ)) (iha :
    SoundProp (.wfTm Δ a .univ)) (ihb : SoundProp (.wfTm Δ b .univ)) (ihf : SoundProp (.wfTm Δ f
    (arrTy Δ (.el a) (.el b)))) (ihg : SoundProp (.wfTm Δ g (arrTy Δ (.el b) (.el a)))) (ihfg :
    SoundProp (.wfTm Δ fg (uaRightInvTy Δ a b f g))) (ihgf : SoundProp (.wfTm Δ gf (uaLeftInvTy Δ a
    b f g))) : SoundProp (.eqTmEq Γ (.substTmEq Δ .univ a b (.ua a b f g fg gf) θ) (.ua (.substTm Δ
    .univ a θ) (.substTm Δ .univ b θ) (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ) (.substTm Δ (arrTy
    Δ (.el b) (.el a)) g θ) (.substTm Δ (uaRightInvTy Δ a b f g) fg θ) (.substTm Δ (uaLeftInvTy Δ a
    b f g) gf θ)) (.substTm Δ .univ a θ) (.substTm Δ .univ b θ) .univ) := by
  obtain ⟨G, D, fθ, hG, hD, hθ⟩ := ihθ
  obtain ⟨D1, Pa, sa, hD1, hPa, hsa⟩ := iha
  have e1 := denCtx_unique hD hD1; subst e1; have ePa := denTy_unique hPa .univ; subst ePa
  obtain ⟨D2, Pb, sb, hD2, hPb, hsb⟩ := ihb
  have e2 := denCtx_unique hD hD2; subst e2; have ePb := denTy_unique hPb .univ; subst ePb
  obtain ⟨D3, Pf, sf, hD3, hPf, hsf⟩ := ihf; have e3 := denCtx_unique hD hD3; subst e3
  have ePf := denTy_unique hPf (denTy_arrTy hD (.el hsa) (.el hsb)); subst ePf
  obtain ⟨D4, Pg, sg, hD4, hPg, hsg⟩ := ihg; have e4 := denCtx_unique hD hD4; subst e4
  have ePg := denTy_unique hPg (denTy_arrTy hD (.el hsb) (.el hsa)); subst ePg
  obtain ⟨D5, R1, sfg, hD5, hR1, hsfg⟩ := ihfg; have e5 := denCtx_unique hD hD5; subst e5
  obtain ⟨D6, R2, sgf, hD6, hR2, hsgf⟩ := ihgf; have e6 := denCtx_unique hD hD6; subst e6
  exact sound_eqTmEq_ua_subst hG hD hθ hsa hsb hsf hsg hR1 hsfg hR2 hsgf

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_map`. -/
theorem sound_rule_eqTmEq_resp_map {Γ' Γ Δ A θ₁ θ₂ σ₁ σ₂ γ δ M} (ihγ : SoundProp (.wfSubEq Γ' γ σ₁
    σ₂ Γ)) (ihA : SoundProp (.wfTy Δ A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihM : SoundProp
    (.wfTm Γ M (.substTy Δ A θ₁))) : SoundProp (.eqTmEq Γ' (.resp Γ (.substTy Δ A θ₂) (.map Δ A δ
    M) γ) (.mapEq Δ A (.compEq Γ (.refl σ₂) δ) (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ
    A θ₁) M σ₁)) (.substTm Γ (.substTy Δ A θ₁) M σ₂) (.resp Γ (.substTy Δ A θ₁) M γ)) (.map Γ
    (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁)) (.substTm Γ (.substTy Δ A
    θ₂) (.map Δ A δ M) σ₂) (.substTy Δ A (.comp Γ σ₂ θ₂))) := by
  obtain ⟨G', G, fs1, fs2, hγ, hG', hG, hσ1, hσ2, hγd⟩ := ihγ
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨G1, D1, f1, f2, hδ, hG1, hD1, hθ1, hθ2, hδd⟩ := ihδ
  have eG1 := denCtx_unique hG hG1; subst eG1; have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G2, R, sM, hG2, hR, hsM⟩ := ihM; have eG2 := denCtx_unique hG hG2; subst eG2
  have eR := denTy_unique hR (.substTy hD hP hθ1); subst eR
  exact sound_eqTmEq_resp_map hG' hG hD hP hσ1 hσ2 hγd hθ1 hθ2 hδd hsM

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_true`. -/
theorem sound_rule_eqTmEq_resp_true {Γ Δ θ₁ θ₂ δ} (ih : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) :
    SoundProp (.eqTmEq Γ (.resp Δ .bool .true δ) (.refl .true) .true .true .bool) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ih
  exact sound_eqTmEq_of_heq hG .bool .true .true (.resp hD .bool .true hδ) (.refl .true)
    rfl rfl rfl rfl (heq_of_eq (gMap_const gBool η (gTrue G))) HEq.rfl HEq.rfl HEq.rfl
    (gResp_constTm gBool (Discrete.mk (ULift.up true)) η)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_false`. -/
theorem sound_rule_eqTmEq_resp_false {Γ Δ θ₁ θ₂ δ} (ih : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) :
    SoundProp (.eqTmEq Γ (.resp Δ .bool .false δ) (.refl .false) .false .false .bool) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ih
  exact sound_eqTmEq_of_heq hG .bool .false .false (.resp hD .bool .false hδ) (.refl .false)
    rfl rfl rfl rfl (heq_of_eq (gMap_const gBool η (gFalse G))) HEq.rfl HEq.rfl HEq.rfl
    (gResp_constTm gBool (Discrete.mk (ULift.up false)) η)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_boolCode`. -/
theorem sound_rule_eqTmEq_resp_boolCode {Γ Δ θ₁ θ₂ δ} (ih : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) :
    SoundProp (.eqTmEq Γ (.resp Δ .univ .boolCode δ) (.refl .boolCode) .boolCode .boolCode .univ)
    := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ih
  exact sound_eqTmEq_of_heq hG .univ .boolCode .boolCode
    (.resp hD .univ .boolCode hδ) (.refl .boolCode)
    rfl rfl rfl rfl (heq_of_eq (gMap_const gUnivGrpd η (gBoolCode G))) HEq.rfl HEq.rfl HEq.rfl
    (gResp_constTm gUnivGrpd ⟨Bool⟩ η)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_unitCode`. -/
theorem sound_rule_eqTmEq_resp_unitCode {Γ Δ θ₁ θ₂ δ} (ih : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) :
    SoundProp (.eqTmEq Γ (.resp Δ .univ .unitCode δ) (.refl .unitCode) .unitCode .unitCode .univ)
    := by
  obtain ⟨G, D, f1, f2, η, hG, hD, _, _, hδ⟩ := ih
  exact sound_eqTmEq_of_heq hG .univ .unitCode .unitCode
    (.resp hD .univ .unitCode hδ) (.refl .unitCode)
    rfl rfl rfl rfl (heq_of_eq (gMap_const gUnivGrpd η (gUnitCode G))) HEq.rfl HEq.rfl HEq.rfl
    (gResp_constTm gUnivGrpd ⟨PUnit.{1}⟩ η)

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_boolInd_true`. -/
theorem sound_rule_eqTmEq_resp_boolInd_true {Γ Δ C t f b θ₁ θ₂ δ} (ihδ : SoundProp (.wfSubEq Γ δ θ₁
    θ₂ Δ)) (ihC : SoundProp (.wfTy (.ext Δ .bool) C)) (iht : SoundProp (.wfTm Δ t (.substTy (.ext Δ
    .bool) C (subSingle Δ .bool .true)))) (ihf : SoundProp (.wfTm Δ f (.substTy (.ext Δ .bool) C
    (subSingle Δ .bool .false)))) (ihb : SoundProp (.wfTm Δ b .bool)) (ihb1 : SoundProp (.eqTm Γ
    (.substTm Δ .bool b θ₁) .true .bool)) (ihb2 : SoundProp (.eqTm Γ (.substTm Δ .bool b θ₂) .true
    .bool)) (_ : SoundProp (.eqTmEq Γ (.resp Δ .bool b δ) (.refl .true) .true .true .bool)) :
    SoundProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f
    b) δ) (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t δ) (.map Δ (.substTy
    (.ext Δ .bool) C (subSingle Δ .bool .true)) δ (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle
    Δ .bool .true)) t θ₁)) (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₂)
    (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .true))) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, hθ1, hθ2, hδ⟩ := ihδ
  obtain ⟨E, PC, hE, hPC⟩ := ihC; have eE := denCtx_unique hE (.ext hD .bool); subst eE
  obtain ⟨D1, R1, st, hD1, hR1, hst⟩ := iht; have e1 := denCtx_unique hD hD1; subst e1
  have eR1 := denTy_unique hR1 (.substTy (.ext hD .bool) hPC (denSub_subSingle hD .bool .true))
  subst eR1
  obtain ⟨D2, R2, sf, hD2, hR2, hsf⟩ := ihf; have e2 := denCtx_unique hD hD2; subst e2
  have eR2 := denTy_unique hR2 (.substTy (.ext hD .bool) hPC (denSub_subSingle hD .bool .false))
  subst eR2
  obtain ⟨D3, R3, sb, hD3, hR3, hsb⟩ := ihb; have e3 := denCtx_unique hD hD3; subst e3
  have eR3 := denTy_unique hR3 .bool; subst eR3
  obtain ⟨G1, Rb1, s1, hG1, hRb1, ha1, hb1⟩ := ihb1; have eG1 := denCtx_unique hG hG1; subst eG1
  have eRb1 := denTy_unique hRb1 .bool; subst eRb1
  have es1 := eq_of_heq (denTm_unique ha1 (.substTm hD .bool hθ1 hsb)).2
  have es1' := eq_of_heq (denTm_unique hb1 .true).2
  obtain ⟨G2, Rb2, s2, hG2, hRb2, ha2, hb2⟩ := ihb2; have eG2 := denCtx_unique hG hG2; subst eG2
  have eRb2 := denTy_unique hRb2 .bool; subst eRb2
  have es2 := eq_of_heq (denTm_unique ha2 (.substTm hD .bool hθ2 hsb)).2
  have es2' := eq_of_heq (denTm_unique hb2 .true).2
  exact sound_eqTmEq_resp_boolInd_true hG hD hθ1 hθ2 hδ hPC hst hsf hsb
    (es1.symm.trans es1') (es2.symm.trans es2')

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_boolInd_false`. -/
theorem sound_rule_eqTmEq_resp_boolInd_false {Γ Δ C t f b θ₁ θ₂ δ} (ihδ : SoundProp (.wfSubEq Γ δ
    θ₁ θ₂ Δ)) (ihC : SoundProp (.wfTy (.ext Δ .bool) C)) (iht : SoundProp (.wfTm Δ t (.substTy
    (.ext Δ .bool) C (subSingle Δ .bool .true)))) (ihf : SoundProp (.wfTm Δ f (.substTy (.ext Δ
    .bool) C (subSingle Δ .bool .false)))) (ihb : SoundProp (.wfTm Δ b .bool)) (ihb1 : SoundProp
    (.eqTm Γ (.substTm Δ .bool b θ₁) .false .bool)) (ihb2 : SoundProp (.eqTm Γ (.substTm Δ .bool b
    θ₂) .false .bool)) (_ : SoundProp (.eqTmEq Γ (.resp Δ .bool b δ) (.refl .false) .false .false
    .bool)) : SoundProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
    (.boolInd C t f b) δ) (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f δ)
    (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) δ (.substTm Δ (.substTy (.ext Δ
    .bool) C (subSingle Δ .bool .false)) f θ₁)) (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ
    .bool .false)) f θ₂) (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .false))) := by
  obtain ⟨G, D, f1, f2, η, hG, hD, hθ1, hθ2, hδ⟩ := ihδ
  obtain ⟨E, PC, hE, hPC⟩ := ihC; have eE := denCtx_unique hE (.ext hD .bool); subst eE
  obtain ⟨D1, R1, st, hD1, hR1, hst⟩ := iht; have e1 := denCtx_unique hD hD1; subst e1
  have eR1 := denTy_unique hR1 (.substTy (.ext hD .bool) hPC (denSub_subSingle hD .bool .true))
  subst eR1
  obtain ⟨D2, R2, sf, hD2, hR2, hsf⟩ := ihf; have e2 := denCtx_unique hD hD2; subst e2
  have eR2 := denTy_unique hR2 (.substTy (.ext hD .bool) hPC (denSub_subSingle hD .bool .false))
  subst eR2
  obtain ⟨D3, R3, sb, hD3, hR3, hsb⟩ := ihb; have e3 := denCtx_unique hD hD3; subst e3
  have eR3 := denTy_unique hR3 .bool; subst eR3
  obtain ⟨G1, Rb1, s1, hG1, hRb1, ha1, hb1⟩ := ihb1; have eG1 := denCtx_unique hG hG1; subst eG1
  have eRb1 := denTy_unique hRb1 .bool; subst eRb1
  have es1 := eq_of_heq (denTm_unique ha1 (.substTm hD .bool hθ1 hsb)).2
  have es1' := eq_of_heq (denTm_unique hb1 .false).2
  obtain ⟨G2, Rb2, s2, hG2, hRb2, ha2, hb2⟩ := ihb2; have eG2 := denCtx_unique hG hG2; subst eG2
  have eRb2 := denTy_unique hRb2 .bool; subst eRb2
  have es2 := eq_of_heq (denTm_unique ha2 (.substTm hD .bool hθ2 hsb)).2
  have es2' := eq_of_heq (denTm_unique hb2 .false).2
  exact sound_eqTmEq_resp_boolInd_false hG hD hθ1 hθ2 hδ hPC hst hsf hsb
    (es1.symm.trans es1') (es2.symm.trans es2')

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_homIntro`. -/
theorem sound_rule_eqTmEq_resp_homIntro {Γ Δ A M N α θ₁ θ₂ δ} (ihA : SoundProp (.wfTy Δ A)) (ihα :
    SoundProp (.wfTmEq Δ α M N A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) : SoundProp (.eqTmEq Γ
    (.resp Δ (.idTy A M N) (.homIntro A M N α) δ) (.refl (.substTm Δ (.idTy A M N) (.homIntro A M N
    α) θ₂)) (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂) (.substTm Δ (.idTy A M N) (.homIntro
    A M N α) θ₂) (.substTy Δ (.idTy A M N) θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA
  obtain ⟨D1, P1, s1, s2, β, hD1, hP1, hs1, hs2, hβ⟩ := ihα
  have e1 := denCtx_unique hD hD1; subst e1; have eP1 := denTy_unique hP hP1; subst eP1
  obtain ⟨G, D2, f1, f2, η, hG, hD2, hθ1, hθ2, hδ⟩ := ihδ
  have e2 := denCtx_unique hD hD2; subst e2
  have hm_eq : gMap (gIdTy P s1 s2) η (gSubstTm (gHomIntro β) f1) =
      gSubstTm (gHomIntro β) f2 := by
    have h1 := gResp_homIntro P β η
    have hobj : ∀ x, (gMap (gIdTy P s1 s2) η (gSubstTm (gHomIntro β) f1)).obj x =
        (gSubstTm (gHomIntro β) f2).obj x := fun x ↦ by
      exact Discrete.ext (Discrete.eq_of_hom ((gResp (gIdTy P s1 s2) (gHomIntro β) η).app x))
    exact eq_of_heq (depSection_heq_of_obj rfl _ _ (fun x ↦ heq_of_eq (hobj x))
      (fun {x y} _ ↦ by
        have haux : ∀ {a₁ a₂ b₁ b₂ : Discrete (s1.obj (f2.obj y) ⟶ s2.obj (f2.obj y))}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (m₁ : a₁ ⟶ b₁) (m₂ : a₂ ⟶ b₂), HEq m₁ m₂ := by
          intro _ _ _ _ ha hb m₁ m₂; subst ha; subst hb; exact heq_of_eq (gDiscrete_hom_eq m₁ m₂)
        exact haux (congrArg ((f2 ⋙ gIdTy P s1 s2).map _).obj (hobj x)) (hobj y) _ _))
  exact sound_eqTmEq_of_heq hG (.substTy hD (.idTy hP hs1 hs2) hθ2)
    (.substTm hD (.idTy hP hs1 hs2) hθ2 (.homIntro hP hs1 hs2 hβ))
    (.substTm hD (.idTy hP hs1 hs2) hθ2 (.homIntro hP hs1 hs2 hβ))
    (.resp hD (.idTy hP hs1 hs2) (.homIntro hP hs1 hs2 hβ) hδ)
    (.refl (.substTm hD (.idTy hP hs1 hs2) hθ2 (.homIntro hP hs1 hs2 hβ)))
    rfl rfl rfl rfl (heq_of_eq hm_eq) HEq.rfl HEq.rfl HEq.rfl (gResp_homIntro P β η)

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_refl`. -/
theorem sound_rule_eqTmEq_appEq_refl {Γ A B f a} (ihA : SoundProp (.wfTy Γ A)) (ihB : SoundProp
    (.wfTy (.ext Γ A) B)) (ihf : SoundProp (.wfTm Γ f (.pi A B))) (iha : SoundProp (.wfTm Γ a A)) :
    SoundProp (.eqTmEq Γ (.appEq A B f f a a (.refl f) (.refl a)) (.refl (.app A B f a)) (.app A B
    f a) (.app A B f a) (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sf, hG1, hR1, hsf⟩ := ihf; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
  obtain ⟨G2, R2, sa, hG2, hR2, hsa⟩ := iha; have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hP hR2; subst eR2
  have hm_r : gMap Q (gSubEqSingle (gRefl sa)) (gApp sf sa) = gApp sf sa := by
    rw [gSubEqSingle_refl sa]; exact gMap_refl Q (gSubSingle sa) (gApp sf sa)
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP hsa))
    (.app hP hQ hsf hsa) (.app hP hQ hsf hsa)
    (.appEq hP hQ hsf hsf hsa hsa (.refl hsf) (.refl hsa)) (.refl (.app hP hQ hsf hsa))
    rfl rfl rfl rfl (heq_of_eq hm_r) HEq.rfl HEq.rfl HEq.rfl (gAppEq_refl sf sa)

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_trans`. -/
theorem sound_rule_eqTmEq_appEq_trans {Γ A B f₁ f₂ f₃ a₁ a₂ a₃ α₁ α₂ β₁ β₂} (ihA : SoundProp (.wfTy
    Γ A)) (ihB : SoundProp (.wfTy (.ext Γ A) B)) (ihα1 : SoundProp (.wfTmEq Γ α₁ f₁ f₂ (.pi A B)))
    (ihα2 : SoundProp (.wfTmEq Γ α₂ f₂ f₃ (.pi A B))) (ihβ1 : SoundProp (.wfTmEq Γ β₁ a₁ a₂ A))
    (ihβ2 : SoundProp (.wfTmEq Γ β₂ a₂ a₃ A)) : SoundProp (.eqTmEq Γ (.appEq A B f₁ f₃ a₁ a₃
    (.trans f₂ α₁ α₂) (.trans a₂ β₁ β₂)) (.trans (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂)
    (.app A B f₂ a₂)) (.mapEq (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂) (.map (.ext Γ A) B
    (subEqSingle Γ A a₁ a₂ β₁) (.app A B f₁ a₁)) (.app A B f₂ a₂) (.appEq A B f₁ f₂ a₁ a₂ α₁ β₁))
    (.appEq A B f₂ f₃ a₂ a₃ α₂ β₂)) (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₃ (.trans a₂ β₁ β₂))
    (.app A B f₁ a₁)) (.app A B f₃ a₃) (.substTy (.ext Γ A) B (subSingle Γ A a₃))) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sf1, sf2, hα1, hG1, hR1, hf1, hf2, hα1d⟩ := ihα1
  have e1 := denCtx_unique hG hG1; subst e1; have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
  obtain ⟨G2, R2, sf2', sf3, hα2, hG2, hR2, hf2', hf3, hα2d⟩ := ihα2
  have e2 := denCtx_unique hG hG2; subst e2; have eR2 := denTy_unique hR2 (.pi hP hQ); subst eR2
  have ef2 := eq_of_heq (denTm_unique hf2 hf2').2; subst ef2
  obtain ⟨G3, R3, sa1, sa2, hβ1, hG3, hR3, ha1, ha2, hβ1d⟩ := ihβ1
  have e3 := denCtx_unique hG hG3; subst e3; have eR3 := denTy_unique hP hR3; subst eR3
  obtain ⟨G4, R4, sa2', sa3, hβ2, hG4, hR4, ha2', ha3, hβ2d⟩ := ihβ2
  have e4 := denCtx_unique hG hG4; subst e4; have eR4 := denTy_unique hP hR4; subst eR4
  have ea2 := eq_of_heq (denTm_unique ha2 ha2').2; subst ea2
  exact sound_eqTmEq_appEq_trans hG hP hQ hf1 hf2 hf3 ha1 ha2 ha3 hα1d hα2d hβ1d hβ2d

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_mapEq_pi`. -/
theorem sound_rule_eqTmEq_appEq_mapEq_pi {Γ Δ A B θ₁ θ₂ δ f₁ f₂ a₁ a₂ α β} (ihA : SoundProp (.wfTy
    Δ A)) (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihα :
    SoundProp (.wfTmEq Γ α f₁ f₂ (.substTy Δ (.pi A B) θ₁))) (ihβ : SoundProp (.wfTmEq Γ β a₁ a₂
    (.substTy Δ A θ₂))) : SoundProp (.eqTmEq Γ (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B
    (liftSub Γ Δ A θ₂)) (.map Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) a₁ a₂ (.mapEq Δ (.pi A B) δ
    f₁ f₂ α) β) (.mapEq (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₂) a₂ δ (.refl a₂)) (.map
    (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) (subEqSingle Γ (.substTy
    Δ A θ₁) (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂) (.mapEq Δ A (.symm δ) a₁ a₂ β)) (.app
    (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ (.map Δ A (.symm δ) a₁))) (.app
    (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₂ (.map Δ A (.symm δ) a₂))
    (.appEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ f₂ (.map Δ A (.symm δ)
    a₁) (.map Δ A (.symm δ) a₂) α (.mapEq Δ A (.symm δ) a₁ a₂ β))) (.map (.ext Δ A) B (.extEq Δ A
    (.map Δ A (.symm δ) a₁) a₂ δ β) (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A
    θ₁)) f₁ (.map Δ A (.symm δ) a₁))) (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A
    θ₂)) (.map Δ (.pi A B) δ f₂) a₂) (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂))) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R1, sf1, sf2, hα, hG1, hR1, hf1, hf2, hαd⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.substTy hD (.pi hP hQ) hθ1); subst eR1
  obtain ⟨G2, R2, sa1, sa2, hβ, hG2, hR2, ha1, ha2, hβd⟩ := ihβ
  have e2 := denCtx_unique hG hG2; subst e2
  have eR2 := denTy_unique hR2 (.substTy hD hP hθ2); subst eR2
  exact sound_eqTmEq_appEq_mapEq_pi hG hD hP hQ hθ1 hθ2 hδ hf1 hf2 hαd ha1 ha2 hβd

/-- Groupoid soundness rule for `Judge.eqTmEq_appEq_resp_lam`. -/
theorem sound_rule_eqTmEq_appEq_resp_lam {Γ Δ A B b θ₁ θ₂ δ a} (ihA : SoundProp (.wfTy Δ A)) (ihB :
    SoundProp (.wfTy (.ext Δ A) B)) (ihb : SoundProp (.wfTm (.ext Δ A) b B)) (ihδ : SoundProp
    (.wfSubEq Γ δ θ₁ θ₂ Δ)) (iha : SoundProp (.wfTm Γ a (.substTy Δ A θ₂))) : SoundProp (.eqTmEq Γ
    (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂)) (.map Δ (.pi A B) δ
    (.substTm Δ (.pi A B) (.lam A B b) θ₁)) (.substTm Δ (.pi A B) (.lam A B b) θ₂) a a (.resp Δ
    (.pi A B) (.lam A B b) δ) (.refl a)) (.resp (.ext Δ A) B b (.extEq Δ A (.map Δ A (.symm δ) a) a
    δ (.refl a))) (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a)) (.substTm
    (.ext Δ A) B b (.ext Δ A θ₁ (.map Δ A (.symm δ) a)))) (.substTm (.ext Δ A) B b (.ext Δ A θ₂ a))
    (.substTy (.ext Δ A) B (.ext Δ A θ₂ a))) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨E1, Q1, sb, hE1, hQ1, hsb⟩ := ihb
  have eE1 := denCtx_unique hE1 (.ext hD hP); subst eE1; have eQ1 := denTy_unique hQ hQ1
  subst eQ1
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R1, sa, hG1, hR1, hsa⟩ := iha; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.substTy hD hP hθ2); subst eR1
  exact sound_eqTmEq_appEq_resp_lam hG hD hP hQ hsb hθ1 hθ2 hδ hsa

/-- Groupoid soundness rule for `Judge.eqTmEq_fstEq_refl`. -/
theorem sound_rule_eqTmEq_fstEq_refl {Γ A B p} (ihA : SoundProp (.wfTy Γ A)) (ihB : SoundProp
    (.wfTy (.ext Γ A) B)) (ihp : SoundProp (.wfTm Γ p (.sigma A B))) : SoundProp (.eqTmEq Γ (.fstEq
    A B p p (.refl p)) (.refl (.fst A B p)) (.fst A B p) (.fst A B p) A) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  exact sound_eqTmEq_of_heq hG hP (.fst hP hQ hsp) (.fst hP hQ hsp)
    (.fstEq hP hQ hsp hsp (.refl hsp)) (.refl (.fst hP hQ hsp))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gFstEq_refl sp))

/-- Groupoid soundness rule for `Judge.eqTmEq_fstEq_trans`. -/
theorem sound_rule_eqTmEq_fstEq_trans {Γ A B p₁ p₂ p₃ α₁ α₂} (ihA : SoundProp (.wfTy Γ A)) (ihB :
    SoundProp (.wfTy (.ext Γ A) B)) (ih1 : SoundProp (.wfTmEq Γ α₁ p₁ p₂ (.sigma A B))) (ih2 :
    SoundProp (.wfTmEq Γ α₂ p₂ p₃ (.sigma A B))) : SoundProp (.eqTmEq Γ (.fstEq A B p₁ p₃ (.trans
    p₂ α₁ α₂)) (.trans (.fst A B p₂) (.fstEq A B p₁ p₂ α₁) (.fstEq A B p₂ p₃ α₂)) (.fst A B p₁)
    (.fst A B p₃) A) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sp1, sp2, hα1, hG1, hR1, hp1, hp2, hα1d⟩ := ih1
  have e1 := denCtx_unique hG hG1; subst e1; have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  obtain ⟨G2, R2, sp2', sp3, hα2, hG2, hR2, hp2', hp3, hα2d⟩ := ih2
  have e2 := denCtx_unique hG hG2; subst e2; have eR2 := denTy_unique hR2 (.sigma hP hQ); subst eR2
  have ep2 := eq_of_heq (denTm_unique hp2 hp2').2; subst ep2
  exact sound_eqTmEq_of_heq hG hP (.fst hP hQ hp1) (.fst hP hQ hp3)
    (.fstEq hP hQ hp1 hp3 (.trans hp2 hα1d hα2d))
    (.trans (.fst hP hQ hp2) (.fstEq hP hQ hp1 hp2 hα1d) (.fstEq hP hQ hp2 hp3 hα2d))
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (gFstEq_trans hα1 hα2))

/-- Groupoid soundness rule for `Judge.eqTmEq_sndEq_refl`. -/
theorem sound_rule_eqTmEq_sndEq_refl {Γ A B p} (ihA : SoundProp (.wfTy Γ A)) (ihB : SoundProp
    (.wfTy (.ext Γ A) B)) (ihp : SoundProp (.wfTm Γ p (.sigma A B))) : SoundProp (.eqTmEq Γ (.sndEq
    A B p p (.refl p)) (.refl (.snd A B p)) (.snd A B p) (.snd A B p) (.substTy (.ext Γ A) B
    (subSingle Γ A (.fst A B p)))) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sp, hG1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  have hm_r : gMap Q (gSubEqSingle (gFstEq (gRefl sp))) (gSnd sp) = gSnd sp := by
    rw [gFstEq_refl sp, gSubEqSingle_refl (gFst sp)]; exact gMap_refl Q _ (gSnd sp)
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP (.fst hP hQ hsp)))
    (.snd hP hQ hsp) (.snd hP hQ hsp)
    (.sndEq hP hQ hsp hsp (.refl hsp)) (.refl (.snd hP hQ hsp))
    rfl rfl rfl rfl (heq_of_eq hm_r) HEq.rfl HEq.rfl HEq.rfl (gSndEq_refl sp)

/-- Groupoid soundness rule for `Judge.eqTmEq_sndEq_trans`. -/
theorem sound_rule_eqTmEq_sndEq_trans {Γ A B p₁ p₂ p₃ α₁ α₂} (ihA : SoundProp (.wfTy Γ A)) (ihB :
    SoundProp (.wfTy (.ext Γ A) B)) (ih1 : SoundProp (.wfTmEq Γ α₁ p₁ p₂ (.sigma A B))) (ih2 :
    SoundProp (.wfTmEq Γ α₂ p₂ p₃ (.sigma A B))) : SoundProp (.eqTmEq Γ (.sndEq A B p₁ p₃ (.trans
    p₂ α₁ α₂)) (.trans (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B
    p₂ p₃ α₂)) (.snd A B p₂)) (.mapEq (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃)
    (.fstEq A B p₂ p₃ α₂)) (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq
    A B p₁ p₂ α₁)) (.snd A B p₁)) (.snd A B p₂) (.sndEq A B p₁ p₂ α₁)) (.sndEq A B p₂ p₃ α₂)) (.map
    (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₃) (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂)))
    (.snd A B p₁)) (.snd A B p₃) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₃)))) := by
  obtain ⟨G, P, hG, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hG hP); subst eE
  obtain ⟨G1, R1, sp1, sp2, hα1, hG1, hR1, hp1, hp2, hα1d⟩ := ih1
  have e1 := denCtx_unique hG hG1; subst e1; have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  obtain ⟨G2, R2, sp2', sp3, hα2, hG2, hR2, hp2', hp3, hα2d⟩ := ih2
  have e2 := denCtx_unique hG hG2; subst e2; have eR2 := denTy_unique hR2 (.sigma hP hQ); subst eR2
  have ep2 := eq_of_heq (denTm_unique hp2 hp2').2; subst ep2
  exact sound_eqTmEq_sndEq_trans hG hP hQ hp1 hp2 hp3 hα1d hα2d

/-- Groupoid soundness rule for `Judge.eqTmEq_fstEq_mapEq_sigma`. -/
theorem sound_rule_eqTmEq_fstEq_mapEq_sigma {Γ Δ A B θ₁ θ₂ δ p₁ p₂ α} (ihA : SoundProp (.wfTy Δ A))
    (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihα :
    SoundProp (.wfTmEq Γ α p₁ p₂ (.substTy Δ (.sigma A B) θ₁))) : SoundProp (.eqTmEq Γ (.fstEq
    (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂)) (.map Δ (.sigma A B) δ p₁) (.map Δ
    (.sigma A B) δ p₂) (.mapEq Δ (.sigma A B) δ p₁ p₂ α)) (.mapEq Δ A δ (.fst (.substTy Δ A θ₁)
    (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁) (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B
    (liftSub Γ Δ A θ₁)) p₂) (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁
    p₂ α)) (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
    (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)) (.substTy Δ
    A θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R1, sp1, sp2, hα, hG1, hR1, hp1, hp2, hαd⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.substTy hD (.sigma hP hQ) hθ1); subst eR1
  exact sound_eqTmEq_fstEq_mapEq_sigma hG hD hP hQ hθ1 hθ2 hδ hp1 hp2 hαd

/-- Groupoid soundness rule for `Judge.eqTmEq_sndEq_mapEq_sigma`. -/
theorem sound_rule_eqTmEq_sndEq_mapEq_sigma {Γ Δ A B θ₁ θ₂ δ p₁ p₂ α} (ihA : SoundProp (.wfTy Δ A))
    (ihB : SoundProp (.wfTy (.ext Δ A) B)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) (ihα :
    SoundProp (.wfTmEq Γ α p₁ p₂ (.substTy Δ (.sigma A B) θ₁))) : SoundProp (.eqTmEq Γ (.sndEq
    (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂)) (.map Δ (.sigma A B) δ p₁) (.map Δ
    (.sigma A B) δ p₂) (.mapEq Δ (.sigma A B) δ p₁ p₂ α)) (.mapEq (.ext Δ A) B (.extEq Δ A (.fst
    (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂) (.map Δ A δ (.fst (.substTy Δ
    A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)) δ (.refl (.map Δ A δ (.fst (.substTy Δ A
    θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)))) (.map (.ext Γ (.substTy Δ A θ₁))
    (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) (subEqSingle Γ (.substTy Δ A θ₁) (.fst (.substTy Δ A
    θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁) (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A)
    B (liftSub Γ Δ A θ₁)) p₂) (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
    p₁ p₂ α)) (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)) (.snd
    (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂) (.sndEq (.substTy Δ A θ₁)
    (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)) (.map (.ext Δ A) B (.extEq Δ A (.fst
    (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁) (.map Δ A δ (.fst (.substTy Δ
    A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)) δ (.mapEq Δ A δ (.fst (.substTy Δ A θ₁)
    (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁) (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B
    (liftSub Γ Δ A θ₁)) p₂) (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁
    p₂ α))) (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)) (.snd (.substTy
    Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂)) (.map Δ (.sigma A B) δ p₂)) (.substTy (.ext
    Δ A) B (.ext Δ A θ₂ (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A
    θ₁)) p₂))))) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨G, D1, f1, f2, η, hG, hD1, hθ1, hθ2, hδ⟩ := ihδ
  have eD1 := denCtx_unique hD hD1; subst eD1
  obtain ⟨G1, R1, sp1, sp2, hα, hG1, hR1, hp1, hp2, hαd⟩ := ihα
  have e1 := denCtx_unique hG hG1; subst e1
  have eR1 := denTy_unique hR1 (.substTy hD (.sigma hP hQ) hθ1); subst eR1
  exact sound_eqTmEq_sndEq_mapEq_sigma hG hD hP hQ hθ1 hθ2 hδ hp1 hp2 hαd

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_app`. -/
theorem sound_rule_eqTmEq_resp_app {Γ Δ A B f a θ₁ θ₂ δ} (ihA : SoundProp (.wfTy Δ A)) (ihB :
    SoundProp (.wfTy (.ext Δ A) B)) (ihf : SoundProp (.wfTm Δ f (.pi A B))) (iha : SoundProp (.wfTm
    Δ a A)) (ihδ : SoundProp (.wfSubEq Γ δ θ₁ θ₂ Δ)) : SoundProp (.eqTmEq Γ (.resp Δ (.substTy
    (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) δ) (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ
    A) B (liftSub Γ Δ A θ₂)) (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁)) (.substTm Δ (.pi A B)
    f θ₂) (.map Δ A δ (.substTm Δ A a θ₁)) (.substTm Δ A a θ₂) (.resp Δ (.pi A B) f δ) (.resp Δ A a
    δ)) (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ (.substTm Δ (.substTy (.ext Δ A) B
    (subSingle Δ A a)) (.app A B f a) θ₁)) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a))
    (.app A B f a) θ₂) (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂)))) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sf, hD1, hR1, hsf⟩ := ihf; have e1 := denCtx_unique hD hD1; subst e1
  have eR1 := denTy_unique hR1 (.pi hP hQ); subst eR1
  obtain ⟨D2, R2, sa, hD2, hR2, hsa⟩ := iha; have e2 := denCtx_unique hD hD2; subst e2
  have eR2 := denTy_unique hP hR2; subst eR2
  obtain ⟨G, D3, f1, f2, η, hG, hD3, hθ1, hθ2, hδ⟩ := ihδ
  have e3 := denCtx_unique hD hD3; subst e3
  exact sound_eqTmEq_resp_app hG hD hP hQ hsf hsa hθ1 hθ2 hδ

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_fst`. -/
theorem sound_rule_eqTmEq_resp_fst {Γ Δ A B p θ₁ θ₂ δ} (ihA : SoundProp (.wfTy Δ A)) (ihB :
    SoundProp (.wfTy (.ext Δ A) B)) (ihp : SoundProp (.wfTm Δ p (.sigma A B))) (ihδ : SoundProp
    (.wfSubEq Γ δ θ₁ θ₂ Δ)) : SoundProp (.eqTmEq Γ (.resp Δ A (.fst A B p) δ) (.fstEq (.substTy Δ A
    θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂)) (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B)
    p θ₁)) (.substTm Δ (.sigma A B) p θ₂) (.resp Δ (.sigma A B) p δ)) (.map Δ A δ (.substTm Δ A
    (.fst A B p) θ₁)) (.substTm Δ A (.fst A B p) θ₂) (.substTy Δ A θ₂)) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sp, hD1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hD hD1; subst e1
  have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  obtain ⟨G, D2, f1, f2, η, hG, hD2, hθ1, hθ2, hδ⟩ := ihδ
  have e2 := denCtx_unique hD hD2; subst e2
  exact sound_eqTmEq_resp_fst hG hD hP hQ hsp hθ1 hθ2 hδ

/-- Groupoid soundness rule for `Judge.eqTmEq_resp_snd`. -/
theorem sound_rule_eqTmEq_resp_snd {Γ Δ A B p θ₁ θ₂ δ} (ihA : SoundProp (.wfTy Δ A)) (ihB :
    SoundProp (.wfTy (.ext Δ A) B)) (ihp : SoundProp (.wfTm Δ p (.sigma A B))) (ihδ : SoundProp
    (.wfSubEq Γ δ θ₁ θ₂ Δ)) : SoundProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A
    (.fst A B p))) (.snd A B p) δ) (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A
    θ₂)) (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
    (.resp Δ (.sigma A B) p δ)) (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
    (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁)) (.substTm Δ
    (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₂) (.substTy (.ext Δ A) B
    (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)))) := by
  obtain ⟨D, P, hD, hP⟩ := ihA; obtain ⟨E, Q, hE, hQ⟩ := ihB
  have eE := denCtx_unique hE (.ext hD hP); subst eE
  obtain ⟨D1, R1, sp, hD1, hR1, hsp⟩ := ihp; have e1 := denCtx_unique hD hD1; subst e1
  have eR1 := denTy_unique hR1 (.sigma hP hQ); subst eR1
  obtain ⟨G, D2, f1, f2, η, hG, hD2, hθ1, hθ2, hδ⟩ := ihδ
  have e2 := denCtx_unique hD hD2; subst e2
  exact sound_eqTmEq_resp_snd hG hD hP hQ hsp hθ1 hθ2 hδ

end

end Papers.arxiv_2308_09621
