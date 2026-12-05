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

public import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqRespCases
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps

/-!
# Canonicity Induction Cases for `Π` and `Σ` `mapEq` Interaction Rules

Proves the 4 `Π`/`Σ` `mapEq` and `resp_lam` interaction `eqTmEq` cases of Theorem 27
(`arXiv:2308.09621`, `main.tex:1137-1155`).

## Main results

* `Papers.«arxiv-2308.09621».canCase_eqTmEq_appEq_mapEq_pi`,
  `Papers.«arxiv-2308.09621».canCase_eqTmEq_appEq_resp_lam`.
* `Papers.«arxiv-2308.09621».canCase_eqTmEq_fstEq_mapEq_sigma`,
  `Papers.«arxiv-2308.09621».canCase_eqTmEq_sndEq_mapEq_sigma`.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Induction case `eqTmEq_appEq_mapEq_pi`. -/
theorem canCase_eqTmEq_appEq_mapEq_pi {Γ Δ G D A B P Q θ₁ θ₂ δ f₁ f₂ a₁ a₂ α β}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hf₁ : RedTm Γ (.substTy Δ (.pi A B) θ₁) G (substTyFam G Γ Δ (piFam D Δ A B P Q) θ₁) f₁)
    (hf₂ : RedTm Γ (.substTy Δ (.pi A B) θ₁) G (substTyFam G Γ Δ (piFam D Δ A B P Q) θ₁) f₂)
    (hα : RedTmEquiv Γ (.substTy Δ (.pi A B) θ₁) G
      (substTyFam G Γ Δ (piFam D Δ A B P Q) θ₁) α f₁ f₂)
    (ha₁ : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) a₁)
    (ha₂ : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) a₂)
    (hβ : RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) β a₁ a₂) :
    CanProp (.eqTmEq Γ
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) a₁ a₂
        (.mapEq Δ (.pi A B) δ f₁ f₂ α) β)
      (.mapEq (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₂) a₂ δ (.refl a₂))
        (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (subEqSingle Γ (.substTy Δ A θ₁) (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂)
            (.mapEq Δ A (.symm δ) a₁ a₂ β))
          (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            f₁ (.map Δ A (.symm δ) a₁)))
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f₂ (.map Δ A (.symm δ) a₂))
        (.appEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f₁ f₂ (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂)
          α (.mapEq Δ A (.symm δ) a₁ a₂ β)))
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₁) a₂ δ β)
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f₁ (.map Δ A (.symm δ) a₁)))
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₂) a₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPpi := presentedByTyFamily_pi hDp hPp hQp
  have hPpi2 := substTyFam_pi hGp hDp hPp hQp hθ₂
  have hlift2 := redSub_liftSub hGp hDp hPp hθ₂
  have hPA2 := presentedByTyFamily_substTy hGp hDp hPp hθ₂
  have hQB2 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA2)
    (presentedByCtx_ext hDp hPp) hQp hlift2
  have hmf1_raw := redTm_map hGp hDp hPpi hθ₁ hθ₂ hδ hf₁
  have hmf2_raw := redTm_map hGp hDp hPpi hθ₁ hθ₂ hδ hf₂
  have hmα_raw := redTmEquiv_mapEq hGp hDp hPpi hθ₁ hθ₂ hδ hf₁.wf hf₂.wf hα
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA; have hB2 := Judge.wfTy_substTy hlift2.wf hB
  have hmf1 : RedTm Γ (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (piFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.pi A B) δ f₁) :=
    hPpi2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPpi hθ₂) hGp.wfCtx
      (.wfTy_pi hA2 hB2) (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB) hmf1_raw
      (.wfTm_conv hmf1_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB))
      (.eqTm_refl hmf1_raw.wf)
  have hmf2 : RedTm Γ (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (piFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.pi A B) δ f₂) :=
    hPpi2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPpi hθ₂) hGp.wfCtx
      (.wfTy_pi hA2 hB2) (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB) hmf2_raw
      (.wfTm_conv hmf2_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB))
      (.eqTm_refl hmf2_raw.wf)
  have hmα : RedTmEquiv Γ (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (piFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.mapEq Δ (.pi A B) δ f₁ f₂ α) (.map Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) :=
    hPpi2 ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPpi hθ₂) hGp.wfCtx
      (.wfTy_pi hA2 hB2) (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB) hmf1.wf hmf2.wf
      (.eqTm_refl hmf1_raw.wf) (.eqTm_refl hmf2_raw.wf) hmα_raw
      (.wfTmEq_conv hmα_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB)
        (.eqTm_refl hmf1_raw.wf) (.eqTm_refl hmf2_raw.wf)) (.eqTmEq_refl hmα_raw.wf)
  have happ2_raw := redTm_app hGp hPA2 hQB2 hmf2 ha₂
  have hlhs_raw := redTmEquiv_appEq hGp hPA2 hQB2 hmf1.wf hmf2.wf ha₁ ha₂ hmα hβ
  have hext2 := redSub_ext hGp hDp hPp hθ₂ ha₂
  have hPeq : substTyFam G Γ (.ext Γ (.substTy Δ A θ₂))
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂) a₂) =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ a₂) :=
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPA2)
        (redSub_subSingle hGp hPA2 ha₂) hlift2.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ₂.wf ha₂.wf))
  have hty2 := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf ha₂.wf
  have hlift1 := wfSub_liftSub hGp.wfCtx hA hθ₁.wf
  have hA1 := Judge.wfTy_substTy hθ₁.wf hA; have hB1 := Judge.wfTy_substTy hlift1 hB
  set sa1 : RawTm := .map Δ A (.symm δ) a₁
  set sa2 : RawTm := .map Δ A (.symm δ) a₂
  have ha1' : WfTm Γ sa1 (.substTy Δ A θ₁) := .wfTm_map hA (.wfSubEq_symm hδ.wf) ha₁.wf
  have ha2' : WfTm Γ sa2 (.substTy Δ A θ₁) := .wfTm_map hA (.wfSubEq_symm hδ.wf) ha₂.wf
  have hβ' := Judge.wfTmEq_mapEq hA (.wfSubEq_symm hδ.wf) hβ.wf
  have hf1_pi : WfTm Γ f₁ (.pi (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTm_conv hf₁.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₁.wf hA hB)
  have hf2_pi : WfTm Γ f₂ (.pi (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTm_conv hf₂.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₁.wf hA hB)
  have hα_pi : WfTmEq Γ α f₁ f₂
      (.pi (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₁.wf hA hB)
      (.eqTm_refl hf₁.wf) (.eqTm_refl hf₂.wf)
  have happ1_1 := Judge.wfTm_app hA1 hB1 hf1_pi ha1'
  have happ1_1c : WfTm Γ (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1)
      (.substTy (.ext Δ A) B (.ext Δ A θ₁ sa1)) :=
    .wfTm_conv happ1_1 (.eqCtx_refl hGp.wfCtx)
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf ha1')
  have hext_a12 : WfSubEq Γ (.extEq Δ A sa1 a₂ δ β)
      (.ext Δ A θ₁ sa1) (.ext Δ A θ₂ a₂) (.ext Δ A) :=
    .wfSubEq_extEq hA hδ.wf ha1' ha₂.wf
      (.wfTmEq_conv hβ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha₁.wf)) (.eqTm_refl ha₂.wf))
  have hext_a22 : WfSubEq Γ (.extEq Δ A sa2 a₂ δ (.refl a₂))
      (.ext Δ A θ₁ sa2) (.ext Δ A θ₂ a₂) (.ext Δ A) :=
    .wfSubEq_extEq hA hδ.wf ha2' ha₂.wf
      (.wfTmEq_conv (.wfTmEq_refl ha₂.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha₂.wf)) (.eqTm_refl ha₂.wf))
  have hext_a11 : WfSubEq Γ (.extEq Δ A sa1 a₁ δ (.refl a₁))
      (.ext Δ A θ₁ sa1) (.ext Δ A θ₂ a₁) (.ext Δ A) :=
    .wfSubEq_extEq hA hδ.wf ha1' ha₁.wf
      (.wfTmEq_conv (.wfTmEq_refl ha₁.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha₁.wf)) (.eqTm_refl ha₁.wf))
  have hlhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subEqSingle Γ (.substTy Δ A θ₂) a₁ a₂ β)
        (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ f₁) a₁))
      (.map (.ext Δ A) B (.extEq Δ A sa1 a₂ δ β)
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂)) := by
    have h1 := eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf ha₁.wf ha₂.wf hβ.wf
      (.wfTm_app hA2 hB2 hmf1.wf ha₁.wf)
    have h2 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_refl (.wfSubEq_extEq hA (.wfSubEq_refl hθ₂.wf) ha₁.wf ha₂.wf
        (.wfTmEq_conv hβ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_refl hθ₂.wf hA ha₁.wf)) (.eqTm_refl ha₂.wf))))
      (.eqTm_map_pi_app hA hB hδ.wf hf₁.wf ha₁.wf)
    have h3 := Judge.eqTm_symm (.eqTm_map_trans hB hext_a11
      (.wfSubEq_extEq hA (.wfSubEq_refl hθ₂.wf) ha₁.wf ha₂.wf
        (.wfTmEq_conv hβ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_refl hθ₂.wf hA ha₁.wf)) (.eqTm_refl ha₂.wf))) happ1_1c)
    have hsub_tr := eqSubEq_extEq_trans_refl_right hGp.wfCtx hDp.wfCtx hA hθ₂.wf hδ.wf
      ha1' ha₁.wf ha₂.wf (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha₁.wf) hβ.wf
    exact .eqTm_trans h1 (.eqTm_trans h2 (.eqTm_trans h3
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB) hsub_tr
        (.eqTm_refl happ1_1c))))
  have hrhs_e1 : EqTm Γ
      (.map (.ext Δ A) B (.extEq Δ A sa2 a₂ δ (.refl a₂))
        (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (subEqSingle Γ (.substTy Δ A θ₁) sa1 sa2 (.mapEq Δ A (.symm δ) a₁ a₂ β))
          (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1)))
      (.map (.ext Δ A) B (.extEq Δ A sa1 a₂ δ β)
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂)) := by
    have h1 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_refl hext_a22)
      (eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf ha1' ha2' hβ' happ1_1)
    have hβ'_r : WfTmEq Γ (.mapEq Δ A (.symm δ) a₁ a₂ β) (.map Δ A (.refl θ₁) sa1) sa2
        (.substTy Δ A θ₁) :=
      .wfTmEq_conv hβ' (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA1)
        (.eqTm_symm (.eqTm_map_refl hθ₁.wf hA ha1')) (.eqTm_refl ha2')
    have h2 := Judge.eqTm_symm (.eqTm_map_trans hB
      (.wfSubEq_extEq hA (.wfSubEq_refl hθ₁.wf) ha1' ha2' hβ'_r) hext_a22 happ1_1c)
    have hsub_tr1 := eqSubEq_extEq_trans_refl_left hGp.wfCtx hDp.wfCtx hA hθ₁.wf hθ₂.wf hδ.wf
      ha1' ha2' ha₂.wf hβ' (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha₂.wf)
    have hsub_tr2 : EqSubEq Γ
        (.extEq Δ A sa1 a₂ δ (.mapEq Δ A δ sa1 sa2 (.mapEq Δ A (.symm δ) a₁ a₂ β)))
        (.extEq Δ A sa1 a₂ δ β) (.ext Δ A θ₁ sa1) (.ext Δ A θ₂ a₂) (.ext Δ A) :=
      .eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqTm_refl ha1')
        (.eqTm_refl ha₂.wf) (.eqSubEq_refl hδ.wf)
        (.eqTmEq_conv
          (eqTmEq_mapEq_mapEq_symm hGp.wfCtx hDp.wfCtx hA hθ₁.wf hθ₂.wf hδ.wf ha₁.wf ha₂.wf hβ.wf)
          (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha₁.wf)) (.eqTm_refl ha₂.wf))
    exact .eqTm_trans h1 (.eqTm_trans h2
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
        (.eqSubEq_trans hsub_tr1 hsub_tr2) (.eqTm_refl happ1_1c)))
  have hPBa2 := presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPA2) hQB2
    (redSub_subSingle hGp hPA2 ha₂)
  have he1_red : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ a₂))
      (.map (.ext Δ A) B (.extEq Δ A sa1 a₂ δ β)
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1)) :=
    hPeq ▸ redTm_of_eq hGp hPBa2 hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty2
      (redTm_map hGp (presentedByCtx_ext hGp hPA2) hQB2 (redSub_subSingle hGp hPA2 ha₁)
        (redSub_subSingle hGp hPA2 ha₂) (redSubEquiv_subEqSingle hGp hPA2 ha₁ ha₂ hβ)
        (redTm_app hGp hPA2 hQB2 hmf1 ha₁))
      (.wfTm_map hB hext_a12 happ1_1c)
      (.eqTm_conv hlhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
  have he2_red : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ a₂))
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₂) a₂) :=
    hPeq ▸ redTm_of_eq hGp hPBa2 hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty2
      happ2_raw (.wfTm_conv happ2_raw.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl happ2_raw.wf)
  have hlhs : RedTmEquiv Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ a₂))
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) a₁ a₂
        (.mapEq Δ (.pi A B) δ f₁ f₂ α) β)
      (.map (.ext Δ A) B (.extEq Δ A sa1 a₂ δ β)
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1))
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₂) a₂) :=
    hPeq ▸ redTmEquiv_of_eq hGp hPBa2 hGp.wfCtx (.wfTy_substTy hext2.wf hB)
      (.eqCtx_refl hGp.wfCtx) hty2 he1_red.wf he2_red.wf
      (.eqTm_conv hlhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)) (.eqTm_refl happ2_raw.wf)
      hlhs_raw (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty2
        (.eqTm_conv hlhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)) (.eqTm_refl happ2_raw.wf))
      (.eqTmEq_refl hlhs_raw.wf)
  have hae1 : WfTmEq Γ (.appEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        f₁ f₂ sa1 sa2 α (.mapEq Δ A (.symm δ) a₁ a₂ β))
      (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (subEqSingle Γ (.substTy Δ A θ₁) sa1 sa2 (.mapEq Δ A (.symm δ) a₁ a₂ β))
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ sa1))
      (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₂ sa2)
      (.substTy (.ext Δ A) B (.ext Δ A θ₁ sa2)) :=
    .wfTmEq_conv (.wfTmEq_appEq hA1 hB1 hα_pi hβ') (.eqCtx_refl hGp.wfCtx)
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf ha2')
      (.eqTm_refl (.wfTm_map hB1 (wfSubEq_subEqSingle hGp.wfCtx hA1 ha1' ha2' hβ') happ1_1))
      (.eqTm_refl (.wfTm_app hA1 hB1 hf2_pi ha2'))
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_mapEq hB hext_a22 hae1)
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hext2.wf hB)) hrhs_e1
    (.eqTm_symm (.eqTm_map_pi_app hA hB hδ.wf hf₂.wf ha₂.wf))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hD hP) hQ hext2) he1_red he2_red hlhs hrhs_wf
    (.eqTmEq_appEq_mapEq_pi hA hB hδ.wf hα.wf hβ.wf)

/-- Induction case `eqTmEq_appEq_resp_lam`. -/
theorem canCase_eqTmEq_appEq_resp_lam {Γ Δ G D A B P Q b θ₁ θ₂ δ a}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hb : RedTm (.ext Δ A) B (extPres D Δ A P) Q b)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (ha : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) a) :
    CanProp (.eqTmEq Γ
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁))
        (.substTm Δ (.pi A B) (.lam A B b) θ₂) a a
        (.resp Δ (.pi A B) (.lam A B b) δ) (.refl a))
      (.resp (.ext Δ A) B b (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a)))
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
        (.substTm (.ext Δ A) B b (.ext Δ A θ₁ (.map Δ A (.symm δ) a))))
      (.substTm (.ext Δ A) B b (.ext Δ A θ₂ a))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hDext := presentedByCtx_ext hDp hPp
  have hδs := redSubEquiv_symm hGp hDp hθ₁.wf hθ₂.wf hδ
  have ha1 := redTm_map hGp hDp hPp hθ₂ hθ₁ hδs ha
  have hext1 := redSub_ext hGp hDp hPp hθ₁ ha1
  have hext2 := redSub_ext hGp hDp hPp hθ₂ ha
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA
  have hrefl_a : RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂)
      (.refl a) (.map Δ A δ (.map Δ A (.symm δ) a)) a :=
    redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPp hθ₂) hGp.wfCtx hA2
      (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2) (.wfTm_map hA hδ.wf ha1.wf) ha.wf
      (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha.wf)) (.eqTm_refl ha.wf)
      (redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp hDp hPp hθ₂) ha)
      (.wfTmEq_conv (.wfTmEq_refl ha.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha.wf)) (.eqTm_refl ha.wf))
      (.eqTmEq_refl (.wfTmEq_refl ha.wf))
  have hextEq := redSubEquiv_extEq hGp hDp hPp hθ₁ hθ₂ hδ ha1 ha hrefl_a
  have hb1 := redTm_substTm hGp hDext hQp hext1 hb
  have hb2 := redTm_substTm hGp hDext hQp hext2 hb
  have hmap1 := redTm_map hGp hDext hQp hext1 hext2 hextEq hb1
  have hrhs := redTmEquiv_resp hGp hDext hQp hext1 hext2 hextEq hb
  have hlift2 := wfSub_liftSub hGp.wfCtx hA hθ₂.wf
  have hB2 := Judge.wfTy_substTy hlift2 hB
  have hlam := Judge.wfTm_lam hA hB hb.wf
  have hresp_lam : WfTmEq Γ (.resp Δ (.pi A B) (.lam A B b) δ)
      (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁))
      (.substTm Δ (.pi A B) (.lam A B b) θ₂)
      (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_pi hA hB) hlam hδ.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_pi_subst hθ₂.wf hA hB)
      (.eqTm_refl (.wfTm_map (.wfTy_pi hA hB) hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hlam)))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_pi hA hB) hlam))
  have hbeta_lam : ∀ {θ} (hθ : WfSub Γ θ Δ) {x} (hx : WfTm Γ x (.substTy Δ A θ)),
      EqTm Γ (.app (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.pi A B) (.lam A B b) θ) x)
        (.substTm (.ext Δ A) B b (.ext Δ A θ x))
        (.substTy (.ext Δ A) B (.ext Δ A θ x)) := fun {θ} hθ {x} hx ↦ by
    have hlift := wfSub_liftSub hGp.wfCtx hA hθ
    have hAθ := Judge.wfTy_substTy hθ hA; have hBθ := Judge.wfTy_substTy hlift hB
    have hty := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ hx
    have h1 := Judge.eqTm_app_cong (.eqTy_refl hAθ) (.eqTy_refl hBθ)
      (.eqTm_conv (.eqTm_lam_subst hθ hA hB hb.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_pi_subst hθ hA hB)) (.eqTm_refl hx)
    have h2 := Judge.eqTm_pi_beta hAθ hBθ (.wfTm_substTm hlift hB hb.wf) hx
    have h3 := Judge.eqTm_substTm_comp (wfSub_subSingle hGp.wfCtx hAθ hx) hlift hB hb.wf
    have h4 := Judge.eqTm_substTm_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ hx) (.eqTm_refl hb.wf)
    exact .eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hGp.wfCtx) hty)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hGp.wfCtx) hty)
        (.eqTm_trans (.eqTm_conv h3 (.eqCtx_refl hGp.wfCtx)
            (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
              (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ hx) (.eqTy_refl hB)))
          (.eqTm_conv h4 (.eqCtx_refl hGp.wfCtx)
            (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
              (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ hx) (.eqTy_refl hB)))))
  have hty2 := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf ha.wf
  have hlhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subEqSingle Γ (.substTy Δ A θ₂) a a (.refl a))
        (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁)) a))
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
        (.substTm (.ext Δ A) B b (.ext Δ A θ₁ (.map Δ A (.symm δ) a))))
      (.substTy (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂) a)) := by
    have happ_mf := Judge.wfTm_app hA2 hB2
      (.wfTm_conv (.wfTm_map (.wfTy_pi hA hB) hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hlam))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB)) ha.wf
    have h1 : EqTm Γ (.map (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (subEqSingle Γ (.substTy Δ A θ₂) a a (.refl a))
          (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁)) a))
        (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁)) a)
        (.substTy (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (subSingle Γ (.substTy Δ A θ₂) a)) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA2)) (.eqTy_refl hB2)
          (eqSubEq_subEqSingle_refl hGp.wfCtx hA2 ha.wf) (.eqTm_refl happ_mf))
        (.eqTm_map_refl (wfSub_subSingle hGp.wfCtx hA2 ha.wf) hB2 happ_mf)
    have h2 := Judge.eqTm_map_pi_app hA hB hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hlam) ha.wf
    have h3 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_refl hextEq.wf) (hbeta_lam hθ₁.wf ha1.wf)
    exact .eqTm_trans h1 (.eqTm_conv (.eqTm_trans h2 h3) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
  have hlhs_wf := Judge.wfTmEq_conv (.wfTmEq_appEq hA2 hB2 hresp_lam (.wfTmEq_refl ha.wf))
    (.eqCtx_refl hGp.wfCtx) hty2 hlhs_e1
    (.eqTm_conv (hbeta_lam hθ₂.wf ha.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
  exact canEqTmEq_of_right hG (.substTy hG (.ext hD hP) hQ hext2) hmap1 hb2 hlhs_wf hrhs
    (.eqTmEq_appEq_resp_lam hA hB hb.wf hδ.wf ha.wf)

/-- Induction case `eqTmEq_fstEq_mapEq_sigma`. -/
theorem canCase_eqTmEq_fstEq_mapEq_sigma {Γ Δ G D A B P Q θ₁ θ₂ δ p₁ p₂ α}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hp₁ : RedTm Γ (.substTy Δ (.sigma A B) θ₁) G (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) p₁)
    (hp₂ : RedTm Γ (.substTy Δ (.sigma A B) θ₁) G (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) p₂)
    (hα : RedTmEquiv Γ (.substTy Δ (.sigma A B) θ₁) G
      (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) α p₁ p₂) :
    CanProp (.eqTmEq Γ
      (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
        (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
      (.mapEq Δ A δ
        (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
        (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
        (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
      (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
      (.substTy Δ A θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPsig := presentedByTyFamily_sigma hDp hPp hQp
  have hPsig1 := substTyFam_sigma hGp hDp hPp hQp hθ₁
  have hlift1 := redSub_liftSub hGp hDp hPp hθ₁
  have hPA1 := presentedByTyFamily_substTy hGp hDp hPp hθ₁
  have hQB1 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA1)
    (presentedByCtx_ext hDp hPp) hQp hlift1
  have hA1 := Judge.wfTy_substTy hθ₁.wf hA; have hB1 := Judge.wfTy_substTy hlift1.wf hB
  have hp1_s : RedTm Γ (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) G
      (sigmaFam G Γ (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (substTyFam G Γ Δ P θ₁)
        (substTyFam (extPres G Γ (.substTy Δ A θ₁) (substTyFam G Γ Δ P θ₁))
          (.ext Γ (.substTy Δ A θ₁)) (.ext Δ A) Q (liftSub Γ Δ A θ₁))) p₁ :=
    hPsig1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₁) hGp.wfCtx
      (.wfTy_sigma hA1 hB1) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB) hp₁
      (.wfTm_conv hp₁.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB))
      (.eqTm_refl hp₁.wf)
  have hp2_s : RedTm Γ (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) G
      (sigmaFam G Γ (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (substTyFam G Γ Δ P θ₁)
        (substTyFam (extPres G Γ (.substTy Δ A θ₁) (substTyFam G Γ Δ P θ₁))
          (.ext Γ (.substTy Δ A θ₁)) (.ext Δ A) Q (liftSub Γ Δ A θ₁))) p₂ :=
    hPsig1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₁) hGp.wfCtx
      (.wfTy_sigma hA1 hB1) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB) hp₂
      (.wfTm_conv hp₂.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB))
      (.eqTm_refl hp₂.wf)
  have hα_s : RedTmEquiv Γ (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) G
      (sigmaFam G Γ (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (substTyFam G Γ Δ P θ₁)
        (substTyFam (extPres G Γ (.substTy Δ A θ₁) (substTyFam G Γ Δ P θ₁))
          (.ext Γ (.substTy Δ A θ₁)) (.ext Δ A) Q (liftSub Γ Δ A θ₁))) α p₁ p₂ :=
    hPsig1 ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₁) hGp.wfCtx
      (.wfTy_sigma hA1 hB1) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB)
      hp1_s.wf hp2_s.wf (.eqTm_refl hp₁.wf) (.eqTm_refl hp₂.wf) hα
      (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB)
        (.eqTm_refl hp₁.wf) (.eqTm_refl hp₂.wf)) (.eqTmEq_refl hα.wf)
  have hf1 := redTm_fst hGp hPA1 hQB1 hp1_s
  have hf2 := redTm_fst hGp hPA1 hQB1 hp2_s
  have hfe := redTmEquiv_fstEq hGp hPA1 hQB1 hp1_s.wf hp2_s.wf hα_s
  have hmf1 := redTm_map hGp hDp hPp hθ₁ hθ₂ hδ hf1
  have hmf2 := redTm_map hGp hDp hPp hθ₁ hθ₂ hδ hf2
  have hrhs := redTmEquiv_mapEq hGp hDp hPp hθ₁ hθ₂ hδ hf1.wf hf2.wf hfe
  have hlift2 := wfSub_liftSub hGp.wfCtx hA hθ₂.wf
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA; have hB2 := Judge.wfTy_substTy hlift2 hB
  have hmα : WfTmEq Γ (.mapEq Δ (.sigma A B) δ p₁ p₂ α)
      (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
      (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTmEq_conv (.wfTmEq_mapEq (.wfTy_sigma hA hB) hδ.wf hα.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ₂.wf hA hB)
      (.eqTm_refl (.wfTm_map (.wfTy_sigma hA hB) hδ.wf hp₁.wf))
      (.eqTm_refl (.wfTm_map (.wfTy_sigma hA hB) hδ.wf hp₂.wf))
  have hlhs_wf := Judge.wfTmEq_conv (.wfTmEq_fstEq hA2 hB2 hmα) (.eqCtx_refl hGp.wfCtx)
    (.eqTy_refl hA2) (.eqTm_map_sigma_fst hA hB hδ.wf hp₁.wf)
    (.eqTm_map_sigma_fst hA hB hδ.wf hp₂.wf)
  exact canEqTmEq_of_right hG (.substTy hG hD hP hθ₂) hmf1 hmf2 hlhs_wf hrhs
    (.eqTmEq_fstEq_mapEq_sigma hA hB hδ.wf hα.wf)

/-- Induction case `eqTmEq_sndEq_mapEq_sigma`. -/
theorem canCase_eqTmEq_sndEq_mapEq_sigma {Γ Δ G D A B P Q θ₁ θ₂ δ p₁ p₂ α}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hp₁ : RedTm Γ (.substTy Δ (.sigma A B) θ₁) G (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) p₁)
    (hp₂ : RedTm Γ (.substTy Δ (.sigma A B) θ₁) G (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) p₂)
    (hα : RedTmEquiv Γ (.substTy Δ (.sigma A B) θ₁) G
      (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) α p₁ p₂) :
    CanProp (.eqTmEq Γ
      (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
        (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
      (.mapEq (.ext Δ A) B
        (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
          δ (.refl (.map Δ A δ
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))))
        (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (subEqSingle Γ (.substTy Δ A θ₁)
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
            (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
          (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
        (.sndEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
      (.map (.ext Δ A) B
        (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
          δ (.mapEq Δ A δ
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
            (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₂))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPsig := presentedByTyFamily_sigma hDp hPp hQp
  have hPsig1 := substTyFam_sigma hGp hDp hPp hQp hθ₁
  have hPsig2 := substTyFam_sigma hGp hDp hPp hQp hθ₂
  have hlift1 := redSub_liftSub hGp hDp hPp hθ₁
  have hlift2 := redSub_liftSub hGp hDp hPp hθ₂
  have hPA1 := presentedByTyFamily_substTy hGp hDp hPp hθ₁
  have hPA2 := presentedByTyFamily_substTy hGp hDp hPp hθ₂
  have hQB1 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA1)
    (presentedByCtx_ext hDp hPp) hQp hlift1
  have hQB2 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA2)
    (presentedByCtx_ext hDp hPp) hQp hlift2
  have hA1 := Judge.wfTy_substTy hθ₁.wf hA; have hB1 := Judge.wfTy_substTy hlift1.wf hB
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA; have hB2 := Judge.wfTy_substTy hlift2.wf hB
  have hp1_s : RedTm Γ (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) G
      (sigmaFam G Γ (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (substTyFam G Γ Δ P θ₁)
        (substTyFam (extPres G Γ (.substTy Δ A θ₁) (substTyFam G Γ Δ P θ₁))
          (.ext Γ (.substTy Δ A θ₁)) (.ext Δ A) Q (liftSub Γ Δ A θ₁))) p₁ :=
    hPsig1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₁) hGp.wfCtx
      (.wfTy_sigma hA1 hB1) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB) hp₁
      (.wfTm_conv hp₁.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB))
      (.eqTm_refl hp₁.wf)
  have hp2_s : RedTm Γ (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) G
      (sigmaFam G Γ (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (substTyFam G Γ Δ P θ₁)
        (substTyFam (extPres G Γ (.substTy Δ A θ₁) (substTyFam G Γ Δ P θ₁))
          (.ext Γ (.substTy Δ A θ₁)) (.ext Δ A) Q (liftSub Γ Δ A θ₁))) p₂ :=
    hPsig1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₁) hGp.wfCtx
      (.wfTy_sigma hA1 hB1) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB) hp₂
      (.wfTm_conv hp₂.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB))
      (.eqTm_refl hp₂.wf)
  have hα_s : RedTmEquiv Γ (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) G
      (sigmaFam G Γ (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (substTyFam G Γ Δ P θ₁)
        (substTyFam (extPres G Γ (.substTy Δ A θ₁) (substTyFam G Γ Δ P θ₁))
          (.ext Γ (.substTy Δ A θ₁)) (.ext Δ A) Q (liftSub Γ Δ A θ₁))) α p₁ p₂ :=
    hPsig1 ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₁) hGp.wfCtx
      (.wfTy_sigma hA1 hB1) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB)
      hp1_s.wf hp2_s.wf (.eqTm_refl hp₁.wf) (.eqTm_refl hp₂.wf) hα
      (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB)
        (.eqTm_refl hp₁.wf) (.eqTm_refl hp₂.wf)) (.eqTmEq_refl hα.wf)
  have hmp1_raw := redTm_map hGp hDp hPsig hθ₁ hθ₂ hδ hp₁
  have hmp2_raw := redTm_map hGp hDp hPsig hθ₁ hθ₂ hδ hp₂
  have hmα_raw := redTmEquiv_mapEq hGp hDp hPsig hθ₁ hθ₂ hδ hp₁.wf hp₂.wf hα
  have hmp1 : RedTm Γ (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (sigmaFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.sigma A B) δ p₁) :=
    hPsig2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₂) hGp.wfCtx
      (.wfTy_sigma hA2 hB2) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB) hmp1_raw
      (.wfTm_conv hmp1_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB))
      (.eqTm_refl hmp1_raw.wf)
  have hmp2 : RedTm Γ (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (sigmaFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.sigma A B) δ p₂) :=
    hPsig2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₂) hGp.wfCtx
      (.wfTy_sigma hA2 hB2) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB) hmp2_raw
      (.wfTm_conv hmp2_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB))
      (.eqTm_refl hmp2_raw.wf)
  have hmα : RedTmEquiv Γ (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (sigmaFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.mapEq Δ (.sigma A B) δ p₁ p₂ α) (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂) :=
    hPsig2 ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₂) hGp.wfCtx
      (.wfTy_sigma hA2 hB2) (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB) hmp1.wf hmp2.wf
      (.eqTm_refl hmp1_raw.wf) (.eqTm_refl hmp2_raw.wf) hmα_raw
      (.wfTmEq_conv hmα_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB)
        (.eqTm_refl hmp1_raw.wf) (.eqTm_refl hmp2_raw.wf)) (.eqTmEq_refl hmα_raw.wf)
  set fst1_1 : RawTm := .fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁
  set fst1_2 : RawTm := .fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂
  set mf1 : RawTm := .map Δ A δ fst1_1
  set mf2 : RawTm := .map Δ A δ fst1_2
  have hf1 := redTm_fst hGp hPA1 hQB1 hp1_s
  have hf2 := redTm_fst hGp hPA1 hQB1 hp2_s
  have hfe := redTmEquiv_fstEq hGp hPA1 hQB1 hp1_s.wf hp2_s.wf hα_s
  have hmf1 := redTm_map hGp hDp hPp hθ₁ hθ₂ hδ hf1
  have hmf2 := redTm_map hGp hDp hPp hθ₁ hθ₂ hδ hf2
  have hmfe := redTmEquiv_mapEq hGp hDp hPp hθ₁ hθ₂ hδ hf1.wf hf2.wf hfe
  have hfst2_1 := redTm_fst hGp hPA2 hQB2 hmp1
  have hfst2_2 := redTm_fst hGp hPA2 hQB2 hmp2
  have hsnd2_1 := redTm_snd hGp hPA2 hQB2 hmp1
  have hsnd2_2 := redTm_snd hGp hPA2 hQB2 hmp2
  have hlhs_raw := redTmEquiv_sndEq hGp hPA2 hQB2 hmp1 hmp2 hmα
  have hext_mf2 := redSub_ext hGp hDp hPp hθ₂ hmf2
  have hPeq : substTyFam G Γ (.ext Γ (.substTy Δ A θ₂))
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₂))) =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ mf2) :=
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPA2)
        (redSub_subSingle hGp hPA2 hfst2_2) hlift2.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_trans (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ₂.wf hfst2_2.wf)
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
            (.eqTm_map_sigma_fst hA hB hδ.wf hp₂.wf))))
  have hty2 : EqTy Γ
      (.substTy (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₂))))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) :=
    .eqTy_trans (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf hfst2_2.wf)
      (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
          (.eqTm_map_sigma_fst hA hB hδ.wf hp₂.wf)) (.eqTy_refl hB))
  have hsnd1_1 := Judge.wfTm_snd hA1 hB1 hp1_s.wf
  have hsnd1_1c : WfTm Γ (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
      (.substTy (.ext Δ A) B (.ext Δ A θ₁ fst1_1)) :=
    .wfTm_conv hsnd1_1 (.eqCtx_refl hGp.wfCtx)
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hf1.wf)
  have hext_f11 := Judge.wfSubEq_extEq hA hδ.wf hf1.wf hmf1.wf (.wfTmEq_refl hmf1.wf)
  have hext_f22 := Judge.wfSubEq_extEq hA hδ.wf hf2.wf hmf2.wf (.wfTmEq_refl hmf2.wf)
  have hext_f12 := Judge.wfSubEq_extEq hA hδ.wf hf1.wf hmf2.wf hmfe.wf
  have hlhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subEqSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₁))
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₂))
          (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
            (.mapEq Δ (.sigma A B) δ p₁ p₂ α)))
        (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ p₁)))
      (.map (.ext Δ A) B
        (.extEq Δ A fst1_1 mf2 δ (.mapEq Δ A δ fst1_1 fst1_2
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) := by
    have h1 := eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf
      hfst2_1.wf hfst2_2.wf (.wfTmEq_fstEq hA2 hB2 hmα.wf) hsnd2_1.wf
    have hfe_m := Judge.eqTmEq_fstEq_mapEq_sigma hA hB hδ.wf hα.wf
    have hext_fe : EqSubEq Γ
        (.extEq Δ A (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₁))
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₂)) (.refl θ₂)
          (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
            (.mapEq Δ (.sigma A B) δ p₁ p₂ α)))
        (.extEq Δ A mf1 mf2 (.refl θ₂)
          (.mapEq Δ A δ fst1_1 fst1_2
            (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.ext Δ A θ₂ (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₁)))
        (.ext Δ A θ₂ (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₂))) (.ext Δ A) :=
      .eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA)
        (.eqTm_map_sigma_fst hA hB hδ.wf hp₁.wf) (.eqTm_map_sigma_fst hA hB hδ.wf hp₂.wf)
        (.eqSubEq_refl (.wfSubEq_refl hθ₂.wf))
        (.eqTmEq_conv hfe_m (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_trans (.eqTm_map_refl hθ₂.wf hA hfst2_1.wf)
            (.eqTm_map_sigma_fst hA hB hδ.wf hp₁.wf)))
          (.eqTm_symm (.eqTm_map_sigma_fst hA hB hδ.wf hp₂.wf)))
    have h2 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      hext_fe (.eqTm_conv (.eqTm_map_sigma_snd hA hB hδ.wf hp₁.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
            (.eqTm_symm (.eqTm_map_sigma_fst hA hB hδ.wf hp₁.wf))) (.eqTy_refl hB)))
    have hmfe_r : WfTmEq Γ (.mapEq Δ A δ fst1_1 fst1_2
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
        (.map Δ A (.refl θ₂) mf1) mf2 (.substTy Δ A θ₂) :=
      .wfTmEq_conv hmfe.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_refl hθ₂.wf hA hmf1.wf)) (.eqTm_refl hmf2.wf)
    have h3 := Judge.eqTm_symm (.eqTm_map_trans hB hext_f11
      (.wfSubEq_extEq hA (.wfSubEq_refl hθ₂.wf) hmf1.wf hmf2.wf hmfe_r) hsnd1_1c)
    have hsub_tr := eqSubEq_extEq_trans_refl_right hGp.wfCtx hDp.wfCtx hA hθ₂.wf hδ.wf
      hf1.wf hmf1.wf hmf2.wf (.eqTm_refl hmf1.wf) hmfe.wf
    have hty_f2 : EqTy Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p₂))))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) :=
      .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
          (.eqTm_map_sigma_fst hA hB hδ.wf hp₂.wf)) (.eqTy_refl hB)
    exact .eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hGp.wfCtx) hty_f2)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hGp.wfCtx) hty_f2)
        (.eqTm_trans h3 (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
          hsub_tr (.eqTm_refl hsnd1_1c))))
  have hrhs_e1 : EqTm Γ
      (.map (.ext Δ A) B (.extEq Δ A fst1_2 mf2 δ (.refl mf2))
        (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (subEqSingle Γ (.substTy Δ A θ₁) fst1_1 fst1_2
            (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
          (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)))
      (.map (.ext Δ A) B
        (.extEq Δ A fst1_1 mf2 δ (.mapEq Δ A δ fst1_1 fst1_2
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) := by
    have h1 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_refl hext_f22)
      (eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hf1.wf hf2.wf hfe.wf hsnd1_1)
    have hfe_r : WfTmEq Γ (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        p₁ p₂ α) (.map Δ A (.refl θ₁) fst1_1) fst1_2 (.substTy Δ A θ₁) :=
      .wfTmEq_conv hfe.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA1)
        (.eqTm_symm (.eqTm_map_refl hθ₁.wf hA hf1.wf)) (.eqTm_refl hf2.wf)
    have h2 := Judge.eqTm_symm (.eqTm_map_trans hB
      (.wfSubEq_extEq hA (.wfSubEq_refl hθ₁.wf) hf1.wf hf2.wf hfe_r) hext_f22 hsnd1_1c)
    have hsub_tr := eqSubEq_extEq_trans_refl_left hGp.wfCtx hDp.wfCtx hA hθ₁.wf hθ₂.wf hδ.wf
      hf1.wf hf2.wf hmf2.wf hfe.wf (.eqTm_refl hmf2.wf)
    exact .eqTm_trans h1 (.eqTm_trans h2
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB) hsub_tr
        (.eqTm_refl hsnd1_1c)))
  have hPBa2 := presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPA2) hQB2
    (redSub_subSingle hGp hPA2 hfst2_2)
  have he1_red : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ mf2))
      (.map (.ext Δ A) B
        (.extEq Δ A fst1_1 mf2 δ (.mapEq Δ A δ fst1_1 fst1_2
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)) :=
    hPeq ▸ redTm_of_eq hGp hPBa2 hGp.wfCtx (.wfTy_substTy hext_mf2.wf hB)
      (.eqCtx_refl hGp.wfCtx) hty2
      (redTm_map hGp (presentedByCtx_ext hGp hPA2) hQB2
        (redSub_subSingle hGp hPA2 hfst2_1) (redSub_subSingle hGp hPA2 hfst2_2)
        (redSubEquiv_subEqSingle hGp hPA2 hfst2_1 hfst2_2
          (redTmEquiv_fstEq hGp hPA2 hQB2 hmp1.wf hmp2.wf hmα)) hsnd2_1)
      (.wfTm_map hB hext_f12 hsnd1_1c)
      (.eqTm_conv hlhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
  have he2_red : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ mf2))
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₂)) :=
    hPeq ▸ redTm_of_eq hGp hPBa2 hGp.wfCtx (.wfTy_substTy hext_mf2.wf hB)
      (.eqCtx_refl hGp.wfCtx) hty2 hsnd2_2
      (.wfTm_conv hsnd2_2.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl hsnd2_2.wf)
  have hlhs : RedTmEquiv Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf2)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ mf2))
      (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
        (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
      (.map (.ext Δ A) B
        (.extEq Δ A fst1_1 mf2 δ (.mapEq Δ A δ fst1_1 fst1_2
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₂)) :=
    hPeq ▸ redTmEquiv_of_eq hGp hPBa2 hGp.wfCtx (.wfTy_substTy hext_mf2.wf hB)
      (.eqCtx_refl hGp.wfCtx) hty2 he1_red.wf he2_red.wf
      (.eqTm_conv hlhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)) (.eqTm_refl hsnd2_2.wf)
      hlhs_raw (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty2
        (.eqTm_conv hlhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)) (.eqTm_refl hsnd2_2.wf))
      (.eqTmEq_refl hlhs_raw.wf)
  have hse1 : WfTmEq Γ (.sndEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        p₁ p₂ α)
      (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (subEqSingle Γ (.substTy Δ A θ₁) fst1_1 fst1_2
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₁ fst1_2)) :=
    .wfTmEq_conv (.wfTmEq_sndEq hA1 hB1 hα_s.wf) (.eqCtx_refl hGp.wfCtx)
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hf2.wf)
      (.eqTm_refl (.wfTm_map hB1 (wfSubEq_subEqSingle hGp.wfCtx hA1 hf1.wf hf2.wf hfe.wf) hsnd1_1))
      (.eqTm_refl (.wfTm_snd hA1 hB1 hp2_s.wf))
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_mapEq hB hext_f22 hse1)
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hext_mf2.wf hB)) hrhs_e1
    (.eqTm_symm (.eqTm_map_sigma_snd hA hB hδ.wf hp₂.wf))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hD hP) hQ hext_mf2) he1_red he2_red hlhs hrhs_wf
    (.eqTmEq_sndEq_mapEq_sigma hA hB hδ.wf hα.wf)

end

end Papers.arxiv_2308_09621
