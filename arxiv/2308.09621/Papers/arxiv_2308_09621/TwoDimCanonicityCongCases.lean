module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 Dmitry Filippov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqMapCases
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps

/-!
# Canonicity Induction Cases for Congruence and Structural `eqTmEq` Rules

Proves the congruence and structural `eqSubEq`/`eqTmEq` cases of Theorem 27 (`arXiv:2308.09621`,
`main.tex:1137-1155`) requiring endpoint or type conversions before calling `canEq*_of_left` or
`canEq*_of_right`.

## Main results

* `Papers.arxiv_2308_09621.canCase_eqSubEq_extEq_cong`.
* `Papers.arxiv_2308_09621.canCase_eqTmEq_substTmEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_resp_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_mapEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_qEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_funext_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_appEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_pairEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_fstEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_sndEq_cong`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_homElim_cong`.
* `Papers.arxiv_2308_09621.canCase_eqTmEq_substTmEq_comp`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_mapEq_trans_sub`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_mapEq_substTy`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_resp_trans`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_resp_subst`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_resp_q`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_resp_homIntro`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_appEq_trans`,
  `Papers.arxiv_2308_09621.canCase_eqTmEq_sndEq_trans`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### `eqSubEq_extEq_cong` and `eqTmEq` Congruence Cases -/

/-- Induction case `eqSubEq_extEq_cong`. -/
theorem canCase_eqSubEq_extEq_cong {Γ Δ₁ Δ₂ G D A₁ A₂ P θ₁ θ₂ M₁ M₁' M₂ M₂' δ₁ δ₂ α₁ α₂}
    (hG : PRelCtx Γ G) (hD₁ : PRelCtx Δ₁ D) (hP₁ : PRelTy Δ₁ D A₁ P) (hA₂w : WfTy Δ₁ A₂)
    (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hθ₁ : RedSub Γ Δ₁ G D θ₁) (hθ₂ : RedSub Γ Δ₁ G D θ₂)
    (hδ₁ : RedSubEquiv Γ Δ₁ G D δ₁ θ₁ θ₂) (hδ₂ : WfSubEq Γ δ₂ θ₁ θ₂ Δ₁)
    (hδ : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁)
    (hM₁ : RedTm Γ (.substTy Δ₁ A₁ θ₁) G (substTyFam G Γ Δ₁ P θ₁) M₁)
    (hM₁' : WfTm Γ M₁' (.substTy Δ₁ A₁ θ₁)) (hM₁_eq : EqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁))
    (hM₂ : RedTm Γ (.substTy Δ₁ A₁ θ₂) G (substTyFam G Γ Δ₁ P θ₂) M₂)
    (hM₂' : WfTm Γ M₂' (.substTy Δ₁ A₁ θ₂)) (hM₂_eq : EqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₂))
    (hα₁ : RedTmEquiv Γ (.substTy Δ₁ A₁ θ₂) G (substTyFam G Γ Δ₁ P θ₂)
      α₁ (.map Δ₁ A₁ δ₁ M₁) M₂)
    (hα₂ : WfTmEq Γ α₂ (.map Δ₁ A₁ δ₁ M₁) M₂ (.substTy Δ₁ A₁ θ₂))
    (hα : EqTmEq Γ α₁ α₂ (.map Δ₁ A₁ δ₁ M₁) M₂ (.substTy Δ₁ A₁ θ₂)) :
    CanProp (.eqSubEq Γ (.extEq Δ₁ A₁ M₁ M₂ δ₁ α₁) (.extEq Δ₂ A₂ M₁' M₂' δ₂ α₂)
      (.ext Δ₁ A₁ θ₁ M₁) (.ext Δ₁ A₁ θ₂ M₂) (.ext Δ₁ A₁)) := by
  have hGp := pRelCtx_presented hG; have hDp₁ := pRelCtx_presented hD₁
  have hPp₁ := pRelTy_presented hP₁
  have hA₂ : WfTy Δ₂ A₂ := .wfTy_conv hA₂w hΔ
  have hδ₂' : WfSubEq Γ δ₂ θ₁ θ₂ Δ₂ :=
    .wfSubEq_conv hδ₂ (.eqCtx_refl hGp.wfCtx) hΔ (.eqSub_refl hθ₁.wf) (.eqSub_refl hθ₂.wf)
  have hty1 : EqTy Γ (.substTy Δ₁ A₁ θ₁) (.substTy Δ₂ A₂ θ₁) :=
    .eqTy_substTy_cong hΔ (.eqSub_refl hθ₁.wf) hA
  have hty2 : EqTy Γ (.substTy Δ₁ A₁ θ₂) (.substTy Δ₂ A₂ θ₂) :=
    .eqTy_substTy_cong hΔ (.eqSub_refl hθ₂.wf) hA
  have hM₁'' : WfTm Γ M₁' (.substTy Δ₂ A₂ θ₁) := .wfTm_conv hM₁' (.eqCtx_refl hGp.wfCtx) hty1
  have hM₂'' : WfTm Γ M₂' (.substTy Δ₂ A₂ θ₂) := .wfTm_conv hM₂' (.eqCtx_refl hGp.wfCtx) hty2
  have hα₂' : WfTmEq Γ α₂ (.map Δ₂ A₂ δ₂ M₁') M₂' (.substTy Δ₂ A₂ θ₂) :=
    .wfTmEq_conv hα₂ (.eqCtx_refl hGp.wfCtx) hty2 (.eqTm_map_cong hΔ hA hδ hM₁_eq) hM₂_eq
  have hrhs_raw := Judge.wfSubEq_extEq hA₂ hδ₂' hM₁'' hM₂'' hα₂'
  have he1 : EqSub Γ (.ext Δ₂ A₂ θ₁ M₁') (.ext Δ₁ A₁ θ₁ M₁) (.ext Δ₂ A₂) :=
    .eqSub_conv (.eqSub_symm (.eqSub_ext_cong hΔ hA (.eqSub_refl hθ₁.wf) hM₁_eq))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_ext hΔ hA)
  have he2 : EqSub Γ (.ext Δ₂ A₂ θ₂ M₂') (.ext Δ₁ A₁ θ₂ M₂) (.ext Δ₂ A₂) :=
    .eqSub_conv (.eqSub_symm (.eqSub_ext_cong hΔ hA (.eqSub_refl hθ₂.wf) hM₂_eq))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_ext hΔ hA)
  have hrhs_wf := Judge.wfSubEq_conv hrhs_raw (.eqCtx_refl hGp.wfCtx)
    (.eqCtx_symm (.eqCtx_ext hΔ hA)) he1 he2
  exact canEqSubEq_of_left hG (.ext hD₁ hP₁) (redSub_ext hGp hDp₁ hPp₁ hθ₁ hM₁)
    (redSub_ext hGp hDp₁ hPp₁ hθ₂ hM₂) (redSubEquiv_extEq hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁ hM₁ hM₂ hα₁)
    hrhs_wf (.eqSubEq_extEq_cong hΔ hA hM₁_eq hM₂_eq hδ hα)

/-- Induction case `eqTmEq_substTmEq_cong`. -/
theorem canCase_eqTmEq_substTmEq_cong {Γ Δ₁ Δ₂ G D A₁ A₂ P M₁ M₁' M₂ M₂' α₁ α₂ θ₁ θ₂}
    (hG : PRelCtx Γ G) (hD₁ : PRelCtx Δ₁ D) (hP₁ : PRelTy Δ₁ D A₁ P) (hA₂w : WfTy Δ₁ A₂)
    (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hM₁ : RedTm Δ₁ A₁ D P M₁) (hM₁_eq : EqTm Δ₁ M₁ M₁' A₁)
    (hM₂ : RedTm Δ₁ A₁ D P M₂) (hM₂_eq : EqTm Δ₁ M₂ M₂' A₁)
    (hθ₁ : RedSub Γ Δ₁ G D θ₁) (hθ₂ : WfSub Γ θ₂ Δ₁) (hθ : EqSub Γ θ₁ θ₂ Δ₁)
    (hα₁ : RedTmEquiv Δ₁ A₁ D P α₁ M₁ M₂) (hα₂ : WfTmEq Δ₁ α₂ M₁ M₂ A₁)
    (hα : EqTmEq Δ₁ α₁ α₂ M₁ M₂ A₁) :
    CanProp (.eqTmEq Γ (.substTmEq Δ₁ A₁ M₁ M₂ α₁ θ₁) (.substTmEq Δ₂ A₂ M₁' M₂' α₂ θ₂)
      (.substTm Δ₁ A₁ M₁ θ₁) (.substTm Δ₁ A₁ M₂ θ₁) (.substTy Δ₁ A₁ θ₁)) := by
  have hGp := pRelCtx_presented hG; have hDp₁ := pRelCtx_presented hD₁
  have hPp₁ := pRelTy_presented hP₁
  have hθ₂' : WfSub Γ θ₂ Δ₂ := .wfSub_conv hθ₂ (.eqCtx_refl hGp.wfCtx) hΔ
  have hA₂ : WfTy Δ₂ A₂ := .wfTy_conv hA₂w hΔ
  have hα₂' : WfTmEq Δ₂ α₂ M₁' M₂' A₂ := .wfTmEq_conv hα₂ hΔ hA hM₁_eq hM₂_eq
  have hty : EqTy Γ (.substTy Δ₂ A₂ θ₂) (.substTy Δ₁ A₁ θ₁) :=
    .eqTy_symm (.eqTy_substTy_cong hΔ hθ hA)
  have he1 : EqTm Γ (.substTm Δ₂ A₂ M₁' θ₂) (.substTm Δ₁ A₁ M₁ θ₁) (.substTy Δ₂ A₂ θ₂) :=
    .eqTm_conv (.eqTm_symm (.eqTm_substTm_cong hΔ hA hθ hM₁_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty)
  have he2 : EqTm Γ (.substTm Δ₂ A₂ M₂' θ₂) (.substTm Δ₁ A₁ M₂ θ₁) (.substTy Δ₂ A₂ θ₂) :=
    .eqTm_conv (.eqTm_symm (.eqTm_substTm_cong hΔ hA hθ hM₂_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_substTmEq hθ₂' hA₂ hα₂') (.eqCtx_refl hGp.wfCtx)
    hty he1 he2
  exact canEqTmEq_of_left hG (.substTy hG hD₁ hP₁ hθ₁)
    (redTm_substTm hGp hDp₁ hPp₁ hθ₁ hM₁) (redTm_substTm hGp hDp₁ hPp₁ hθ₁ hM₂)
    (redTmEquiv_substTmEq hGp hDp₁ hPp₁ hθ₁ hM₁.wf hM₂.wf hα₁) hrhs_wf
    (.eqTmEq_substTmEq_cong hΔ hA hM₁_eq hM₂_eq hθ hα)

/-- Induction case `eqTmEq_resp_cong`. -/
theorem canCase_eqTmEq_resp_cong {Γ Δ₁ Δ₂ G D A₁ A₂ P M₁ M₂ θ₁ θ₂ δ₁ δ₂}
    (hG : PRelCtx Γ G) (hD₁ : PRelCtx Δ₁ D) (hP₁ : PRelTy Δ₁ D A₁ P) (hA₂w : WfTy Δ₁ A₂)
    (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hM₁ : RedTm Δ₁ A₁ D P M₁) (hM₂ : WfTm Δ₁ M₂ A₁) (hM : EqTm Δ₁ M₁ M₂ A₁)
    (hθ₁ : RedSub Γ Δ₁ G D θ₁) (hθ₂ : RedSub Γ Δ₁ G D θ₂)
    (hδ₁ : RedSubEquiv Γ Δ₁ G D δ₁ θ₁ θ₂) (hδ₂ : WfSubEq Γ δ₂ θ₁ θ₂ Δ₁)
    (hδ : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁) :
    CanProp (.eqTmEq Γ (.resp Δ₁ A₁ M₁ δ₁) (.resp Δ₂ A₂ M₂ δ₂)
      (.map Δ₁ A₁ δ₁ (.substTm Δ₁ A₁ M₁ θ₁)) (.substTm Δ₁ A₁ M₁ θ₂) (.substTy Δ₁ A₁ θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp₁ := pRelCtx_presented hD₁
  have hPp₁ := pRelTy_presented hP₁
  have hA₂ : WfTy Δ₂ A₂ := .wfTy_conv hA₂w hΔ
  have hM₂' : WfTm Δ₂ M₂ A₂ := .wfTm_conv hM₂ hΔ hA
  have hδ₂' : WfSubEq Γ δ₂ θ₁ θ₂ Δ₂ :=
    .wfSubEq_conv hδ₂ (.eqCtx_refl hGp.wfCtx) hΔ (.eqSub_refl hθ₁.wf) (.eqSub_refl hθ₂.wf)
  have hty2 : EqTy Γ (.substTy Δ₂ A₂ θ₂) (.substTy Δ₁ A₁ θ₂) :=
    .eqTy_symm (.eqTy_substTy_cong hΔ (.eqSub_refl hθ₂.wf) hA)
  have he1 : EqTm Γ (.map Δ₂ A₂ δ₂ (.substTm Δ₂ A₂ M₂ θ₁))
      (.map Δ₁ A₁ δ₁ (.substTm Δ₁ A₁ M₁ θ₁)) (.substTy Δ₂ A₂ θ₂) :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_cong hΔ hA hδ (.eqTm_substTm_cong hΔ hA (.eqSub_refl hθ₁.wf)
      hM))) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)
  have he2 : EqTm Γ (.substTm Δ₂ A₂ M₂ θ₂) (.substTm Δ₁ A₁ M₁ θ₂) (.substTy Δ₂ A₂ θ₂) :=
    .eqTm_conv (.eqTm_symm (.eqTm_substTm_cong hΔ hA (.eqSub_refl hθ₂.wf) hM))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_resp hA₂ hM₂' hδ₂') (.eqCtx_refl hGp.wfCtx)
    hty2 he1 he2
  exact canEqTmEq_of_left hG (.substTy hG hD₁ hP₁ hθ₂)
    (redTm_map hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁ (redTm_substTm hGp hDp₁ hPp₁ hθ₁ hM₁))
    (redTm_substTm hGp hDp₁ hPp₁ hθ₂ hM₁)
    (redTmEquiv_resp hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁ hM₁) hrhs_wf
    (.eqTmEq_resp_cong hΔ hA hM hδ)

/-- Induction case `eqTmEq_mapEq_cong`. -/
theorem canCase_eqTmEq_mapEq_cong {Γ Δ₁ Δ₂ G D A₁ A₂ P θ₁ θ₂ δ₁ δ₂ M₁ M₁' M₂ M₂' α₁ α₂}
    (hG : PRelCtx Γ G) (hD₁ : PRelCtx Δ₁ D) (hP₁ : PRelTy Δ₁ D A₁ P) (hA₂w : WfTy Δ₁ A₂)
    (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hθ₁ : RedSub Γ Δ₁ G D θ₁) (hθ₂ : RedSub Γ Δ₁ G D θ₂)
    (hδ₁ : RedSubEquiv Γ Δ₁ G D δ₁ θ₁ θ₂) (hδ₂ : WfSubEq Γ δ₂ θ₁ θ₂ Δ₁)
    (hδ : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁)
    (hM₁ : RedTm Γ (.substTy Δ₁ A₁ θ₁) G (substTyFam G Γ Δ₁ P θ₁) M₁)
    (hM₁_eq : EqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁))
    (hM₂ : RedTm Γ (.substTy Δ₁ A₁ θ₁) G (substTyFam G Γ Δ₁ P θ₁) M₂)
    (hM₂_eq : EqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₁))
    (hα₁ : RedTmEquiv Γ (.substTy Δ₁ A₁ θ₁) G (substTyFam G Γ Δ₁ P θ₁) α₁ M₁ M₂)
    (hα₂ : WfTmEq Γ α₂ M₁ M₂ (.substTy Δ₁ A₁ θ₁))
    (hα : EqTmEq Γ α₁ α₂ M₁ M₂ (.substTy Δ₁ A₁ θ₁)) :
    CanProp (.eqTmEq Γ (.mapEq Δ₁ A₁ δ₁ M₁ M₂ α₁) (.mapEq Δ₂ A₂ δ₂ M₁' M₂' α₂)
      (.map Δ₁ A₁ δ₁ M₁) (.map Δ₁ A₁ δ₁ M₂) (.substTy Δ₁ A₁ θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp₁ := pRelCtx_presented hD₁
  have hPp₁ := pRelTy_presented hP₁
  have hA₂ : WfTy Δ₂ A₂ := .wfTy_conv hA₂w hΔ
  have hδ₂' : WfSubEq Γ δ₂ θ₁ θ₂ Δ₂ :=
    .wfSubEq_conv hδ₂ (.eqCtx_refl hGp.wfCtx) hΔ (.eqSub_refl hθ₁.wf) (.eqSub_refl hθ₂.wf)
  have hty1 : EqTy Γ (.substTy Δ₁ A₁ θ₁) (.substTy Δ₂ A₂ θ₁) :=
    .eqTy_substTy_cong hΔ (.eqSub_refl hθ₁.wf) hA
  have hty2 : EqTy Γ (.substTy Δ₂ A₂ θ₂) (.substTy Δ₁ A₁ θ₂) :=
    .eqTy_symm (.eqTy_substTy_cong hΔ (.eqSub_refl hθ₂.wf) hA)
  have hα₂' : WfTmEq Γ α₂ M₁' M₂' (.substTy Δ₂ A₂ θ₁) :=
    .wfTmEq_conv hα₂ (.eqCtx_refl hGp.wfCtx) hty1 hM₁_eq hM₂_eq
  have he1 : EqTm Γ (.map Δ₂ A₂ δ₂ M₁') (.map Δ₁ A₁ δ₁ M₁) (.substTy Δ₂ A₂ θ₂) :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_cong hΔ hA hδ hM₁_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty2)
  have he2 : EqTm Γ (.map Δ₂ A₂ δ₂ M₂') (.map Δ₁ A₁ δ₁ M₂) (.substTy Δ₂ A₂ θ₂) :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_cong hΔ hA hδ hM₂_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty2)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_mapEq hA₂ hδ₂' hα₂') (.eqCtx_refl hGp.wfCtx)
    hty2 he1 he2
  exact canEqTmEq_of_left hG (.substTy hG hD₁ hP₁ hθ₂)
    (redTm_map hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁ hM₁) (redTm_map hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁ hM₂)
    (redTmEquiv_mapEq hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁ hM₁.wf hM₂.wf hα₁) hrhs_wf
    (.eqTmEq_mapEq_cong hΔ hA hδ hM₁_eq hM₂_eq hα)

/-- Induction case `eqTmEq_qEq_cong`. -/
theorem canCase_eqTmEq_qEq_cong {Γ Δ₁ Δ₂ G D A₁ A₂ P θ₁ θ₂ δ₁ δ₂}
    (hG : PRelCtx Γ G) (hD₁ : PRelCtx Δ₁ D) (hP₁ : PRelTy Δ₁ D A₁ P) (hA₂w : WfTy Δ₁ A₂)
    (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hθ₁ : RedSub Γ (.ext Δ₁ A₁) G (extPres D Δ₁ A₁ P) θ₁)
    (hθ₂ : RedSub Γ (.ext Δ₁ A₁) G (extPres D Δ₁ A₁ P) θ₂)
    (hδ₁ : RedSubEquiv Γ (.ext Δ₁ A₁) G (extPres D Δ₁ A₁ P) δ₁ θ₁ θ₂)
    (hδ₂ : WfSubEq Γ δ₂ θ₁ θ₂ (.ext Δ₁ A₁))
    (hδ : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ (.ext Δ₁ A₁)) :
    CanProp (.eqTmEq Γ (.qEq Δ₁ A₁ δ₁) (.qEq Δ₂ A₂ δ₂)
      (.map Δ₁ A₁ (wkEqSub Δ₁ A₁ δ₁)
        (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₁))
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₂)
      (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁)))) := by
  have hGp := pRelCtx_presented hG; have hDp₁ := pRelCtx_presented hD₁
  have hPp₁ := pRelTy_presented hP₁; have hA₁ := hPp₁.wfTy
  have hA₂ : WfTy Δ₂ A₂ := .wfTy_conv hA₂w hΔ
  have hExt : EqCtx (.ext Δ₁ A₁) (.ext Δ₂ A₂) := .eqCtx_ext hΔ hA
  have hδ₂' : WfSubEq Γ δ₂ θ₁ θ₂ (.ext Δ₂ A₂) :=
    .wfSubEq_conv hδ₂ (.eqCtx_refl hGp.wfCtx) hExt (.eqSub_refl hθ₁.wf) (.eqSub_refl hθ₂.wf)
  have hwk_eq : EqSub (.ext Δ₁ A₁) (.wk Δ₁ A₁) (.wk Δ₂ A₂) Δ₁ := .eqSub_wk_cong hΔ hA
  have hc2_eq : EqSub Γ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁))
      (.comp (.ext Δ₂ A₂) θ₂ (.wk Δ₂ A₂)) Δ₁ :=
    .eqSub_comp_cong hExt (.eqSub_refl hθ₂.wf) hwk_eq
  have hty2 : EqTy Γ (.substTy Δ₂ A₂ (.comp (.ext Δ₂ A₂) θ₂ (.wk Δ₂ A₂)))
      (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁))) :=
    .eqTy_symm (.eqTy_substTy_cong hΔ hc2_eq hA)
  have hwkEq : EqSubEq Γ (wkEqSub Δ₁ A₁ δ₁) (wkEqSub Δ₂ A₂ δ₂)
      (.comp (.ext Δ₁ A₁) θ₁ (.wk Δ₁ A₁)) (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁)) Δ₁ :=
    .eqSubEq_compEq_cong hExt hδ
      (.eqSubEq_conv (.eqSubEq_refl_cong hwk_eq) (.eqCtx_refl (.wfCtx_ext hDp₁.wfCtx hA₁))
        (.eqCtx_refl hDp₁.wfCtx) (.eqSub_refl (.wfSub_wk hDp₁.wfCtx hA₁)) (.eqSub_symm hwk_eq))
  have hq_ty : EqTy (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.substTy Δ₂ A₂ (.wk Δ₂ A₂)) :=
    .eqTy_substTy_cong hΔ hwk_eq hA
  have hq1_eq : EqTm Γ
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₁)
      (.substTm (.ext Δ₂ A₂) (.substTy Δ₂ A₂ (.wk Δ₂ A₂)) (.q Δ₂ A₂) θ₁)
      (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₁ (.wk Δ₁ A₁))) :=
    .eqTm_conv (.eqTm_substTm_cong hExt hq_ty (.eqSub_refl hθ₁.wf) (.eqTm_q_cong hΔ hA))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf (.wfSub_wk hDp₁.wfCtx hA₁) hA₁)
  have hq2_eq : EqTm Γ
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₂)
      (.substTm (.ext Δ₂ A₂) (.substTy Δ₂ A₂ (.wk Δ₂ A₂)) (.q Δ₂ A₂) θ₂)
      (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁))) :=
    .eqTm_conv (.eqTm_substTm_cong hExt hq_ty (.eqSub_refl hθ₂.wf) (.eqTm_q_cong hΔ hA))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₂.wf (.wfSub_wk hDp₁.wfCtx hA₁) hA₁)
  have he1 : EqTm Γ
      (.map Δ₂ A₂ (wkEqSub Δ₂ A₂ δ₂)
        (.substTm (.ext Δ₂ A₂) (.substTy Δ₂ A₂ (.wk Δ₂ A₂)) (.q Δ₂ A₂) θ₁))
      (.map Δ₁ A₁ (wkEqSub Δ₁ A₁ δ₁)
        (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₁))
      (.substTy Δ₂ A₂ (.comp (.ext Δ₂ A₂) θ₂ (.wk Δ₂ A₂))) :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_cong hΔ hA hwkEq hq1_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty2)
  have he2 : EqTm Γ
      (.substTm (.ext Δ₂ A₂) (.substTy Δ₂ A₂ (.wk Δ₂ A₂)) (.q Δ₂ A₂) θ₂)
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₂)
      (.substTy Δ₂ A₂ (.comp (.ext Δ₂ A₂) θ₂ (.wk Δ₂ A₂))) :=
    .eqTm_conv (.eqTm_symm hq2_eq) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_qEq hA₂ hδ₂') (.eqCtx_refl hGp.wfCtx) hty2 he1 he2
  have hwk_r := redSub_wk hDp₁ hPp₁
  have hc1 := redSub_comp hGp hDp₁ hθ₁ hwk_r; have hc2 := redSub_comp hGp hDp₁ hθ₂ hwk_r
  have hq := redTm_q hDp₁ hPp₁
  have hPeq1 := substTyFam_comp hGp (presentedByCtx_ext hDp₁ hPp₁) hθ₁ hwk_r.wf (P := P)
  have hPeq2 := substTyFam_comp hGp (presentedByCtx_ext hDp₁ hPp₁) hθ₂ hwk_r.wf (P := P)
  have hPq := presentedByTyFamily_substTy (presentedByCtx_ext hDp₁ hPp₁) hDp₁ hPp₁ hwk_r
  have hq1_red : RedTm Γ (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₁ (.wk Δ₁ A₁))) G
      (substTyFam G Γ Δ₁ P (.comp (.ext Δ₁ A₁) θ₁ (.wk Δ₁ A₁)))
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₁) :=
    hPeq1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hDp₁ hPp₁) hPq hθ₁)
      hGp.wfCtx (.wfTy_substTy hc1.wf hA₁) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ₁.wf hwk_r.wf hA₁)
      (redTm_substTm hGp (presentedByCtx_ext hDp₁ hPp₁) hPq hθ₁ hq)
      (.wfTm_conv (.wfTm_substTm hθ₁.wf (.wfTy_substTy hwk_r.wf hA₁) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hwk_r.wf hA₁))
      (.eqTm_refl (.wfTm_substTm hθ₁.wf (.wfTy_substTy hwk_r.wf hA₁) hq.wf))
  have hq2_red : RedTm Γ (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁))) G
      (substTyFam G Γ Δ₁ P (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁)))
      (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₂) :=
    hPeq2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hDp₁ hPp₁) hPq hθ₂)
      hGp.wfCtx (.wfTy_substTy hc2.wf hA₁) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ₂.wf hwk_r.wf hA₁)
      (redTm_substTm hGp (presentedByCtx_ext hDp₁ hPp₁) hPq hθ₂ hq)
      (.wfTm_conv (.wfTm_substTm hθ₂.wf (.wfTy_substTy hwk_r.wf hA₁) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₂.wf hwk_r.wf hA₁))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_substTy hwk_r.wf hA₁) hq.wf))
  have hwkδ := redSubEquiv_compEq hGp hDp₁ hθ₁.wf hθ₂.wf hwk_r.wf hwk_r.wf hδ₁
    (redSubEquiv_refl hwk_r)
  exact canEqTmEq_of_left hG (.substTy hG hD₁ hP₁ hc2)
    (redTm_map hGp hDp₁ hPp₁ hc1 hc2 hwkδ hq1_red) hq2_red
    (redTmEquiv_qEq hGp hDp₁ hPp₁ hθ₁ hθ₂ hδ₁) hrhs_wf (.eqTmEq_qEq_cong hΔ hA hδ)

/-- Helper: congruence of `wkApp Γ A B f` in `A`, `B`, and `f`. -/
private theorem eqTm_wkApp_cong {Γ A₁ A₂ B₁ B₂ f₁ f₂}
    (hΓ : WfCtx Γ) (hA₁ : WfTy Γ A₁) (hB₁ : WfTy (.ext Γ A₁) B₁)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy (.ext Γ A₁) B₁ B₂)
    (hf : EqTm Γ f₁ f₂ (.pi A₁ B₁)) :
    EqTm (.ext Γ A₁) (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₂ B₂ f₂) B₁ := by
  have hwk1 := Judge.wfSub_wk hΓ hA₁
  have hwk_eq : EqSub (.ext Γ A₁) (.wk Γ A₁) (.wk Γ A₂) Γ := .eqSub_wk_cong (.eqCtx_refl hΓ) hA
  have hAw : EqTy (.ext Γ A₁) (.substTy Γ A₁ (.wk Γ A₁)) (.substTy Γ A₂ (.wk Γ A₂)) :=
    .eqTy_substTy_cong (.eqCtx_refl hΓ) hwk_eq hA
  have hlift_eq : EqSub (.ext (.ext Γ A₁) (.substTy Γ A₁ (.wk Γ A₁)))
      (liftSub (.ext Γ A₁) Γ A₁ (.wk Γ A₁)) (liftSub (.ext Γ A₂) Γ A₂ (.wk Γ A₂)) (.ext Γ A₁) :=
    .eqSub_ext_cong (.eqCtx_refl hΓ) hA
      (.eqSub_comp_cong (.eqCtx_ext (.eqCtx_refl hΓ) hA)
        (.eqSub_wk_cong (.eqCtx_ext (.eqCtx_refl hΓ) hA) hAw) hwk_eq)
      (.eqTm_conv (.eqTm_q_cong (.eqCtx_ext (.eqCtx_refl hΓ) hA) hAw)
        (.eqCtx_refl (.wfCtx_ext (.wfCtx_ext hΓ hA₁) (.wfTy_substTy hwk1 hA₁)))
        (.eqTy_substTy_comp (.wfSub_wk (.wfCtx_ext hΓ hA₁) (.wfTy_substTy hwk1 hA₁)) hwk1 hA₁))
  have hBw : EqTy (.ext (.ext Γ A₁) (.substTy Γ A₁ (.wk Γ A₁)))
      (.substTy (.ext Γ A₁) B₁ (liftSub (.ext Γ A₁) Γ A₁ (.wk Γ A₁)))
      (.substTy (.ext Γ A₂) B₂ (liftSub (.ext Γ A₂) Γ A₂ (.wk Γ A₂))) :=
    .eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hΓ) hA) hlift_eq hB
  have hfs : EqTm (.ext Γ A₁) (.substTm Γ (.pi A₁ B₁) f₁ (.wk Γ A₁))
      (.substTm Γ (.pi A₂ B₂) f₂ (.wk Γ A₂))
      (.pi (.substTy Γ A₁ (.wk Γ A₁))
        (.substTy (.ext Γ A₁) B₁ (liftSub (.ext Γ A₁) Γ A₁ (.wk Γ A₁)))) :=
    .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_pi_cong hA hB) hwk_eq hf)
      (.eqCtx_refl (.wfCtx_ext hΓ hA₁)) (.eqTy_pi_subst hwk1 hA₁ hB₁)
  have happ := Judge.eqTm_app_cong hAw hBw hfs (.eqTm_q_cong (.eqCtx_refl hΓ) hA)
  have hext_id : EqSub (.ext Γ A₁) (.ext Γ A₁ (.wk Γ A₁) (.q Γ A₁)) (.id (.ext Γ A₁)) (.ext Γ A₁) :=
    .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA₁)
        (.eqSub_symm (.eqSub_id_comp hwk1))
        (.eqTm_symm (.eqTm_substTm_id (.wfTy_substTy hwk1 hA₁) (.wfTm_q hΓ hA₁))))
      (.eqSub_ext_eta hA₁ (.wfSub_id (.wfCtx_ext hΓ hA₁)))
  exact .eqTm_conv happ (.eqCtx_refl (.wfCtx_ext hΓ hA₁))
    (.eqTy_trans (eqTy_substTy_subSingle_liftSub (.wfCtx_ext hΓ hA₁) hΓ hA₁ hB₁ hwk1
        (.wfTm_q hΓ hA₁))
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hA₁))
          hext_id (.eqTy_refl hB₁)) (.eqTy_substTy_id hB₁)))

/-- Induction case `eqTmEq_funext_cong`. -/
theorem canCase_eqTmEq_funext_cong {Γ G A₁ A₂ B₁ B₂ P Q f₁ f₁' f₂ f₂' α₁ α₂}
    (hG : PRelCtx Γ G) (hP₁ : PRelTy Γ G A₁ P) (hA₂w : WfTy Γ A₂)
    (hQ₁ : PRelTy (.ext Γ A₁) (extPres G Γ A₁ P) B₁ Q) (hB₂w : WfTy (.ext Γ A₁) B₂)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy (.ext Γ A₁) B₁ B₂)
    (hf₁ : RedTm Γ (.pi A₁ B₁) G (piFam G Γ A₁ B₁ P Q) f₁)
    (hf₁' : WfTm Γ f₁' (.pi A₁ B₁)) (hf₁_eq : EqTm Γ f₁ f₁' (.pi A₁ B₁))
    (hf₂ : RedTm Γ (.pi A₁ B₁) G (piFam G Γ A₁ B₁ P Q) f₂)
    (hf₂' : WfTm Γ f₂' (.pi A₁ B₁)) (hf₂_eq : EqTm Γ f₂ f₂' (.pi A₁ B₁))
    (hα₁ : RedTmEquiv (.ext Γ A₁) B₁ (extPres G Γ A₁ P) Q α₁ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂))
    (hα₂ : WfTmEq (.ext Γ A₁) α₂ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂) B₁)
    (hα : EqTmEq (.ext Γ A₁) α₁ α₂ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂) B₁) :
    CanProp (.eqTmEq Γ (.funext A₁ B₁ f₁ f₂ α₁) (.funext A₂ B₂ f₁' f₂' α₂) f₁ f₂ (.pi A₁ B₁)) := by
  have hGp := pRelCtx_presented hG; have hPp₁ := pRelTy_presented hP₁
  have hQp₁ := pRelTy_presented hQ₁
  have hB₂ : WfTy (.ext Γ A₂) B₂ := .wfTy_conv hB₂w (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hf₁'' : WfTm Γ f₁' (.pi A₂ B₂) :=
    .wfTm_conv hf₁' (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_cong hA hB)
  have hf₂'' : WfTm Γ f₂' (.pi A₂ B₂) :=
    .wfTm_conv hf₂' (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_cong hA hB)
  have hα₂' : WfTmEq (.ext Γ A₂) α₂ (wkApp Γ A₂ B₂ f₁') (wkApp Γ A₂ B₂ f₂') B₂ :=
    .wfTmEq_conv hα₂ (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA) hB
      (eqTm_wkApp_cong hGp.wfCtx hPp₁.wfTy hQp₁.wfTy hA hB hf₁_eq)
      (eqTm_wkApp_cong hGp.wfCtx hPp₁.wfTy hQp₁.wfTy hA hB hf₂_eq)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_funext hA₂w hB₂ hf₁'' hf₂'' hα₂')
    (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_pi_cong hA hB))
    (.eqTm_conv (.eqTm_symm hf₁_eq) (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_cong hA hB))
    (.eqTm_conv (.eqTm_symm hf₂_eq) (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_cong hA hB))
  exact canEqTmEq_of_left hG (.pi hG hP₁ hQ₁) hf₁ hf₂
    (redTmEquiv_funext hGp hPp₁ hQp₁ hf₁ hf₂ hα₁) hrhs_wf
    (.eqTmEq_funext_cong hA hB hf₁_eq hf₂_eq hα)

/-- Induction case `eqTmEq_appEq_cong`. -/
theorem canCase_eqTmEq_appEq_cong {Γ G A₁ A₂ B₁ B₂ P Q f₁ f₁' f₂ f₂' a₁ a₁' a₂ a₂' α₁ α₂ β₁ β₂}
    (hG : PRelCtx Γ G) (hP₁ : PRelTy Γ G A₁ P) (hA₂w : WfTy Γ A₂)
    (hQ₁ : PRelTy (.ext Γ A₁) (extPres G Γ A₁ P) B₁ Q) (hB₂w : WfTy (.ext Γ A₁) B₂)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy (.ext Γ A₁) B₁ B₂)
    (hf₁ : RedTm Γ (.pi A₁ B₁) G (piFam G Γ A₁ B₁ P Q) f₁)
    (hf₁_eq : EqTm Γ f₁ f₁' (.pi A₁ B₁))
    (hf₂ : RedTm Γ (.pi A₁ B₁) G (piFam G Γ A₁ B₁ P Q) f₂)
    (hf₂_eq : EqTm Γ f₂ f₂' (.pi A₁ B₁))
    (ha₁ : RedTm Γ A₁ G P a₁) (ha₁_eq : EqTm Γ a₁ a₁' A₁)
    (ha₂ : RedTm Γ A₁ G P a₂) (ha₂_eq : EqTm Γ a₂ a₂' A₁)
    (hα₁ : RedTmEquiv Γ (.pi A₁ B₁) G (piFam G Γ A₁ B₁ P Q) α₁ f₁ f₂)
    (hα₂ : WfTmEq Γ α₂ f₁ f₂ (.pi A₁ B₁)) (hα : EqTmEq Γ α₁ α₂ f₁ f₂ (.pi A₁ B₁))
    (hβ₁ : RedTmEquiv Γ A₁ G P β₁ a₁ a₂) (hβ₂ : WfTmEq Γ β₂ a₁ a₂ A₁)
    (hβ : EqTmEq Γ β₁ β₂ a₁ a₂ A₁) :
    CanProp (.eqTmEq Γ (.appEq A₁ B₁ f₁ f₂ a₁ a₂ α₁ β₁) (.appEq A₂ B₂ f₁' f₂' a₁' a₂' α₂ β₂)
      (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ β₁) (.app A₁ B₁ f₁ a₁))
      (.app A₁ B₁ f₂ a₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))) := by
  have hGp := pRelCtx_presented hG; have hPp₁ := pRelTy_presented hP₁
  have hQp₁ := pRelTy_presented hQ₁
  have hB₂ : WfTy (.ext Γ A₂) B₂ := .wfTy_conv hB₂w (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hα₂' : WfTmEq Γ α₂ f₁' f₂' (.pi A₂ B₂) :=
    .wfTmEq_conv hα₂ (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_cong hA hB) hf₁_eq hf₂_eq
  have hβ₂' : WfTmEq Γ β₂ a₁' a₂' A₂ := .wfTmEq_conv hβ₂ (.eqCtx_refl hGp.wfCtx) hA ha₁_eq ha₂_eq
  have hsub2 := eqSub_subSingle_cong hGp.wfCtx hPp₁.wfTy (.eqCtx_refl hGp.wfCtx) hA ha₂_eq
  have hty2 : EqTy Γ (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₂'))
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)) :=
    .eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA) hsub2 hB)
  have he1 : EqTm Γ
      (.map (.ext Γ A₂) B₂ (subEqSingle Γ A₂ a₁' a₂' β₂) (.app A₂ B₂ f₁' a₁'))
      (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ β₁) (.app A₁ B₁ f₁ a₁))
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₂')) :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA) hB
        (eqSubEq_subEqSingle_cong hGp.wfCtx hPp₁.wfTy ha₁.wf ha₂.wf (.eqCtx_refl hGp.wfCtx) hA
          ha₁_eq ha₂_eq hβ)
        (.eqTm_app_cong hA hB hf₁_eq ha₁_eq)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)
  have he2 : EqTm Γ (.app A₂ B₂ f₂' a₂') (.app A₁ B₁ f₂ a₂)
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₂')) :=
    .eqTm_conv (.eqTm_symm (.eqTm_app_cong hA hB hf₂_eq ha₂_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty2)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_appEq hA₂w hB₂ hα₂' hβ₂') (.eqCtx_refl hGp.wfCtx)
    hty2 he1 he2
  have hsub1 := redSub_subSingle hGp hPp₁ ha₁; have hsub2_r := redSub_subSingle hGp hPp₁ ha₂
  exact canEqTmEq_of_left hG (.substTy hG (.ext hG hP₁) hQ₁ hsub2_r)
    (redTm_map hGp (presentedByCtx_ext hGp hPp₁) hQp₁ hsub1 hsub2_r
      (redSubEquiv_subEqSingle hGp hPp₁ ha₁ ha₂ hβ₁) (redTm_app hGp hPp₁ hQp₁ hf₁ ha₁))
    (redTm_app hGp hPp₁ hQp₁ hf₂ ha₂)
    (redTmEquiv_appEq hGp hPp₁ hQp₁ hf₁.wf hf₂.wf ha₁ ha₂ hα₁ hβ₁) hrhs_wf
    (.eqTmEq_appEq_cong hA hB hf₁_eq hf₂_eq ha₁_eq ha₂_eq hα hβ)

/-- Induction case `eqTmEq_pairEq_cong`. -/
theorem canCase_eqTmEq_pairEq_cong {Γ G A₁ A₂ B₁ B₂ P Q a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' α₁ α₂ β₁ β₂}
    (hG : PRelCtx Γ G) (hP₁ : PRelTy Γ G A₁ P) (hA₂w : WfTy Γ A₂)
    (hQ₁ : PRelTy (.ext Γ A₁) (extPres G Γ A₁ P) B₁ Q) (hB₂w : WfTy (.ext Γ A₁) B₂)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy (.ext Γ A₁) B₁ B₂)
    (ha₁ : RedTm Γ A₁ G P a₁) (ha₁_eq : EqTm Γ a₁ a₁' A₁)
    (ha₂ : RedTm Γ A₁ G P a₂) (ha₂_eq : EqTm Γ a₂ a₂' A₁)
    (hα₁ : RedTmEquiv Γ A₁ G P α₁ a₁ a₂) (hα₂ : WfTmEq Γ α₂ a₁ a₂ A₁)
    (hα : EqTmEq Γ α₁ α₂ a₁ a₂ A₁)
    (hb₁ : RedTm Γ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁)) G
      (substTyFam G Γ (.ext Γ A₁) Q (subSingle Γ A₁ a₁)) b₁)
    (hb₁' : WfTm Γ b₁' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁)))
    (hb₁_eq : EqTm Γ b₁ b₁' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁)))
    (hb₂ : RedTm Γ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)) G
      (substTyFam G Γ (.ext Γ A₁) Q (subSingle Γ A₁ a₂)) b₂)
    (hb₂' : WfTm Γ b₂' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)))
    (hb₂_eq : EqTm Γ b₂ b₂' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)))
    (hβ₁ : RedTmEquiv Γ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)) G
      (substTyFam G Γ (.ext Γ A₁) Q (subSingle Γ A₁ a₂))
      β₁ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂)
    (hβ₂ : WfTmEq Γ β₂ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)))
    (hβ : EqTmEq Γ β₁ β₂ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))) :
    CanProp (.eqTmEq Γ (.pairEq A₁ B₁ a₁ a₂ b₁ b₂ α₁ β₁) (.pairEq A₂ B₂ a₁' a₂' b₁' b₂' α₂ β₂)
      (.pair A₁ B₁ a₁ b₁) (.pair A₁ B₁ a₂ b₂) (.sigma A₁ B₁)) := by
  have hGp := pRelCtx_presented hG; have hPp₁ := pRelTy_presented hP₁
  have hQp₁ := pRelTy_presented hQ₁
  have hB₂ : WfTy (.ext Γ A₂) B₂ := .wfTy_conv hB₂w (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hα₂' : WfTmEq Γ α₂ a₁' a₂' A₂ := .wfTmEq_conv hα₂ (.eqCtx_refl hGp.wfCtx) hA ha₁_eq ha₂_eq
  have hty1 : EqTy Γ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₁')) :=
    .eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
      (eqSub_subSingle_cong hGp.wfCtx hPp₁.wfTy (.eqCtx_refl hGp.wfCtx) hA ha₁_eq) hB
  have hty2 : EqTy Γ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₂')) :=
    .eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
      (eqSub_subSingle_cong hGp.wfCtx hPp₁.wfTy (.eqCtx_refl hGp.wfCtx) hA ha₂_eq) hB
  have hb₁'' : WfTm Γ b₁' (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₁')) :=
    .wfTm_conv hb₁' (.eqCtx_refl hGp.wfCtx) hty1
  have hb₂'' : WfTm Γ b₂' (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₂')) :=
    .wfTm_conv hb₂' (.eqCtx_refl hGp.wfCtx) hty2
  have hβ₂' : WfTmEq Γ β₂ (.map (.ext Γ A₂) B₂ (subEqSingle Γ A₂ a₁' a₂' α₂) b₁') b₂'
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ a₂')) :=
    .wfTmEq_conv hβ₂ (.eqCtx_refl hGp.wfCtx) hty2
      (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA) hB
        (eqSubEq_subEqSingle_cong hGp.wfCtx hPp₁.wfTy ha₁.wf ha₂.wf (.eqCtx_refl hGp.wfCtx) hA
          ha₁_eq ha₂_eq hα)
        hb₁_eq)
      hb₂_eq
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_pairEq hA₂w hB₂ hα₂' hb₁'' hb₂'' hβ₂')
    (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_sigma_cong hA hB))
    (.eqTm_conv (.eqTm_symm (.eqTm_pair_cong hA hB ha₁_eq hb₁_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_cong hA hB))
    (.eqTm_conv (.eqTm_symm (.eqTm_pair_cong hA hB ha₂_eq hb₂_eq)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_cong hA hB))
  exact canEqTmEq_of_left hG (.sigma hG hP₁ hQ₁)
    (redTm_pair hGp hPp₁ hQp₁ ha₁ hb₁) (redTm_pair hGp hPp₁ hQp₁ ha₂ hb₂)
    (redTmEquiv_pairEq hGp hPp₁ hQp₁ ha₁ ha₂ hα₁ hb₁ hb₂ hβ₁) hrhs_wf
    (.eqTmEq_pairEq_cong hA hB ha₁_eq ha₂_eq hα hb₁_eq hb₂_eq hβ)

/-- Induction case `eqTmEq_fstEq_cong`. -/
theorem canCase_eqTmEq_fstEq_cong {Γ G A₁ A₂ B₁ B₂ P Q p₁ p₁' p₂ p₂' α₁ α₂}
    (hG : PRelCtx Γ G) (hP₁ : PRelTy Γ G A₁ P) (hA₂w : WfTy Γ A₂)
    (hQ₁ : PRelTy (.ext Γ A₁) (extPres G Γ A₁ P) B₁ Q) (hB₂w : WfTy (.ext Γ A₁) B₂)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy (.ext Γ A₁) B₁ B₂)
    (hp₁ : RedTm Γ (.sigma A₁ B₁) G (sigmaFam G Γ A₁ B₁ P Q) p₁)
    (hp₁_eq : EqTm Γ p₁ p₁' (.sigma A₁ B₁))
    (hp₂ : RedTm Γ (.sigma A₁ B₁) G (sigmaFam G Γ A₁ B₁ P Q) p₂)
    (hp₂_eq : EqTm Γ p₂ p₂' (.sigma A₁ B₁))
    (hα₁ : RedTmEquiv Γ (.sigma A₁ B₁) G (sigmaFam G Γ A₁ B₁ P Q) α₁ p₁ p₂)
    (hα₂ : WfTmEq Γ α₂ p₁ p₂ (.sigma A₁ B₁)) (hα : EqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)) :
    CanProp (.eqTmEq Γ (.fstEq A₁ B₁ p₁ p₂ α₁) (.fstEq A₂ B₂ p₁' p₂' α₂)
      (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) A₁) := by
  have hGp := pRelCtx_presented hG; have hPp₁ := pRelTy_presented hP₁
  have hQp₁ := pRelTy_presented hQ₁
  have hB₂ : WfTy (.ext Γ A₂) B₂ := .wfTy_conv hB₂w (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hα₂' : WfTmEq Γ α₂ p₁' p₂' (.sigma A₂ B₂) :=
    .wfTmEq_conv hα₂ (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_cong hA hB) hp₁_eq hp₂_eq
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_fstEq hA₂w hB₂ hα₂') (.eqCtx_refl hGp.wfCtx)
    (.eqTy_symm hA)
    (.eqTm_conv (.eqTm_symm (.eqTm_fst_cong hA hB hp₁_eq)) (.eqCtx_refl hGp.wfCtx) hA)
    (.eqTm_conv (.eqTm_symm (.eqTm_fst_cong hA hB hp₂_eq)) (.eqCtx_refl hGp.wfCtx) hA)
  exact canEqTmEq_of_left hG hP₁
    (redTm_fst hGp hPp₁ hQp₁ hp₁) (redTm_fst hGp hPp₁ hQp₁ hp₂)
    (redTmEquiv_fstEq hGp hPp₁ hQp₁ hp₁.wf hp₂.wf hα₁) hrhs_wf
    (.eqTmEq_fstEq_cong hA hB hp₁_eq hp₂_eq hα)

/-- Induction case `eqTmEq_sndEq_cong`. -/
theorem canCase_eqTmEq_sndEq_cong {Γ G A₁ A₂ B₁ B₂ P Q p₁ p₁' p₂ p₂' α₁ α₂}
    (hG : PRelCtx Γ G) (hP₁ : PRelTy Γ G A₁ P) (hA₂w : WfTy Γ A₂)
    (hQ₁ : PRelTy (.ext Γ A₁) (extPres G Γ A₁ P) B₁ Q) (hB₂w : WfTy (.ext Γ A₁) B₂)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy (.ext Γ A₁) B₁ B₂)
    (hp₁ : RedTm Γ (.sigma A₁ B₁) G (sigmaFam G Γ A₁ B₁ P Q) p₁)
    (hp₁_eq : EqTm Γ p₁ p₁' (.sigma A₁ B₁))
    (hp₂ : RedTm Γ (.sigma A₁ B₁) G (sigmaFam G Γ A₁ B₁ P Q) p₂)
    (hp₂_eq : EqTm Γ p₂ p₂' (.sigma A₁ B₁))
    (hα₁ : RedTmEquiv Γ (.sigma A₁ B₁) G (sigmaFam G Γ A₁ B₁ P Q) α₁ p₁ p₂)
    (hα₂ : WfTmEq Γ α₂ p₁ p₂ (.sigma A₁ B₁)) (hα : EqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)) :
    CanProp (.eqTmEq Γ (.sndEq A₁ B₁ p₁ p₂ α₁) (.sndEq A₂ B₂ p₁' p₂' α₂)
      (.map (.ext Γ A₁) B₁
        (subEqSingle Γ A₁ (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) (.fstEq A₁ B₁ p₁ p₂ α₁))
        (.snd A₁ B₁ p₁))
      (.snd A₁ B₁ p₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ (.fst A₁ B₁ p₂)))) := by
  have hGp := pRelCtx_presented hG; have hPp₁ := pRelTy_presented hP₁
  have hQp₁ := pRelTy_presented hQ₁
  have hB₂ : WfTy (.ext Γ A₂) B₂ := .wfTy_conv hB₂w (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hα₂' : WfTmEq Γ α₂ p₁' p₂' (.sigma A₂ B₂) :=
    .wfTmEq_conv hα₂ (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_cong hA hB) hp₁_eq hp₂_eq
  have hf1_eq := Judge.eqTm_fst_cong hA hB hp₁_eq
  have hf2_eq := Judge.eqTm_fst_cong hA hB hp₂_eq
  have hfe_eq := Judge.eqTmEq_fstEq_cong hA hB hp₁_eq hp₂_eq hα
  have hty2 : EqTy Γ (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ (.fst A₂ B₂ p₂')))
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ (.fst A₁ B₁ p₂))) :=
    .eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
      (eqSub_subSingle_cong hGp.wfCtx hPp₁.wfTy (.eqCtx_refl hGp.wfCtx) hA hf2_eq) hB)
  have he1 : EqTm Γ
      (.map (.ext Γ A₂) B₂
        (subEqSingle Γ A₂ (.fst A₂ B₂ p₁') (.fst A₂ B₂ p₂') (.fstEq A₂ B₂ p₁' p₂' α₂))
        (.snd A₂ B₂ p₁'))
      (.map (.ext Γ A₁) B₁
        (subEqSingle Γ A₁ (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) (.fstEq A₁ B₁ p₁ p₂ α₁))
        (.snd A₁ B₁ p₁))
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ (.fst A₂ B₂ p₂'))) :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA) hB
        (eqSubEq_subEqSingle_cong hGp.wfCtx hPp₁.wfTy (.wfTm_fst hPp₁.wfTy hQp₁.wfTy hp₁.wf)
          (.wfTm_fst hPp₁.wfTy hQp₁.wfTy hp₂.wf) (.eqCtx_refl hGp.wfCtx) hA hf1_eq hf2_eq hfe_eq)
        (.eqTm_snd_cong hA hB hp₁_eq)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)
  have he2 : EqTm Γ (.snd A₂ B₂ p₂') (.snd A₁ B₁ p₂)
      (.substTy (.ext Γ A₂) B₂ (subSingle Γ A₂ (.fst A₂ B₂ p₂'))) :=
    .eqTm_conv (.eqTm_symm (.eqTm_snd_cong hA hB hp₂_eq)) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_sndEq hA₂w hB₂ hα₂') (.eqCtx_refl hGp.wfCtx)
    hty2 he1 he2
  have hf1 := redTm_fst hGp hPp₁ hQp₁ hp₁; have hf2 := redTm_fst hGp hPp₁ hQp₁ hp₂
  exact canEqTmEq_of_left hG (.substTy hG (.ext hG hP₁) hQ₁ (redSub_subSingle hGp hPp₁ hf2))
    (redTm_map hGp (presentedByCtx_ext hGp hPp₁) hQp₁
      (redSub_subSingle hGp hPp₁ hf1) (redSub_subSingle hGp hPp₁ hf2)
      (redSubEquiv_subEqSingle hGp hPp₁ hf1 hf2 (redTmEquiv_fstEq hGp hPp₁ hQp₁ hp₁.wf hp₂.wf hα₁))
      (redTm_snd hGp hPp₁ hQp₁ hp₁))
    (redTm_snd hGp hPp₁ hQp₁ hp₂)
    (redTmEquiv_sndEq hGp hPp₁ hQp₁ hp₁ hp₂ hα₁) hrhs_wf
    (.eqTmEq_sndEq_cong hA hB hp₁_eq hp₂_eq hα)

/-- Induction case `eqTmEq_homElim_cong`. -/
theorem canCase_eqTmEq_homElim_cong {Γ G A₁ A₂ P M₁ M₂ N₁ N₂ p₁ p₂}
    (hG : PRelCtx Γ G) (hP₁ : PRelTy Γ G A₁ P) (hA₂w : WfTy Γ A₂)
    (hA : EqTy Γ A₁ A₂)
    (hM₁ : RedTm Γ A₁ G P M₁) (hM₂ : WfTm Γ M₂ A₁) (hM : EqTm Γ M₁ M₂ A₁)
    (hN₁ : RedTm Γ A₁ G P N₁) (hN₂ : WfTm Γ N₂ A₁) (hN : EqTm Γ N₁ N₂ A₁)
    (hp₁ : RedTm Γ (.idTy A₁ M₁ N₁) G (idTyFam G Γ A₁ M₁ N₁ P) p₁)
    (hp₂ : WfTm Γ p₂ (.idTy A₁ M₁ N₁)) (hp : EqTm Γ p₁ p₂ (.idTy A₁ M₁ N₁)) :
    CanProp (.eqTmEq Γ (.homElim A₁ M₁ N₁ p₁) (.homElim A₂ M₂ N₂ p₂) M₁ N₁ A₁) := by
  have hGp := pRelCtx_presented hG; have hPp₁ := pRelTy_presented hP₁
  have hM₂' : WfTm Γ M₂ A₂ := .wfTm_conv hM₂ (.eqCtx_refl hGp.wfCtx) hA
  have hN₂' : WfTm Γ N₂ A₂ := .wfTm_conv hN₂ (.eqCtx_refl hGp.wfCtx) hA
  have hp₂' : WfTm Γ p₂ (.idTy A₂ M₂ N₂) :=
    .wfTm_conv hp₂ (.eqCtx_refl hGp.wfCtx) (.eqTy_idTy_cong hA hM hN)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_homElim hA₂w hM₂' hN₂' hp₂') (.eqCtx_refl hGp.wfCtx)
    (.eqTy_symm hA) (.eqTm_conv (.eqTm_symm hM) (.eqCtx_refl hGp.wfCtx) hA)
    (.eqTm_conv (.eqTm_symm hN) (.eqCtx_refl hGp.wfCtx) hA)
  exact canEqTmEq_of_left hG hP₁ hM₁ hN₁
    (redTmEquiv_homElim hGp hPp₁ hM₁.wf hN₁.wf hp₁) hrhs_wf
    (.eqTmEq_homElim_cong hA hM hN hp)

/-! ### Structural `eqTmEq` Cases -/

/-- Induction case `eqTmEq_substTmEq_comp`. -/
theorem canCase_eqTmEq_substTmEq_comp {Γ Δ Ξ G D X A P M₁ M₂ α θ₁ θ₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hX : PRelCtx Ξ X) (hP : PRelTy Ξ X A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Δ Ξ D X θ₂)
    (hM₁ : RedTm Ξ A X P M₁) (hM₂ : RedTm Ξ A X P M₂) (hα : RedTmEquiv Ξ A X P α M₁ M₂) :
    CanProp (.eqTmEq Γ (.substTmEq Δ (.substTy Ξ A θ₂) (.substTm Ξ A M₁ θ₂)
        (.substTm Ξ A M₂ θ₂) (.substTmEq Ξ A M₁ M₂ α θ₂) θ₁)
      (.substTmEq Ξ A M₁ M₂ α (.comp Δ θ₁ θ₂)) (.substTm Ξ A M₁ (.comp Δ θ₁ θ₂))
      (.substTm Ξ A M₂ (.comp Δ θ₁ θ₂)) (.substTy Ξ A (.comp Δ θ₁ θ₂))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hXp := pRelCtx_presented hX; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hc := redSub_comp hGp hXp hθ₁ hθ₂
  have hlhs_wf := Judge.wfTmEq_conv
    (.wfTmEq_substTmEq hθ₁.wf (.wfTy_substTy hθ₂.wf hA) (.wfTmEq_substTmEq hθ₂.wf hA hα.wf))
    (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hθ₂.wf hA)
    (.eqTm_conv (.eqTm_substTm_comp hθ₁.wf hθ₂.wf hA hM₁.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_comp hθ₁.wf hθ₂.wf hA)))
    (.eqTm_conv (.eqTm_substTm_comp hθ₁.wf hθ₂.wf hA hM₂.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_comp hθ₁.wf hθ₂.wf hA)))
  exact canEqTmEq_of_right hG (.substTy hG hX hP hc)
    (redTm_substTm hGp hXp hPp hc hM₁) (redTm_substTm hGp hXp hPp hc hM₂) hlhs_wf
    (redTmEquiv_substTmEq hGp hXp hPp hc hM₁.wf hM₂.wf hα)
    (.eqTmEq_substTmEq_comp hθ₁.wf hθ₂.wf hA hα.wf)

/-- Induction case `eqTmEq_mapEq_trans_sub`. -/
theorem canCase_eqTmEq_mapEq_trans_sub {Γ Δ G D A P θ₁ θ₂ θ₃ δ₁ δ₂ M₁ M₂ α}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₃ : RedSub Γ Δ G D θ₃)
    (hδ₁ : RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂) (hδ₂ : RedSubEquiv Γ Δ G D δ₂ θ₂ θ₃)
    (hM₁ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₁)
    (hM₂ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₂)
    (hα : RedTmEquiv Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) α M₁ M₂) :
    CanProp (.eqTmEq Γ (.mapEq Δ A (.trans θ₂ δ₁ δ₂) M₁ M₂ α)
      (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) (.map Δ A δ₁ M₂) (.mapEq Δ A δ₁ M₁ M₂ α))
      (.map Δ A (.trans θ₂ δ₁ δ₂) M₁) (.map Δ A (.trans θ₂ δ₁ δ₂) M₂) (.substTy Δ A θ₃)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hδ12 := redSubEquiv_trans hGp hDp hθ₁.wf hθ₃.wf hδ₁ hδ₂
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_mapEq hA hδ₂.wf (.wfTmEq_mapEq hA hδ₁.wf hα.wf))
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ₃.wf hA))
    (.eqTm_symm (.eqTm_map_trans hA hδ₁.wf hδ₂.wf hM₁.wf))
    (.eqTm_symm (.eqTm_map_trans hA hδ₁.wf hδ₂.wf hM₂.wf))
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ₃)
    (redTm_map hGp hDp hPp hθ₁ hθ₃ hδ12 hM₁) (redTm_map hGp hDp hPp hθ₁ hθ₃ hδ12 hM₂)
    (redTmEquiv_mapEq hGp hDp hPp hθ₁ hθ₃ hδ12 hM₁.wf hM₂.wf hα) hrhs_wf
    (.eqTmEq_mapEq_trans_sub hA hδ₁.wf hδ₂.wf hα.wf)

/-- Induction case `eqTmEq_mapEq_substTy`. -/
theorem canCase_eqTmEq_mapEq_substTy {Γ Δ Ξ G D X A P θ₁ θ₂ σ δ M₁ M₂ α}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hX : PRelCtx Ξ X) (hP : PRelTy Ξ X A P)
    (hσ : RedSub Δ Ξ D X σ) (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM₁ : RedTm Γ (.substTy Ξ A (.comp Δ θ₁ σ)) G (substTyFam G Γ Ξ P (.comp Δ θ₁ σ)) M₁)
    (hM₂ : RedTm Γ (.substTy Ξ A (.comp Δ θ₁ σ)) G (substTyFam G Γ Ξ P (.comp Δ θ₁ σ)) M₂)
    (hα : RedTmEquiv Γ (.substTy Ξ A (.comp Δ θ₁ σ)) G (substTyFam G Γ Ξ P (.comp Δ θ₁ σ))
      α M₁ M₂) :
    CanProp (.eqTmEq Γ (.mapEq Δ (.substTy Ξ A σ) δ M₁ M₂ α)
      (.mapEq Ξ A (.compEq Δ δ (.refl σ)) M₁ M₂ α)
      (.map Ξ A (.compEq Δ δ (.refl σ)) M₁) (.map Ξ A (.compEq Δ δ (.refl σ)) M₂)
      (.substTy Ξ A (.comp Δ θ₂ σ))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hXp := pRelCtx_presented hX; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hc1 := redSub_comp hGp hXp hθ₁ hσ; have hc2 := redSub_comp hGp hXp hθ₂ hσ
  have hδc := redSubEquiv_compEq hGp hXp hθ₁.wf hθ₂.wf hσ.wf hσ.wf hδ (redSubEquiv_refl hσ)
  have hα' : WfTmEq Γ α M₁ M₂ (.substTy Δ (.substTy Ξ A σ) θ₁) :=
    .wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_comp hθ₁.wf hσ.wf hA))
      (.eqTm_refl hM₁.wf) (.eqTm_refl hM₂.wf)
  have hty2 := Judge.eqTy_substTy_comp hθ₂.wf hσ.wf hA
  have hlhs_wf := Judge.wfTmEq_conv (.wfTmEq_mapEq (.wfTy_substTy hσ.wf hA) hδ.wf hα')
    (.eqCtx_refl hGp.wfCtx) hty2
    (.eqTm_conv (.eqTm_map_substTy hσ.wf hA hδ.wf hM₁.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
    (.eqTm_conv (.eqTm_map_substTy hσ.wf hA hδ.wf hM₂.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
  exact canEqTmEq_of_right hG (.substTy hG hX hP hc2)
    (redTm_map hGp hXp hPp hc1 hc2 hδc hM₁) (redTm_map hGp hXp hPp hc1 hc2 hδc hM₂) hlhs_wf
    (redTmEquiv_mapEq hGp hXp hPp hc1 hc2 hδc hM₁.wf hM₂.wf hα)
    (.eqTmEq_mapEq_substTy hσ.wf hA hδ.wf hα.wf)

/-- Induction case `eqTmEq_resp_trans`. -/
theorem canCase_eqTmEq_resp_trans {Γ Δ G D A P M θ₁ θ₂ θ₃ δ₁ δ₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hM : RedTm Δ A D P M)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₃ : RedSub Γ Δ G D θ₃)
    (hδ₁ : RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂) (hδ₂ : RedSubEquiv Γ Δ G D δ₂ θ₂ θ₃) :
    CanProp (.eqTmEq Γ (.resp Δ A M (.trans θ₂ δ₁ δ₂))
      (.trans (.map Δ A δ₂ (.substTm Δ A M θ₂))
        (.mapEq Δ A δ₂ (.map Δ A δ₁ (.substTm Δ A M θ₁)) (.substTm Δ A M θ₂) (.resp Δ A M δ₁))
        (.resp Δ A M δ₂))
      (.map Δ A (.trans θ₂ δ₁ δ₂) (.substTm Δ A M θ₁)) (.substTm Δ A M θ₃) (.substTy Δ A θ₃)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hδ12 := redSubEquiv_trans hGp hDp hθ₁.wf hθ₃.wf hδ₁ hδ₂
  have hrhs_wf := Judge.wfTmEq_conv
    (.wfTmEq_trans (.wfTmEq_mapEq hA hδ₂.wf (.wfTmEq_resp hA hM.wf hδ₁.wf))
      (.wfTmEq_resp hA hM.wf hδ₂.wf))
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ₃.wf hA))
    (.eqTm_symm (.eqTm_map_trans hA hδ₁.wf hδ₂.wf (.wfTm_substTm hθ₁.wf hA hM.wf)))
    (.eqTm_refl (.wfTm_substTm hθ₃.wf hA hM.wf))
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ₃)
    (redTm_map hGp hDp hPp hθ₁ hθ₃ hδ12 (redTm_substTm hGp hDp hPp hθ₁ hM))
    (redTm_substTm hGp hDp hPp hθ₃ hM)
    (redTmEquiv_resp hGp hDp hPp hθ₁ hθ₃ hδ12 hM) hrhs_wf
    (.eqTmEq_resp_trans hA hM.wf hδ₁.wf hδ₂.wf)

/-- Induction case `eqTmEq_resp_subst`. -/
theorem canCase_eqTmEq_resp_subst {Γ Δ Ξ G D X A P M θ₁ θ₂ σ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hX : PRelCtx Ξ X) (hP : PRelTy Ξ X A P)
    (hσ : RedSub Δ Ξ D X σ) (hM : RedTm Ξ A X P M)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ (.resp Δ (.substTy Ξ A σ) (.substTm Ξ A M σ) δ)
      (.resp Ξ A M (.compEq Δ δ (.refl σ)))
      (.map Ξ A (.compEq Δ δ (.refl σ)) (.substTm Ξ A M (.comp Δ θ₁ σ)))
      (.substTm Ξ A M (.comp Δ θ₂ σ)) (.substTy Ξ A (.comp Δ θ₂ σ))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hXp := pRelCtx_presented hX; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hc1 := redSub_comp hGp hXp hθ₁ hσ; have hc2 := redSub_comp hGp hXp hθ₂ hσ
  have hδc := redSubEquiv_compEq hGp hXp hθ₁.wf hθ₂.wf hσ.wf hσ.wf hδ (redSubEquiv_refl hσ)
  have hty2 := Judge.eqTy_substTy_comp hθ₂.wf hσ.wf hA
  have hMσ := Judge.wfTm_substTm hσ.wf hA hM.wf
  have he1 : EqTm Γ (.map Δ (.substTy Ξ A σ) δ (.substTm Δ (.substTy Ξ A σ) (.substTm Ξ A M σ) θ₁))
      (.map Ξ A (.compEq Δ δ (.refl σ)) (.substTm Ξ A M (.comp Δ θ₁ σ)))
      (.substTy Δ (.substTy Ξ A σ) θ₂) :=
    .eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl (.wfTy_substTy hσ.wf hA))
        (.eqSubEq_refl hδ.wf)
        (.eqTm_conv (.eqTm_substTm_comp hθ₁.wf hσ.wf hA hM.wf) (.eqCtx_refl hGp.wfCtx)
          (.eqTy_symm (.eqTy_substTy_comp hθ₁.wf hσ.wf hA))))
      (.eqTm_conv (.eqTm_map_substTy hσ.wf hA hδ.wf (.wfTm_substTm hc1.wf hA hM.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2))
  have hlhs_wf := Judge.wfTmEq_conv (.wfTmEq_resp (.wfTy_substTy hσ.wf hA) hMσ hδ.wf)
    (.eqCtx_refl hGp.wfCtx) hty2 he1
    (.eqTm_conv (.eqTm_substTm_comp hθ₂.wf hσ.wf hA hM.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty2))
  exact canEqTmEq_of_right hG (.substTy hG hX hP hc2)
    (redTm_map hGp hXp hPp hc1 hc2 hδc (redTm_substTm hGp hXp hPp hc1 hM))
    (redTm_substTm hGp hXp hPp hc2 hM) hlhs_wf
    (redTmEquiv_resp hGp hXp hPp hc1 hc2 hδc hM) (.eqTmEq_resp_subst hσ.wf hA hM.wf hδ.wf)

/-- Induction case `eqTmEq_resp_q`. -/
theorem canCase_eqTmEq_resp_q {Γ Δ G D A P θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hθ₁ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₁)
    (hθ₂ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₂)
    (hδ : RedSubEquiv Γ (.ext Δ A) G (extPres D Δ A P) δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ) (.qEq Δ A δ)
      (.map Δ A (wkEqSub Δ A δ)
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hwk_r := redSub_wk hDp hPp
  have hc1 := redSub_comp hGp hDp hθ₁ hwk_r; have hc2 := redSub_comp hGp hDp hθ₂ hwk_r
  have hq := redTm_q hDp hPp
  have hPeq1 := substTyFam_comp hGp (presentedByCtx_ext hDp hPp) hθ₁ hwk_r.wf (P := P)
  have hPeq2 := substTyFam_comp hGp (presentedByCtx_ext hDp hPp) hθ₂ hwk_r.wf (P := P)
  have hPq := presentedByTyFamily_substTy (presentedByCtx_ext hDp hPp) hDp hPp hwk_r
  have hq1_red : RedTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) G
      (substTyFam G Γ Δ P (.comp (.ext Δ A) θ₁ (.wk Δ A)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁) :=
    hPeq1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hDp hPp) hPq hθ₁)
      hGp.wfCtx (.wfTy_substTy hc1.wf hA) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ₁.wf hwk_r.wf hA)
      (redTm_substTm hGp (presentedByCtx_ext hDp hPp) hPq hθ₁ hq)
      (.wfTm_conv (.wfTm_substTm hθ₁.wf (.wfTy_substTy hwk_r.wf hA) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hwk_r.wf hA))
      (.eqTm_refl (.wfTm_substTm hθ₁.wf (.wfTy_substTy hwk_r.wf hA) hq.wf))
  have hq2_red : RedTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) G
      (substTyFam G Γ Δ P (.comp (.ext Δ A) θ₂ (.wk Δ A)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) :=
    hPeq2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hDp hPp) hPq hθ₂)
      hGp.wfCtx (.wfTy_substTy hc2.wf hA) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ₂.wf hwk_r.wf hA)
      (redTm_substTm hGp (presentedByCtx_ext hDp hPp) hPq hθ₂ hq)
      (.wfTm_conv (.wfTm_substTm hθ₂.wf (.wfTy_substTy hwk_r.wf hA) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₂.wf hwk_r.wf hA))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_substTy hwk_r.wf hA) hq.wf))
  have hwkδ := redSubEquiv_compEq hGp hDp hθ₁.wf hθ₂.wf hwk_r.wf hwk_r.wf hδ
    (redSubEquiv_refl hwk_r)
  have hty2 := Judge.eqTy_substTy_comp hθ₂.wf hwk_r.wf hA
  have hlhs_wf := Judge.wfTmEq_conv (.wfTmEq_resp (.wfTy_substTy hwk_r.wf hA) hq.wf hδ.wf)
    (.eqCtx_refl hGp.wfCtx) hty2
    (.eqTm_conv (.eqTm_map_substTy hwk_r.wf hA hδ.wf hq1_red.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm hty2))
    (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_substTy hwk_r.wf hA) hq.wf))
  exact canEqTmEq_of_right hG (.substTy hG hD hP hc2)
    (redTm_map hGp hDp hPp hc1 hc2 hwkδ hq1_red) hq2_red hlhs_wf
    (redTmEquiv_qEq hGp hDp hPp hθ₁ hθ₂ hδ) (.eqTmEq_resp_q hA hδ.wf)

/-- Induction case `eqTmEq_resp_homIntro`. -/
theorem canCase_eqTmEq_resp_homIntro {Γ Δ G D A P M N α θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hM : RedTm Δ A D P M) (hN : RedTm Δ A D P N) (hα : RedTmEquiv Δ A D P α M N)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ (.resp Δ (.idTy A M N) (.homIntro A M N α) δ)
      (.refl (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂))
      (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂)
      (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂) (.substTy Δ (.idTy A M N) θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hhi := redTm_homIntro hDp hPp hM hN hα
  have hPid := presentedByTyFamily_idTy hDp hPp hM hN
  have hhi2 := redTm_substTm hGp hDp hPid hθ₂ hhi
  have hrhs := redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp hDp hPid hθ₂) hhi2
  have hid := Judge.wfTy_idTy hA hM.wf hN.wf
  have hA1 := Judge.wfTy_substTy hθ₁.wf hA; have hA2 := Judge.wfTy_substTy hθ₂.wf hA
  have hM1 := Judge.wfTm_substTm hθ₁.wf hA hM.wf; have hN1 := Judge.wfTm_substTm hθ₁.wf hA hN.wf
  have hM2 := Judge.wfTm_substTm hθ₂.wf hA hM.wf; have hN2 := Judge.wfTm_substTm hθ₂.wf hA hN.wf
  have hhi1_wf := Judge.wfTm_substTm hθ₁.wf hid hhi.wf
  have helim_eq : EqTmEq Γ
      (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
        (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁))
      (.substTmEq Δ A M N α θ₁)
      (.substTm Δ A M θ₁) (.substTm Δ A N θ₁) (.substTy Δ A θ₁) :=
    .eqTmEq_trans
      (.eqTmEq_homElim_cong (.eqTy_refl hA1) (.eqTm_refl hM1) (.eqTm_refl hN1)
        (.eqTm_conv (.eqTm_homIntro_subst hθ₁.wf hA hα.wf) (.eqCtx_refl hGp.wfCtx)
          (.eqTy_idTy_subst hθ₁.wf hA hM.wf hN.wf)))
      (.eqTmEq_homElim_homIntro hA1 (.wfTmEq_substTmEq hθ₁.wf hA hα.wf))
  have hinner : EqTmEq Γ
      (.trans (.map Δ A δ (.substTm Δ A M θ₁)) (.symm (.resp Δ A M δ))
        (.trans (.map Δ A δ (.substTm Δ A N θ₁))
          (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
            (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
              (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁)))
          (.resp Δ A N δ)))
      (.substTmEq Δ A M N α θ₂)
      (.substTm Δ A M θ₂) (.substTm Δ A N θ₂) (.substTy Δ A θ₂) := by
    have hrm := Judge.wfTmEq_resp hA hM.wf hδ.wf
    have hrn := Judge.wfTmEq_resp hA hN.wf hδ.wf
    have hα2 := Judge.wfTmEq_substTmEq hθ₂.wf hA hα.wf
    have h1 := Judge.eqTmEq_trans_cong (.eqTm_refl (.wfTm_map hA hδ.wf hM1))
      (.eqTmEq_refl (.wfTmEq_symm hrm))
      (.eqTmEq_trans
        (.eqTmEq_trans_cong (.eqTm_refl (.wfTm_map hA hδ.wf hN1))
          (.eqTmEq_mapEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSubEq_refl hδ.wf)
            (.eqTm_refl hM1) (.eqTm_refl hN1) helim_eq)
          (.eqTmEq_refl hrn))
        (.eqTmEq_resp_nat hA hα.wf hδ.wf))
    have h2 := Judge.eqTmEq_symm (.eqTmEq_trans_assoc (.wfTmEq_symm hrm) hrm hα2)
    have h3 := Judge.eqTmEq_trans
      (.eqTmEq_trans_cong (.eqTm_refl hM2) (.eqTmEq_symm_trans hrm) (.eqTmEq_refl hα2))
      (.eqTmEq_id_trans hα2)
    exact .eqTmEq_trans h1 (.eqTmEq_trans h2 h3)
  have hmap_eq : EqTm Γ
      (.map Δ (.idTy A M N) δ (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁))
      (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂)
      (.substTy Δ (.idTy A M N) θ₂) :=
    .eqTm_trans (.eqTm_map_idTy hA hM.wf hN.wf hδ.wf hhi1_wf)
      (.eqTm_trans (.eqTm_conv (.eqTm_homIntro_cong (.eqTy_refl hA2) (.eqTm_refl hM2)
            (.eqTm_refl hN2) hinner)
          (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_idTy_subst hθ₂.wf hA hM.wf hN.wf)))
        (.eqTm_symm (.eqTm_homIntro_subst hθ₂.wf hA hα.wf)))
  have hlhs_wf := Judge.wfTmEq_conv (.wfTmEq_resp hid hhi.wf hδ.wf) (.eqCtx_refl hGp.wfCtx)
    (.eqTy_refl (.wfTy_substTy hθ₂.wf hid)) hmap_eq (.eqTm_refl hhi2.wf)
  exact canEqTmEq_of_right hG (.substTy hG hD (.idTy hD hP hM hN) hθ₂) hhi2 hhi2 hlhs_wf hrhs
    (.eqTmEq_resp_homIntro hA hα.wf hδ.wf)

/-- Induction case `eqTmEq_appEq_trans`. -/
theorem canCase_eqTmEq_appEq_trans {Γ G A B P Q f₁ f₂ f₃ a₁ a₂ a₃ α₁ α₂ β₁ β₂}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hQ : PRelTy (.ext Γ A) (extPres G Γ A P) B Q)
    (hf₁ : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f₁)
    (hf₃ : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f₃)
    (hα₁ : RedTmEquiv Γ (.pi A B) G (piFam G Γ A B P Q) α₁ f₁ f₂)
    (hα₂ : RedTmEquiv Γ (.pi A B) G (piFam G Γ A B P Q) α₂ f₂ f₃)
    (ha₁ : RedTm Γ A G P a₁) (ha₂ : RedTm Γ A G P a₂) (ha₃ : RedTm Γ A G P a₃)
    (hβ₁ : RedTmEquiv Γ A G P β₁ a₁ a₂) (hβ₂ : RedTmEquiv Γ A G P β₂ a₂ a₃) :
    CanProp (.eqTmEq Γ
      (.appEq A B f₁ f₃ a₁ a₃ (.trans f₂ α₁ α₂) (.trans a₂ β₁ β₂))
      (.trans (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂) (.app A B f₂ a₂))
        (.mapEq (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂)
          (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β₁) (.app A B f₁ a₁)) (.app A B f₂ a₂)
          (.appEq A B f₁ f₂ a₁ a₂ α₁ β₁))
        (.appEq A B f₂ f₃ a₂ a₃ α₂ β₂))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₃ (.trans a₂ β₁ β₂)) (.app A B f₁ a₁))
      (.app A B f₃ a₃) (.substTy (.ext Γ A) B (subSingle Γ A a₃))) := by
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPpi := presentedByTyFamily_pi hGp hPp hQp
  have hα := redTmEquiv_trans hGp hPpi hf₁.wf hf₃.wf hα₁ hα₂
  have hβ := redTmEquiv_trans hGp hPp ha₁.wf ha₃.wf hβ₁ hβ₂
  have hsub1 := redSub_subSingle hGp hPp ha₁; have hsub3 := redSub_subSingle hGp hPp ha₃
  have hβ1_s := wfSubEq_subEqSingle hGp.wfCtx hA ha₁.wf ha₂.wf hβ₁.wf
  have hβ2_s := wfSubEq_subEqSingle hGp.wfCtx hA ha₂.wf ha₃.wf hβ₂.wf
  have he1 : EqTm Γ
      (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂)
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β₁) (.app A B f₁ a₁)))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₃ (.trans a₂ β₁ β₂)) (.app A B f₁ a₁))
      (.substTy (.ext Γ A) B (subSingle Γ A a₃)) :=
    .eqTm_trans (.eqTm_symm (.eqTm_map_trans hB hβ1_s hβ2_s (.wfTm_app hA hB hf₁.wf ha₁.wf)))
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
        (eqSubEq_subEqSingle_trans hGp.wfCtx hA ha₁.wf ha₂.wf ha₃.wf hβ₁.wf hβ₂.wf)
        (.eqTm_refl (.wfTm_app hA hB hf₁.wf ha₁.wf)))
  have hrhs_wf := Judge.wfTmEq_conv
    (.wfTmEq_trans (.wfTmEq_mapEq hB hβ2_s (.wfTmEq_appEq hA hB hα₁.wf hβ₁.wf))
      (.wfTmEq_appEq hA hB hα₂.wf hβ₂.wf))
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hsub3.wf hB))
    he1 (.eqTm_refl (.wfTm_app hA hB hf₃.wf ha₃.wf))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hG hP) hQ hsub3)
    (redTm_map hGp (presentedByCtx_ext hGp hPp) hQp hsub1 hsub3
      (redSubEquiv_subEqSingle hGp hPp ha₁ ha₃ hβ) (redTm_app hGp hPp hQp hf₁ ha₁))
    (redTm_app hGp hPp hQp hf₃ ha₃)
    (redTmEquiv_appEq hGp hPp hQp hf₁.wf hf₃.wf ha₁ ha₃ hα hβ) hrhs_wf
    (.eqTmEq_appEq_trans hA hB hα₁.wf hα₂.wf hβ₁.wf hβ₂.wf)

/-- Induction case `eqTmEq_sndEq_trans`. -/
theorem canCase_eqTmEq_sndEq_trans {Γ G A B P Q p₁ p₂ p₃ α₁ α₂}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hQ : PRelTy (.ext Γ A) (extPres G Γ A P) B Q)
    (hp₁ : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p₁)
    (hp₂ : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p₂)
    (hp₃ : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p₃)
    (hα₁ : RedTmEquiv Γ (.sigma A B) G (sigmaFam G Γ A B P Q) α₁ p₁ p₂)
    (hα₂ : RedTmEquiv Γ (.sigma A B) G (sigmaFam G Γ A B P Q) α₂ p₂ p₃) :
    CanProp (.eqTmEq Γ (.sndEq A B p₁ p₃ (.trans p₂ α₁ α₂))
      (.trans (.map (.ext Γ A) B
          (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂)) (.snd A B p₂))
        (.mapEq (.ext Γ A) B
          (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂))
          (.map (.ext Γ A) B
            (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α₁)) (.snd A B p₁))
          (.snd A B p₂) (.sndEq A B p₁ p₂ α₁))
        (.sndEq A B p₂ p₃ α₂))
      (.map (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₁) (.fst A B p₃) (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂)))
        (.snd A B p₁))
      (.snd A B p₃) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₃)))) := by
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPsig := presentedByTyFamily_sigma hGp hPp hQp
  have hα := redTmEquiv_trans hGp hPsig hp₁.wf hp₃.wf hα₁ hα₂
  have hf1 := redTm_fst hGp hPp hQp hp₁; have hf2 := redTm_fst hGp hPp hQp hp₂
  have hf3 := redTm_fst hGp hPp hQp hp₃
  have hsub1 := redSub_subSingle hGp hPp hf1; have hsub3 := redSub_subSingle hGp hPp hf3
  have hfe1 := Judge.wfTmEq_fstEq hA hB hα₁.wf
  have hfe2 := Judge.wfTmEq_fstEq hA hB hα₂.wf
  have hfe1_s := wfSubEq_subEqSingle hGp.wfCtx hA hf1.wf hf2.wf hfe1
  have hfe2_s := wfSubEq_subEqSingle hGp.wfCtx hA hf2.wf hf3.wf hfe2
  have he1 : EqTm Γ
      (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂))
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α₁))
          (.snd A B p₁)))
      (.map (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₁) (.fst A B p₃) (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂)))
        (.snd A B p₁))
      (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₃))) :=
    .eqTm_trans (.eqTm_symm (.eqTm_map_trans hB hfe1_s hfe2_s (.wfTm_snd hA hB hp₁.wf)))
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
        (.eqSubEq_trans (eqSubEq_subEqSingle_trans hGp.wfCtx hA hf1.wf hf2.wf hf3.wf hfe1 hfe2)
          (eqSubEq_subEqSingle_cong hGp.wfCtx hA hf1.wf hf3.wf (.eqCtx_refl hGp.wfCtx)
            (.eqTy_refl hA) (.eqTm_refl hf1.wf) (.eqTm_refl hf3.wf)
            (.eqTmEq_symm (.eqTmEq_fstEq_trans hA hB hα₁.wf hα₂.wf))))
        (.eqTm_refl (.wfTm_snd hA hB hp₁.wf)))
  have hrhs_wf := Judge.wfTmEq_conv
    (.wfTmEq_trans (.wfTmEq_mapEq hB hfe2_s (.wfTmEq_sndEq hA hB hα₁.wf))
      (.wfTmEq_sndEq hA hB hα₂.wf))
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hsub3.wf hB))
    he1 (.eqTm_refl (.wfTm_snd hA hB hp₃.wf))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hG hP) hQ hsub3)
    (redTm_map hGp (presentedByCtx_ext hGp hPp) hQp hsub1 hsub3
      (redSubEquiv_subEqSingle hGp hPp hf1 hf3 (redTmEquiv_fstEq hGp hPp hQp hp₁.wf hp₃.wf hα))
      (redTm_snd hGp hPp hQp hp₁))
    (redTm_snd hGp hPp hQp hp₃)
    (redTmEquiv_sndEq hGp hPp hQp hp₁ hp₃ hα) hrhs_wf
    (.eqTmEq_sndEq_trans hA hB hα₁.wf hα₂.wf)

end

end Papers.arxiv_2308_09621
