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

public import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqSubCases
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps

/-!
# Canonicity Induction Cases for `resp` Interaction Rules

Proves the 6 `resp`-interaction `eqTmEq` cases of Theorem 27 (`arXiv:2308.09621`,
`main.tex:1137-1155`): `resp_map`, `resp_boolInd_true`, `resp_boolInd_false`, `resp_app`,
`resp_fst`, and `resp_snd`, together with shared `extEq` transitivity helpers.

## Main results

* `Papers.«arxiv-2308.09621».eqSubEq_extEq_trans_refl_right`,
  `Papers.«arxiv-2308.09621».eqSubEq_extEq_trans_refl_left`.
* `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_map`.
* `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_boolInd_true`,
  `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_boolInd_false`.
* `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_app`,
  `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_fst`,
  `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_snd`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Shared `extEq` Transitivity and `resp` + `subSingle` Helpers -/

/-- Simplifies `trans (extEq M₁ M₂ δ (refl M₂)) (extEq M₂ M₃ (refl θ₂) α)` to `extEq M₁ M₃ δ α`. -/
theorem eqSubEq_extEq_trans_refl_right {Γ Δ A θ₁ θ₂ δ M₁ M₂ M₃ α}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A)
    (hθ₂ : WfSub Γ θ₂ Δ) (hδ : WfSubEq Γ δ θ₁ θ₂ Δ)
    (hM₁ : WfTm Γ M₁ (.substTy Δ A θ₁)) (hM₂ : WfTm Γ M₂ (.substTy Δ A θ₂))
    (hM₃ : WfTm Γ M₃ (.substTy Δ A θ₂))
    (hmap12 : EqTm Γ (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂))
    (hα : WfTmEq Γ α M₂ M₃ (.substTy Δ A θ₂)) :
    EqSubEq Γ
      (.trans (.ext Δ A θ₂ M₂) (.extEq Δ A M₁ M₂ δ (.refl M₂)) (.extEq Δ A M₂ M₃ (.refl θ₂) α))
      (.extEq Δ A M₁ M₃ δ α) (.ext Δ A θ₁ M₁) (.ext Δ A θ₂ M₃) (.ext Δ A) := by
  have hA2 := Judge.wfTy_substTy hθ₂ hA
  have hrefl12 : WfTmEq Γ (.refl M₂) (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂) :=
    .wfTmEq_conv (.wfTmEq_refl hM₂) (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      (.eqTm_symm hmap12) (.eqTm_refl hM₂)
  have hα_r : WfTmEq Γ α (.map Δ A (.refl θ₂) M₂) M₃ (.substTy Δ A θ₂) :=
    .wfTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      (.eqTm_symm (.eqTm_map_refl hθ₂ hA hM₂)) (.eqTm_refl hM₃)
  have hstep1 := Judge.eqSubEq_extEq_trans hA hδ (.wfSubEq_refl hθ₂) hM₁ hM₂ hM₃ hrefl12 hα_r
  have hm1 : EqTmEq Γ (.mapEq Δ A (.refl θ₂) (.map Δ A δ M₁) M₂ (.refl M₂)) (.refl M₂)
      M₂ (.map Δ A (.refl θ₂) M₂) (.substTy Δ A θ₂) :=
    .eqTmEq_conv (.eqTmEq_mapEq_refl_sub hθ₂ hA hrefl12) (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      hmap12 (.eqTm_symm (.eqTm_map_refl hθ₂ hA hM₂))
  have hm2 : EqTmEq Γ α α (.map Δ A (.refl θ₂) M₂) M₃ (.substTy Δ A θ₂) :=
    .eqTmEq_conv (.eqTmEq_refl hα) (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      (.eqTm_symm (.eqTm_map_refl hθ₂ hA hM₂)) (.eqTm_refl hM₃)
  have htr : EqTmEq Γ (.trans (.map Δ A (.refl θ₂) M₂)
        (.mapEq Δ A (.refl θ₂) (.map Δ A δ M₁) M₂ (.refl M₂)) α) α
      M₂ M₃ (.substTy Δ A θ₂) :=
    .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_map_refl hθ₂ hA hM₂) hm1 hm2) (.eqTmEq_id_trans hα)
  have hlhs_ep : EqTm Γ (.map Δ A (.trans θ₂ δ (.refl θ₂)) M₁) M₂ (.substTy Δ A θ₂) :=
    .eqTm_trans (.eqTm_map_trans hA hδ (.wfSubEq_refl hθ₂) hM₁)
      (.eqTm_trans (.eqTm_map_refl hθ₂ hA (.wfTm_map hA hδ hM₁)) hmap12)
  exact .eqSubEq_trans hstep1
    (.eqSubEq_extEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqTm_refl hM₁) (.eqTm_refl hM₃)
      (.eqSubEq_trans_id hδ)
      (.eqTmEq_conv htr (.eqCtx_refl hΓ) (.eqTy_refl hA2) (.eqTm_symm hlhs_ep) (.eqTm_refl hM₃)))

/-- Simplifies `trans (extEq M₁ M₂ (refl θ₁) α) (extEq M₂ M₃ δ (refl M₃))` to
`extEq M₁ M₃ δ (mapEq δ α)`. -/
theorem eqSubEq_extEq_trans_refl_left {Γ Δ A θ₁ θ₂ δ M₁ M₂ M₃ α}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ) (hδ : WfSubEq Γ δ θ₁ θ₂ Δ)
    (hM₁ : WfTm Γ M₁ (.substTy Δ A θ₁)) (hM₂ : WfTm Γ M₂ (.substTy Δ A θ₁))
    (hM₃ : WfTm Γ M₃ (.substTy Δ A θ₂))
    (hα : WfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁))
    (hmap23 : EqTm Γ (.map Δ A δ M₂) M₃ (.substTy Δ A θ₂)) :
    EqSubEq Γ
      (.trans (.ext Δ A θ₁ M₂) (.extEq Δ A M₁ M₂ (.refl θ₁) α) (.extEq Δ A M₂ M₃ δ (.refl M₃)))
      (.extEq Δ A M₁ M₃ δ (.mapEq Δ A δ M₁ M₂ α)) (.ext Δ A θ₁ M₁) (.ext Δ A θ₂ M₃) (.ext Δ A) := by
  have hA1 := Judge.wfTy_substTy hθ₁ hA; have hA2 := Judge.wfTy_substTy hθ₂ hA
  have hα_r : WfTmEq Γ α (.map Δ A (.refl θ₁) M₁) M₂ (.substTy Δ A θ₁) :=
    .wfTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_refl hA1)
      (.eqTm_symm (.eqTm_map_refl hθ₁ hA hM₁)) (.eqTm_refl hM₂)
  have hrefl23 : WfTmEq Γ (.refl M₃) (.map Δ A δ M₂) M₃ (.substTy Δ A θ₂) :=
    .wfTmEq_conv (.wfTmEq_refl hM₃) (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      (.eqTm_symm hmap23) (.eqTm_refl hM₃)
  have hstep1 := Judge.eqSubEq_extEq_trans hA (.wfSubEq_refl hθ₁) hδ hM₁ hM₂ hM₃ hα_r hrefl23
  have hm1 : EqTmEq Γ (.mapEq Δ A δ (.map Δ A (.refl θ₁) M₁) M₂ α) (.mapEq Δ A δ M₁ M₂ α)
      (.map Δ A δ M₁) (.map Δ A δ M₂) (.substTy Δ A θ₂) :=
    .eqTmEq_conv
      (.eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hδ)
        (.eqTm_map_refl hθ₁ hA hM₁) (.eqTm_refl hM₂) (.eqTmEq_refl hα_r))
      (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hδ)
        (.eqTm_map_refl hθ₁ hA hM₁))
      (.eqTm_refl (.wfTm_map hA hδ hM₂))
  have hmα_c : WfTmEq Γ (.mapEq Δ A δ M₁ M₂ α) (.map Δ A δ M₁) M₃ (.substTy Δ A θ₂) :=
    .wfTmEq_conv (.wfTmEq_mapEq hA hδ hα) (.eqCtx_refl hΓ) (.eqTy_refl hA2)
      (.eqTm_refl (.wfTm_map hA hδ hM₁)) hmap23
  have htr : EqTmEq Γ (.trans (.map Δ A δ M₂)
        (.mapEq Δ A δ (.map Δ A (.refl θ₁) M₁) M₂ α) (.refl M₃))
      (.mapEq Δ A δ M₁ M₂ α) (.map Δ A δ M₁) M₃ (.substTy Δ A θ₂) :=
    .eqTmEq_trans (.eqTmEq_trans_cong hmap23 hm1 (.eqTmEq_refl hrefl23)) (.eqTmEq_trans_id hmα_c)
  have hlhs_ep : EqTm Γ (.map Δ A (.trans θ₁ (.refl θ₁) δ) M₁) (.map Δ A δ M₁)
      (.substTy Δ A θ₂) :=
    .eqTm_trans (.eqTm_map_trans hA (.wfSubEq_refl hθ₁) hδ hM₁)
      (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hδ)
        (.eqTm_map_refl hθ₁ hA hM₁))
  exact .eqSubEq_trans hstep1
    (.eqSubEq_extEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqTm_refl hM₁) (.eqTm_refl hM₃)
      (.eqSubEq_id_trans hδ)
      (.eqTmEq_conv htr (.eqCtx_refl hΓ) (.eqTy_refl hA2) (.eqTm_symm hlhs_ep) (.eqTm_refl hM₃)))

/-- General-context version of `eqTmEq_resp_substTy_id`: `resp Δ A[id] a δ ≡ resp Δ A a δ`. -/
private theorem eqTmEq_resp_substTy_id_gen {Γ Δ A a θ₁ θ₂ δ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (ha : WfTm Δ a A)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ) (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) :
    EqTmEq Γ (.resp Δ (.substTy Δ A (.id Δ)) a δ) (.resp Δ A a δ)
      (.map Δ A δ (.substTm Δ A a θ₁)) (.substTm Δ A a θ₂) (.substTy Δ A θ₂) := by
  have hAid := Judge.wfTy_substTy (.wfSub_id hΔ) hA
  have ha' : WfTm Δ a (.substTy Δ A (.id Δ)) :=
    .wfTm_conv ha (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA))
  have hcong := Judge.eqTmEq_resp_cong (.eqCtx_refl hΔ) (.eqTy_substTy_id hA)
    (.eqTm_refl ha') (.eqSubEq_refl hδ)
  have hty2 : EqTy Γ (.substTy Δ (.substTy Δ A (.id Δ)) θ₂) (.substTy Δ A θ₂) :=
    .eqTy_trans (.eqTy_substTy_comp hθ₂ (.wfSub_id hΔ) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΔ) (.eqSub_comp_id hθ₂) (.eqTy_refl hA))
  have he1 : EqTm Γ (.map Δ (.substTy Δ A (.id Δ)) δ (.substTm Δ (.substTy Δ A (.id Δ)) a θ₁))
      (.map Δ A δ (.substTm Δ A a θ₁)) (.substTy Δ (.substTy Δ A (.id Δ)) θ₂) :=
    .eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_substTy_id hA) (.eqSubEq_refl hδ)
        (.eqTm_refl (.wfTm_substTm hθ₁ hAid ha')))
      (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hδ)
          (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha hθ₁))
        (.eqCtx_refl hΓ) (.eqTy_symm hty2))
  have he2 : EqTm Γ (.substTm Δ (.substTy Δ A (.id Δ)) a θ₂) (.substTm Δ A a θ₂)
      (.substTy Δ (.substTy Δ A (.id Δ)) θ₂) :=
    .eqTm_conv (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha hθ₂) (.eqCtx_refl hΓ) (.eqTy_symm hty2)
  exact .eqTmEq_conv hcong (.eqCtx_refl hΓ) hty2 he1 he2

/-- General-context law `compEq δ (refl (subSingle Δ A a)) ≡ extEq a[θ₁] a[θ₂] δ (resp a δ)`. -/
private theorem eqSubEq_comp_subSingle_resp {Γ Δ A a θ₁ θ₂ δ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (ha : WfTm Δ a A)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ) (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) :
    EqSubEq Γ (.compEq Δ δ (.refl (subSingle Δ A a)))
      (.extEq Δ A (.substTm Δ A a θ₁) (.substTm Δ A a θ₂) δ (.resp Δ A a δ))
      (.ext Δ A θ₁ (.substTm Δ A a θ₁)) (.ext Δ A θ₂ (.substTm Δ A a θ₂)) (.ext Δ A) := by
  have ha' : WfTm Δ a (.substTy Δ A (.id Δ)) :=
    .wfTm_conv ha (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA))
  have h1 := Judge.eqSubEq_ext_compEq hδ (.wfSub_id hΔ) hA ha'
  have hc1 := Judge.eqSub_comp_id hθ₁; have hc2 := Judge.eqSub_comp_id hθ₂
  have hty1 : EqTy Γ (.substTy Δ A (.comp Δ θ₁ (.id Δ))) (.substTy Δ A θ₁) :=
    .eqTy_substTy_cong (.eqCtx_refl hΔ) hc1 (.eqTy_refl hA)
  have hty2 : EqTy Γ (.substTy Δ A (.comp Δ θ₂ (.id Δ))) (.substTy Δ A θ₂) :=
    .eqTy_substTy_cong (.eqCtx_refl hΔ) hc2 (.eqTy_refl hA)
  have he1 : EqTm Γ (.substTm Δ (.substTy Δ A (.id Δ)) a θ₁) (.substTm Δ A a θ₁)
      (.substTy Δ A (.comp Δ θ₁ (.id Δ))) :=
    .eqTm_conv (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha hθ₁) (.eqCtx_refl hΓ) (.eqTy_symm hty1)
  have he2 : EqTm Γ (.substTm Δ (.substTy Δ A (.id Δ)) a θ₂) (.substTm Δ A a θ₂)
      (.substTy Δ A (.comp Δ θ₂ (.id Δ))) :=
    .eqTm_conv (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha hθ₂) (.eqCtx_refl hΓ) (.eqTy_symm hty2)
  have hδr : EqSubEq Γ (.compEq Δ δ (.refl (.id Δ))) δ
      (.comp Δ θ₁ (.id Δ)) (.comp Δ θ₂ (.id Δ)) Δ :=
    .eqSubEq_conv (.eqSubEq_compEq_id_right hδ) (.eqCtx_refl hΓ) (.eqCtx_refl hΔ)
      (.eqSub_symm hc1) (.eqSub_symm hc2)
  have hmap_eq : EqTm Γ (.map Δ A (.compEq Δ δ (.refl (.id Δ)))
        (.substTm Δ (.substTy Δ A (.id Δ)) a θ₁))
      (.map Δ A δ (.substTm Δ A a θ₁)) (.substTy Δ A (.comp Δ θ₂ (.id Δ))) :=
    .eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hδr he1) (.eqCtx_refl hΓ)
      (.eqTy_refl (.wfTy_substTy (.wfSub_comp hθ₂ (.wfSub_id hΔ)) hA))
  have hαr : EqTmEq Γ (.resp Δ (.substTy Δ A (.id Δ)) a δ) (.resp Δ A a δ)
      (.map Δ A (.compEq Δ δ (.refl (.id Δ))) (.substTm Δ (.substTy Δ A (.id Δ)) a θ₁))
      (.substTm Δ (.substTy Δ A (.id Δ)) a θ₂) (.substTy Δ A (.comp Δ θ₂ (.id Δ))) :=
    .eqTmEq_conv (eqTmEq_resp_substTy_id_gen hΓ hΔ hA ha hθ₁ hθ₂ hδ)
      (.eqCtx_refl hΓ) (.eqTy_symm hty2)
      (.eqTm_conv (.eqTm_symm hmap_eq) (.eqCtx_refl hΓ) hty2)
      (.eqTm_symm (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha hθ₂))
  have h2 := Judge.eqSubEq_extEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) he1 he2 hδr hαr
  have h1' := Judge.eqSubEq_conv h1 (.eqCtx_refl hΓ) (.eqCtx_refl (.wfCtx_ext hΔ hA))
    (.eqSub_ext_comp hθ₁ (.wfSub_id hΔ) hA ha') (.eqSub_ext_comp hθ₂ (.wfSub_id hΔ) hA ha')
  exact .eqSubEq_conv (.eqSubEq_trans h1' h2) (.eqCtx_refl hΓ) (.eqCtx_refl (.wfCtx_ext hΔ hA))
    (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hc1 he1)
    (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hc2 he2)

/-! ### `resp_map` and `resp_boolInd` Cases -/

/-- Induction case `eqTmEq_resp_map`. -/
theorem canCase_eqTmEq_resp_map {Γ' Γ Δ G' G D A P θ₁ θ₂ σ₁ σ₂ γ δ M}
    (hG' : PRelCtx Γ' G') (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hσ₁ : RedSub Γ' Γ G' G σ₁) (hσ₂ : RedSub Γ' Γ G' G σ₂)
    (hγ : RedSubEquiv Γ' Γ G' G γ σ₁ σ₂)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M) :
    CanProp (.eqTmEq Γ' (.resp Γ (.substTy Δ A θ₂) (.map Δ A δ M) γ)
      (.mapEq Δ A (.compEq Γ (.refl σ₂) δ)
        (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ A θ₁) M σ₁))
        (.substTm Γ (.substTy Δ A θ₁) M σ₂) (.resp Γ (.substTy Δ A θ₁) M γ))
      (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁))
      (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₂) (.substTy Δ A (.comp Γ σ₂ θ₂))) := by
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hPA2 := presentedByTyFamily_substTy hGp hDp hPp hθ₂
  have hmapM := redTm_map hGp hDp hPp hθ₁ hθ₂ hδ hM
  have hM1 := redTm_substTm hGp' hGp hPA2 hσ₁ hmapM
  have hM2 := redTm_substTm hGp' hGp hPA2 hσ₂ hmapM
  have hmapG := redTm_map hGp' hGp hPA2 hσ₁ hσ₂ hγ hM1
  have hlhs_raw := redTmEquiv_resp hGp' hGp hPA2 hσ₁ hσ₂ hγ hmapM
  have hc2 := redSub_comp hGp' hDp hσ₂ hθ₂
  have hPeq2 := substTyFam_comp hGp' hGp hσ₂ hθ₂.wf (P := P)
  have hty2 := Judge.eqTy_substTy_comp hσ₂.wf hθ₂.wf hA
  have hPA2s := presentedByTyFamily_substTy hGp' hGp hPA2 hσ₂
  have he1 : RedTm Γ' (.substTy Δ A (.comp Γ σ₂ θ₂)) G' (substTyFam G' Γ' Δ P (.comp Γ σ₂ θ₂))
      (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁)) :=
    hPeq2 ▸ redTm_of_eq hGp' hPA2s hGp'.wfCtx (.wfTy_substTy hc2.wf hA) (.eqCtx_refl hGp'.wfCtx)
      hty2 hmapG (.wfTm_conv hmapG.wf (.eqCtx_refl hGp'.wfCtx) hty2) (.eqTm_refl hmapG.wf)
  have he2 : RedTm Γ' (.substTy Δ A (.comp Γ σ₂ θ₂)) G' (substTyFam G' Γ' Δ P (.comp Γ σ₂ θ₂))
      (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₂) :=
    hPeq2 ▸ redTm_of_eq hGp' hPA2s hGp'.wfCtx (.wfTy_substTy hc2.wf hA) (.eqCtx_refl hGp'.wfCtx)
      hty2 hM2 (.wfTm_conv hM2.wf (.eqCtx_refl hGp'.wfCtx) hty2) (.eqTm_refl hM2.wf)
  have hlhs : RedTmEquiv Γ' (.substTy Δ A (.comp Γ σ₂ θ₂)) G'
      (substTyFam G' Γ' Δ P (.comp Γ σ₂ θ₂))
      (.resp Γ (.substTy Δ A θ₂) (.map Δ A δ M) γ)
      (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁))
      (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₂) :=
    hPeq2 ▸ redTmEquiv_of_eq hGp' hPA2s hGp'.wfCtx (.wfTy_substTy hc2.wf hA)
      (.eqCtx_refl hGp'.wfCtx) hty2 he1.wf he2.wf (.eqTm_refl hmapG.wf) (.eqTm_refl hM2.wf)
      hlhs_raw (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp'.wfCtx) hty2 (.eqTm_refl hmapG.wf)
        (.eqTm_refl hM2.wf)) (.eqTmEq_refl hlhs_raw.wf)
  have hδ2 := Judge.wfSubEq_compEq (.wfSubEq_refl hσ₂.wf) hδ.wf
  have hrespM : WfTmEq Γ' (.resp Γ (.substTy Δ A θ₁) M γ)
      (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ A θ₁) M σ₁))
      (.substTm Γ (.substTy Δ A θ₁) M σ₂) (.substTy Δ A (.comp Γ σ₂ θ₁)) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_substTy hθ₁.wf hA) hM.wf hγ.wf) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ₂.wf hθ₁.wf hA)
      (.eqTm_refl (.wfTm_map (.wfTy_substTy hθ₁.wf hA) hγ.wf
        (.wfTm_substTm hσ₁.wf (.wfTy_substTy hθ₁.wf hA) hM.wf)))
      (.eqTm_refl (.wfTm_substTm hσ₂.wf (.wfTy_substTy hθ₁.wf hA) hM.wf))
  have hM1_c : WfTm Γ' (.substTm Γ (.substTy Δ A θ₁) M σ₁) (.substTy Δ A (.comp Γ σ₁ θ₁)) :=
    .wfTm_conv (.wfTm_substTm hσ₁.wf (.wfTy_substTy hθ₁.wf hA) hM.wf) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ₁.wf hθ₁.wf hA)
  have hmap_lhs : EqTm Γ'
      (.map Δ A (.compEq Γ (.refl σ₂) δ)
        (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ A θ₁) M σ₁)))
      (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁))
      (.substTy Δ A (.comp Γ σ₂ θ₂)) := by
    have h1 := Judge.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSubEq_refl hδ2)
      (.eqTm_map_substTy hθ₁.wf hA hγ.wf hM1_c)
    have h2 := Judge.eqTm_symm (.eqTm_map_trans hA (.wfSubEq_compEq hγ.wf (.wfSubEq_refl hθ₁.wf))
      hδ2 hM1_c)
    have hint1 : EqSubEq Γ' (.trans (.comp Γ σ₂ θ₁)
          (.compEq Γ γ (.refl θ₁)) (.compEq Γ (.refl σ₂) δ))
        (.compEq Γ γ δ) (.comp Γ σ₁ θ₁) (.comp Γ σ₂ θ₂) Δ :=
      .eqSubEq_trans (.eqSubEq_symm (.eqSubEq_compEq_interchange hγ.wf (.wfSubEq_refl hσ₂.wf)
          (.wfSubEq_refl hθ₁.wf) hδ.wf))
        (.eqSubEq_compEq_cong (.eqCtx_refl hGp.wfCtx) (.eqSubEq_trans_id hγ.wf)
          (.eqSubEq_id_trans hδ.wf))
    have hint2 : EqSubEq Γ' (.compEq Γ γ δ)
        (.trans (.comp Γ σ₁ θ₂) (.compEq Γ (.refl σ₁) δ) (.compEq Γ γ (.refl θ₂)))
        (.comp Γ σ₁ θ₁) (.comp Γ σ₂ θ₂) Δ :=
      .eqSubEq_trans (.eqSubEq_compEq_cong (.eqCtx_refl hGp.wfCtx)
          (.eqSubEq_symm (.eqSubEq_id_trans hγ.wf)) (.eqSubEq_symm (.eqSubEq_trans_id hδ.wf)))
        (.eqSubEq_compEq_interchange (.wfSubEq_refl hσ₁.wf) hγ.wf hδ.wf (.wfSubEq_refl hθ₂.wf))
    have h3 := Judge.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA)
      (.eqSubEq_trans hint1 hint2) (.eqTm_refl hM1_c)
    have h4 := Judge.eqTm_map_trans hA (.wfSubEq_compEq (.wfSubEq_refl hσ₁.wf) hδ.wf)
      (.wfSubEq_compEq hγ.wf (.wfSubEq_refl hθ₂.wf)) hM1_c
    have h5 := Judge.eqTm_symm (.eqTm_map_substTy hθ₂.wf hA hγ.wf
      (.wfTm_map hA (.wfSubEq_compEq (.wfSubEq_refl hσ₁.wf) hδ.wf) hM1_c))
    have h6 := Judge.eqTm_map_cong (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_substTy hθ₂.wf hA)) (.eqSubEq_refl hγ.wf)
      (.eqTm_conv (.eqTm_symm (.eqTm_map_subst hσ₁.wf hA hδ.wf hM.wf)) (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_symm (.eqTy_substTy_comp hσ₁.wf hθ₂.wf hA)))
    exact .eqTm_trans h1 (.eqTm_trans h2 (.eqTm_trans h3 (.eqTm_trans h4
      (.eqTm_trans h5 (.eqTm_conv h6 (.eqCtx_refl hGp'.wfCtx) hty2)))))
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_mapEq hA hδ2 hrespM) (.eqCtx_refl hGp'.wfCtx)
    (.eqTy_refl (.wfTy_substTy hc2.wf hA)) hmap_lhs
    (.eqTm_symm (.eqTm_map_subst hσ₂.wf hA hδ.wf hM.wf))
  exact canEqTmEq_of_left hG' (.substTy hG' hD hP hc2) he1 he2 hlhs hrhs_wf
    (.eqTmEq_resp_map hγ.wf hA hδ.wf hM.wf)

/-- Shared proof for `eqTmEq_resp_boolInd_true` and `eqTmEq_resp_boolInd_false`. -/
private theorem canCase_eqTmEq_resp_boolInd_aux {Γ Δ G D C Q t f b v br θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hQ : PRelTy (.ext Δ .bool) (extPres D Δ .bool (boolFam D)) C Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (ht : WfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)))
    (hf : WfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)))
    (hb : WfTm Δ b .bool)
    (hvD : RedTm Δ .bool D (boolFam D) v) (hvG : RedTm Γ .bool G (boolFam G) v)
    (hvs1 : EqTm Γ (.substTm Δ .bool v θ₁) v .bool)
    (hvs2 : EqTm Γ (.substTm Δ .bool v θ₂) v .bool)
    (hvresp : EqTmEq Γ (.resp Δ .bool v δ) (.refl v) v v .bool)
    (hbr : RedTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) D
      (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool v)) br)
    (hbr_sub : ∀ {θ}, WfSub Γ θ Δ → EqTm Γ (.substTm Δ .bool b θ) v .bool →
      EqTm Γ (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ)
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ)
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ v)))
    (hb1 : EqTm Γ (.substTm Δ .bool b θ₁) v .bool)
    (hb2 : EqTm Γ (.substTm Δ .bool b θ₂) v .bool)
    (hresp_b : EqTmEq Γ (.resp Δ .bool b δ) (.refl v) v v .bool)
    (hrule : EqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
        (.boolInd C t f b) δ)
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v))) :
    CanProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
        (.boolInd C t f b) δ)
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hQp := pRelTy_presented hQ; have hPb := presentedByTyFamily_bool hDp
  have hC := hQp.wfTy; have hbD := Judge.wfTy_bool hDp.wfCtx
  have hv_red : RedTm Γ (.substTy Δ .bool θ₂) G (substTyFam G Γ Δ (boolFam D) θ₂) v :=
    (substTyFam_bool hDp hθ₂).symm ▸ redTm_of_eq hGp (presentedByTyFamily_bool hGp) hGp.wfCtx
      (.wfTy_substTy hθ₂.wf hbD) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))
      hvG (.wfTm_conv hvG.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ₂.wf)))
      (.eqTm_refl hvG.wf)
  have hext_v2 := redSub_ext hGp hDp hPb hθ₂ hv_red
  have hsub_v := redSub_subSingle hDp hPb hvD
  have hPsub_v := presentedByTyFamily_substTy hDp (presentedByCtx_ext hDp hPb) hQp hsub_v
  have hbr1 := redTm_substTm hGp hDp hPsub_v hθ₁ hbr
  have hbr2 := redTm_substTm hGp hDp hPsub_v hθ₂ hbr
  have hmap_v := redTm_map hGp hDp hPsub_v hθ₁ hθ₂ hδ hbr1
  have hrhs_raw := redTmEquiv_resp hGp hDp hPsub_v hθ₁ hθ₂ hδ hbr
  have hty_v2 : EqTy Γ (.substTy Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) :=
    .eqTy_trans (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hbD hC hθ₂.wf hvD.wf)
      (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD) (.eqSub_refl hθ₂.wf)
          (.eqTm_conv hvs2 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))))
        (.eqTy_refl hC))
  have hPeq2 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool v)) θ₂ =
      substTyFam G Γ (.ext Δ .bool) Q (.ext Δ .bool θ₂ v) :=
    (substTyFam_comp hGp hDp hθ₂ hsub_v.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_trans (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hbD hvD.wf hθ₂.wf)
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD) (.eqSub_refl hθ₂.wf)
            (.eqTm_conv hvs2 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))))))
  have hPv2 := presentedByTyFamily_substTy hGp hDp hPsub_v hθ₂
  have he1 : RedTm Γ (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) G
      (substTyFam G Γ (.ext Δ .bool) Q (.ext Δ .bool θ₂ v))
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₁)) :=
    hPeq2 ▸ redTm_of_eq hGp hPv2 hGp.wfCtx (.wfTy_substTy hext_v2.wf hC) (.eqCtx_refl hGp.wfCtx)
      hty_v2 hmap_v (.wfTm_conv hmap_v.wf (.eqCtx_refl hGp.wfCtx) hty_v2) (.eqTm_refl hmap_v.wf)
  have he2 : RedTm Γ (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) G
      (substTyFam G Γ (.ext Δ .bool) Q (.ext Δ .bool θ₂ v))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₂) :=
    hPeq2 ▸ redTm_of_eq hGp hPv2 hGp.wfCtx (.wfTy_substTy hext_v2.wf hC) (.eqCtx_refl hGp.wfCtx)
      hty_v2 hbr2 (.wfTm_conv hbr2.wf (.eqCtx_refl hGp.wfCtx) hty_v2) (.eqTm_refl hbr2.wf)
  have hrhs : RedTmEquiv Γ (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) G
      (substTyFam G Γ (.ext Δ .bool) Q (.ext Δ .bool θ₂ v))
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₂) :=
    hPeq2 ▸ redTmEquiv_of_eq hGp hPv2 hGp.wfCtx (.wfTy_substTy hext_v2.wf hC)
      (.eqCtx_refl hGp.wfCtx) hty_v2 he1.wf he2.wf (.eqTm_refl hmap_v.wf) (.eqTm_refl hbr2.wf)
      hrhs_raw (.wfTmEq_conv hrhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_v2 (.eqTm_refl hmap_v.wf)
        (.eqTm_refl hbr2.wf)) (.eqTmEq_refl hrhs_raw.wf)
  have hty_b2 : EqTy Γ (.substTy Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) :=
    .eqTy_trans (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hbD hC hθ₂.wf hb)
      (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD) (.eqSub_refl hθ₂.wf)
          (.eqTm_conv hb2 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))))
        (.eqTy_refl hC))
  have hsub_b_eq : EqSubEq Γ (.compEq Δ δ (.refl (subSingle Δ .bool b)))
      (.compEq Δ δ (.refl (subSingle Δ .bool v)))
      (.ext Δ .bool θ₁ (.substTm Δ .bool b θ₁)) (.ext Δ .bool θ₂ (.substTm Δ .bool b θ₂))
      (.ext Δ .bool) := by
    have h1 := eqSubEq_comp_subSingle_resp hGp.wfCtx hDp.wfCtx hbD hb hθ₁.wf hθ₂.wf hδ.wf
    have h2 := eqSubEq_comp_subSingle_resp hGp.wfCtx hDp.wfCtx hbD hvD.wf hθ₁.wf hθ₂.wf hδ.wf
    have hb1' : EqTm Γ (.substTm Δ .bool b θ₁) (.substTm Δ .bool v θ₁) (.substTy Δ .bool θ₁) :=
      .eqTm_conv (.eqTm_trans hb1 (.eqTm_symm hvs1)) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_symm (.eqTy_bool_subst hθ₁.wf))
    have hb2' : EqTm Γ (.substTm Δ .bool b θ₂) (.substTm Δ .bool v θ₂) (.substTy Δ .bool θ₂) :=
      .eqTm_conv (.eqTm_trans hb2 (.eqTm_symm hvs2)) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))
    have hr_bv : EqTmEq Γ (.resp Δ .bool b δ) (.resp Δ .bool v δ)
        (.map Δ .bool δ (.substTm Δ .bool b θ₁)) (.substTm Δ .bool b θ₂) (.substTy Δ .bool θ₂) :=
      .eqTmEq_conv (.eqTmEq_trans hresp_b (.eqTmEq_symm hvresp)) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))
        (.eqTm_symm (.eqTm_trans (.eqTm_map_bool hδ.wf (.wfTm_conv (.wfTm_substTm hθ₁.wf hbD hb)
          (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ₁.wf))) hb1))
        (.eqTm_symm hb2)
    have hmid := Judge.eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD)
      hb1' hb2' (.eqSubEq_refl hδ.wf) hr_bv
    have h2_c := Judge.eqSubEq_conv (.eqSubEq_symm h2) (.eqCtx_refl hGp.wfCtx)
      (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
      (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD) (.eqSub_refl hθ₁.wf)
        (.eqTm_symm hb1'))
      (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD) (.eqSub_refl hθ₂.wf)
        (.eqTm_symm hb2'))
    exact .eqSubEq_trans h1 (.eqSubEq_trans hmid h2_c)
  have hbi_wf := Judge.wfTm_boolInd hC ht hf hb
  have hbi1_wf := Judge.wfTm_substTm hθ₁.wf
    (.wfTy_substTy (wfSub_subSingle hDp.wfCtx hbD hb) hC) hbi_wf
  have hmap_bv : EqTm Γ
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ₁))
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₁))
      (.substTy Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) θ₂) := by
    have hms1 := Judge.eqTm_map_substTy (wfSub_subSingle hDp.wfCtx hbD hb) hC hδ.wf
      (.wfTm_conv hbi1_wf (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_comp hθ₁.wf (wfSub_subSingle hDp.wfCtx hbD hb) hC))
    have hms2 := Judge.eqTm_map_substTy hsub_v.wf hC hδ.wf
      (.wfTm_conv hbr1.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hsub_v.wf hC))
    have hcomp_b1 := eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hbD hb hθ₁.wf
    have hcomp_b2 := eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hbD hb hθ₂.wf
    have hcomp_v2 := eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hbD hvD.wf hθ₂.wf
    have hmid := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD)) (.eqTy_refl hC)
      (.eqSubEq_conv hsub_b_eq (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_symm hcomp_b1) (.eqSub_symm hcomp_b2))
      (.eqTm_conv (hbr_sub hθ₁.wf hb1) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
          (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD)
            (.eqSub_refl hθ₁.wf) (.eqTm_conv (.eqTm_symm hb1) (.eqCtx_refl hGp.wfCtx)
              (.eqTy_symm (.eqTy_bool_subst hθ₁.wf)))) (.eqSub_symm hcomp_b1)) (.eqTy_refl hC)))
    have hty_mb : EqTy Γ (.substTy (.ext Δ .bool) C (.comp Δ θ₂ (subSingle Δ .bool b)))
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) :=
      .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_trans hcomp_b2 (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD)
          (.eqSub_refl hθ₂.wf) (.eqTm_conv hb2 (.eqCtx_refl hGp.wfCtx)
            (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))))) (.eqTy_refl hC)
    have hty_mv : EqTy Γ (.substTy (.ext Δ .bool) C (.comp Δ θ₂ (subSingle Δ .bool v)))
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) :=
      .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_trans hcomp_v2 (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD)
          (.eqSub_refl hθ₂.wf) (.eqTm_conv hvs2 (.eqCtx_refl hGp.wfCtx)
            (.eqTy_symm (.eqTy_bool_subst hθ₂.wf))))) (.eqTy_refl hC)
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv hms1 (.eqCtx_refl hGp.wfCtx) hty_mb)
        (.eqTm_trans (.eqTm_conv hmid (.eqCtx_refl hGp.wfCtx) hty_mb)
          (.eqTm_symm (.eqTm_conv hms2 (.eqCtx_refl hGp.wfCtx) hty_mv))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_b2)
  have hlhs_wf : WfTmEq Γ
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ v)) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_substTy (wfSub_subSingle hDp.wfCtx hbD hb) hC) hbi_wf hδ.wf)
      (.eqCtx_refl hGp.wfCtx) hty_b2 hmap_bv
      (.eqTm_conv (hbr_sub hθ₂.wf hb2) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_b2))
  exact canEqTmEq_of_right hG (.substTy hG (.ext hD (.bool hD)) hQ hext_v2) he1 he2 hlhs_wf hrhs
    hrule

/-- Helper: substituting `boolInd C t f b` along `θ` when `b[θ] ≡ v` equals `br[θ]`. -/
private theorem eqTm_boolInd_subst_branch {Γ Δ C t f b v br θ} (sel : RawTm → RawTm → RawTm)
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hC : WfTy (.ext Δ .bool) C)
    (ht : WfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)))
    (hf : WfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)))
    (hb : WfTm Δ b .bool) (hθ : WfSub Γ θ Δ)
    (hvG : WfTm Γ v .bool) (hbr_eq : ∀ {C' t' f'}, WfTy (.ext Γ .bool) C' →
      WfTm Γ t' (.substTy (.ext Γ .bool) C' (subSingle Γ .bool .true)) →
      WfTm Γ f' (.substTy (.ext Γ .bool) C' (subSingle Γ .bool .false)) →
      EqTm Γ (.boolInd C' t' f' v) (sel t' f') (.substTy (.ext Γ .bool) C' (subSingle Γ .bool v)))
    (hbr_sel : sel (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ)
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ) =
      .substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ)
    (hbv : EqTm Γ (.substTm Δ .bool b θ) v .bool) :
    EqTm Γ (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ)
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) br θ)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ v)) := by
  have hbD := Judge.wfTy_bool hΔ; have hbG := Judge.wfTy_bool hΓ
  have hlift_b : WfSub (.ext Γ .bool) (liftSub Γ Δ .bool θ) (.ext Δ .bool) :=
    .wfSub_conv (wfSub_liftSub hΓ hbD hθ)
      (.eqCtx_ext (.eqCtx_refl hΓ) (.eqTy_bool_subst hθ)) (.eqCtx_refl (.wfCtx_ext hΔ hbD))
  have hC' : WfTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ)) :=
    .wfTy_substTy hlift_b hC
  have hbranch : ∀ {w : RawTm} (hwD : WfTm Δ w .bool) (hwG : WfTm Γ w .bool)
      (hws : EqTm Γ (.substTm Δ .bool w θ) w .bool) {m : RawTm}
      (hm : WfTm Δ m (.substTy (.ext Δ .bool) C (subSingle Δ .bool w))),
      WfTm Γ (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool w)) m θ)
        (.substTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
          (subSingle Γ .bool w)) := fun {w} hwD hwG hws {m} hm ↦ by
    have hw' : WfTm Γ w (.substTy Δ .bool θ) :=
      .wfTm_conv hwG (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hθ))
    exact .wfTm_conv (.wfTm_substTm hθ (.wfTy_substTy (wfSub_subSingle hΔ hbD hwD) hC) hm)
      (.eqCtx_refl hΓ)
      (.eqTy_trans (eqTy_substTy_subSingle_subst hΓ hΔ hbD hC hθ hwD)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΔ hbD))
            (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hbD) (.eqSub_refl hθ)
              (.eqTm_conv hws (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hθ))))
            (.eqTy_refl hC))
          (.eqTy_trans (.eqTy_symm (eqTy_substTy_subSingle_liftSub hΓ hΔ hbD hC hθ hw'))
            (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hΓ) (.eqTy_bool_subst hθ))
              (eqSub_subSingle_cong hΓ (.wfTy_substTy hθ hbD) (.eqCtx_refl hΓ)
                (.eqTy_bool_subst hθ) (.eqTm_refl hw'))
              (.eqTy_refl (.wfTy_substTy (wfSub_liftSub hΓ hbD hθ) hC))))))
  have ht' := hbranch (.wfTm_true hΔ) (.wfTm_true hΓ) (.eqTm_true_subst hθ) ht
  have hf' := hbranch (.wfTm_false hΔ) (.wfTm_false hΓ) (.eqTm_false_subst hθ) hf
  have hty_b : EqTy Γ (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ)))
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ v)) :=
    .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΔ hbD))
      (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hbD) (.eqSub_refl hθ)
        (.eqTm_conv hbv (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hθ)))) (.eqTy_refl hC)
  have hty_v : EqTy Γ (.substTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
      (subSingle Γ .bool v)) (.substTy (.ext Δ .bool) C (.ext Δ .bool θ v)) :=
    .eqTy_trans (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hθ)))
        (eqSub_subSingle_cong hΓ hbG (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hθ))
          (.eqTm_refl hvG)) (.eqTy_refl hC'))
      (eqTy_substTy_subSingle_liftSub hΓ hΔ hbD hC hθ
        (.wfTm_conv hvG (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hθ))))
  have hty_bi : EqTy Γ (.substTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
      (subSingle Γ .bool (.substTm Δ .bool b θ)))
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ v)) :=
    .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hbG))
      (eqSub_subSingle_cong hΓ hbG (.eqCtx_refl hΓ) (.eqTy_refl hbG) hbv) (.eqTy_refl hC')) hty_v
  have h1 := Judge.eqTm_boolInd_subst hθ hC ht hf hb
  have h2 := Judge.eqTm_boolInd_cong (.eqTy_refl hC') (.eqTm_refl ht') (.eqTm_refl hf') hbv
  have h3 := hbr_eq hC' ht' hf'
  rw [← hbr_sel]
  exact .eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hΓ) hty_b)
    (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hΓ) hty_bi) (.eqTm_conv h3 (.eqCtx_refl hΓ) hty_v))

/-- Induction case `eqTmEq_resp_boolInd_true`. -/
theorem canCase_eqTmEq_resp_boolInd_true {Γ Δ G D C Q t f b θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hQ : PRelTy (.ext Δ .bool) (extPres D Δ .bool (boolFam D)) C Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (ht : RedTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) D
      (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool .true)) t)
    (hf : WfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)))
    (hb : WfTm Δ b .bool)
    (hb1 : EqTm Γ (.substTm Δ .bool b θ₁) .true .bool)
    (hb2 : EqTm Γ (.substTm Δ .bool b θ₂) .true .bool)
    (hresp : EqTmEq Γ (.resp Δ .bool b δ) (.refl .true) .true .true .bool) :
    CanProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
        (.boolInd C t f b) δ)
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .true))) :=
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hC := (pRelTy_presented hQ).wfTy
  canCase_eqTmEq_resp_boolInd_aux hG hD hQ hθ₁ hθ₂ hδ ht.wf hf hb
    (redTm_true hDp) (redTm_true hGp) (.eqTm_true_subst hθ₁.wf) (.eqTm_true_subst hθ₂.wf)
    (.eqTmEq_resp_true hδ.wf) ht
    (fun hθ hbv ↦ eqTm_boolInd_subst_branch (fun x _ ↦ x) hGp.wfCtx hDp.wfCtx hC ht.wf hf hb hθ
      (.wfTm_true hGp.wfCtx) (fun hC' ht' hf' ↦ .eqTm_boolInd_true hC' ht' hf') rfl hbv)
    hb1 hb2 hresp (.eqTmEq_resp_boolInd_true hδ.wf hC ht.wf hf hb hb1 hb2 hresp)

/-- Induction case `eqTmEq_resp_boolInd_false`. -/
theorem canCase_eqTmEq_resp_boolInd_false {Γ Δ G D C Q t f b θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hQ : PRelTy (.ext Δ .bool) (extPres D Δ .bool (boolFam D)) C Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (ht : WfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)))
    (hf : RedTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) D
      (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool .false)) f)
    (hb : WfTm Δ b .bool)
    (hb1 : EqTm Γ (.substTm Δ .bool b θ₁) .false .bool)
    (hb2 : EqTm Γ (.substTm Δ .bool b θ₂) .false .bool)
    (hresp : EqTmEq Γ (.resp Δ .bool b δ) (.refl .false) .false .false .bool) :
    CanProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
        (.boolInd C t f b) δ)
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .false))) :=
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hC := (pRelTy_presented hQ).wfTy
  canCase_eqTmEq_resp_boolInd_aux hG hD hQ hθ₁ hθ₂ hδ ht hf.wf hb
    (redTm_false hDp) (redTm_false hGp) (.eqTm_false_subst hθ₁.wf) (.eqTm_false_subst hθ₂.wf)
    (.eqTmEq_resp_false hδ.wf) hf
    (fun hθ hbv ↦ eqTm_boolInd_subst_branch (fun _ y ↦ y) hGp.wfCtx hDp.wfCtx hC ht hf.wf hb hθ
      (.wfTm_false hGp.wfCtx) (fun hC' ht' hf' ↦ .eqTm_boolInd_false hC' ht' hf') rfl hbv)
    hb1 hb2 hresp (.eqTmEq_resp_boolInd_false hδ.wf hC ht hf.wf hb hb1 hb2 hresp)

/-! ### `resp_app`, `resp_fst`, and `resp_snd` Cases -/

/-- Induction case `eqTmEq_resp_app`. -/
theorem canCase_eqTmEq_resp_app {Γ Δ G D A B P Q f a θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hf : RedTm Δ (.pi A B) D (piFam D Δ A B P Q) f) (ha : RedTm Δ A D P a)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ
      (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) δ)
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁)) (.substTm Δ (.pi A B) f θ₂)
        (.map Δ A δ (.substTm Δ A a θ₁)) (.substTm Δ A a θ₂)
        (.resp Δ (.pi A B) f δ) (.resp Δ A a δ))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hDext := presentedByCtx_ext hDp hPp
  have ha1 := redTm_substTm hGp hDp hPp hθ₁ ha; have ha2 := redTm_substTm hGp hDp hPp hθ₂ ha
  have hext2 := redSub_ext hGp hDp hPp hθ₂ ha2
  have hsub := redSub_subSingle hDp hPp ha
  have hPsub := presentedByTyFamily_substTy hDp hDext hQp hsub
  have happ := redTm_app hDp hPp hQp hf ha
  have happ1 := redTm_substTm hGp hDp hPsub hθ₁ happ
  have happ2 := redTm_substTm hGp hDp hPsub hθ₂ happ
  have hmap1 := redTm_map hGp hDp hPsub hθ₁ hθ₂ hδ happ1
  have hlhs_raw := redTmEquiv_resp hGp hDp hPsub hθ₁ hθ₂ hδ happ
  have hPeq2 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a)) θ₂ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A a θ₂)) :=
    (substTyFam_comp hGp hDp hθ₂ hsub.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha.wf hθ₂.wf))
  have hty2 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf ha.wf
  have hPsub2 := presentedByTyFamily_substTy hGp hDp hPsub hθ₂
  have he1 : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A a θ₂)))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁)) :=
    hPeq2 ▸ redTm_of_eq hGp hPsub2 hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx)
      hty2 hmap1 (.wfTm_conv hmap1.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl hmap1.wf)
  have he2 : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A a θ₂)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₂) :=
    hPeq2 ▸ redTm_of_eq hGp hPsub2 hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx)
      hty2 happ2 (.wfTm_conv happ2.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl happ2.wf)
  have hlhs : RedTmEquiv Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A a θ₂)))
      (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) δ)
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₂) :=
    hPeq2 ▸ redTmEquiv_of_eq hGp hPsub2 hGp.wfCtx (.wfTy_substTy hext2.wf hB)
      (.eqCtx_refl hGp.wfCtx) hty2 he1.wf he2.wf (.eqTm_refl hmap1.wf) (.eqTm_refl happ2.wf)
      hlhs_raw (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty2 (.eqTm_refl hmap1.wf)
        (.eqTm_refl happ2.wf)) (.eqTmEq_refl hlhs_raw.wf)
  have hlift1 := wfSub_liftSub hGp.wfCtx hA hθ₁.wf
  have hlift2 := wfSub_liftSub hGp.wfCtx hA hθ₂.wf
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA; have hB2 := Judge.wfTy_substTy hlift2 hB
  have hrf : WfTmEq Γ (.resp Δ (.pi A B) f δ)
      (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁)) (.substTm Δ (.pi A B) f θ₂)
      (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_pi hA hB) hf.wf hδ.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_pi_subst hθ₂.wf hA hB)
      (.eqTm_refl (.wfTm_map (.wfTy_pi hA hB) hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hf.wf)))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_pi hA hB) hf.wf))
  have hra := Judge.wfTmEq_resp hA ha.wf hδ.wf
  set ma1 : RawTm := .map Δ A δ (.substTm Δ A a θ₁)
  set sma1 : RawTm := .map Δ A (.symm δ) ma1
  have hma1 : WfTm Γ ma1 (.substTy Δ A θ₂) := .wfTm_map hA hδ.wf ha1.wf
  have hsma1 : WfTm Γ sma1 (.substTy Δ A θ₁) := .wfTm_map hA (.wfSubEq_symm hδ.wf) hma1
  have hmf1 : WfTm Γ (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁))
      (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTm_conv (.wfTm_map (.wfTy_pi hA hB) hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hf.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB)
  have hty_lift := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf ha2.wf
  have hrhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subEqSingle Γ (.substTy Δ A θ₂) ma1 (.substTm Δ A a θ₂) (.resp Δ A a δ))
        (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁)) ma1))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂))) := by
    have h1 := eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf
      hma1 ha2.wf hra (.wfTm_app hA2 hB2 hmf1 hma1)
    have hra_r : WfTmEq Γ (.resp Δ A a δ) (.map Δ A (.refl θ₂) ma1) (.substTm Δ A a θ₂)
        (.substTy Δ A θ₂) :=
      .wfTmEq_conv hra (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_refl hθ₂.wf hA hma1)) (.eqTm_refl ha2.wf)
    have h2 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_refl (.wfSubEq_extEq hA (.wfSubEq_refl hθ₂.wf) hma1 ha2.wf hra_r))
      (.eqTm_map_pi_app hA hB hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hf.wf) hma1)
    have ha1_back : EqTm Γ sma1 (.substTm Δ A a θ₁) (.substTy Δ A θ₁) :=
      eqTm_map_symm_map hDp.wfCtx hA hθ₁.wf hδ.wf ha1.wf
    have hf1_pi : WfTm Γ (.substTm Δ (.pi A B) f θ₁)
        (.pi (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
      .wfTm_conv (.wfTm_substTm hθ₁.wf (.wfTy_pi hA hB) hf.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_pi_subst hθ₁.wf hA hB)
    have happ_back : EqTm Γ
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (.substTm Δ (.pi A B) f θ₁) sma1)
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁)
        (.substTy (.ext Δ A) B (.ext Δ A θ₁ (.substTm Δ A a θ₁))) :=
      .eqTm_trans (.eqTm_conv (.eqTm_app_cong (.eqTy_refl (.wfTy_substTy hθ₁.wf hA))
            (.eqTy_refl (.wfTy_substTy hlift1 hB)) (.eqTm_refl hf1_pi) ha1_back)
          (.eqCtx_refl hGp.wfCtx)
          (.eqTy_trans (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hsma1)
            (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
              (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₁.wf)
                ha1_back) (.eqTy_refl hB))))
        (.eqTm_symm (.eqTm_app_subst hθ₁.wf hA hB hf.wf ha.wf))
    have hext_back : WfSubEq Γ (.extEq Δ A sma1 ma1 δ (.refl ma1))
        (.ext Δ A θ₁ sma1) (.ext Δ A θ₂ ma1) (.ext Δ A) :=
      .wfSubEq_extEq hA hδ.wf hsma1 hma1
        (.wfTmEq_conv (.wfTmEq_refl hma1) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf hma1)) (.eqTm_refl hma1))
    have happ1_m : WfTm Γ (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
        (.substTm Δ (.pi A B) f θ₁) sma1) (.substTy (.ext Δ A) B (.ext Δ A θ₁ sma1)) :=
      .wfTm_conv (.wfTm_app (.wfTy_substTy hθ₁.wf hA) (.wfTy_substTy hlift1 hB) hf1_pi hsma1)
        (.eqCtx_refl hGp.wfCtx)
        (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hsma1)
    have h3 := Judge.eqTm_symm (.eqTm_map_trans hB hext_back
      (.wfSubEq_extEq hA (.wfSubEq_refl hθ₂.wf) hma1 ha2.wf hra_r) happ1_m)
    have hsub_tr1 := eqSubEq_extEq_trans_refl_right hGp.wfCtx hDp.wfCtx hA hθ₂.wf hδ.wf
      hsma1 hma1 ha2.wf (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf hma1) hra
    have hsub_tr2 : EqSubEq Γ (.extEq Δ A sma1 (.substTm Δ A a θ₂) δ (.resp Δ A a δ))
        (.extEq Δ A (.substTm Δ A a θ₁) (.substTm Δ A a θ₂) δ (.resp Δ A a δ))
        (.ext Δ A θ₁ sma1) (.ext Δ A θ₂ (.substTm Δ A a θ₂)) (.ext Δ A) :=
      .eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) ha1_back (.eqTm_refl ha2.wf)
        (.eqSubEq_refl hδ.wf)
        (.eqTmEq_conv (.eqTmEq_refl hra) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf hma1)) (.eqTm_refl ha2.wf))
    have h4 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_trans hsub_tr1 hsub_tr2)
      (.eqTm_conv happ_back (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₁.wf)
            (.eqTm_symm ha1_back)) (.eqTy_refl hB)))
    have hcomp2 := eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha.wf hθ₂.wf
    have h5 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_symm (eqSubEq_comp_subSingle_resp hGp.wfCtx hDp.wfCtx hA ha.wf hθ₁.wf hθ₂.wf hδ.wf))
      (.eqTm_refl (.wfTm_conv happ1.wf (.eqCtx_refl hGp.wfCtx)
        (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf ha.wf)))
    have h6 := Judge.eqTm_symm (.eqTm_map_substTy hsub.wf hB hδ.wf
      (.wfTm_conv happ1.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hsub.wf hB)))
    exact .eqTm_trans h1 (.eqTm_trans h2 (.eqTm_trans h3 (.eqTm_trans h4
      (.eqTm_trans h5 (.eqTm_conv h6 (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) hcomp2 (.eqTy_refl hB)))))))
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_appEq hA2 hB2 hrf hra)
    (.eqCtx_refl hGp.wfCtx) hty_lift
    (.eqTm_conv hrhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_lift))
    (.eqTm_conv (.eqTm_symm (.eqTm_app_subst hθ₂.wf hA hB hf.wf ha.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_lift))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hD hP) hQ hext2) he1 he2 hlhs hrhs_wf
    (.eqTmEq_resp_app hA hB hf.wf ha.wf hδ.wf)

/-- Induction case `eqTmEq_resp_fst`. -/
theorem canCase_eqTmEq_resp_fst {Γ Δ G D A B P Q p θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hp : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ (.resp Δ A (.fst A B p) δ)
      (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
        (.resp Δ (.sigma A B) p δ))
      (.map Δ A δ (.substTm Δ A (.fst A B p) θ₁))
      (.substTm Δ A (.fst A B p) θ₂) (.substTy Δ A θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hfst := redTm_fst hDp hPp hQp hp
  have hf1 := redTm_substTm hGp hDp hPp hθ₁ hfst
  have hf2 := redTm_substTm hGp hDp hPp hθ₂ hfst
  have hmap1 := redTm_map hGp hDp hPp hθ₁ hθ₂ hδ hf1
  have hlhs := redTmEquiv_resp hGp hDp hPp hθ₁ hθ₂ hδ hfst
  have hlift2 := wfSub_liftSub hGp.wfCtx hA hθ₂.wf
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA; have hB2 := Judge.wfTy_substTy hlift2 hB
  have hrp : WfTmEq Γ (.resp Δ (.sigma A B) p δ)
      (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
      (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_sigma hA hB) hp.wf hδ.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ₂.wf hA hB)
      (.eqTm_refl (.wfTm_map (.wfTy_sigma hA hB) hδ.wf
        (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf)))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_sigma hA hB) hp.wf))
  have hrhs_e1 : EqTm Γ
      (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)))
      (.map Δ A δ (.substTm Δ A (.fst A B p) θ₁)) (.substTy Δ A θ₂) :=
    .eqTm_trans (.eqTm_map_sigma_fst hA hB hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf))
      (.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSubEq_refl hδ.wf)
        (.eqTm_symm (.eqTm_fst_subst hθ₁.wf hA hB hp.wf)))
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_fstEq hA2 hB2 hrp) (.eqCtx_refl hGp.wfCtx)
    (.eqTy_refl hA2) hrhs_e1 (.eqTm_symm (.eqTm_fst_subst hθ₂.wf hA hB hp.wf))
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ₂) hmap1 hf2 hlhs hrhs_wf
    (.eqTmEq_resp_fst hA hB hp.wf hδ.wf)

/-- Induction case `eqTmEq_resp_snd`. -/
theorem canCase_eqTmEq_resp_snd {Γ Δ G D A B P Q p θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hp : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ
      (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) δ)
      (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
        (.resp Δ (.sigma A B) p δ))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hDext := presentedByCtx_ext hDp hPp
  have hfst := redTm_fst hDp hPp hQp hp; have hsnd := redTm_snd hDp hPp hQp hp
  have hf1 := redTm_substTm hGp hDp hPp hθ₁ hfst; have hf2 := redTm_substTm hGp hDp hPp hθ₂ hfst
  have hext2 := redSub_ext hGp hDp hPp hθ₂ hf2
  have hsub := redSub_subSingle hDp hPp hfst
  have hPsub := presentedByTyFamily_substTy hDp hDext hQp hsub
  have hs1 := redTm_substTm hGp hDp hPsub hθ₁ hsnd
  have hs2 := redTm_substTm hGp hDp hPsub hθ₂ hsnd
  have hmap1 := redTm_map hGp hDp hPsub hθ₁ hθ₂ hδ hs1
  have hlhs_raw := redTmEquiv_resp hGp hDp hPsub hθ₁ hθ₂ hδ hsnd
  have hPeq2 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A (.fst A B p))) θ₂ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)) :=
    (substTyFam_comp hGp hDp hθ₂ hsub.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hfst.wf hθ₂.wf))
  have hty2 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf hfst.wf
  have hPsub2 := presentedByTyFamily_substTy hGp hDp hPsub hθ₂
  have he1 : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁)) :=
    hPeq2 ▸ redTm_of_eq hGp hPsub2 hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx)
      hty2 hmap1 (.wfTm_conv hmap1.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl hmap1.wf)
  have he2 : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₂) :=
    hPeq2 ▸ redTm_of_eq hGp hPsub2 hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx)
      hty2 hs2 (.wfTm_conv hs2.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl hs2.wf)
  have hlhs : RedTmEquiv Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)))
      (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) δ)
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₂) :=
    hPeq2 ▸ redTmEquiv_of_eq hGp hPsub2 hGp.wfCtx (.wfTy_substTy hext2.wf hB)
      (.eqCtx_refl hGp.wfCtx) hty2 he1.wf he2.wf (.eqTm_refl hmap1.wf) (.eqTm_refl hs2.wf)
      hlhs_raw (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty2 (.eqTm_refl hmap1.wf)
        (.eqTm_refl hs2.wf)) (.eqTmEq_refl hlhs_raw.wf)
  have hlift1 := wfSub_liftSub hGp.wfCtx hA hθ₁.wf
  have hlift2 := wfSub_liftSub hGp.wfCtx hA hθ₂.wf
  have hA1 := Judge.wfTy_substTy hθ₁.wf hA; have hB1 := Judge.wfTy_substTy hlift1 hB
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA; have hB2 := Judge.wfTy_substTy hlift2 hB
  have hp1_s : WfTm Γ (.substTm Δ (.sigma A B) p θ₁)
      (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTm_conv (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ₁.wf hA hB)
  have hp2_s : WfTm Γ (.substTm Δ (.sigma A B) p θ₂)
      (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTm_conv (.wfTm_substTm hθ₂.wf (.wfTy_sigma hA hB) hp.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ₂.wf hA hB)
  have hmp1_s : WfTm Γ (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁))
      (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTm_conv
      (.wfTm_map (.wfTy_sigma hA hB) hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB)
  have hrp : WfTmEq Γ (.resp Δ (.sigma A B) p δ)
      (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
      (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_sigma hA hB) hp.wf hδ.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ₂.wf hA hB)
      (.eqTm_refl (.wfTm_map (.wfTy_sigma hA hB) hδ.wf
        (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf)))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_sigma hA hB) hp.wf))
  have hty_snd : EqTy Γ
      (.substTy (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.substTm Δ (.sigma A B) p θ₂))))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))) :=
    .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA2))
        (eqSub_subSingle_cong hGp.wfCtx hA2 (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_fst_subst hθ₂.wf hA hB hp.wf))) (.eqTy_refl hB2))
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf hf2.wf)
  have hf_m1 := Judge.wfTm_fst hA2 hB2 hmp1_s
  have hf_p2 := Judge.wfTm_fst hA2 hB2 hp2_s
  have hfe_rp := Judge.wfTmEq_fstEq hA2 hB2 hrp
  set mf1 : RawTm := .map Δ A δ (.substTm Δ A (.fst A B p) θ₁)
  have hmf1 : WfTm Γ mf1 (.substTy Δ A θ₂) := .wfTm_map hA hδ.wf hf1.wf
  have hf_m1_eq : EqTm Γ
      (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)))
      mf1 (.substTy Δ A θ₂) :=
    .eqTm_trans (.eqTm_map_sigma_fst hA hB hδ.wf (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf))
      (.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSubEq_refl hδ.wf)
        (.eqTm_symm (.eqTm_fst_subst hθ₁.wf hA hB hp.wf)))
  have hrfst := Judge.wfTmEq_resp hA hfst.wf hδ.wf
  have hrhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subEqSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)))
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.substTm Δ (.sigma A B) p θ₂))
          (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
            (.resp Δ (.sigma A B) p δ)))
        (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁))))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))) := by
    have h1 := eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf
      hf_m1 hf_p2 hfe_rp (.wfTm_snd hA2 hB2 hmp1_s)
    have hty_p2 : EqTy Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.substTm Δ (.sigma A B) p θ₂))))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))) :=
      .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
          (.eqTm_symm (.eqTm_fst_subst hθ₂.wf hA hB hp.wf))) (.eqTy_refl hB)
    have hfe_eq := Judge.eqTmEq_symm (.eqTmEq_resp_fst hA hB hp.wf hδ.wf)
    have hext_fe : EqSubEq Γ
        (.extEq Δ A
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)))
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.substTm Δ (.sigma A B) p θ₂))
          (.refl θ₂)
          (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
            (.resp Δ (.sigma A B) p δ)))
        (.extEq Δ A mf1 (.substTm Δ A (.fst A B p) θ₂) (.refl θ₂) (.resp Δ A (.fst A B p) δ))
        (.ext Δ A θ₂ (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁))))
        (.ext Δ A θ₂ (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.substTm Δ (.sigma A B) p θ₂))) (.ext Δ A) :=
      .eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) hf_m1_eq
        (.eqTm_symm (.eqTm_fst_subst hθ₂.wf hA hB hp.wf))
        (.eqSubEq_refl (.wfSubEq_refl hθ₂.wf))
        (.eqTmEq_conv hfe_eq (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_trans (.eqTm_map_refl hθ₂.wf hA hf_m1) hf_m1_eq))
          (.eqTm_fst_subst hθ₂.wf hA hB hp.wf))
    set fst1 : RawTm := .fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
      (.substTm Δ (.sigma A B) p θ₁)
    set mfst1 : RawTm := .map Δ A δ fst1
    have hfst1_w : WfTm Γ fst1 (.substTy Δ A θ₁) := .wfTm_fst hA1 hB1 hp1_s
    have hmfst1_w : WfTm Γ mfst1 (.substTy Δ A θ₂) := .wfTm_map hA hδ.wf hfst1_w
    have hsnd_p1_eq : EqTm Γ
        (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)))
        (.map (.ext Δ A) B (.extEq Δ A (.substTm Δ A (.fst A B p) θ₁) mf1 δ (.refl mf1))
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf1)) := by
      have hm_snd := Judge.eqTm_map_sigma_snd hA hB hδ.wf
        (.wfTm_substTm hθ₁.wf (.wfTy_sigma hA hB) hp.wf)
      have hfs1 := Judge.eqTm_symm (.eqTm_fst_subst hθ₁.wf hA hB hp.wf)
      have hmfs1 := Judge.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA)
        (.eqSubEq_refl hδ.wf) hfs1
      have hext_c := Judge.eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA)
        hfs1 hmfs1 (.eqSubEq_refl hδ.wf)
        (.eqTmEq_conv (.eqTmEq_refl_cong hmfs1) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
          (.eqTm_refl hmfst1_w) (.eqTm_symm hmfs1))
      have hss1 := Judge.eqTm_symm (.eqTm_snd_subst hθ₁.wf hA hB hp.wf)
      have hty_m1 : EqTy Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ mfst1))
          (.substTy (.ext Δ A) B (.ext Δ A θ₂ mf1)) :=
        .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf) hmfs1)
          (.eqTy_refl hB)
      exact .eqTm_trans (.eqTm_conv hm_snd (.eqCtx_refl hGp.wfCtx) hty_m1)
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB) hext_c
            (.eqTm_conv hss1 (.eqCtx_refl hGp.wfCtx)
              (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
                (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₁.wf)
                  (.eqTm_symm hfs1)) (.eqTy_refl hB))))
          (.eqCtx_refl hGp.wfCtx) hty_m1)
    have h2 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      hext_fe (.eqTm_conv hsnd_p1_eq (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
            (.eqTm_symm hf_m1_eq)) (.eqTy_refl hB)))
    have hrfst_r : WfTmEq Γ (.resp Δ A (.fst A B p) δ) (.map Δ A (.refl θ₂) mf1)
        (.substTm Δ A (.fst A B p) θ₂) (.substTy Δ A θ₂) :=
      .wfTmEq_conv hrfst (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_refl hθ₂.wf hA hmf1)) (.eqTm_refl hf2.wf)
    have hs1_ext : WfTm Γ (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p)))
        (.snd A B p) θ₁) (.substTy (.ext Δ A) B (.ext Δ A θ₁ (.substTm Δ A (.fst A B p) θ₁))) :=
      .wfTm_conv hs1.wf (.eqCtx_refl hGp.wfCtx)
        (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hfst.wf)
    have h3 := Judge.eqTm_symm (.eqTm_map_trans hB
      (.wfSubEq_extEq hA hδ.wf hf1.wf hmf1 (.wfTmEq_refl hmf1))
      (.wfSubEq_extEq hA (.wfSubEq_refl hθ₂.wf) hmf1 hf2.wf hrfst_r) hs1_ext)
    have hsub_tr := eqSubEq_extEq_trans_refl_right hGp.wfCtx hDp.wfCtx hA hθ₂.wf hδ.wf
      hf1.wf hmf1 hf2.wf (.eqTm_refl hmf1) hrfst
    have h4 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_trans hsub_tr (.eqSubEq_symm
        (eqSubEq_comp_subSingle_resp hGp.wfCtx hDp.wfCtx hA hfst.wf hθ₁.wf hθ₂.wf hδ.wf)))
      (.eqTm_refl hs1_ext)
    have hcomp2 := eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hfst.wf hθ₂.wf
    have h5 := Judge.eqTm_symm (.eqTm_map_substTy hsub.wf hB hδ.wf
      (.wfTm_conv hs1.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hsub.wf hB)))
    exact .eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hGp.wfCtx) hty_p2)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hGp.wfCtx) hty_p2)
        (.eqTm_trans h3 (.eqTm_trans h4 (.eqTm_conv h5 (.eqCtx_refl hGp.wfCtx)
          (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) hcomp2 (.eqTy_refl hB))))))
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_sndEq hA2 hB2 hrp) (.eqCtx_refl hGp.wfCtx) hty_snd
    (.eqTm_conv hrhs_e1 (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_snd))
    (.eqTm_conv (.eqTm_symm (.eqTm_snd_subst hθ₂.wf hA hB hp.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_snd))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hD hP) hQ hext2) he1 he2 hlhs hrhs_wf
    (.eqTmEq_resp_snd hA hB hp.wf hδ.wf)

end

end Papers.arxiv_2308_09621
