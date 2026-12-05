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

public import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmCases
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps

/-!
# Canonicity Induction Cases for Term-Equivalence Substitution and Elimination Rules

Proves the `eqTmEq` cases of Theorem 27 (`arXiv:2308.09621`, `main.tex:1137-1155`) covering
universe transport (`mapEq_el`, `coeUEq_ua`, `coeUEq_symm_ua`), `Π`-eliminators (`appEq_funext`,
`appEq_refl_lam`), and substitution commutation for all term-equivalence constructors.

## Main results

* `Papers.«arxiv-2308.09621».eqTm_map_subSingle_liftSub_gen`, `eqSubEq_comp_subEqSingle_gen`:
  general-context fiber transport commutation helpers.
* `Papers.«arxiv-2308.09621».canCase_eqTmEq_mapEq_el`, `canCase_eqTmEq_coeUEq_ua`,
  `canCase_eqTmEq_coeUEq_symm_ua`, `canCase_eqTmEq_appEq_funext`,
  `canCase_eqTmEq_appEq_refl_lam`.
* `Papers.«arxiv-2308.09621».canCase_eqTmEq_resp_subst_left`, `canCase_eqTmEq_mapEq_subst`,
  `canCase_eqTmEq_qEq_subst`, `canCase_eqTmEq_funext_subst`, `canCase_eqTmEq_appEq_subst`,
  `canCase_eqTmEq_pairEq_subst`, `canCase_eqTmEq_fstEq_subst`, `canCase_eqTmEq_sndEq_subst`,
  `canCase_eqTmEq_homElim_subst`, `canCase_eqTmEq_ua_subst`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### General-Context Fiber Transport Commutation Helpers -/

/-- General-context version of `eqTm_map_subSingle_liftSub`: transporting along `subEqSingle` in
`B[θ⁺]` equals transporting along `extEq (refl θ) β` in `B`. -/
theorem eqTm_map_subSingle_liftSub_gen {Γ Δ A B θ a₁ a₂ β M}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hB : WfTy (.ext Δ A) B)
    (hθ : WfSub Γ θ Δ)
    (ha₁ : WfTm Γ a₁ (.substTy Δ A θ)) (ha₂ : WfTm Γ a₂ (.substTy Δ A θ))
    (hβ : WfTmEq Γ β a₁ a₂ (.substTy Δ A θ))
    (hM : WfTm Γ M (.substTy (.ext Γ (.substTy Δ A θ))
      (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
      (subSingle Γ (.substTy Δ A θ) a₁))) :
    EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subEqSingle Γ (.substTy Δ A θ) a₁ a₂ β) M)
      (.map (.ext Δ A) B (.extEq Δ A a₁ a₂ (.refl θ) β) M)
      (.substTy (.ext Δ A) B (.ext Δ A θ a₂)) := by
  have hAθ := Judge.wfTy_substTy hθ hA
  have hlift := wfSub_liftSub hΓ hA hθ
  have hsub := wfSubEq_subEqSingle hΓ hAθ ha₁ ha₂ hβ
  have he1 := eqSub_subSingle_comp_liftSub hΓ hΔ hA hθ ha₁
  have he2 := eqSub_subSingle_comp_liftSub hΓ hΔ hA hθ ha₂
  have hM_c : WfTm Γ M (.substTy (.ext Δ A) B
      (.comp (.ext Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a₁) (liftSub Γ Δ A θ))) :=
    .wfTm_conv hM (.eqCtx_refl hΓ) (.eqTy_substTy_comp (wfSub_subSingle hΓ hAθ ha₁) hlift hB)
  have hstep1 := Judge.eqTm_map_substTy hlift hB hsub hM_c
  have hsubEq := eqSubEq_subEqSingle_comp_liftSub_gen hΓ hΔ hA hθ ha₁ ha₂ hβ
  have hstep2 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hΔ hA)) (.eqTy_refl hB)
    (.eqSubEq_conv hsubEq (.eqCtx_refl hΓ) (.eqCtx_refl (.wfCtx_ext hΔ hA))
      (.eqSub_symm he1) (.eqSub_symm he2)) (.eqTm_refl hM_c)
  exact .eqTm_conv (.eqTm_trans hstep1 hstep2) (.eqCtx_refl hΓ)
    (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΔ hA)) he2 (.eqTy_refl hB))

/-- General-context law `compEq (refl θ) (subEqSingle β) ≡ extEq (refl θ) β[θ]`. -/
theorem eqSubEq_comp_subEqSingle_gen {Γ Δ A θ a₁ a₂ β}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ : WfSub Γ θ Δ)
    (ha₁ : WfTm Δ a₁ A) (ha₂ : WfTm Δ a₂ A) (hβ : WfTmEq Δ β a₁ a₂ A) :
    EqSubEq Γ (.compEq Δ (.refl θ) (subEqSingle Δ A a₁ a₂ β))
      (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ) (.substTmEq Δ A a₁ a₂ β θ))
      (.ext Δ A θ (.substTm Δ A a₁ θ)) (.ext Δ A θ (.substTm Δ A a₂ θ)) (.ext Δ A) := by
  have hAid := Judge.wfTy_substTy (.wfSub_id hΔ) hA
  have ha1' : WfTm Δ a₁ (.substTy Δ A (.id Δ)) :=
    .wfTm_conv ha₁ (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA))
  have ha2' : WfTm Δ a₂ (.substTy Δ A (.id Δ)) :=
    .wfTm_conv ha₂ (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA))
  have hβ' : WfTmEq Δ β (.map Δ A (.refl (.id Δ)) a₁) a₂ (.substTy Δ A (.id Δ)) :=
    .wfTmEq_conv hβ (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA))
      (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id hΔ) hA ha1')
        (.eqCtx_refl hΔ) (.eqTy_substTy_id hA))) (.eqTm_refl ha₂)
  have h1 := Judge.eqSubEq_extEq_comp_left hθ hA (.wfSubEq_refl (.wfSub_id hΔ)) ha1' ha2' hβ'
  have hcid := Judge.eqSub_comp_id hθ
  have hty_id : EqTy Γ (.substTy Δ A (.comp Δ θ (.id Δ))) (.substTy Δ A θ) :=
    .eqTy_substTy_cong (.eqCtx_refl hΔ) hcid (.eqTy_refl hA)
  have he1 : EqTm Γ (.substTm Δ (.substTy Δ A (.id Δ)) a₁ θ) (.substTm Δ A a₁ θ)
      (.substTy Δ A (.comp Δ θ (.id Δ))) :=
    .eqTm_conv (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha₁ hθ) (.eqCtx_refl hΓ) (.eqTy_symm hty_id)
  have he2 : EqTm Γ (.substTm Δ (.substTy Δ A (.id Δ)) a₂ θ) (.substTm Δ A a₂ θ)
      (.substTy Δ A (.comp Δ θ (.id Δ))) :=
    .eqTm_conv (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha₂ hθ) (.eqCtx_refl hΓ) (.eqTy_symm hty_id)
  have hδ_id : EqSubEq Γ (.compEq Δ (.refl θ) (.refl (.id Δ))) (.refl θ)
      (.comp Δ θ (.id Δ)) (.comp Δ θ (.id Δ)) Δ :=
    .eqSubEq_trans (.eqSubEq_compEq_refl hθ (.wfSub_id hΔ))
      (.eqSubEq_conv (.eqSubEq_refl_cong hcid) (.eqCtx_refl hΓ) (.eqCtx_refl hΔ)
        (.eqSub_refl (.wfSub_comp hθ (.wfSub_id hΔ))) (.eqSub_symm hcid))
  have hα_id : EqTmEq Γ
      (.substTmEq Δ (.substTy Δ A (.id Δ)) (.map Δ A (.refl (.id Δ)) a₁) a₂ β θ)
      (.substTmEq Δ A a₁ a₂ β θ)
      (.map Δ A (.compEq Δ (.refl θ) (.refl (.id Δ)))
        (.substTm Δ (.substTy Δ A (.id Δ)) a₁ θ))
      (.substTm Δ (.substTy Δ A (.id Δ)) a₂ θ) (.substTy Δ A (.comp Δ θ (.id Δ))) := by
    have hmap_a1 : EqTm Δ (.map Δ A (.refl (.id Δ)) a₁) a₁ (.substTy Δ A (.id Δ)) :=
      .eqTm_map_refl (.wfSub_id hΔ) hA ha1'
    have hsc := Judge.eqTmEq_substTmEq_cong (.eqCtx_refl hΔ) (.eqTy_substTy_id hA)
      hmap_a1 (.eqTm_refl ha2') (.eqSub_refl hθ) (.eqTmEq_refl hβ')
    exact .eqTmEq_conv hsc (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ (.wfSub_id hΔ) hA)
      (.eqTm_conv (.eqTm_map_subst hθ hA (.wfSubEq_refl (.wfSub_id hΔ)) ha1') (.eqCtx_refl hΓ)
        (.eqTy_symm (.eqTy_substTy_comp hθ (.wfSub_id hΔ) hA)))
      (.eqTm_refl (.wfTm_substTm hθ hAid ha2'))
  have h2 := Judge.eqSubEq_extEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) he1 he2 hδ_id hα_id
  have h1' := Judge.eqSubEq_conv h1 (.eqCtx_refl hΓ) (.eqCtx_refl (.wfCtx_ext hΔ hA))
    (.eqSub_ext_comp hθ (.wfSub_id hΔ) hA ha1') (.eqSub_ext_comp hθ (.wfSub_id hΔ) hA ha2')
  exact .eqSubEq_conv (.eqSubEq_trans h1' h2) (.eqCtx_refl hΓ) (.eqCtx_refl (.wfCtx_ext hΔ hA))
    (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hcid he1)
    (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hcid he2)

/-! ### Universe Transport and `Π`-Eliminator `eqTmEq` Cases -/

/-- Induction case `eqTmEq_mapEq_el`. -/
theorem canCase_eqTmEq_mapEq_el {Γ Δ G D c θ₁ θ₂ δ M₁ M₂ α}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hc : RedTm Δ .univ D (univFam D) c)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM₁ : RedTm Γ (.el (.substTm Δ .univ c θ₁)) G (elFam G Γ (.substTm Δ .univ c θ₁)) M₁)
    (hM₂ : RedTm Γ (.el (.substTm Δ .univ c θ₁)) G (elFam G Γ (.substTm Δ .univ c θ₁)) M₂)
    (hα : RedTmEquiv Γ (.el (.substTm Δ .univ c θ₁)) G
      (elFam G Γ (.substTm Δ .univ c θ₁)) α M₁ M₂) :
    CanProp (.eqTmEq Γ (.mapEq Δ (.el c) δ M₁ M₂ α)
      (coeUEq Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M₁ M₂ α)
      (.map Δ (.el c) δ M₁) (.map Δ (.el c) δ M₂) (.el (.substTm Δ .univ c θ₂))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPel := presentedByTyFamily_el hDp hc; have hPu := presentedByTyFamily_univ hDp
  have huG := Judge.wfTy_univ hGp.wfCtx
  have hc1_raw := redTm_substTm hGp hDp hPu hθ₁ hc
  have hc2_raw := redTm_substTm hGp hDp hPu hθ₂ hc
  have hc1 : RedTm Γ .univ G (univFam G) (.substTm Δ .univ c θ₁) :=
    (substTyFam_univ hDp hθ₁) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPu hθ₁)
      hGp.wfCtx huG (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ₁.wf) hc1_raw
      (.wfTm_conv hc1_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ₁.wf))
      (.eqTm_refl hc1_raw.wf)
  have hc2 : RedTm Γ .univ G (univFam G) (.substTm Δ .univ c θ₂) :=
    (substTyFam_univ hDp hθ₂) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPu hθ₂)
      hGp.wfCtx huG (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ₂.wf) hc2_raw
      (.wfTm_conv hc2_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ₂.wf))
      (.eqTm_refl hc2_raw.wf)
  have hM1' : RedTm Γ (.substTy Δ (.el c) θ₁) G (substTyFam G Γ Δ (elFam D Δ c) θ₁) M₁ :=
    (substTyFam_el hGp hDp hc hθ₁).symm ▸ redTm_of_eq hGp (presentedByTyFamily_el hGp hc1)
      hGp.wfCtx (.wfTy_substTy hθ₁.wf (.wfTy_el hc.wf)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)) hM₁
      (.wfTm_conv hM₁.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)))
      (.eqTm_refl hM₁.wf)
  have hM2' : RedTm Γ (.substTy Δ (.el c) θ₁) G (substTyFam G Γ Δ (elFam D Δ c) θ₁) M₂ :=
    (substTyFam_el hGp hDp hc hθ₁).symm ▸ redTm_of_eq hGp (presentedByTyFamily_el hGp hc1)
      hGp.wfCtx (.wfTy_substTy hθ₁.wf (.wfTy_el hc.wf)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)) hM₂
      (.wfTm_conv hM₂.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)))
      (.eqTm_refl hM₂.wf)
  have hα' : RedTmEquiv Γ (.substTy Δ (.el c) θ₁) G (substTyFam G Γ Δ (elFam D Δ c) θ₁)
      α M₁ M₂ :=
    (substTyFam_el hGp hDp hc hθ₁).symm ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_el hGp hc1)
      hGp.wfCtx (.wfTy_substTy hθ₁.wf (.wfTy_el hc.wf)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)) hM1'.wf hM2'.wf
      (.eqTm_refl hM₁.wf) (.eqTm_refl hM₂.wf) hα
      (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf))
        (.eqTm_refl hM₁.wf) (.eqTm_refl hM₂.wf))
      (.eqTmEq_refl hα.wf)
  have hmap1_raw := redTm_map hGp hDp hPel hθ₁ hθ₂ hδ hM1'
  have hmap2_raw := redTm_map hGp hDp hPel hθ₁ hθ₂ hδ hM2'
  have hme_raw := redTmEquiv_mapEq hGp hDp hPel hθ₁ hθ₂ hδ hM1'.wf hM2'.wf hα'
  have hmap1 : RedTm Γ (.el (.substTm Δ .univ c θ₂)) G (elFam G Γ (.substTm Δ .univ c θ₂))
      (.map Δ (.el c) δ M₁) :=
    (substTyFam_el hGp hDp hc hθ₂) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPel hθ₂)
      hGp.wfCtx (.wfTy_el hc2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf) hmap1_raw
      (.wfTm_conv hmap1_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf))
      (.eqTm_refl hmap1_raw.wf)
  have hmap2 : RedTm Γ (.el (.substTm Δ .univ c θ₂)) G (elFam G Γ (.substTm Δ .univ c θ₂))
      (.map Δ (.el c) δ M₂) :=
    (substTyFam_el hGp hDp hc hθ₂) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPel hθ₂)
      hGp.wfCtx (.wfTy_el hc2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf) hmap2_raw
      (.wfTm_conv hmap2_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf))
      (.eqTm_refl hmap2_raw.wf)
  have hlhs : RedTmEquiv Γ (.el (.substTm Δ .univ c θ₂)) G (elFam G Γ (.substTm Δ .univ c θ₂))
      (.mapEq Δ (.el c) δ M₁ M₂ α) (.map Δ (.el c) δ M₁) (.map Δ (.el c) δ M₂) :=
    (substTyFam_el hGp hDp hc hθ₂) ▸ redTmEquiv_of_eq hGp
      (presentedByTyFamily_substTy hGp hDp hPel hθ₂) hGp.wfCtx (.wfTy_el hc2.wf)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf) hmap1.wf hmap2.wf
      (.eqTm_refl hmap1_raw.wf) (.eqTm_refl hmap2_raw.wf) hme_raw
      (.wfTmEq_conv hme_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf)
        (.eqTm_refl hmap1_raw.wf) (.eqTm_refl hmap2_raw.wf))
      (.eqTmEq_refl hme_raw.wf)
  have hresp : WfTmEq Γ (.resp Δ .univ c δ) (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) .univ :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_univ hDp.wfCtx) hc.wf hδ.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_univ_subst hθ₂.wf)
      (.eqTm_conv (.eqTm_map_univ hδ.wf hc1.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_symm (.eqTy_univ_subst hθ₂.wf)))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_univ hDp.wfCtx) hc.wf))
  have hrhs_wf := Judge.wfTmEq_conv
    (wfTmEq_coeUEq hGp.wfCtx hc1.wf hc2.wf hresp hM₁.wf hM₂.wf hα.wf)
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_el hc2.wf))
    (.eqTm_symm (.eqTm_map_el hc.wf hδ.wf hM₁.wf))
    (.eqTm_symm (.eqTm_map_el hc.wf hδ.wf hM₂.wf))
  exact canEqTmEq_of_left hG (.el hG hc2) hmap1 hmap2 hlhs hrhs_wf
    (.eqTmEq_mapEq_el hc.wf hδ.wf hα.wf)

/-- Induction case `eqTmEq_coeUEq_ua`. -/
theorem canCase_eqTmEq_coeUEq_ua {Γ G a b f g fg gf M₁ M₂ β Pf}
    (hG : PRelCtx Γ G)
    (ha : RedTm Γ .univ G (univFam G) a) (hb : RedTm Γ .univ G (univFam G) b)
    (hPf : PRelTy Γ G (arrTy Γ (.el a) (.el b)) Pf)
    (hf : RedTm Γ (arrTy Γ (.el a) (.el b)) G Pf f)
    (hg : WfTm Γ g (arrTy Γ (.el b) (.el a)))
    (hfg : WfTm Γ fg (uaRightInvTy Γ a b f g)) (hgf : WfTm Γ gf (uaLeftInvTy Γ a b f g))
    (hM₁ : RedTm Γ (.el a) G (elFam G Γ a) M₁) (hM₂ : RedTm Γ (.el a) G (elFam G Γ a) M₂)
    (hβ : RedTmEquiv Γ (.el a) G (elFam G Γ a) β M₁ M₂) :
    CanProp (.eqTmEq Γ (coeUEq Γ a b (.ua a b f g fg gf) M₁ M₂ β)
      (.appEq (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f f M₁ M₂ (.refl f) β)
      (coeU Γ a b (.ua a b f g fg gf) M₁) (coeU Γ a b (.ua a b f g fg gf) M₂) (.el b)) := by
  have hGp := pRelCtx_presented hG
  have hPa := presentedByTyFamily_el hGp ha; have hPb := presentedByTyFamily_el hGp hb
  have hwk := redSub_wk hGp hPa
  have hPf' : PRelTy Γ G (arrTy Γ (.el a) (.el b))
      (piFam G Γ (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) (elFam G Γ a)
        (substTyFam (extPres G Γ (.el a) (elFam G Γ a)) (.ext Γ (.el a)) Γ (elFam G Γ b)
          (.wk Γ (.el a)))) :=
    .pi hG (.el hG ha) (.substTy (.ext hG (.el hG ha)) hG (.el hG hb) hwk)
  have hPfeq := pRelTy_unique hPf hPf'; subst hPfeq
  have hQb := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPa) hGp hPb hwk
  have hPpi := presentedByTyFamily_pi hGp hPa hQb
  have hty_of : ∀ {X} (hX : WfTm Γ X (.el a)),
      EqTy Γ (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
        (subSingle Γ (.el a) X)) (.el b) := fun {X} hX ↦
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el ha.wf) hX)
        hwk.wf (.wfTy_el hb.wf))
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hGp.wfCtx)
          (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hX) (.eqTy_refl (.wfTy_el hb.wf)))
        (.eqTy_substTy_id (.wfTy_el hb.wf)))
  have hPeq : ∀ {X} (hX : RedTm Γ (.el a) G (elFam G Γ a) X),
      substTyFam G Γ (.ext Γ (.el a))
        (substTyFam (extPres G Γ (.el a) (elFam G Γ a)) (.ext Γ (.el a)) Γ (elFam G Γ b)
          (.wk Γ (.el a)))
        (subSingle Γ (.el a) X) = elFam G Γ b := fun {X} hX ↦
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPa)
        (redSub_subSingle hGp hPa hX) hwk.wf).trans
      ((substTyFam_eq_of_eq hGp (.eqCtx_refl hGp.wfCtx)
        (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hX.wf)).trans (substTyFam_id hGp hPb))
  have hua := Judge.wfTmEq_ua ha.wf hb.wf hf.wf hg hfg hgf
  have hcoe1_wf := wfTm_coeU hGp.wfCtx ha.wf hb.wf hua hM₁.wf
  have hcoe2_wf := wfTm_coeU hGp.wfCtx ha.wf hb.wf hua hM₂.wf
  have happ1_raw := redTm_app hGp hPa hQb hf hM₁
  have happ2_raw := redTm_app hGp hPa hQb hf hM₂
  have happ1 : RedTm Γ (.el b) G (elFam G Γ b)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M₁) :=
    (hPeq hM₁) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPa) hQb
        (redSub_subSingle hGp hPa hM₁))
      hGp.wfCtx (.wfTy_el hb.wf) (.eqCtx_refl hGp.wfCtx) (hty_of hM₁.wf) happ1_raw
      (.wfTm_conv happ1_raw.wf (.eqCtx_refl hGp.wfCtx) (hty_of hM₁.wf)) (.eqTm_refl happ1_raw.wf)
  have happ2 : RedTm Γ (.el b) G (elFam G Γ b)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M₂) :=
    (hPeq hM₂) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPa) hQb
        (redSub_subSingle hGp hPa hM₂))
      hGp.wfCtx (.wfTy_el hb.wf) (.eqCtx_refl hGp.wfCtx) (hty_of hM₂.wf) happ2_raw
      (.wfTm_conv happ2_raw.wf (.eqCtx_refl hGp.wfCtx) (hty_of hM₂.wf)) (.eqTm_refl happ2_raw.wf)
  have hcoe1 : RedTm Γ (.el b) G (elFam G Γ b) (coeU Γ a b (.ua a b f g fg gf) M₁) :=
    redTm_of_eq hGp hPb hGp.wfCtx (.wfTy_el hb.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_el hb.wf)) happ1 hcoe1_wf
      (.eqTm_symm (.eqTm_coeU_ua ha.wf hb.wf hf.wf hg hfg hgf hM₁.wf))
  have hcoe2 : RedTm Γ (.el b) G (elFam G Γ b) (coeU Γ a b (.ua a b f g fg gf) M₂) :=
    redTm_of_eq hGp hPb hGp.wfCtx (.wfTy_el hb.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_el hb.wf)) happ2 hcoe2_wf
      (.eqTm_symm (.eqTm_coeU_ua ha.wf hb.wf hf.wf hg hfg hgf hM₂.wf))
  have hmap_id : EqTm Γ (.map (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
      (subEqSingle Γ (.el a) M₁ M₂ β)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M₁))
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M₁) (.el b) := by
    have hsub := wfSubEq_subEqSingle hGp.wfCtx (.wfTy_el ha.wf) hM₁.wf hM₂.wf hβ.wf
    have hms := Judge.eqTm_map_substTy hwk.wf (.wfTy_el hb.wf) hsub
      (.wfTm_conv happ1_raw.wf (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el ha.wf) hM₁.wf)
          hwk.wf (.wfTy_el hb.wf)))
    have hAid := Judge.wfTy_substTy (.wfSub_id hGp.wfCtx) (.wfTy_el ha.wf)
    have hM1i : WfTm Γ M₁ (.substTy Γ (.el a) (.id Γ)) :=
      .wfTm_conv hM₁.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el ha.wf)))
    have hM2i : WfTm Γ M₂ (.substTy Γ (.el a) (.id Γ)) :=
      .wfTm_conv hM₂.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el ha.wf)))
    have hβi : WfTmEq Γ β (.map Γ (.el a) (.refl (.id Γ)) M₁) M₂ (.substTy Γ (.el a) (.id Γ)) :=
      .wfTmEq_conv hβ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el ha.wf)))
        (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id hGp.wfCtx) (.wfTy_el ha.wf) hM1i)
          (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_id (.wfTy_el ha.wf)))) (.eqTm_refl hM₂.wf)
    have hwk_r := Judge.eqSubEq_extEq_wk (.wfTy_el ha.wf) (.wfSubEq_refl (.wfSub_id hGp.wfCtx))
      hM1i hM2i hβi
    have hty2 : EqTy Γ (.substTy Γ (.el b) (.comp (.ext Γ (.el a))
        (subSingle Γ (.el a) M₂) (.wk Γ (.el a)))) (.el b) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hGp.wfCtx)
          (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hM₂.wf) (.eqTy_refl (.wfTy_el hb.wf)))
        (.eqTy_substTy_id (.wfTy_el hb.wf))
    exact .eqTm_trans (.eqTm_conv hms (.eqCtx_refl hGp.wfCtx) hty2)
      (.eqTm_trans (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_el hb.wf))
          (.eqSubEq_conv hwk_r (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hGp.wfCtx)
            (.eqSub_symm (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hM₁.wf))
            (.eqSub_symm (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hM₂.wf)))
          (.eqTm_refl (.wfTm_conv happ1_raw.wf (.eqCtx_refl hGp.wfCtx)
            (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el ha.wf) hM₁.wf)
              hwk.wf (.wfTy_el hb.wf))))) (.eqCtx_refl hGp.wfCtx) hty2)
        (.eqTm_conv (.eqTm_map_refl (.wfSub_id hGp.wfCtx) (.wfTy_el hb.wf)
            (.wfTm_conv happ1.wf (.eqCtx_refl hGp.wfCtx)
              (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hb.wf)))))
          (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_id (.wfTy_el hb.wf))))
  have hae_raw := redTmEquiv_appEq hGp hPa hQb hf.wf hf.wf hM₁ hM₂ (redTmEquiv_refl hGp hPpi hf) hβ
  have he1 : EqTm Γ (.map (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
      (subEqSingle Γ (.el a) M₁ M₂ β)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M₁))
      (coeU Γ a b (.ua a b f g fg gf) M₁)
      (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
        (subSingle Γ (.el a) M₂)) :=
    .eqTm_conv (.eqTm_trans hmap_id
        (.eqTm_symm (.eqTm_coeU_ua ha.wf hb.wf hf.wf hg hfg hgf hM₁.wf)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (hty_of hM₂.wf))
  have he2 : EqTm Γ (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M₂)
      (coeU Γ a b (.ua a b f g fg gf) M₂)
      (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
        (subSingle Γ (.el a) M₂)) :=
    .eqTm_conv (.eqTm_symm (.eqTm_coeU_ua ha.wf hb.wf hf.wf hg hfg hgf hM₂.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (hty_of hM₂.wf))
  have hrhs : RedTmEquiv Γ (.el b) G (elFam G Γ b)
      (.appEq (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f f M₁ M₂ (.refl f) β)
      (coeU Γ a b (.ua a b f g fg gf) M₁) (coeU Γ a b (.ua a b f g fg gf) M₂) :=
    (hPeq hM₂) ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPa)
        hQb (redSub_subSingle hGp hPa hM₂))
      hGp.wfCtx (.wfTy_el hb.wf) (.eqCtx_refl hGp.wfCtx) (hty_of hM₂.wf)
      hcoe1_wf hcoe2_wf he1 he2 hae_raw
      (.wfTmEq_conv hae_raw.wf (.eqCtx_refl hGp.wfCtx) (hty_of hM₂.wf) he1 he2)
      (.eqTmEq_refl hae_raw.wf)
  have hlhs_wf := wfTmEq_coeUEq hGp.wfCtx ha.wf hb.wf hua hM₁.wf hM₂.wf hβ.wf
  exact canEqTmEq_of_right hG (.el hG hb) hcoe1 hcoe2 hlhs_wf hrhs
    (.eqTmEq_coeUEq_ua ha.wf hb.wf hf.wf hg hfg hgf hβ.wf)

/-- Induction case `eqTmEq_coeUEq_symm_ua`. -/
theorem canCase_eqTmEq_coeUEq_symm_ua {Γ G a b f g fg gf N₁ N₂ β Pg}
    (hG : PRelCtx Γ G)
    (ha : RedTm Γ .univ G (univFam G) a) (hb : RedTm Γ .univ G (univFam G) b)
    (hf : WfTm Γ f (arrTy Γ (.el a) (.el b)))
    (hPg : PRelTy Γ G (arrTy Γ (.el b) (.el a)) Pg)
    (hg : RedTm Γ (arrTy Γ (.el b) (.el a)) G Pg g)
    (hfg : WfTm Γ fg (uaRightInvTy Γ a b f g)) (hgf : WfTm Γ gf (uaLeftInvTy Γ a b f g))
    (hN₁ : RedTm Γ (.el b) G (elFam G Γ b) N₁) (hN₂ : RedTm Γ (.el b) G (elFam G Γ b) N₂)
    (hβ : RedTmEquiv Γ (.el b) G (elFam G Γ b) β N₁ N₂) :
    CanProp (.eqTmEq Γ (coeUEq Γ b a (.symm (.ua a b f g fg gf)) N₁ N₂ β)
      (.appEq (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g g N₁ N₂ (.refl g) β)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) (.el a)) := by
  have hGp := pRelCtx_presented hG
  have hPa := presentedByTyFamily_el hGp ha; have hPb := presentedByTyFamily_el hGp hb
  have hwk := redSub_wk hGp hPb
  have hPg' : PRelTy Γ G (arrTy Γ (.el b) (.el a))
      (piFam G Γ (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) (elFam G Γ b)
        (substTyFam (extPres G Γ (.el b) (elFam G Γ b)) (.ext Γ (.el b)) Γ (elFam G Γ a)
          (.wk Γ (.el b)))) :=
    .pi hG (.el hG hb) (.substTy (.ext hG (.el hG hb)) hG (.el hG ha) hwk)
  have hPgeq := pRelTy_unique hPg hPg'; subst hPgeq
  have hQa := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPb) hGp hPa hwk
  have hPpi := presentedByTyFamily_pi hGp hPb hQa
  have hty_of : ∀ {X} (hX : WfTm Γ X (.el b)),
      EqTy Γ (.substTy (.ext Γ (.el b)) (.substTy Γ (.el a) (.wk Γ (.el b)))
        (subSingle Γ (.el b) X)) (.el a) := fun {X} hX ↦
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el hb.wf) hX)
        hwk.wf (.wfTy_el ha.wf))
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hGp.wfCtx)
          (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hX) (.eqTy_refl (.wfTy_el ha.wf)))
        (.eqTy_substTy_id (.wfTy_el ha.wf)))
  have hPeq : ∀ {X} (hX : RedTm Γ (.el b) G (elFam G Γ b) X),
      substTyFam G Γ (.ext Γ (.el b))
        (substTyFam (extPres G Γ (.el b) (elFam G Γ b)) (.ext Γ (.el b)) Γ (elFam G Γ a)
          (.wk Γ (.el b)))
        (subSingle Γ (.el b) X) = elFam G Γ a := fun {X} hX ↦
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPb)
        (redSub_subSingle hGp hPb hX) hwk.wf).trans
      ((substTyFam_eq_of_eq hGp (.eqCtx_refl hGp.wfCtx)
        (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hX.wf)).trans (substTyFam_id hGp hPa))
  have hua := Judge.wfTmEq_symm (.wfTmEq_ua ha.wf hb.wf hf hg.wf hfg hgf)
  have hcoe1_wf := wfTm_coeU hGp.wfCtx hb.wf ha.wf hua hN₁.wf
  have hcoe2_wf := wfTm_coeU hGp.wfCtx hb.wf ha.wf hua hN₂.wf
  have happ1_raw := redTm_app hGp hPb hQa hg hN₁
  have happ2_raw := redTm_app hGp hPb hQa hg hN₂
  have happ1 : RedTm Γ (.el a) G (elFam G Γ a)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N₁) :=
    (hPeq hN₁) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPb) hQa
        (redSub_subSingle hGp hPb hN₁))
      hGp.wfCtx (.wfTy_el ha.wf) (.eqCtx_refl hGp.wfCtx) (hty_of hN₁.wf) happ1_raw
      (.wfTm_conv happ1_raw.wf (.eqCtx_refl hGp.wfCtx) (hty_of hN₁.wf)) (.eqTm_refl happ1_raw.wf)
  have happ2 : RedTm Γ (.el a) G (elFam G Γ a)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N₂) :=
    (hPeq hN₂) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPb) hQa
        (redSub_subSingle hGp hPb hN₂))
      hGp.wfCtx (.wfTy_el ha.wf) (.eqCtx_refl hGp.wfCtx) (hty_of hN₂.wf) happ2_raw
      (.wfTm_conv happ2_raw.wf (.eqCtx_refl hGp.wfCtx) (hty_of hN₂.wf)) (.eqTm_refl happ2_raw.wf)
  have hcoe1 : RedTm Γ (.el a) G (elFam G Γ a) (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁) :=
    redTm_of_eq hGp hPa hGp.wfCtx (.wfTy_el ha.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_el ha.wf)) happ1 hcoe1_wf
      (.eqTm_symm (.eqTm_coeU_symm_ua ha.wf hb.wf hf hg.wf hfg hgf hN₁.wf))
  have hcoe2 : RedTm Γ (.el a) G (elFam G Γ a) (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) :=
    redTm_of_eq hGp hPa hGp.wfCtx (.wfTy_el ha.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_el ha.wf)) happ2 hcoe2_wf
      (.eqTm_symm (.eqTm_coeU_symm_ua ha.wf hb.wf hf hg.wf hfg hgf hN₂.wf))
  have hmap_id : EqTm Γ (.map (.ext Γ (.el b)) (.substTy Γ (.el a) (.wk Γ (.el b)))
      (subEqSingle Γ (.el b) N₁ N₂ β)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N₁))
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N₁) (.el a) := by
    have hsub := wfSubEq_subEqSingle hGp.wfCtx (.wfTy_el hb.wf) hN₁.wf hN₂.wf hβ.wf
    have hms := Judge.eqTm_map_substTy hwk.wf (.wfTy_el ha.wf) hsub
      (.wfTm_conv happ1_raw.wf (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el hb.wf) hN₁.wf)
          hwk.wf (.wfTy_el ha.wf)))
    have hN1i : WfTm Γ N₁ (.substTy Γ (.el b) (.id Γ)) :=
      .wfTm_conv hN₁.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hb.wf)))
    have hN2i : WfTm Γ N₂ (.substTy Γ (.el b) (.id Γ)) :=
      .wfTm_conv hN₂.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hb.wf)))
    have hβi : WfTmEq Γ β (.map Γ (.el b) (.refl (.id Γ)) N₁) N₂ (.substTy Γ (.el b) (.id Γ)) :=
      .wfTmEq_conv hβ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hb.wf)))
        (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id hGp.wfCtx) (.wfTy_el hb.wf) hN1i)
          (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_id (.wfTy_el hb.wf)))) (.eqTm_refl hN₂.wf)
    have hwk_r := Judge.eqSubEq_extEq_wk (.wfTy_el hb.wf) (.wfSubEq_refl (.wfSub_id hGp.wfCtx))
      hN1i hN2i hβi
    have hty2 : EqTy Γ (.substTy Γ (.el a) (.comp (.ext Γ (.el b))
        (subSingle Γ (.el b) N₂) (.wk Γ (.el b)))) (.el a) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hGp.wfCtx)
          (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hN₂.wf) (.eqTy_refl (.wfTy_el ha.wf)))
        (.eqTy_substTy_id (.wfTy_el ha.wf))
    exact .eqTm_trans (.eqTm_conv hms (.eqCtx_refl hGp.wfCtx) hty2)
      (.eqTm_trans (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_el ha.wf))
          (.eqSubEq_conv hwk_r (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hGp.wfCtx)
            (.eqSub_symm (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hN₁.wf))
            (.eqSub_symm (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hN₂.wf)))
          (.eqTm_refl (.wfTm_conv happ1_raw.wf (.eqCtx_refl hGp.wfCtx)
            (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el hb.wf) hN₁.wf)
              hwk.wf (.wfTy_el ha.wf))))) (.eqCtx_refl hGp.wfCtx) hty2)
        (.eqTm_conv (.eqTm_map_refl (.wfSub_id hGp.wfCtx) (.wfTy_el ha.wf)
            (.wfTm_conv happ1.wf (.eqCtx_refl hGp.wfCtx)
              (.eqTy_symm (.eqTy_substTy_id (.wfTy_el ha.wf)))))
          (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_id (.wfTy_el ha.wf))))
  have hae_raw := redTmEquiv_appEq hGp hPb hQa hg.wf hg.wf hN₁ hN₂ (redTmEquiv_refl hGp hPpi hg) hβ
  have he1 : EqTm Γ (.map (.ext Γ (.el b)) (.substTy Γ (.el a) (.wk Γ (.el b)))
      (subEqSingle Γ (.el b) N₁ N₂ β)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N₁))
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁)
      (.substTy (.ext Γ (.el b)) (.substTy Γ (.el a) (.wk Γ (.el b)))
        (subSingle Γ (.el b) N₂)) :=
    .eqTm_conv (.eqTm_trans hmap_id
        (.eqTm_symm (.eqTm_coeU_symm_ua ha.wf hb.wf hf hg.wf hfg hgf hN₁.wf)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (hty_of hN₂.wf))
  have he2 : EqTm Γ (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N₂)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂)
      (.substTy (.ext Γ (.el b)) (.substTy Γ (.el a) (.wk Γ (.el b)))
        (subSingle Γ (.el b) N₂)) :=
    .eqTm_conv (.eqTm_symm (.eqTm_coeU_symm_ua ha.wf hb.wf hf hg.wf hfg hgf hN₂.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (hty_of hN₂.wf))
  have hrhs : RedTmEquiv Γ (.el a) G (elFam G Γ a)
      (.appEq (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g g N₁ N₂ (.refl g) β)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) :=
    (hPeq hN₂) ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPb)
        hQa (redSub_subSingle hGp hPb hN₂))
      hGp.wfCtx (.wfTy_el ha.wf) (.eqCtx_refl hGp.wfCtx) (hty_of hN₂.wf)
      hcoe1_wf hcoe2_wf he1 he2 hae_raw
      (.wfTmEq_conv hae_raw.wf (.eqCtx_refl hGp.wfCtx) (hty_of hN₂.wf) he1 he2)
      (.eqTmEq_refl hae_raw.wf)
  have hlhs_wf := wfTmEq_coeUEq hGp.wfCtx hb.wf ha.wf hua hN₁.wf hN₂.wf hβ.wf
  exact canEqTmEq_of_right hG (.el hG ha) hcoe1 hcoe2 hlhs_wf hrhs
    (.eqTmEq_coeUEq_symm_ua ha.wf hb.wf hf hg.wf hfg hgf hβ.wf)

/-- Induction case `eqTmEq_appEq_funext`. -/
theorem canCase_eqTmEq_appEq_funext {Γ G A B P Q f₁ f₂ a α}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hQ : PRelTy (.ext Γ A) (extPres G Γ A P) B Q)
    (hf₁ : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f₁)
    (hf₂ : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f₂)
    (hα : RedTmEquiv (.ext Γ A) B (extPres G Γ A P) Q α (wkApp Γ A B f₁) (wkApp Γ A B f₂))
    (ha : RedTm Γ A G P a) :
    CanProp (.eqTmEq Γ (.appEq A B f₁ f₂ a a (.funext A B f₁ f₂ α) (.refl a))
      (.substTmEq (.ext Γ A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α (subSingle Γ A a))
      (.app A B f₁ a) (.app A B f₂ a) (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hsub := redSub_subSingle hGp hPp ha
  have happ1 := redTm_app hGp hPp hQp hf₁ ha; have happ2 := redTm_app hGp hPp hQp hf₂ ha
  have hfe := redTmEquiv_funext hGp hPp hQp hf₁ hf₂ hα
  have hlhs_raw := redTmEquiv_appEq hGp hPp hQp hf₁.wf hf₂.wf ha ha hfe
    (redTmEquiv_refl hGp hPp ha)
  have hBa := Judge.wfTy_substTy hsub.wf hB
  have hPBa := presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPp) hQp hsub
  have hmap_r : EqTm Γ (.map (.ext Γ A) B (subEqSingle Γ A a a (.refl a)) (.app A B f₁ a))
      (.app A B f₁ a) (.substTy (.ext Γ A) B (subSingle Γ A a)) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
        (eqSubEq_subEqSingle_refl hGp.wfCtx hA ha.wf) (.eqTm_refl happ1.wf))
      (.eqTm_map_refl hsub.wf hB happ1.wf)
  have hlhs : RedTmEquiv Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a))
      (.appEq A B f₁ f₂ a a (.funext A B f₁ f₂ α) (.refl a))
      (.app A B f₁ a) (.app A B f₂ a) :=
    redTmEquiv_of_eq hGp hPBa hGp.wfCtx hBa (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hBa)
      happ1.wf happ2.wf hmap_r (.eqTm_refl happ2.wf) hlhs_raw
      (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hBa) hmap_r
        (.eqTm_refl happ2.wf)) (.eqTmEq_refl hlhs_raw.wf)
  have hrhs_wf : WfTmEq Γ (.substTmEq (.ext Γ A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α
      (subSingle Γ A a)) (.app A B f₁ a) (.app A B f₂ a)
      (.substTy (.ext Γ A) B (subSingle Γ A a)) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hsub.wf hB hα.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hBa)
      (eqTm_wkApp_subSingle hGp.wfCtx hA hB hf₁.wf ha.wf)
      (eqTm_wkApp_subSingle hGp.wfCtx hA hB hf₂.wf ha.wf)
  exact canEqTmEq_of_left hG (.substTy hG (.ext hG hP) hQ hsub) happ1 happ2 hlhs hrhs_wf
    (.eqTmEq_appEq_funext hA hB hf₁.wf hf₂.wf hα.wf ha.wf)

/-- Induction case `eqTmEq_appEq_refl_lam`. -/
theorem canCase_eqTmEq_appEq_refl_lam {Γ G A B P Q b a₁ a₂ β}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hQ : PRelTy (.ext Γ A) (extPres G Γ A P) B Q)
    (hb : RedTm (.ext Γ A) B (extPres G Γ A P) Q b)
    (ha₁ : RedTm Γ A G P a₁) (ha₂ : RedTm Γ A G P a₂)
    (hβ : RedTmEquiv Γ A G P β a₁ a₂) :
    CanProp (.eqTmEq Γ (.appEq A B (.lam A B b) (.lam A B b) a₁ a₂ (.refl (.lam A B b)) β)
      (.resp (.ext Γ A) B b (subEqSingle Γ A a₁ a₂ β))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B (.lam A B b) a₁))
      (.app A B (.lam A B b) a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂))) := by
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hlam := redTm_lam hGp hPp hQp hb
  have happ1 := redTm_app hGp hPp hQp hlam ha₁; have happ2 := redTm_app hGp hPp hQp hlam ha₂
  have hsub1 := redSub_subSingle hGp hPp ha₁; have hsub2 := redSub_subSingle hGp hPp ha₂
  have hsubEq := redSubEquiv_subEqSingle hGp hPp ha₁ ha₂ hβ
  have hmap1 := redTm_map hGp (presentedByCtx_ext hGp hPp) hQp hsub1 hsub2 hsubEq happ1
  have hlhs := redTmEquiv_appEq hGp hPp hQp hlam.wf hlam.wf ha₁ ha₂
    (redTmEquiv_refl hGp (presentedByTyFamily_pi hGp hPp hQp) hlam) hβ
  have hrhs_wf : WfTmEq Γ (.resp (.ext Γ A) B b (subEqSingle Γ A a₁ a₂ β))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B (.lam A B b) a₁))
      (.app A B (.lam A B b) a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂)) :=
    .wfTmEq_conv (.wfTmEq_resp hB hb.wf hsubEq.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_substTy hsub2.wf hB))
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
        (.eqSubEq_refl hsubEq.wf) (.eqTm_symm (.eqTm_pi_beta hA hB hb.wf ha₁.wf)))
      (.eqTm_symm (.eqTm_pi_beta hA hB hb.wf ha₂.wf))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hG hP) hQ hsub2) hmap1 happ2 hlhs hrhs_wf
    (.eqTmEq_appEq_refl_lam hA hB hb.wf hβ.wf)

/-! ### Substitution Commutation `eqTmEq` Cases -/

/-- Induction case `eqTmEq_resp_subst_left`. -/
theorem canCase_eqTmEq_resp_subst_left {Γ' Γ Δ G' G D A P M θ₁ θ₂ σ δ}
    (hG' : PRelCtx Γ' G') (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hσ : RedSub Γ' Γ G' G σ) (hM : RedTm Δ A D P M)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ'
      (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ (.substTm Δ A M θ₁))
        (.substTm Δ A M θ₂) (.resp Δ A M δ) σ)
      (.resp Δ A M (.compEq Γ (.refl σ) δ))
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Δ A M (.comp Γ σ θ₁)))
      (.substTm Δ A M (.comp Γ σ θ₂)) (.substTy Δ A (.comp Γ σ θ₂))) := by
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hc1 := redSub_comp hGp' hDp hσ hθ₁; have hc2 := redSub_comp hGp' hDp hσ hθ₂
  have hδc := redSubEquiv_compEq hGp' hDp hσ.wf hσ.wf hθ₁.wf hθ₂.wf (redSubEquiv_refl hσ) hδ
  have hM1 := redTm_substTm hGp' hDp hPp hc1 hM
  have hM2 := redTm_substTm hGp' hDp hPp hc2 hM
  have hmap1 := redTm_map hGp' hDp hPp hc1 hc2 hδc hM1
  have hrhs := redTmEquiv_resp hGp' hDp hPp hc1 hc2 hδc hM
  have hlhs_wf : WfTmEq Γ' (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ (.substTm Δ A M θ₁))
      (.substTm Δ A M θ₂) (.resp Δ A M δ) σ)
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Δ A M (.comp Γ σ θ₁)))
      (.substTm Δ A M (.comp Γ σ θ₂)) (.substTy Δ A (.comp Γ σ θ₂)) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hσ.wf (.wfTy_substTy hθ₂.wf hA) (.wfTmEq_resp hA hM.wf hδ.wf))
      (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)
      (.eqTm_conv (.eqTm_trans (.eqTm_map_subst hσ.wf hA hδ.wf (.wfTm_substTm hθ₁.wf hA hM.wf))
          (.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSubEq_refl hδc.wf)
            (.eqTm_substTm_comp hσ.wf hθ₁.wf hA hM.wf)))
        (.eqCtx_refl hGp'.wfCtx) (.eqTy_symm (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)))
      (.eqTm_conv (.eqTm_substTm_comp hσ.wf hθ₂.wf hA hM.wf)
        (.eqCtx_refl hGp'.wfCtx) (.eqTy_symm (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)))
  exact canEqTmEq_of_right hG' (.substTy hG' hD hP hc2) hmap1 hM2 hlhs_wf hrhs
    (.eqTmEq_resp_subst_left hσ.wf hA hM.wf hδ.wf)

/-- Induction case `eqTmEq_mapEq_subst`. -/
theorem canCase_eqTmEq_mapEq_subst {Γ' Γ Δ G' G D A P θ₁ θ₂ σ δ M₁ M₂ α}
    (hG' : PRelCtx Γ' G') (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hσ : RedSub Γ' Γ G' G σ)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM₁ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₁)
    (hM₂ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₂)
    (hα : RedTmEquiv Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) α M₁ M₂) :
    CanProp (.eqTmEq Γ'
      (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) (.map Δ A δ M₂)
        (.mapEq Δ A δ M₁ M₂ α) σ)
      (.mapEq Δ A (.compEq Γ (.refl σ) δ)
        (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ)
        (.substTmEq Γ (.substTy Δ A θ₁) M₁ M₂ α σ))
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₁ σ))
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ))
      (.substTy Δ A (.comp Γ σ θ₂))) := by
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hPA1 := presentedByTyFamily_substTy hGp hDp hPp hθ₁
  have hc1 := redSub_comp hGp' hDp hσ hθ₁; have hc2 := redSub_comp hGp' hDp hσ hθ₂
  have hδc := redSubEquiv_compEq hGp' hDp hσ.wf hσ.wf hθ₁.wf hθ₂.wf (redSubEquiv_refl hσ) hδ
  have hPeq1 := substTyFam_comp hGp' hGp hσ hθ₁.wf (P := P)
  have hM1s_raw := redTm_substTm hGp' hGp hPA1 hσ hM₁
  have hM2s_raw := redTm_substTm hGp' hGp hPA1 hσ hM₂
  have hαs_raw := redTmEquiv_substTmEq hGp' hGp hPA1 hσ hM₁.wf hM₂.wf hα
  have hM1s : RedTm Γ' (.substTy Δ A (.comp Γ σ θ₁)) G' (substTyFam G' Γ' Δ P (.comp Γ σ θ₁))
      (.substTm Γ (.substTy Δ A θ₁) M₁ σ) :=
    hPeq1 ▸ redTm_of_eq hGp' (presentedByTyFamily_substTy hGp' hGp hPA1 hσ) hGp'.wfCtx
      (.wfTy_substTy hc1.wf hA) (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₁.wf hA)
      hM1s_raw (.wfTm_conv hM1s_raw.wf (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_substTy_comp hσ.wf hθ₁.wf hA))
      (.eqTm_refl hM1s_raw.wf)
  have hM2s : RedTm Γ' (.substTy Δ A (.comp Γ σ θ₁)) G' (substTyFam G' Γ' Δ P (.comp Γ σ θ₁))
      (.substTm Γ (.substTy Δ A θ₁) M₂ σ) :=
    hPeq1 ▸ redTm_of_eq hGp' (presentedByTyFamily_substTy hGp' hGp hPA1 hσ) hGp'.wfCtx
      (.wfTy_substTy hc1.wf hA) (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₁.wf hA)
      hM2s_raw (.wfTm_conv hM2s_raw.wf (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_substTy_comp hσ.wf hθ₁.wf hA))
      (.eqTm_refl hM2s_raw.wf)
  have hαs : RedTmEquiv Γ' (.substTy Δ A (.comp Γ σ θ₁)) G' (substTyFam G' Γ' Δ P (.comp Γ σ θ₁))
      (.substTmEq Γ (.substTy Δ A θ₁) M₁ M₂ α σ)
      (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ) :=
    hPeq1 ▸ redTmEquiv_of_eq hGp' (presentedByTyFamily_substTy hGp' hGp hPA1 hσ) hGp'.wfCtx
      (.wfTy_substTy hc1.wf hA) (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₁.wf hA)
      hM1s.wf hM2s.wf (.eqTm_refl hM1s_raw.wf) (.eqTm_refl hM2s_raw.wf) hαs_raw
      (.wfTmEq_conv hαs_raw.wf (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₁.wf hA)
        (.eqTm_refl hM1s_raw.wf) (.eqTm_refl hM2s_raw.wf))
      (.eqTmEq_refl hαs_raw.wf)
  have hmap1 := redTm_map hGp' hDp hPp hc1 hc2 hδc hM1s
  have hmap2 := redTm_map hGp' hDp hPp hc1 hc2 hδc hM2s
  have hrhs := redTmEquiv_mapEq hGp' hDp hPp hc1 hc2 hδc hM1s.wf hM2s.wf hαs
  have hlhs_wf : WfTmEq Γ' (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) (.map Δ A δ M₂)
      (.mapEq Δ A δ M₁ M₂ α) σ)
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₁ σ))
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ))
      (.substTy Δ A (.comp Γ σ θ₂)) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hσ.wf (.wfTy_substTy hθ₂.wf hA) (.wfTmEq_mapEq hA hδ.wf hα.wf))
      (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)
      (.eqTm_conv (.eqTm_map_subst hσ.wf hA hδ.wf hM₁.wf) (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_symm (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)))
      (.eqTm_conv (.eqTm_map_subst hσ.wf hA hδ.wf hM₂.wf) (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_symm (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)))
  exact canEqTmEq_of_right hG' (.substTy hG' hD hP hc2) hmap1 hmap2 hlhs_wf hrhs
    (.eqTmEq_mapEq_subst hσ.wf hA hδ.wf hα.wf)

/-- Induction case `eqTmEq_qEq_subst`. -/
theorem canCase_eqTmEq_qEq_subst {Γ' Γ Δ G' G D A P θ₁ θ₂ σ δ}
    (hG' : PRelCtx Γ' G') (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hσ : RedSub Γ' Γ G' G σ)
    (hθ₁ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₁)
    (hθ₂ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₂)
    (hδ : RedSubEquiv Γ (.ext Δ A) G (extPres D Δ A P) δ θ₁ θ₂) :
    CanProp (.eqTmEq Γ'
      (.substTmEq Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
        (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ) σ)
      (.qEq Δ A (.compEq Γ (.refl σ) δ))
      (.map Δ A (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂))
      (.substTy Δ A (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A)))) := by
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hDext := presentedByCtx_ext hDp hPp; have hwk := redSub_wk hDp hPp
  have hc1 := redSub_comp hGp' hDext hσ hθ₁; have hc2 := redSub_comp hGp' hDext hσ hθ₂
  have hδc := redSubEquiv_compEq hGp' hDext hσ.wf hσ.wf hθ₁.wf hθ₂.wf (redSubEquiv_refl hσ) hδ
  have hcw1 := redSub_comp hGp' hDp hc1 hwk; have hcw2 := redSub_comp hGp' hDp hc2 hwk
  have hwkc := redSubEquiv_compEq hGp' hDp hc1.wf hc2.wf hwk.wf hwk.wf hδc (redSubEquiv_refl hwk)
  have hq := redTm_q hDp hPp
  have hPeq1 := substTyFam_comp hGp' hDext hc1 hwk.wf (P := P)
  have hPeq2 := substTyFam_comp hGp' hDext hc2 hwk.wf (P := P)
  have hq1_raw := redTm_substTm hGp' hDext (presentedByTyFamily_substTy hDext hDp hPp hwk) hc1 hq
  have hq2_raw := redTm_substTm hGp' hDext (presentedByTyFamily_substTy hDext hDp hPp hwk) hc2 hq
  have hq1 : RedTm Γ' (.substTy Δ A (.comp (.ext Δ A) (.comp Γ σ θ₁) (.wk Δ A))) G'
      (substTyFam G' Γ' Δ P (.comp (.ext Δ A) (.comp Γ σ θ₁) (.wk Δ A)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁)) :=
    hPeq1 ▸ redTm_of_eq hGp'
      (presentedByTyFamily_substTy hGp' hDext (presentedByTyFamily_substTy hDext hDp hPp hwk) hc1)
      hGp'.wfCtx (.wfTy_substTy hcw1.wf hA) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hc1.wf hwk.wf hA) hq1_raw
      (.wfTm_conv hq1_raw.wf (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hc1.wf hwk.wf hA))
      (.eqTm_refl hq1_raw.wf)
  have hq2 : RedTm Γ' (.substTy Δ A (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A))) G'
      (substTyFam G' Γ' Δ P (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂)) :=
    hPeq2 ▸ redTm_of_eq hGp'
      (presentedByTyFamily_substTy hGp' hDext (presentedByTyFamily_substTy hDext hDp hPp hwk) hc2)
      hGp'.wfCtx (.wfTy_substTy hcw2.wf hA) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hc2.wf hwk.wf hA) hq2_raw
      (.wfTm_conv hq2_raw.wf (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hc2.wf hwk.wf hA))
      (.eqTm_refl hq2_raw.wf)
  have hmap1 := redTm_map hGp' hDp hPp hcw1 hcw2 hwkc hq1
  have hrhs := redTmEquiv_qEq hGp' hDp hPp hc1 hc2 hδc
  have hty_as : EqTy Γ' (.substTy Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) σ)
      (.substTy Δ A (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A))) :=
    .eqTy_trans (.eqTy_substTy_comp hσ.wf (.wfSub_comp hθ₂.wf hwk.wf) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hDp.wfCtx)
        (.eqSub_symm (.eqSub_comp_assoc hσ.wf hθ₂.wf hwk.wf)) (.eqTy_refl hA))
  have hwk_as : EqSubEq Γ' (.compEq Γ (.refl σ) (wkEqSub Δ A δ))
      (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
      (.comp Γ σ (.comp (.ext Δ A) θ₁ (.wk Δ A)))
      (.comp Γ σ (.comp (.ext Δ A) θ₂ (.wk Δ A))) Δ :=
    .eqSubEq_conv (.eqSubEq_symm (.eqSubEq_compEq_assoc (.wfSubEq_refl hσ.wf) hδ.wf
        (.wfSubEq_refl hwk.wf)))
      (.eqCtx_refl hGp'.wfCtx) (.eqCtx_refl hDp.wfCtx)
      (.eqSub_comp_assoc hσ.wf hθ₁.wf hwk.wf) (.eqSub_comp_assoc hσ.wf hθ₂.wf hwk.wf)
  have hq1_sub : EqTm Γ' (.substTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A)))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁) σ)
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁))
      (.substTy Δ A (.comp Γ σ (.comp (.ext Δ A) θ₁ (.wk Δ A)))) := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_comp hθ₁.wf hwk.wf hA)) (.eqSub_refl hσ.wf)
      (.eqTm_refl (.wfTm_conv (.wfTm_substTm hθ₁.wf (.wfTy_substTy hwk.wf hA) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hwk.wf hA)))
    have h2 := Judge.eqTm_substTm_comp hσ.wf hθ₁.wf (.wfTy_substTy hwk.wf hA) hq.wf
    have hty_1 := Judge.eqTy_substTy_comp hσ.wf (.wfSub_comp hθ₁.wf hwk.wf) hA
    have hty_2 : EqTy Γ' (.substTy (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.comp Γ σ θ₁))
        (.substTy Δ A (.comp Γ σ (.comp (.ext Δ A) θ₁ (.wk Δ A)))) :=
      .eqTy_trans (.eqTy_substTy_comp hc1.wf hwk.wf hA)
        (.eqTy_substTy_cong (.eqCtx_refl hDp.wfCtx) (.eqSub_comp_assoc hσ.wf hθ₁.wf hwk.wf)
          (.eqTy_refl hA))
    exact .eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hGp'.wfCtx) hty_1)
      (.eqTm_conv h2 (.eqCtx_refl hGp'.wfCtx) hty_2)
  have hq2_sub : EqTm Γ' (.substTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) σ)
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂))
      (.substTy Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) σ) := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_comp hθ₂.wf hwk.wf hA)) (.eqSub_refl hσ.wf)
      (.eqTm_refl (.wfTm_conv (.wfTm_substTm hθ₂.wf (.wfTy_substTy hwk.wf hA) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₂.wf hwk.wf hA)))
    have h2 := Judge.eqTm_substTm_comp hσ.wf hθ₂.wf (.wfTy_substTy hwk.wf hA) hq.wf
    have hty_2 : EqTy Γ' (.substTy (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.comp Γ σ θ₂))
        (.substTy Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) σ) :=
      .eqTy_trans (.eqTy_substTy_comp hc2.wf hwk.wf hA) (.eqTy_symm hty_as)
    exact .eqTm_trans h1 (.eqTm_conv h2 (.eqCtx_refl hGp'.wfCtx) hty_2)
  have hlhs_e1 : EqTm Γ' (.substTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
        (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)) σ)
      (.map Δ A (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁)))
      (.substTy Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) σ) :=
    .eqTm_conv (.eqTm_trans
        (.eqTm_map_subst hσ.wf hA (wfSubEq_wkEqSub hDp.wfCtx hA hδ.wf)
          (.wfTm_conv (.wfTm_substTm hθ₁.wf (.wfTy_substTy hwk.wf hA) hq.wf)
            (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ₁.wf hwk.wf hA)))
        (.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) hwk_as hq1_sub))
      (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_symm (.eqTy_substTy_comp hσ.wf (.wfSub_comp hθ₂.wf hwk.wf) hA))
  have hlhs_wf : WfTmEq Γ' (.substTmEq Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
      (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ) σ)
      (.map Δ A (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂))
      (.substTy Δ A (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A))) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hσ.wf (.wfTy_substTy (.wfSub_comp hθ₂.wf hwk.wf) hA)
        (.wfTmEq_qEq hA hδ.wf))
      (.eqCtx_refl hGp'.wfCtx) hty_as hlhs_e1 hq2_sub
  exact canEqTmEq_of_right hG' (.substTy hG' hD hP hcw2) hmap1 hq2 hlhs_wf hrhs
    (.eqTmEq_qEq_subst hσ.wf hA hδ.wf)

/-- Induction case `eqTmEq_funext_subst`. -/
theorem canCase_eqTmEq_funext_subst {Γ Δ G D A B P Q f₁ f₂ α θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ)
    (hf₁ : RedTm Δ (.pi A B) D (piFam D Δ A B P Q) f₁)
    (hf₂ : RedTm Δ (.pi A B) D (piFam D Δ A B P Q) f₂)
    (hα : RedTmEquiv (.ext Δ A) B (extPres D Δ A P) Q α (wkApp Δ A B f₁) (wkApp Δ A B f₂)) :
    CanProp (.eqTmEq Γ (.substTmEq Δ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) θ)
      (.funext (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
        (.substTmEq (.ext Δ A) B (wkApp Δ A B f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ)))
      (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTy Δ (.pi A B) θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPpi := presentedByTyFamily_pi hDp hPp hQp
  have hf1s := redTm_substTm hGp hDp hPpi hθ hf₁
  have hf2s := redTm_substTm hGp hDp hPpi hθ hf₂
  have hlhs := redTmEquiv_substTmEq hGp hDp hPpi hθ hf₁.wf hf₂.wf
    (redTmEquiv_funext hDp hPp hQp hf₁ hf₂ hα)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hAθ := Judge.wfTy_substTy hθ.wf hA; have hBlift := Judge.wfTy_substTy hlift hB
  have hα_s : WfTmEq (.ext Γ (.substTy Δ A θ))
      (.substTmEq (.ext Δ A) B (wkApp Δ A B f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ))
      (wkApp Γ (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f₁ θ))
      (wkApp Γ (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f₂ θ))
      (.substTy (.ext Δ A) B (liftSub Γ Δ A θ)) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hlift hB hα.wf)
      (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hAθ)) (.eqTy_refl hBlift)
      (eqTm_wkApp_liftSub hGp.wfCtx hDp.wfCtx hA hB hf₁.wf hθ.wf)
      (eqTm_wkApp_liftSub hGp.wfCtx hDp.wfCtx hA hB hf₂.wf hθ.wf)
  have hf1_pi : WfTm Γ (.substTm Δ (.pi A B) f₁ θ)
      (.pi (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv hf1s.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ.wf hA hB)
  have hf2_pi : WfTm Γ (.substTm Δ (.pi A B) f₂ θ)
      (.pi (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv hf2s.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ.wf hA hB)
  have hrhs_wf : WfTmEq Γ (.funext (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
      (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
      (.substTmEq (.ext Δ A) B (wkApp Δ A B f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ)))
      (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTy Δ (.pi A B) θ) :=
    .wfTmEq_conv (.wfTmEq_funext hAθ hBlift hf1_pi hf2_pi hα_s)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_pi_subst hθ.wf hA hB))
      (.eqTm_refl hf1_pi) (.eqTm_refl hf2_pi)
  exact canEqTmEq_of_left hG (.substTy hG hD (.pi hD hP hQ) hθ) hf1s hf2s hlhs hrhs_wf
    (.eqTmEq_funext_subst hθ.wf hA hB hf₁.wf hf₂.wf hα.wf)

/-- Induction case `eqTmEq_appEq_subst`. -/
theorem canCase_eqTmEq_appEq_subst {Γ Δ G D A B P Q f₁ f₂ a₁ a₂ α β θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ)
    (hf₁ : RedTm Δ (.pi A B) D (piFam D Δ A B P Q) f₁)
    (hf₂ : RedTm Δ (.pi A B) D (piFam D Δ A B P Q) f₂)
    (ha₁ : RedTm Δ A D P a₁) (ha₂ : RedTm Δ A D P a₂)
    (hα : RedTmEquiv Δ (.pi A B) D (piFam D Δ A B P Q) α f₁ f₂)
    (hβ : RedTmEquiv Δ A D P β a₁ a₂) :
    CanProp (.eqTmEq Γ
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ β) (.app A B f₁ a₁)) (.app A B f₂ a₂)
        (.appEq A B f₁ f₂ a₁ a₂ α β) θ)
      (.appEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
        (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
        (.substTmEq Δ (.pi A B) f₁ f₂ α θ) (.substTmEq Δ A a₁ a₂ β θ))
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
          (.substTmEq Δ A a₁ a₂ β θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.app A B f₂ a₂) θ)
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hDext := presentedByCtx_ext hDp hPp
  have ha1θ := redTm_substTm hGp hDp hPp hθ ha₁
  have ha2θ := redTm_substTm hGp hDp hPp hθ ha₂
  have hβθ := redTmEquiv_substTmEq hGp hDp hPp hθ ha₁.wf ha₂.wf hβ
  have hext1 := redSub_ext hGp hDp hPp hθ ha1θ
  have hext2 := redSub_ext hGp hDp hPp hθ ha2θ
  have hextEq := redSubEquiv_extEq hGp hDp hPp hθ hθ (redSubEquiv_refl hθ) ha1θ ha2θ
    (redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPp hθ) hGp.wfCtx
      (.wfTy_substTy hθ.wf hA) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ.wf hA))
      (.wfTm_map hA (.wfSubEq_refl hθ.wf) ha1θ.wf) ha2θ.wf
      (.eqTm_symm (.eqTm_map_refl hθ.wf hA ha1θ.wf)) (.eqTm_refl ha2θ.wf) hβθ
      (.wfTmEq_conv hβθ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ.wf hA))
        (.eqTm_symm (.eqTm_map_refl hθ.wf hA ha1θ.wf)) (.eqTm_refl ha2θ.wf))
      (.eqTmEq_refl hβθ.wf))
  have hsub1 := redSub_subSingle hDp hPp ha₁; have hsub2 := redSub_subSingle hDp hPp ha₂
  have hPsub1 := presentedByTyFamily_substTy hDp hDext hQp hsub1
  have hPsub2 := presentedByTyFamily_substTy hDp hDext hQp hsub2
  have happ1 := redTm_app hDp hPp hQp hf₁ ha₁; have happ2 := redTm_app hDp hPp hQp hf₂ ha₂
  have happ1θ_raw := redTm_substTm hGp hDp hPsub1 hθ happ1
  have happ2θ_raw := redTm_substTm hGp hDp hPsub2 hθ happ2
  have hPeq1 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a₁)) θ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a₁ θ)) :=
    (substTyFam_comp hGp hDp hθ hsub1.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₁.wf hθ.wf))
  have hPeq2 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a₂)) θ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a₂ θ)) :=
    (substTyFam_comp hGp hDp hθ hsub2.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₂.wf hθ.wf))
  have hty1 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha₁.wf
  have hty2 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha₂.wf
  have happ1θ : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₁ θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a₁ θ)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ) :=
    hPeq1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub1 hθ) hGp.wfCtx
      (.wfTy_substTy hext1.wf hB) (.eqCtx_refl hGp.wfCtx) hty1 happ1θ_raw
      (.wfTm_conv happ1θ_raw.wf (.eqCtx_refl hGp.wfCtx) hty1) (.eqTm_refl happ1θ_raw.wf)
  have happ2θ : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a₂ θ)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.app A B f₂ a₂) θ) :=
    hPeq2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub2 hθ) hGp.wfCtx
      (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty2 happ2θ_raw
      (.wfTm_conv happ2θ_raw.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl happ2θ_raw.wf)
  have hmap1 := redTm_map hGp hDext hQp hext1 hext2 hextEq happ1θ
  have hsubEqD := redSubEquiv_subEqSingle hDp hPp ha₁ ha₂ hβ
  have hmapD := redTm_map hDp hDext hQp hsub1 hsub2 hsubEqD happ1
  have hlhs_raw := redTmEquiv_substTmEq hGp hDp hPsub2 hθ hmapD.wf happ2.wf
    (redTmEquiv_appEq hDp hPp hQp hf₁.wf hf₂.wf ha₁ ha₂ hα hβ)
  have hlhs_e1 : EqTm Γ (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ β) (.app A B f₁ a₁)) θ)
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
          (.substTmEq Δ A a₁ a₂ β θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ))
      (.substTy Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) θ) :=
    .eqTm_conv (.eqTm_trans (.eqTm_map_subst hθ.wf hB hsubEqD.wf happ1.wf)
        (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
          (.eqSubEq_conv (eqSubEq_comp_subEqSingle_gen hGp.wfCtx hDp.wfCtx hA hθ.wf
              ha₁.wf ha₂.wf hβ.wf)
            (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
            (.eqSub_symm (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₁.wf hθ.wf))
            (.eqSub_symm (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₂.wf hθ.wf)))
          (.eqTm_refl (.wfTm_conv happ1θ_raw.wf (.eqCtx_refl hGp.wfCtx)
            (.eqTy_substTy_comp hθ.wf hsub1.wf hB)))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_comp hθ.wf hsub2.wf hB))
  have hlhs : RedTmEquiv Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a₂ θ)))
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ β) (.app A B f₁ a₁)) (.app A B f₂ a₂)
        (.appEq A B f₁ f₂ a₁ a₂ α β) θ)
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
          (.substTmEq Δ A a₁ a₂ β θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.app A B f₂ a₂) θ) :=
    hPeq2 ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub2 hθ) hGp.wfCtx
      (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty2 hmap1.wf happ2θ.wf
      hlhs_e1 (.eqTm_refl happ2θ_raw.wf) hlhs_raw
      (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty2 hlhs_e1 (.eqTm_refl happ2θ_raw.wf))
      (.eqTmEq_refl hlhs_raw.wf)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hAθ := Judge.wfTy_substTy hθ.wf hA; have hBlift := Judge.wfTy_substTy hlift hB
  have hαθ : WfTmEq Γ (.substTmEq Δ (.pi A B) f₁ f₂ α θ)
      (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.pi (.substTy Δ A θ)
        (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hθ.wf (.wfTy_pi hA hB) hα.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_pi_subst hθ.wf hA hB) (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_pi hA hB) hf₁.wf))
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_pi hA hB) hf₂.wf))
  have hf1_pi : WfTm Γ (.substTm Δ (.pi A B) f₁ θ)
      (.pi (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_pi hA hB) hf₁.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_pi_subst hθ.wf hA hB)
  have hty_lift := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha2θ.wf
  have hrhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subEqSingle Γ (.substTy Δ A θ) (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
          (.substTmEq Δ A a₁ a₂ β θ))
        (.app (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ A a₁ θ)))
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
          (.substTmEq Δ A a₁ a₂ β θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ))
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a₂ θ))) :=
    .eqTm_conv (.eqTm_trans
        (eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha1θ.wf ha2θ.wf hβθ.wf
          (.wfTm_app hAθ hBlift hf1_pi ha1θ.wf))
        (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
          (.eqSubEq_refl hextEq.wf) (.eqTm_symm (.eqTm_app_subst hθ.wf hA hB hf₁.wf ha₁.wf))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_lift)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_appEq hAθ hBlift hαθ hβθ.wf)
    (.eqCtx_refl hGp.wfCtx) hty_lift hrhs_e1
    (.eqTm_conv (.eqTm_symm (.eqTm_app_subst hθ.wf hA hB hf₂.wf ha₂.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_lift))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hD hP) hQ hext2) hmap1 happ2θ hlhs hrhs_wf
    (.eqTmEq_appEq_subst hθ.wf hA hB hα.wf hβ.wf)

/-- Induction case `eqTmEq_pairEq_subst`. -/
theorem canCase_eqTmEq_pairEq_subst {Γ Δ G D A B P Q a₁ a₂ b₁ b₂ α β θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ)
    (ha₁ : RedTm Δ A D P a₁) (ha₂ : RedTm Δ A D P a₂)
    (hα : RedTmEquiv Δ A D P α a₁ a₂)
    (hb₁ : RedTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) D
      (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a₁)) b₁)
    (hb₂ : RedTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) D
      (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a₂)) b₂)
    (hβ : RedTmEquiv Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) D
      (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a₂)) β
      (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂) :
    CanProp (.eqTmEq Γ
      (.substTmEq Δ (.sigma A B) (.pair A B a₁ b₁) (.pair A B a₂ b₂)
        (.pairEq A B a₁ a₂ b₁ b₂ α β) θ)
      (.pairEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ)
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ)
        (.substTmEq Δ A a₁ a₂ α θ)
        (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
          (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ β θ))
      (.substTm Δ (.sigma A B) (.pair A B a₁ b₁) θ)
      (.substTm Δ (.sigma A B) (.pair A B a₂ b₂) θ) (.substTy Δ (.sigma A B) θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPsig := presentedByTyFamily_sigma hDp hPp hQp
  have hp1 := redTm_pair hDp hPp hQp ha₁ hb₁; have hp2 := redTm_pair hDp hPp hQp ha₂ hb₂
  have hp1s := redTm_substTm hGp hDp hPsig hθ hp1
  have hp2s := redTm_substTm hGp hDp hPsig hθ hp2
  have hlhs := redTmEquiv_substTmEq hGp hDp hPsig hθ hp1.wf hp2.wf
    (redTmEquiv_pairEq hDp hPp hQp ha₁ ha₂ hα hb₁ hb₂ hβ)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hAθ := Judge.wfTy_substTy hθ.wf hA; have hBlift := Judge.wfTy_substTy hlift hB
  have ha1θ := Judge.wfTm_substTm hθ.wf hA ha₁.wf
  have ha2θ := Judge.wfTm_substTm hθ.wf hA ha₂.wf
  have hαθ := Judge.wfTmEq_substTmEq hθ.wf hA hα.wf
  have hsub1 := wfSub_subSingle hDp.wfCtx hA ha₁.wf
  have hsub2 := wfSub_subSingle hDp.wfCtx hA ha₂.wf
  have hsubEqD := wfSubEq_subEqSingle hDp.wfCtx hA ha₁.wf ha₂.wf hα.wf
  have hty1_c : EqTy Γ (.substTy Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) θ)
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a₁ θ))) :=
    .eqTy_trans (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha₁.wf)
      (.eqTy_symm (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha1θ))
  have hty2_c : EqTy Γ (.substTy Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) θ)
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a₂ θ))) :=
    .eqTy_trans (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha₂.wf)
      (.eqTy_symm (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha2θ))
  have hb1θ : WfTm Γ (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ)
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a₁ θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_substTy hsub1 hB) hb₁.wf) (.eqCtx_refl hGp.wfCtx) hty1_c
  have hb2θ : WfTm Γ (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ)
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a₂ θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_substTy hsub2 hB) hb₂.wf) (.eqCtx_refl hGp.wfCtx) hty2_c
  have hmap_eq : EqTm Γ
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) θ)
      (.map (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subEqSingle Γ (.substTy Δ A θ) (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
          (.substTmEq Δ A a₁ a₂ α θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ))
      (.substTy Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) θ) :=
    .eqTm_conv (.eqTm_trans
        (.eqTm_conv (.eqTm_trans (.eqTm_map_subst hθ.wf hB hsubEqD hb₁.wf)
            (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
              (.eqSubEq_conv (eqSubEq_comp_subEqSingle_gen hGp.wfCtx hDp.wfCtx hA hθ.wf
                  ha₁.wf ha₂.wf hα.wf)
                (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
                (.eqSub_symm (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₁.wf hθ.wf))
                (.eqSub_symm (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₂.wf hθ.wf)))
              (.eqTm_refl (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_substTy hsub1 hB) hb₁.wf)
                (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ.wf hsub1 hB)))))
          (.eqCtx_refl hGp.wfCtx)
          (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
            (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha₂.wf hθ.wf) (.eqTy_refl hB)))
        (.eqTm_symm (eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ.wf
          ha1θ ha2θ hαθ hb1θ)))
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha₂.wf))
  have hβθ : WfTmEq Γ (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ β θ)
      (.map (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subEqSingle Γ (.substTy Δ A θ) (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
          (.substTmEq Δ A a₁ a₂ α θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ)
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a₂ θ))) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hθ.wf (.wfTy_substTy hsub2 hB) hβ.wf)
      (.eqCtx_refl hGp.wfCtx) hty2_c hmap_eq
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_substTy hsub2 hB) hb₂.wf))
  have hrhs_wf : WfTmEq Γ (.pairEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
      (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ)
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ)
      (.substTmEq Δ A a₁ a₂ α θ)
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ β θ))
      (.substTm Δ (.sigma A B) (.pair A B a₁ b₁) θ)
      (.substTm Δ (.sigma A B) (.pair A B a₂ b₂) θ) (.substTy Δ (.sigma A B) θ) :=
    .wfTmEq_conv (.wfTmEq_pairEq hAθ hBlift hαθ hb1θ hb2θ hβθ) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_sigma_subst hθ.wf hA hB))
      (.eqTm_conv (.eqTm_symm (.eqTm_pair_subst hθ.wf hA hB ha₁.wf hb₁.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ.wf hA hB))
      (.eqTm_conv (.eqTm_symm (.eqTm_pair_subst hθ.wf hA hB ha₂.wf hb₂.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ.wf hA hB))
  exact canEqTmEq_of_left hG (.substTy hG hD (.sigma hD hP hQ) hθ) hp1s hp2s hlhs hrhs_wf
    (.eqTmEq_pairEq_subst hθ.wf hA hB hα.wf hb₁.wf hb₂.wf hβ.wf)

/-- Induction case `eqTmEq_fstEq_subst`. -/
theorem canCase_eqTmEq_fstEq_subst {Γ Δ G D A B P Q p₁ p₂ α θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ)
    (hp₁ : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p₁)
    (hp₂ : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p₂)
    (hα : RedTmEquiv Δ (.sigma A B) D (sigmaFam D Δ A B P Q) α p₁ p₂) :
    CanProp (.eqTmEq Γ (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ)
      (.fstEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
        (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
      (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.substTy Δ A θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hf1 := redTm_fst hDp hPp hQp hp₁; have hf2 := redTm_fst hDp hPp hQp hp₂
  have hf1s := redTm_substTm hGp hDp hPp hθ hf1
  have hf2s := redTm_substTm hGp hDp hPp hθ hf2
  have hlhs := redTmEquiv_substTmEq hGp hDp hPp hθ hf1.wf hf2.wf
    (redTmEquiv_fstEq hDp hPp hQp hp₁.wf hp₂.wf hα)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hαθ : WfTmEq Γ (.substTmEq Δ (.sigma A B) p₁ p₂ α θ)
      (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
      (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hθ.wf (.wfTy_sigma hA hB) hα.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ.wf hA hB)
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp₁.wf))
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp₂.wf))
  have hrhs_wf := Judge.wfTmEq_conv
    (.wfTmEq_fstEq (.wfTy_substTy hθ.wf hA) (.wfTy_substTy hlift hB) hαθ)
    (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ.wf hA))
    (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp₁.wf))
    (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp₂.wf))
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ) hf1s hf2s hlhs hrhs_wf
    (.eqTmEq_fstEq_subst hθ.wf hA hB hα.wf)

/-- Induction case `eqTmEq_sndEq_subst`. -/
theorem canCase_eqTmEq_sndEq_subst {Γ Δ G D A B P Q p₁ p₂ α θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ)
    (hp₁ : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p₁)
    (hp₂ : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p₂)
    (hα : RedTmEquiv Δ (.sigma A B) D (sigmaFam D Δ A B P Q) α p₁ p₂) :
    CanProp (.eqTmEq Γ
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂)))
        (.map (.ext Δ A) B (subEqSingle Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁))
        (.snd A B p₂) (.sndEq A B p₁ p₂ α) θ)
      (.sndEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
        (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ)
          (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) (.snd A B p₂) θ)
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hDext := presentedByCtx_ext hDp hPp
  have hf1 := redTm_fst hDp hPp hQp hp₁; have hf2 := redTm_fst hDp hPp hQp hp₂
  have hfe := redTmEquiv_fstEq hDp hPp hQp hp₁.wf hp₂.wf hα
  have hs1 := redTm_snd hDp hPp hQp hp₁; have hs2 := redTm_snd hDp hPp hQp hp₂
  have hf1θ := redTm_substTm hGp hDp hPp hθ hf1
  have hf2θ := redTm_substTm hGp hDp hPp hθ hf2
  have hfeθ := redTmEquiv_substTmEq hGp hDp hPp hθ hf1.wf hf2.wf hfe
  have hext1 := redSub_ext hGp hDp hPp hθ hf1θ
  have hext2 := redSub_ext hGp hDp hPp hθ hf2θ
  have hextEq := redSubEquiv_extEq hGp hDp hPp hθ hθ (redSubEquiv_refl hθ) hf1θ hf2θ
    (redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPp hθ) hGp.wfCtx
      (.wfTy_substTy hθ.wf hA) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ.wf hA))
      (.wfTm_map hA (.wfSubEq_refl hθ.wf) hf1θ.wf) hf2θ.wf
      (.eqTm_symm (.eqTm_map_refl hθ.wf hA hf1θ.wf)) (.eqTm_refl hf2θ.wf) hfeθ
      (.wfTmEq_conv hfeθ.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ.wf hA))
        (.eqTm_symm (.eqTm_map_refl hθ.wf hA hf1θ.wf)) (.eqTm_refl hf2θ.wf))
      (.eqTmEq_refl hfeθ.wf))
  have hsub1 := redSub_subSingle hDp hPp hf1; have hsub2 := redSub_subSingle hDp hPp hf2
  have hPsub1 := presentedByTyFamily_substTy hDp hDext hQp hsub1
  have hPsub2 := presentedByTyFamily_substTy hDp hDext hQp hsub2
  have hs1θ_raw := redTm_substTm hGp hDp hPsub1 hθ hs1
  have hs2θ_raw := redTm_substTm hGp hDp hPsub2 hθ hs2
  have hPeq1 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A (.fst A B p₁))) θ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p₁) θ)) :=
    (substTyFam_comp hGp hDp hθ hsub1.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hf1.wf hθ.wf))
  have hPeq2 : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A (.fst A B p₂))) θ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ)) :=
    (substTyFam_comp hGp hDp hθ hsub2.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hf2.wf hθ.wf))
  have hty1 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf hf1.wf
  have hty2 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf hf2.wf
  have hs1θ : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₁) θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p₁) θ)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ) :=
    hPeq1 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub1 hθ) hGp.wfCtx
      (.wfTy_substTy hext1.wf hB) (.eqCtx_refl hGp.wfCtx) hty1 hs1θ_raw
      (.wfTm_conv hs1θ_raw.wf (.eqCtx_refl hGp.wfCtx) hty1) (.eqTm_refl hs1θ_raw.wf)
  have hs2θ : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) (.snd A B p₂) θ) :=
    hPeq2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub2 hθ) hGp.wfCtx
      (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty2 hs2θ_raw
      (.wfTm_conv hs2θ_raw.wf (.eqCtx_refl hGp.wfCtx) hty2) (.eqTm_refl hs2θ_raw.wf)
  have hmap1 := redTm_map hGp hDext hQp hext1 hext2 hextEq hs1θ
  have hsubEqD := redSubEquiv_subEqSingle hDp hPp hf1 hf2 hfe
  have hmapD := redTm_map hDp hDext hQp hsub1 hsub2 hsubEqD hs1
  have hlhs_raw := redTmEquiv_substTmEq hGp hDp hPsub2 hθ hmapD.wf hs2.wf
    (redTmEquiv_sndEq hDp hPp hQp hp₁ hp₂ hα)
  have hlhs_e1 : EqTm Γ (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂)))
        (.map (.ext Δ A) B (subEqSingle Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁)) θ)
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ)
          (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ))
      (.substTy Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) θ) :=
    .eqTm_conv (.eqTm_trans (.eqTm_map_subst hθ.wf hB hsubEqD.wf hs1.wf)
        (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
          (.eqSubEq_conv (eqSubEq_comp_subEqSingle_gen hGp.wfCtx hDp.wfCtx hA hθ.wf
              hf1.wf hf2.wf hfe.wf)
            (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
            (.eqSub_symm (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hf1.wf hθ.wf))
            (.eqSub_symm (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hf2.wf hθ.wf)))
          (.eqTm_refl (.wfTm_conv hs1θ_raw.wf (.eqCtx_refl hGp.wfCtx)
            (.eqTy_substTy_comp hθ.wf hsub1.wf hB)))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_comp hθ.wf hsub2.wf hB))
  have hlhs : RedTmEquiv Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ)))
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂)))
        (.map (.ext Δ A) B (subEqSingle Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁))
        (.snd A B p₂) (.sndEq A B p₁ p₂ α) θ)
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ)
          (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) (.snd A B p₂) θ) :=
    hPeq2 ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub2 hθ) hGp.wfCtx
      (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty2 hmap1.wf hs2θ.wf
      hlhs_e1 (.eqTm_refl hs2θ_raw.wf) hlhs_raw
      (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty2 hlhs_e1 (.eqTm_refl hs2θ_raw.wf))
      (.eqTmEq_refl hlhs_raw.wf)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hAθ := Judge.wfTy_substTy hθ.wf hA; have hBlift := Judge.wfTy_substTy hlift hB
  have hp1_s : WfTm Γ (.substTm Δ (.sigma A B) p₁ θ)
      (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp₁.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ.wf hA hB)
  have hp2_s : WfTm Γ (.substTm Δ (.sigma A B) p₂ θ)
      (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp₂.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ.wf hA hB)
  have hαθ : WfTmEq Γ (.substTmEq Δ (.sigma A B) p₁ p₂ α θ)
      (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
      (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hθ.wf (.wfTy_sigma hA hB) hα.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ.wf hA hB)
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp₁.wf))
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp₂.wf))
  have hty_snd := Judge.eqTy_trans
    (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hAθ))
      (eqSub_subSingle_cong hGp.wfCtx hAθ (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hAθ)
        (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp₂.wf))) (.eqTy_refl hBlift))
    (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf hf2θ.wf)
  have hfst_r1 := Judge.wfTm_fst hAθ hBlift hp1_s
  have hfst_r2 := Judge.wfTm_fst hAθ hBlift hp2_s
  have hfe_r := Judge.wfTmEq_fstEq hAθ hBlift hαθ
  have hfe_eq := Judge.eqTmEq_symm (.eqTmEq_fstEq_subst hθ.wf hA hB hα.wf)
  have hrhs_e1 : EqTm Γ
      (.map (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subEqSingle Γ (.substTy Δ A θ)
          (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
            (.substTm Δ (.sigma A B) p₁ θ))
          (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
            (.substTm Δ (.sigma A B) p₂ θ))
          (.fstEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
            (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
            (.substTmEq Δ (.sigma A B) p₁ p₂ α θ)))
        (.snd (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.sigma A B) p₁ θ)))
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ)
          (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ))
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ)
          (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
            (.substTm Δ (.sigma A B) p₂ θ)))) := by
    have hstep1 := eqTm_map_subSingle_liftSub_gen hGp.wfCtx hDp.wfCtx hA hB hθ.wf
      hfst_r1 hfst_r2 hfe_r (.wfTm_snd hAθ hBlift hp1_s)
    have hstep2 := Judge.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA)) (.eqTy_refl hB)
      (.eqSubEq_extEq_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA)
        (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp₁.wf))
        (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp₂.wf))
        (.eqSubEq_refl (.wfSubEq_refl hθ.wf))
        (.eqTmEq_conv hfe_eq (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hAθ)
          (.eqTm_trans (.eqTm_fst_subst hθ.wf hA hB hp₁.wf)
            (.eqTm_symm (.eqTm_map_refl hθ.wf hA hfst_r1)))
          (.eqTm_fst_subst hθ.wf hA hB hp₂.wf)))
      (.eqTm_conv (.eqTm_symm (.eqTm_snd_subst hθ.wf hA hB hp₁.wf)) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ.wf)
            (.eqTm_fst_subst hθ.wf hA hB hp₁.wf)) (.eqTy_refl hB)))
    have hty_mid : EqTy Γ (.substTy (.ext Δ A) B (.ext Δ A θ
          (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
            (.substTm Δ (.sigma A B) p₂ θ))))
        (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ))) :=
      .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ.wf)
          (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp₂.wf))) (.eqTy_refl hB)
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv hstep1 (.eqCtx_refl hGp.wfCtx) hty_mid)
        (.eqTm_conv hstep2 (.eqCtx_refl hGp.wfCtx) hty_mid))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_snd)
  have hrhs_wf := Judge.wfTmEq_conv (.wfTmEq_sndEq hAθ hBlift hαθ)
    (.eqCtx_refl hGp.wfCtx) hty_snd hrhs_e1
    (.eqTm_conv (.eqTm_symm (.eqTm_snd_subst hθ.wf hA hB hp₂.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty_snd))
  exact canEqTmEq_of_left hG (.substTy hG (.ext hD hP) hQ hext2) hmap1 hs2θ hlhs hrhs_wf
    (.eqTmEq_sndEq_subst hθ.wf hA hB hα.wf)

/-- Induction case `eqTmEq_homElim_subst`. -/
theorem canCase_eqTmEq_homElim_subst {Γ Δ G D A P M N p θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hθ : RedSub Γ Δ G D θ) (hM : RedTm Δ A D P M) (hN : RedTm Δ A D P N)
    (hp : RedTm Δ (.idTy A M N) D (idTyFam D Δ A M N P) p) :
    CanProp (.eqTmEq Γ (.substTmEq Δ A M N (.homElim A M N p) θ)
      (.homElim (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)
        (.substTm Δ (.idTy A M N) p θ))
      (.substTm Δ A M θ) (.substTm Δ A N θ) (.substTy Δ A θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hMs := redTm_substTm hGp hDp hPp hθ hM
  have hNs := redTm_substTm hGp hDp hPp hθ hN
  have hlhs := redTmEquiv_substTmEq hGp hDp hPp hθ hM.wf hN.wf
    (redTmEquiv_homElim hDp hPp hM.wf hN.wf hp)
  have hpθ : WfTm Γ (.substTm Δ (.idTy A M N) p θ)
      (.idTy (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_idTy hA hM.wf hN.wf) hp.wf)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_idTy_subst hθ.wf hA hM.wf hN.wf)
  have hrhs_wf := Judge.wfTmEq_homElim (.wfTy_substTy hθ.wf hA) hMs.wf hNs.wf hpθ
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ) hMs hNs hlhs hrhs_wf
    (.eqTmEq_homElim_subst hθ.wf hA hM.wf hN.wf hp.wf)

/-- Induction case `eqTmEq_ua_subst`. -/
theorem canCase_eqTmEq_ua_subst {Γ Δ G D a b f g fg gf θ Pf Pg}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hθ : RedSub Γ Δ G D θ)
    (ha : RedTm Δ .univ D (univFam D) a) (hb : RedTm Δ .univ D (univFam D) b)
    (hPf : PRelTy Δ D (arrTy Δ (.el a) (.el b)) Pf)
    (hf : RedTm Δ (arrTy Δ (.el a) (.el b)) D Pf f)
    (hPg : PRelTy Δ D (arrTy Δ (.el b) (.el a)) Pg)
    (hg : RedTm Δ (arrTy Δ (.el b) (.el a)) D Pg g)
    (hfg : WfTm Δ fg (uaRightInvTy Δ a b f g)) (hgf : WfTm Δ gf (uaLeftInvTy Δ a b f g)) :
    CanProp (.eqTmEq Γ (.substTmEq Δ .univ a b (.ua a b f g fg gf) θ)
      (.ua (.substTm Δ .univ a θ) (.substTm Δ .univ b θ)
        (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ)
        (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)
        (.substTm Δ (uaRightInvTy Δ a b f g) fg θ)
        (.substTm Δ (uaLeftInvTy Δ a b f g) gf θ))
      (.substTm Δ .univ a θ) (.substTm Δ .univ b θ) .univ) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPu := presentedByTyFamily_univ hDp; have huG := Judge.wfTy_univ hGp.wfCtx
  have hPa := presentedByTyFamily_el hDp ha; have hPb := presentedByTyFamily_el hDp hb
  have hPf' : PRelTy Δ D (arrTy Δ (.el a) (.el b))
      (piFam D Δ (.el a) (.substTy Δ (.el b) (.wk Δ (.el a))) (elFam D Δ a)
        (substTyFam (extPres D Δ (.el a) (elFam D Δ a)) (.ext Δ (.el a)) Δ (elFam D Δ b)
          (.wk Δ (.el a)))) :=
    .pi hD (.el hD ha) (.substTy (.ext hD (.el hD ha)) hD (.el hD hb) (redSub_wk hDp hPa))
  have hPg' : PRelTy Δ D (arrTy Δ (.el b) (.el a))
      (piFam D Δ (.el b) (.substTy Δ (.el a) (.wk Δ (.el b))) (elFam D Δ b)
        (substTyFam (extPres D Δ (.el b) (elFam D Δ b)) (.ext Δ (.el b)) Δ (elFam D Δ a)
          (.wk Δ (.el b)))) :=
    .pi hD (.el hD hb) (.substTy (.ext hD (.el hD hb)) hD (.el hD ha) (redSub_wk hDp hPb))
  have hPfeq := pRelTy_unique hPf hPf'; subst hPfeq
  have hPgeq := pRelTy_unique hPg hPg'; subst hPgeq
  have haθ_raw := redTm_substTm hGp hDp hPu hθ ha
  have hbθ_raw := redTm_substTm hGp hDp hPu hθ hb
  have haθ : RedTm Γ .univ G (univFam G) (.substTm Δ .univ a θ) :=
    (substTyFam_univ hDp hθ) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPu hθ)
      hGp.wfCtx huG (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf) haθ_raw
      (.wfTm_conv haθ_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf))
      (.eqTm_refl haθ_raw.wf)
  have hbθ : RedTm Γ .univ G (univFam G) (.substTm Δ .univ b θ) :=
    (substTyFam_univ hDp hθ) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPu hθ)
      hGp.wfCtx huG (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf) hbθ_raw
      (.wfTm_conv hbθ_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf))
      (.eqTm_refl hbθ_raw.wf)
  have hlhs_raw := redTmEquiv_substTmEq hGp hDp hPu hθ ha.wf hb.wf
    (redTmEquiv_ua hDp ha hb hf hg hfg hgf)
  have hlhs : RedTmEquiv Γ .univ G (univFam G) (.substTmEq Δ .univ a b (.ua a b f g fg gf) θ)
      (.substTm Δ .univ a θ) (.substTm Δ .univ b θ) :=
    (substTyFam_univ hDp hθ) ▸ redTmEquiv_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPu hθ)
      hGp.wfCtx huG (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf) haθ.wf hbθ.wf
      (.eqTm_refl haθ_raw.wf) (.eqTm_refl hbθ_raw.wf) hlhs_raw
      (.wfTmEq_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf)
        (.eqTm_refl haθ_raw.wf) (.eqTm_refl hbθ_raw.wf))
      (.eqTmEq_refl hlhs_raw.wf)
  have eA := Judge.eqTy_el_subst hθ.wf ha.wf; have eB := Judge.eqTy_el_subst hθ.wf hb.wf
  have hfθ : WfTm Γ (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ)
      (arrTy Γ (.el (.substTm Δ .univ a θ)) (.el (.substTm Δ .univ b θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (wfTy_arrTy hDp.wfCtx (.wfTy_el ha.wf) (.wfTy_el hb.wf)) hf.wf)
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_trans (eqTy_arrTy_subst hGp.wfCtx hDp.wfCtx (.wfTy_el ha.wf) (.wfTy_el hb.wf) hθ.wf)
        (eqTy_arrTy_cong hGp.wfCtx eA eB))
  have hgθ : WfTm Γ (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)
      (arrTy Γ (.el (.substTm Δ .univ b θ)) (.el (.substTm Δ .univ a θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (wfTy_arrTy hDp.wfCtx (.wfTy_el hb.wf) (.wfTy_el ha.wf)) hg.wf)
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_trans (eqTy_arrTy_subst hGp.wfCtx hDp.wfCtx (.wfTy_el hb.wf) (.wfTy_el ha.wf) hθ.wf)
        (eqTy_arrTy_cong hGp.wfCtx eB eA))
  have hfgθ : WfTm Γ (.substTm Δ (uaRightInvTy Δ a b f g) fg θ)
      (uaRightInvTy Γ (.substTm Δ .univ a θ) (.substTm Δ .univ b θ)
        (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ) (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (wfTy_uaRightInvTy hDp.wfCtx ha.wf hb.wf hf.wf hg.wf) hfg)
      (.eqCtx_refl hGp.wfCtx)
      (eqTy_uaRightInvTy_subst hGp.wfCtx hDp.wfCtx ha.wf hb.wf hf.wf hg.wf hθ.wf)
  have hgfθ : WfTm Γ (.substTm Δ (uaLeftInvTy Δ a b f g) gf θ)
      (uaLeftInvTy Γ (.substTm Δ .univ a θ) (.substTm Δ .univ b θ)
        (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ) (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (wfTy_uaRightInvTy hDp.wfCtx hb.wf ha.wf hg.wf hf.wf) hgf)
      (.eqCtx_refl hGp.wfCtx)
      (eqTy_uaRightInvTy_subst hGp.wfCtx hDp.wfCtx hb.wf ha.wf hg.wf hf.wf hθ.wf)
  have hrhs_wf := Judge.wfTmEq_ua haθ.wf hbθ.wf hfθ hgθ hfgθ hgfθ
  exact canEqTmEq_of_left hG (.univ hG) haθ hbθ hlhs hrhs_wf
    (.eqTmEq_ua_subst hθ.wf ha.wf hb.wf hf.wf hg.wf hfg hgf)

end

end Papers.arxiv_2308_09621
