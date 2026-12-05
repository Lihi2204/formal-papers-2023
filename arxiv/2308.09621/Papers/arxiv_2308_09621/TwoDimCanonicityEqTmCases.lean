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

public import Papers.arxiv_2308_09621.TwoDimCanonicityPRel
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps

/-!
# Canonicity Induction Cases for Equality of Substitutions and Terms

Proves the complex substitution-equality, substitution-equivalence-equality, and term-equality
cases of the mutual induction for Theorem 27 (`arXiv:2308.09621`, `main.tex:1137-1155`).

## Main results

* `Papers.arxiv_2308_09621.eqTy_substTy_subSingle_liftSub`, `eqTy_substTy_subSingle_subst`:
  general-context fiber commutation and substitution laws.
* `Papers.arxiv_2308_09621.canCase_eqSubEq_extEq_eta`, `canCase_eqSubEq_extEq_trans`,
  `canCase_eqSubEq_extEq_comp_left`, `canCase_eqSubEq_ext_compEq`.
* `Papers.arxiv_2308_09621.canCase_eqTm_boolInd_subst`, `canCase_eqTm_lam_subst`,
  `canCase_eqTm_app_subst`, `canCase_eqTm_pair_subst`, `canCase_eqTm_fst_subst`,
  `canCase_eqTm_snd_subst`, `canCase_eqTm_homIntro_subst`, `canCase_eqTm_map_pi_app`,
  `canCase_eqTm_map_sigma_fst`, `canCase_eqTm_map_sigma_snd`, `canCase_eqTm_map_idTy`,
  `canCase_eqTm_map_el`, `canCase_eqTm_coeU_ua`, `canCase_eqTm_coeU_symm_ua`,
  `canCase_eqTm_pi_eta`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Shared Syntactic Fiber Helpers -/

/-- General context fiber commutation `B[θ⁺][id, a] ≡ B[θ, a]` for `Γ ⊢ θ : Δ` and
`Γ ⊢ a : A[θ]`. -/
theorem eqTy_substTy_subSingle_liftSub {Γ Δ A B θ a}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hB : WfTy (.ext Δ A) B)
    (hθ : WfSub Γ θ Δ) (ha : WfTm Γ a (.substTy Δ A θ)) :
    EqTy Γ
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) a))
      (.substTy (.ext Δ A) B (.ext Δ A θ a)) :=
  .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hΓ (.wfTy_substTy hθ hA) ha)
      (wfSub_liftSub hΓ hA hθ) hB)
    (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΔ hA))
      (eqSub_subSingle_comp_liftSub hΓ hΔ hA hθ ha) (.eqTy_refl hB))

/-- General context substitution law `a[θ] : A[id][θ] ≡ a[θ] : A[θ]`. -/
theorem eqTm_substTm_substTy_id_gen {Γ Δ A a θ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (ha : WfTm Δ a A) (hθ : WfSub Γ θ Δ) :
    EqTm Γ (.substTm Δ (.substTy Δ A (.id Δ)) a θ) (.substTm Δ A a θ) (.substTy Δ A θ) :=
  .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΔ) (.eqTy_substTy_id hA) (.eqSub_refl hθ)
      (.eqTm_refl (.wfTm_conv ha (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA)))))
    (.eqCtx_refl hΓ)
    (.eqTy_trans (.eqTy_substTy_comp hθ (.wfSub_id hΔ) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΔ) (.eqSub_comp_id hθ) (.eqTy_refl hA)))

/-- General context composition law `θ ≫ (id, a) ≡ (θ, a[θ])`. -/
theorem eqSub_comp_subSingle_gen {Γ Δ A a θ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (ha : WfTm Δ a A) (hθ : WfSub Γ θ Δ) :
    EqSub Γ (.comp Δ θ (subSingle Δ A a)) (.ext Δ A θ (.substTm Δ A a θ)) (.ext Δ A) :=
  .eqSub_trans (.eqSub_ext_comp hθ (.wfSub_id hΔ) hA
      (.wfTm_conv ha (.eqCtx_refl hΔ) (.eqTy_symm (.eqTy_substTy_id hA))))
    (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSub_comp_id hθ)
      (.eqTm_conv (eqTm_substTm_substTy_id_gen hΓ hΔ hA ha hθ) (.eqCtx_refl hΓ)
        (.eqTy_substTy_cong (.eqCtx_refl hΔ) (.eqSub_symm (.eqSub_comp_id hθ)) (.eqTy_refl hA))))

/-- General context fiber substitution law `B[id, a][θ] ≡ B[θ, a[θ]]` for `Γ ⊢ θ : Δ` and
`Δ ⊢ a : A`. -/
theorem eqTy_substTy_subSingle_subst {Γ Δ A B θ a}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hB : WfTy (.ext Δ A) B)
    (hθ : WfSub Γ θ Δ) (ha : WfTm Δ a A) :
    EqTy Γ
      (.substTy Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) θ)
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a θ))) :=
  .eqTy_trans (.eqTy_substTy_comp hθ (wfSub_subSingle hΔ hA ha) hB)
    (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΔ hA))
      (eqSub_comp_subSingle_gen hΓ hΔ hA ha hθ) (.eqTy_refl hB))

/-! ### Complex `eqSubEq` Induction Cases -/

/-- Induction case `eqSubEq_extEq_eta`. -/
theorem canCase_eqSubEq_extEq_eta {Γ Δ G D A P θ₁ θ₂ δ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hθ₁ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₁)
    (hθ₂ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₂)
    (hδ : RedSubEquiv Γ (.ext Δ A) G (extPres D Δ A P) δ θ₁ θ₂) :
    CanProp (.eqSubEq Γ (.extEq Δ A
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
        (wkEqSub Δ A δ) (.qEq Δ A δ)) δ θ₁ θ₂ (.ext Δ A)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  have hA := hPp.wfTy; have hwk := Judge.wfSub_wk hDp.wfCtx hA
  have hAwk := Judge.wfTy_substTy hwk hA; have hq := Judge.wfTm_q hDp.wfCtx hA
  have hq1 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
      (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₁.wf hAwk hq) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ₁.wf hwk hA)
  have hq2 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₂.wf hAwk hq) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ₂.wf hwk hA)
  have hlhs_wf : WfSubEq Γ (.extEq Δ A
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (wkEqSub Δ A δ) (.qEq Δ A δ)) θ₁ θ₂ (.ext Δ A) :=
    .wfSubEq_conv (.wfSubEq_extEq hA (wfSubEq_wkEqSub hDp.wfCtx hA hδ.wf) hq1 hq2
        (.wfTmEq_qEq hA hδ.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
      (.eqSub_ext_eta hA hθ₁.wf) (.eqSub_ext_eta hA hθ₂.wf)
  exact canEqSubEq_of_right hG (.ext hD hP) hθ₁ hθ₂ hlhs_wf hδ (.eqSubEq_extEq_eta hA hδ.wf)

/-- Induction case `eqSubEq_extEq_trans`. -/
theorem canCase_eqSubEq_extEq_trans {Γ Δ G D A P θ₁ θ₂ θ₃ M₁ M₂ M₃ δ₁ δ₂ α₁ α₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂) (hθ₃ : RedSub Γ Δ G D θ₃)
    (hδ₁ : RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂) (hδ₂ : RedSubEquiv Γ Δ G D δ₂ θ₂ θ₃)
    (hM₁ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₁)
    (hM₂ : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) M₂)
    (hM₃ : RedTm Γ (.substTy Δ A θ₃) G (substTyFam G Γ Δ P θ₃) M₃)
    (hα₁ : RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) α₁ (.map Δ A δ₁ M₁) M₂)
    (hα₂ : RedTmEquiv Γ (.substTy Δ A θ₃) G (substTyFam G Γ Δ P θ₃) α₂ (.map Δ A δ₂ M₂) M₃) :
    CanProp (.eqSubEq Γ
      (.trans (.ext Δ A θ₂ M₂) (.extEq Δ A M₁ M₂ δ₁ α₁) (.extEq Δ A M₂ M₃ δ₂ α₂))
      (.extEq Δ A M₁ M₃ (.trans θ₂ δ₁ δ₂)
        (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) M₂ α₁) α₂))
      (.ext Δ A θ₁ M₁) (.ext Δ A θ₃ M₃) (.ext Δ A)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have he1 := redSub_ext hGp hDp hPp hθ₁ hM₁
  have he2 := redSub_ext hGp hDp hPp hθ₂ hM₂
  have he3 := redSub_ext hGp hDp hPp hθ₃ hM₃
  have hlhs := redSubEquiv_trans hGp (presentedByCtx_ext hDp hPp) he1.wf he3.wf
    (redSubEquiv_extEq hGp hDp hPp hθ₁ hθ₂ hδ₁ hM₁ hM₂ hα₁)
    (redSubEquiv_extEq hGp hDp hPp hθ₂ hθ₃ hδ₂ hM₂ hM₃ hα₂)
  have hrhs_wf : WfSubEq Γ (.extEq Δ A M₁ M₃ (.trans θ₂ δ₁ δ₂)
      (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) M₂ α₁) α₂))
      (.ext Δ A θ₁ M₁) (.ext Δ A θ₃ M₃) (.ext Δ A) :=
    .wfSubEq_extEq hA (.wfSubEq_trans hδ₁.wf hδ₂.wf) hM₁.wf hM₃.wf
      (.wfTmEq_conv (.wfTmEq_trans (.wfTmEq_mapEq hA hδ₂.wf hα₁.wf) hα₂.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hθ₃.wf hA))
        (.eqTm_symm (.eqTm_map_trans hA hδ₁.wf hδ₂.wf hM₁.wf)) (.eqTm_refl hM₃.wf))
  exact canEqSubEq_of_left hG (.ext hD hP) he1 he3 hlhs hrhs_wf
    (.eqSubEq_extEq_trans hA hδ₁.wf hδ₂.wf hM₁.wf hM₂.wf hM₃.wf hα₁.wf hα₂.wf)

/-- Induction case `eqSubEq_extEq_comp_left`. -/
theorem canCase_eqSubEq_extEq_comp_left {Γ' Γ Δ G' G D A P σ θ₁ θ₂ M₁ M₂ δ α}
    (hG' : PRelCtx Γ' G') (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hσ : RedSub Γ' Γ G' G σ)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM₁ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₁)
    (hM₂ : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) M₂)
    (hα : RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) α (.map Δ A δ M₁) M₂) :
    CanProp (.eqSubEq Γ' (.compEq Γ (.refl σ) (.extEq Δ A M₁ M₂ δ α))
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₂) M₂ σ)
        (.compEq Γ (.refl σ) δ) (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ))
      (.comp Γ σ (.ext Δ A θ₁ M₁)) (.comp Γ σ (.ext Δ A θ₂ M₂)) (.ext Δ A)) := by
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have he1 := redSub_ext hGp hDp hPp hθ₁ hM₁
  have he2 := redSub_ext hGp hDp hPp hθ₂ hM₂
  have hc1 := redSub_comp hGp' (presentedByCtx_ext hDp hPp) hσ he1
  have hc2 := redSub_comp hGp' (presentedByCtx_ext hDp hPp) hσ he2
  have hlhs := redSubEquiv_compEq hGp' (presentedByCtx_ext hDp hPp)
    hσ.wf hσ.wf he1.wf he2.wf (redSubEquiv_refl hσ)
    (redSubEquiv_extEq hGp hDp hPp hθ₁ hθ₂ hδ hM₁ hM₂ hα)
  have hM1s : WfTm Γ' (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTy Δ A (.comp Γ σ θ₁)) :=
    .wfTm_conv (.wfTm_substTm hσ.wf (.wfTy_substTy hθ₁.wf hA) hM₁.wf) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ.wf hθ₁.wf hA)
  have hM2s : WfTm Γ' (.substTm Γ (.substTy Δ A θ₂) M₂ σ) (.substTy Δ A (.comp Γ σ θ₂)) :=
    .wfTm_conv (.wfTm_substTm hσ.wf (.wfTy_substTy hθ₂.wf hA) hM₂.wf) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)
  have hαs : WfTmEq Γ' (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ)
      (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₁ σ))
      (.substTm Γ (.substTy Δ A θ₂) M₂ σ) (.substTy Δ A (.comp Γ σ θ₂)) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hσ.wf (.wfTy_substTy hθ₂.wf hA) hα.wf)
      (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)
      (.eqTm_conv (.eqTm_map_subst hσ.wf hA hδ.wf hM₁.wf) (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_symm (.eqTy_substTy_comp hσ.wf hθ₂.wf hA)))
      (.eqTm_refl (.wfTm_substTm hσ.wf (.wfTy_substTy hθ₂.wf hA) hM₂.wf))
  have hrhs_wf : WfSubEq Γ'
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₂) M₂ σ)
        (.compEq Γ (.refl σ) δ) (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ))
      (.comp Γ σ (.ext Δ A θ₁ M₁)) (.comp Γ σ (.ext Δ A θ₂ M₂)) (.ext Δ A) :=
    .wfSubEq_conv (.wfSubEq_extEq hA (.wfSubEq_compEq (.wfSubEq_refl hσ.wf) hδ.wf) hM1s hM2s hαs)
      (.eqCtx_refl hGp'.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
      (.eqSub_symm (.eqSub_ext_comp hσ.wf hθ₁.wf hA hM₁.wf))
      (.eqSub_symm (.eqSub_ext_comp hσ.wf hθ₂.wf hA hM₂.wf))
  exact canEqSubEq_of_left hG' (.ext hD hP) hc1 hc2 hlhs hrhs_wf
    (.eqSubEq_extEq_comp_left hσ.wf hA hδ.wf hM₁.wf hM₂.wf hα.wf)

/-- Induction case `eqSubEq_ext_compEq`. -/
theorem canCase_eqSubEq_ext_compEq {Γ' Γ Δ G' G D A P σ₁ σ₂ δ θ M}
    (hG' : PRelCtx Γ' G') (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hσ₁ : RedSub Γ' Γ G' G σ₁) (hσ₂ : RedSub Γ' Γ G' G σ₂)
    (hδ : RedSubEquiv Γ' Γ G' G δ σ₁ σ₂)
    (hθ : RedSub Γ Δ G D θ)
    (hM : RedTm Γ (.substTy Δ A θ) G (substTyFam G Γ Δ P θ) M) :
    CanProp (.eqSubEq Γ' (.compEq Γ δ (.refl (.ext Δ A θ M)))
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTm Γ (.substTy Δ A θ) M σ₂)
        (.compEq Γ δ (.refl θ)) (.resp Γ (.substTy Δ A θ) M δ))
      (.comp Γ σ₁ (.ext Δ A θ M)) (.comp Γ σ₂ (.ext Δ A θ M)) (.ext Δ A)) := by
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have he := redSub_ext hGp hDp hPp hθ hM
  have hc1 := redSub_comp hGp' (presentedByCtx_ext hDp hPp) hσ₁ he
  have hc2 := redSub_comp hGp' (presentedByCtx_ext hDp hPp) hσ₂ he
  have hlhs := redSubEquiv_compEq hGp' (presentedByCtx_ext hDp hPp)
    hσ₁.wf hσ₂.wf he.wf he.wf hδ (redSubEquiv_refl he)
  have hM1s : WfTm Γ' (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTy Δ A (.comp Γ σ₁ θ)) :=
    .wfTm_conv (.wfTm_substTm hσ₁.wf (.wfTy_substTy hθ.wf hA) hM.wf) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ₁.wf hθ.wf hA)
  have hM2s : WfTm Γ' (.substTm Γ (.substTy Δ A θ) M σ₂) (.substTy Δ A (.comp Γ σ₂ θ)) :=
    .wfTm_conv (.wfTm_substTm hσ₂.wf (.wfTy_substTy hθ.wf hA) hM.wf) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ₂.wf hθ.wf hA)
  have hresp : WfTmEq Γ' (.resp Γ (.substTy Δ A θ) M δ)
      (.map Δ A (.compEq Γ δ (.refl θ)) (.substTm Γ (.substTy Δ A θ) M σ₁))
      (.substTm Γ (.substTy Δ A θ) M σ₂) (.substTy Δ A (.comp Γ σ₂ θ)) :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_substTy hθ.wf hA) hM.wf hδ.wf)
      (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ₂.wf hθ.wf hA)
      (.eqTm_conv (.eqTm_map_substTy hθ.wf hA hδ.wf hM1s) (.eqCtx_refl hGp'.wfCtx)
        (.eqTy_symm (.eqTy_substTy_comp hσ₂.wf hθ.wf hA)))
      (.eqTm_refl (.wfTm_substTm hσ₂.wf (.wfTy_substTy hθ.wf hA) hM.wf))
  have hrhs_wf : WfSubEq Γ'
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTm Γ (.substTy Δ A θ) M σ₂)
        (.compEq Γ δ (.refl θ)) (.resp Γ (.substTy Δ A θ) M δ))
      (.comp Γ σ₁ (.ext Δ A θ M)) (.comp Γ σ₂ (.ext Δ A θ M)) (.ext Δ A) :=
    .wfSubEq_conv (.wfSubEq_extEq hA (.wfSubEq_compEq hδ.wf (.wfSubEq_refl hθ.wf)) hM1s hM2s hresp)
      (.eqCtx_refl hGp'.wfCtx) (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
      (.eqSub_symm (.eqSub_ext_comp hσ₁.wf hθ.wf hA hM.wf))
      (.eqSub_symm (.eqSub_ext_comp hσ₂.wf hθ.wf hA hM.wf))
  exact canEqSubEq_of_left hG' (.ext hD hP) hc1 hc2 hlhs hrhs_wf
    (.eqSubEq_ext_compEq hδ.wf hθ.wf hA hM.wf)

/-! ### Complex `eqTm` Substitution Cases -/

/-- Induction case `eqTm_boolInd_subst`. -/
theorem canCase_eqTm_boolInd_subst {Γ Δ G D C Q t f b θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hQ : PRelTy (.ext Δ .bool) (extPres D Δ .bool (boolFam D)) C Q)
    (hθ : RedSub Γ Δ G D θ)
    (ht : RedTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) D
      (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool .true)) t)
    (hf : RedTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) D
      (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool .false)) f)
    (hb : RedTm Δ .bool D (boolFam D) b) :
    CanProp (.eqTm Γ
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ)
      (.boolInd (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ)
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ)
        (.substTm Δ .bool b θ))
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hQp := pRelTy_presented hQ; have hPb := presentedByTyFamily_bool hDp
  have hC := hQp.wfTy; have hbD := Judge.wfTy_bool hDp.wfCtx; have hbG := Judge.wfTy_bool hGp.wfCtx
  have hbθ_raw := redTm_substTm hGp hDp hPb hθ hb
  have hbθ_eq : substTyFam G Γ Δ (boolFam D) θ = boolFam G := substTyFam_bool hDp hθ
  have hbθ : RedTm Γ .bool G (boolFam G) (.substTm Δ .bool b θ) :=
    hbθ_eq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPb hθ) hGp.wfCtx hbG
      (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ.wf) hbθ_raw
      (.wfTm_conv hbθ_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ.wf))
      (.eqTm_refl hbθ_raw.wf)
  have hext_b := redSub_ext hGp hDp hPb hθ hbθ_raw
  have hbi := redTm_boolInd hDp hQp ht hf hb
  have hlhs_raw := redTm_substTm hGp hDp
    (presentedByTyFamily_substTy hDp (presentedByCtx_ext hDp hPb) hQp
      (redSub_subSingle hDp hPb hb)) hθ hbi
  have hPeq : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ .bool) Q (subSingle Δ .bool b)) θ =
      substTyFam G Γ (.ext Δ .bool) Q (.ext Δ .bool θ (.substTm Δ .bool b θ)) :=
    (substTyFam_comp hGp hDp hθ (wfSub_subSingle hDp.wfCtx hbD hb.wf)).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hbD hb.wf hθ.wf))
  have hty_l := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hbD hC hθ.wf hb.wf
  have hlhs : RedTm Γ (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ))) G
      (substTyFam G Γ (.ext Δ .bool) Q (.ext Δ .bool θ (.substTm Δ .bool b θ)))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp
        (presentedByTyFamily_substTy hDp (presentedByCtx_ext hDp hPb) hQp
          (redSub_subSingle hDp hPb hb)) hθ)
      hGp.wfCtx (.wfTy_substTy hext_b.wf hC) (.eqCtx_refl hGp.wfCtx) hty_l
      hlhs_raw (.wfTm_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_l)
      (.eqTm_refl hlhs_raw.wf)
  have hlift_b : WfSub (.ext Γ .bool) (liftSub Γ Δ .bool θ) (.ext Δ .bool) :=
    .wfSub_conv (wfSub_liftSub hGp.wfCtx hbD hθ.wf)
      (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ.wf))
      (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
  have hC' : WfTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ)) :=
    .wfTy_substTy hlift_b hC
  have hbranch : ∀ {v : RawTm} (hvD : WfTm Δ v .bool) (hvG : WfTm Γ v .bool)
      (hvs : EqTm Γ (.substTm Δ .bool v θ) v .bool) {m : RawTm}
      (hm : WfTm Δ m (.substTy (.ext Δ .bool) C (subSingle Δ .bool v))),
      WfTm Γ (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool v)) m θ)
        (.substTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
          (subSingle Γ .bool v)) := fun {v} hvD hvG hvs {m} hm ↦ by
    have hv' : WfTm Γ v (.substTy Δ .bool θ) :=
      .wfTm_conv hvG (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ.wf))
    have he1 := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hbD hC hθ.wf hvD
    have he2 : EqTy Γ (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool v θ)))
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ v)) :=
      .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hbD))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hbD) (.eqSub_refl hθ.wf)
          (.eqTm_conv hvs (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ.wf))))
        (.eqTy_refl hC)
    have he3 := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hbD hC hθ.wf hv'
    have he4 : EqTy Γ
        (.substTy (.ext Γ (.substTy Δ .bool θ)) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
          (subSingle Γ (.substTy Δ .bool θ) v))
        (.substTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
          (subSingle Γ .bool v)) :=
      .eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ.wf))
        (eqSub_subSingle_cong hGp.wfCtx (.wfTy_substTy hθ.wf hbD) (.eqCtx_refl hGp.wfCtx)
          (.eqTy_bool_subst hθ.wf) (.eqTm_refl hv'))
        (.eqTy_refl (.wfTy_substTy (wfSub_liftSub hGp.wfCtx hbD hθ.wf) hC))
    exact .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_substTy (wfSub_subSingle hDp.wfCtx hbD hvD) hC) hm)
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_trans he1 (.eqTy_trans he2 (.eqTy_trans (.eqTy_symm he3) he4)))
  have ht' := hbranch (.wfTm_true hDp.wfCtx) (.wfTm_true hGp.wfCtx) (.eqTm_true_subst hθ.wf) ht.wf
  have hf' := hbranch (.wfTm_false hDp.wfCtx) (.wfTm_false hGp.wfCtx)
    (.eqTm_false_subst hθ.wf) hf.wf
  have hty_r : EqTy Γ
      (.substTy (.ext Γ .bool) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
        (subSingle Γ .bool (.substTm Δ .bool b θ)))
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ))) :=
    .eqTy_trans
      (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ.wf)))
        (eqSub_subSingle_cong hGp.wfCtx hbG (.eqCtx_refl hGp.wfCtx)
          (.eqTy_symm (.eqTy_bool_subst hθ.wf)) (.eqTm_refl hbθ.wf)) (.eqTy_refl hC'))
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hbD hC hθ.wf hbθ_raw.wf)
  have hrhs_wf := Judge.wfTm_conv (.wfTm_boolInd hC' ht' hf' hbθ.wf) (.eqCtx_refl hGp.wfCtx) hty_r
  exact canEqTm_of_left hG (.substTy hG (.ext hD (.bool hD)) hQ hext_b) hlhs hrhs_wf
    (.eqTm_boolInd_subst hθ.wf hC ht.wf hf.wf hb.wf)

/-- Induction case `eqTm_lam_subst`. -/
theorem canCase_eqTm_lam_subst {Γ Δ G D A B P Q b θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ) (hb : RedTm (.ext Δ A) B (extPres D Δ A P) Q b) :
    CanProp (.eqTm Γ (.substTm Δ (.pi A B) (.lam A B b) θ)
      (.lam (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm (.ext Δ A) B b (liftSub Γ Δ A θ)))
      (.substTy Δ (.pi A B) θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hlhs := redTm_substTm hGp hDp (presentedByTyFamily_pi hDp hPp hQp) hθ
    (redTm_lam hDp hPp hQp hb)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hrhs_wf : WfTm Γ (.lam (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
      (.substTm (.ext Δ A) B b (liftSub Γ Δ A θ))) (.substTy Δ (.pi A B) θ) :=
    .wfTm_conv (.wfTm_lam (.wfTy_substTy hθ.wf hA) (.wfTy_substTy hlift hB)
        (.wfTm_substTm hlift hB hb.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_pi_subst hθ.wf hA hB))
  exact canEqTm_of_left hG (.substTy hG hD (.pi hD hP hQ) hθ) hlhs hrhs_wf
    (.eqTm_lam_subst hθ.wf hA hB hb.wf)

/-- Induction case `eqTm_app_subst`. -/
theorem canCase_eqTm_app_subst {Γ Δ G D A B P Q f a θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ)
    (hf : RedTm Δ (.pi A B) D (piFam D Δ A B P Q) f)
    (ha : RedTm Δ A D P a) :
    CanProp (.eqTm Γ
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ)
      (.app (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f θ) (.substTm Δ A a θ))
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a θ)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have haθ := redTm_substTm hGp hDp hPp hθ ha
  have hext_a := redSub_ext hGp hDp hPp hθ haθ
  have happ := redTm_app hDp hPp hQp hf ha
  have hPsub := presentedByTyFamily_substTy hDp (presentedByCtx_ext hDp hPp) hQp
    (redSub_subSingle hDp hPp ha)
  have hlhs_raw := redTm_substTm hGp hDp hPsub hθ happ
  have hPeq : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a)) θ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a θ)) :=
    (substTyFam_comp hGp hDp hθ (wfSub_subSingle hDp.wfCtx hA ha.wf)).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA ha.wf hθ.wf))
  have hty_l := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha.wf
  have hlhs : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A a θ)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub hθ) hGp.wfCtx
      (.wfTy_substTy hext_a.wf hB) (.eqCtx_refl hGp.wfCtx) hty_l
      hlhs_raw (.wfTm_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_l)
      (.eqTm_refl hlhs_raw.wf)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hfθ : WfTm Γ (.substTm Δ (.pi A B) f θ)
      (.pi (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_pi hA hB) hf.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_pi_subst hθ.wf hA hB)
  have hrhs_wf := Judge.wfTm_conv
    (.wfTm_app (.wfTy_substTy hθ.wf hA) (.wfTy_substTy hlift hB) hfθ haθ.wf)
    (.eqCtx_refl hGp.wfCtx) (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf haθ.wf)
  exact canEqTm_of_left hG (.substTy hG (.ext hD hP) hQ hext_a) hlhs hrhs_wf
    (.eqTm_app_subst hθ.wf hA hB hf.wf ha.wf)

/-- Induction case `eqTm_pair_subst`. -/
theorem canCase_eqTm_pair_subst {Γ Δ G D A B P Q a b θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ) (ha : RedTm Δ A D P a)
    (hb : RedTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) D
      (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A a)) b) :
    CanProp (.eqTm Γ (.substTm Δ (.sigma A B) (.pair A B a b) θ)
      (.pair (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ A a θ)
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) b θ))
      (.substTy Δ (.sigma A B) θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hlhs := redTm_substTm hGp hDp (presentedByTyFamily_sigma hDp hPp hQp) hθ
    (redTm_pair hDp hPp hQp ha hb)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have haθ := Judge.wfTm_substTm hθ.wf hA ha.wf
  have hbθ : WfTm Γ (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) b θ)
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ) (.substTm Δ A a θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_substTy (wfSub_subSingle hDp.wfCtx hA ha.wf) hB) hb.wf)
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_trans (eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf ha.wf)
        (.eqTy_symm (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf haθ)))
  have hrhs_wf : WfTm Γ (.pair (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
      (.substTm Δ A a θ) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) b θ))
      (.substTy Δ (.sigma A B) θ) :=
    .wfTm_conv (.wfTm_pair (.wfTy_substTy hθ.wf hA) (.wfTy_substTy hlift hB) haθ hbθ)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_sigma_subst hθ.wf hA hB))
  exact canEqTm_of_left hG (.substTy hG hD (.sigma hD hP hQ) hθ) hlhs hrhs_wf
    (.eqTm_pair_subst hθ.wf hA hB ha.wf hb.wf)

/-- Induction case `eqTm_fst_subst`. -/
theorem canCase_eqTm_fst_subst {Γ Δ G D A B P Q p θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ) (hp : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p) :
    CanProp (.eqTm Γ (.substTm Δ A (.fst A B p) θ)
      (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p θ))
      (.substTy Δ A θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hlhs := redTm_substTm hGp hDp hPp hθ (redTm_fst hDp hPp hQp hp)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hpθ : WfTm Γ (.substTm Δ (.sigma A B) p θ)
      (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ.wf hA hB)
  have hrhs_wf := Judge.wfTm_fst (.wfTy_substTy hθ.wf hA) (.wfTy_substTy hlift hB) hpθ
  exact canEqTm_of_left hG (.substTy hG hD hP hθ) hlhs hrhs_wf
    (.eqTm_fst_subst hθ.wf hA hB hp.wf)

/-- Induction case `eqTm_snd_subst`. -/
theorem canCase_eqTm_snd_subst {Γ Δ G D A B P Q p θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ) (hp : RedTm Δ (.sigma A B) D (sigmaFam D Δ A B P Q) p) :
    CanProp (.eqTm Γ
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ)
      (.snd (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p θ))
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p) θ)))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hfst := redTm_fst hDp hPp hQp hp
  have hsnd := redTm_snd hDp hPp hQp hp
  have hfstθ := redTm_substTm hGp hDp hPp hθ hfst
  have hext_f := redSub_ext hGp hDp hPp hθ hfstθ
  have hPsub := presentedByTyFamily_substTy hDp (presentedByCtx_ext hDp hPp) hQp
    (redSub_subSingle hDp hPp hfst)
  have hlhs_raw := redTm_substTm hGp hDp hPsub hθ hsnd
  have hPeq : substTyFam G Γ Δ (substTyFam D Δ (.ext Δ A) Q (subSingle Δ A (.fst A B p))) θ =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p) θ)) :=
    (substTyFam_comp hGp hDp hθ (wfSub_subSingle hDp.wfCtx hA hfst.wf)).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_comp_subSingle_gen hGp.wfCtx hDp.wfCtx hA hfst.wf hθ.wf))
  have hty_l := eqTy_substTy_subSingle_subst hGp.wfCtx hDp.wfCtx hA hB hθ.wf hfst.wf
  have hlhs : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p) θ))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ (.substTm Δ A (.fst A B p) θ)))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsub hθ) hGp.wfCtx
      (.wfTy_substTy hext_f.wf hB) (.eqCtx_refl hGp.wfCtx) hty_l
      hlhs_raw (.wfTm_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_l)
      (.eqTm_refl hlhs_raw.wf)
  have hlift := wfSub_liftSub hGp.wfCtx hA hθ.wf
  have hpθ : WfTm Γ (.substTm Δ (.sigma A B) p θ)
      (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))) :=
    .wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_sigma hA hB) hp.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_sigma_subst hθ.wf hA hB)
  have hty_r : EqTy Γ
      (.substTy (.ext Γ (.substTy Δ A θ)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (subSingle Γ (.substTy Δ A θ)
          (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
            (.substTm Δ (.sigma A B) p θ))))
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p) θ))) :=
    .eqTy_trans
      (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx (.wfTy_substTy hθ.wf hA)))
        (eqSub_subSingle_cong hGp.wfCtx (.wfTy_substTy hθ.wf hA) (.eqCtx_refl hGp.wfCtx)
          (.eqTy_refl (.wfTy_substTy hθ.wf hA)) (.eqTm_symm (.eqTm_fst_subst hθ.wf hA hB hp.wf)))
        (.eqTy_refl (.wfTy_substTy hlift hB)))
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ.wf hfstθ.wf)
  have hrhs_wf := Judge.wfTm_conv
    (.wfTm_snd (.wfTy_substTy hθ.wf hA) (.wfTy_substTy hlift hB) hpθ) (.eqCtx_refl hGp.wfCtx) hty_r
  exact canEqTm_of_left hG (.substTy hG (.ext hD hP) hQ hext_f) hlhs hrhs_wf
    (.eqTm_snd_subst hθ.wf hA hB hp.wf)

/-- Induction case `eqTm_homIntro_subst`. -/
theorem canCase_eqTm_homIntro_subst {Γ Δ G D A P M N α θ}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hθ : RedSub Γ Δ G D θ) (hM : RedTm Δ A D P M) (hN : RedTm Δ A D P N)
    (hα : RedTmEquiv Δ A D P α M N) :
    CanProp (.eqTm Γ (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ)
      (.homIntro (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)
        (.substTmEq Δ A M N α θ))
      (.substTy Δ (.idTy A M N) θ)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hlhs := redTm_substTm hGp hDp (presentedByTyFamily_idTy hDp hPp hM hN) hθ
    (redTm_homIntro hDp hPp hM hN hα)
  have hrhs_wf : WfTm Γ (.homIntro (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)
      (.substTmEq Δ A M N α θ)) (.substTy Δ (.idTy A M N) θ) :=
    .wfTm_conv (.wfTm_homIntro (.wfTy_substTy hθ.wf hA) (.wfTmEq_substTmEq hθ.wf hA hα.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_idTy_subst hθ.wf hA hM.wf hN.wf))
  exact canEqTm_of_left hG (.substTy hG hD (.idTy hD hP hM hN) hθ) hlhs hrhs_wf
    (.eqTm_homIntro_subst hθ.wf hA hα.wf)

/-! ### Complex `eqTm` Transport (`map`) and Univalence (`coeU`/`ua`) Cases -/

/-- Induction case `eqTm_map_pi_app`. -/
theorem canCase_eqTm_map_pi_app {Γ Δ G D A B P Q θ₁ θ₂ δ f a}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hf : RedTm Γ (.substTy Δ (.pi A B) θ₁) G (substTyFam G Γ Δ (piFam D Δ A B P Q) θ₁) f)
    (ha : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) a) :
    CanProp (.eqTm Γ
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f) a)
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f (.map Δ A (.symm δ) a)))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPpi := presentedByTyFamily_pi hDp hPp hQp
  have hmf_raw := redTm_map hGp hDp hPpi hθ₁ hθ₂ hδ hf
  have hPpi2 := substTyFam_pi hGp hDp hPp hQp hθ₂
  have hlift2 := redSub_liftSub hGp hDp hPp hθ₂
  have hPA2 := presentedByTyFamily_substTy hGp hDp hPp hθ₂
  have hQB2 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA2)
    (presentedByCtx_ext hDp hPp) hQp hlift2
  have hmf : RedTm Γ (.pi (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (piFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.pi A B) δ f) :=
    hPpi2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPpi hθ₂) hGp.wfCtx
      (.wfTy_pi (.wfTy_substTy hθ₂.wf hA) (.wfTy_substTy hlift2.wf hB))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB) hmf_raw
      (.wfTm_conv hmf_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₂.wf hA hB))
      (.eqTm_refl hmf_raw.wf)
  have hlhs_raw := redTm_app hGp hPA2 hQB2 hmf ha
  have hPeq : substTyFam G Γ (.ext Γ (.substTy Δ A θ₂))
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂) a) =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ a) :=
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPA2)
        (redSub_subSingle hGp hPA2 ha) hlift2.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ₂.wf ha.wf))
  have hty_l := eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf ha.wf
  have hext2 := redSub_ext hGp hDp hPp hθ₂ ha
  have hlhs : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂ a)) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂ a))
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f) a) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPA2) hQB2
        (redSub_subSingle hGp hPA2 ha))
      hGp.wfCtx (.wfTy_substTy hext2.wf hB) (.eqCtx_refl hGp.wfCtx) hty_l
      hlhs_raw (.wfTm_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_l)
      (.eqTm_refl hlhs_raw.wf)
  have hlift1 := wfSub_liftSub hGp.wfCtx hA hθ₁.wf
  have ha1 := Judge.wfTm_map hA (.wfSubEq_symm hδ.wf) ha.wf
  have hf1 : WfTm Γ f (.pi (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTm_conv hf.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_subst hθ₁.wf hA hB)
  have happ1 : WfTm Γ (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
      f (.map Δ A (.symm δ) a)) (.substTy (.ext Δ A) B (.ext Δ A θ₁ (.map Δ A (.symm δ) a))) :=
    .wfTm_conv (.wfTm_app (.wfTy_substTy hθ₁.wf hA) (.wfTy_substTy hlift1 hB) hf1 ha1)
      (.eqCtx_refl hGp.wfCtx) (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf ha1)
  have hextEq : WfSubEq Γ (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
      (.ext Δ A θ₁ (.map Δ A (.symm δ) a)) (.ext Δ A θ₂ a) (.ext Δ A) :=
    .wfSubEq_extEq hA hδ.wf ha1 ha.wf
      (.wfTmEq_conv (.wfTmEq_refl ha.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_refl (.wfTy_substTy hθ₂.wf hA))
        (.eqTm_symm (eqTm_map_map_symm hDp.wfCtx hA hθ₂.wf hδ.wf ha.wf)) (.eqTm_refl ha.wf))
  have hrhs_wf := Judge.wfTm_map hB hextEq happ1
  exact canEqTm_of_left hG (.substTy hG (.ext hD hP) hQ hext2) hlhs hrhs_wf
    (.eqTm_map_pi_app hA hB hδ.wf hf.wf ha.wf)

/-- Induction case `eqTm_map_sigma_fst`. -/
theorem canCase_eqTm_map_sigma_fst {Γ Δ G D A B P Q θ₁ θ₂ δ p}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hp : RedTm Γ (.substTy Δ (.sigma A B) θ₁) G (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) p) :
    CanProp (.eqTm Γ
      (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p))
      (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
      (.substTy Δ A θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPsig := presentedByTyFamily_sigma hDp hPp hQp
  have hmp_raw := redTm_map hGp hDp hPsig hθ₁ hθ₂ hδ hp
  have hPsig2 := substTyFam_sigma hGp hDp hPp hQp hθ₂
  have hlift2 := redSub_liftSub hGp hDp hPp hθ₂
  have hPA2 := presentedByTyFamily_substTy hGp hDp hPp hθ₂
  have hQB2 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA2)
    (presentedByCtx_ext hDp hPp) hQp hlift2
  have hmp : RedTm Γ (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (sigmaFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.sigma A B) δ p) :=
    hPsig2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₂) hGp.wfCtx
      (.wfTy_sigma (.wfTy_substTy hθ₂.wf hA) (.wfTy_substTy hlift2.wf hB))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB) hmp_raw
      (.wfTm_conv hmp_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB))
      (.eqTm_refl hmp_raw.wf)
  have hlhs := redTm_fst hGp hPA2 hQB2 hmp
  have hlift1 := wfSub_liftSub hGp.wfCtx hA hθ₁.wf
  have hp1 : WfTm Γ p (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTm_conv hp.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB)
  have hrhs_wf := Judge.wfTm_map hA hδ.wf
    (.wfTm_fst (.wfTy_substTy hθ₁.wf hA) (.wfTy_substTy hlift1 hB) hp1)
  exact canEqTm_of_left hG (.substTy hG hD hP hθ₂) hlhs hrhs_wf
    (.eqTm_map_sigma_fst hA hB hδ.wf hp.wf)

/-- Induction case `eqTm_map_sigma_snd`. -/
theorem canCase_eqTm_map_sigma_snd {Γ Δ G D A B P Q θ₁ θ₂ δ p}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hQ : PRelTy (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hp : RedTm Γ (.substTy Δ (.sigma A B) θ₁) G (substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ₁) p) :
    CanProp (.eqTm Γ
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p))
      (.map (.ext Δ A) B
        (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
          δ (.refl (.map Δ A δ
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hA := hPp.wfTy; have hB := hQp.wfTy
  have hPsig := presentedByTyFamily_sigma hDp hPp hQp
  have hmp_raw := redTm_map hGp hDp hPsig hθ₁ hθ₂ hδ hp
  have hPsig2 := substTyFam_sigma hGp hDp hPp hQp hθ₂
  have hlift2 := redSub_liftSub hGp hDp hPp hθ₂
  have hPA2 := presentedByTyFamily_substTy hGp hDp hPp hθ₂
  have hQB2 := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPA2)
    (presentedByCtx_ext hDp hPp) hQp hlift2
  have hmp : RedTm Γ (.sigma (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))) G
      (sigmaFam G Γ (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (substTyFam G Γ Δ P θ₂)
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂)))
      (.map Δ (.sigma A B) δ p) :=
    hPsig2 ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPsig hθ₂) hGp.wfCtx
      (.wfTy_sigma (.wfTy_substTy hθ₂.wf hA) (.wfTy_substTy hlift2.wf hB))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB) hmp_raw
      (.wfTm_conv hmp_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₂.wf hA hB))
      (.eqTm_refl hmp_raw.wf)
  have hfst2 := redTm_fst hGp hPA2 hQB2 hmp
  have hsnd2 := redTm_snd hGp hPA2 hQB2 hmp
  have hlift1 := wfSub_liftSub hGp.wfCtx hA hθ₁.wf
  have hp1 : WfTm Γ p (.sigma (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))) :=
    .wfTm_conv hp.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_subst hθ₁.wf hA hB)
  have hfst1 := Judge.wfTm_fst (.wfTy_substTy hθ₁.wf hA) (.wfTy_substTy hlift1 hB) hp1
  have hmfst1 : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂)
      (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)) :=
    redTm_of_eq hGp hPA2 hGp.wfCtx (.wfTy_substTy hθ₂.wf hA) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_substTy hθ₂.wf hA)) hfst2 (.wfTm_map hA hδ.wf hfst1)
      (.eqTm_map_sigma_fst hA hB hδ.wf hp.wf)
  have hext_mf := redSub_ext hGp hDp hPp hθ₂ hmfst1
  have hPeq : substTyFam G Γ (.ext Γ (.substTy Δ A θ₂))
        (substTyFam (extPres G Γ (.substTy Δ A θ₂) (substTyFam G Γ Δ P θ₂))
          (.ext Γ (.substTy Δ A θ₂)) (.ext Δ A) Q (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p))) =
      substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))) :=
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPA2)
        (redSub_subSingle hGp hPA2 hfst2) hlift2.wf).trans
      (substTyFam_eq_of_eq hGp (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_trans (eqSub_subSingle_comp_liftSub hGp.wfCtx hDp.wfCtx hA hθ₂.wf hfst2.wf)
          (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
            (.eqTm_map_sigma_fst hA hB hδ.wf hp.wf))))
  have hty_l : EqTy Γ
      (.substTy (.ext Γ (.substTy Δ A θ₂)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (subSingle Γ (.substTy Δ A θ₂)
          (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
            (.map Δ (.sigma A B) δ p))))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)))) :=
    .eqTy_trans (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₂.wf hfst2.wf)
      (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hDp.wfCtx hA))
        (.eqSub_ext_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA) (.eqSub_refl hθ₂.wf)
          (.eqTm_map_sigma_fst hA hB hδ.wf hp.wf)) (.eqTy_refl hB))
  have hlhs : RedTm Γ (.substTy (.ext Δ A) B (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)))) G
      (substTyFam G Γ (.ext Δ A) Q (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))))
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p)) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPA2) hQB2
        (redSub_subSingle hGp hPA2 hfst2))
      hGp.wfCtx (.wfTy_substTy hext_mf.wf hB) (.eqCtx_refl hGp.wfCtx) hty_l
      hsnd2 (.wfTm_conv hsnd2.wf (.eqCtx_refl hGp.wfCtx) hty_l) (.eqTm_refl hsnd2.wf)
  have hsnd1 : WfTm Γ (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)
      (.substTy (.ext Δ A) B (.ext Δ A θ₁
        (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))) :=
    .wfTm_conv (.wfTm_snd (.wfTy_substTy hθ₁.wf hA) (.wfTy_substTy hlift1 hB) hp1)
      (.eqCtx_refl hGp.wfCtx)
      (eqTy_substTy_subSingle_liftSub hGp.wfCtx hDp.wfCtx hA hB hθ₁.wf hfst1)
  have hrhs_wf := Judge.wfTm_map hB
    (.wfSubEq_extEq hA hδ.wf hfst1 (.wfTm_map hA hδ.wf hfst1)
      (.wfTmEq_refl (.wfTm_map hA hδ.wf hfst1))) hsnd1
  exact canEqTm_of_left hG (.substTy hG (.ext hD hP) hQ hext_mf) hlhs hrhs_wf
    (.eqTm_map_sigma_snd hA hB hδ.wf hp.wf)

/-- Induction case `eqTm_map_idTy`. -/
theorem canCase_eqTm_map_idTy {Γ Δ G D A P M N θ₁ θ₂ δ p}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D) (hP : PRelTy Δ D A P)
    (hM : RedTm Δ A D P M) (hN : RedTm Δ A D P N)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hp : RedTm Γ (.substTy Δ (.idTy A M N) θ₁) G
      (substTyFam G Γ Δ (idTyFam D Δ A M N P) θ₁) p) :
    CanProp (.eqTm Γ
      (.map Δ (.idTy A M N) δ p)
      (.homIntro (.substTy Δ A θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂)
        (.trans (.map Δ A δ (.substTm Δ A M θ₁))
          (.symm (.resp Δ A M δ))
          (.trans (.map Δ A δ (.substTm Δ A N θ₁))
            (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
              (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁) p))
            (.resp Δ A N δ))))
      (.substTy Δ (.idTy A M N) θ₂)) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hPid := presentedByTyFamily_idTy hDp hPp hM hN
  have hlhs := redTm_map hGp hDp hPid hθ₁ hθ₂ hδ hp
  have hp1 : WfTm Γ p (.idTy (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)) :=
    .wfTm_conv hp.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_idTy_subst hθ₁.wf hA hM.wf hN.wf)
  have hel := Judge.wfTmEq_homElim (.wfTy_substTy hθ₁.wf hA)
    (.wfTm_substTm hθ₁.wf hA hM.wf) (.wfTm_substTm hθ₁.wf hA hN.wf) hp1
  have hrhs_wf : WfTm Γ (.homIntro (.substTy Δ A θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂)
      (.trans (.map Δ A δ (.substTm Δ A M θ₁))
        (.symm (.resp Δ A M δ))
        (.trans (.map Δ A δ (.substTm Δ A N θ₁))
          (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
            (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁) p))
          (.resp Δ A N δ)))) (.substTy Δ (.idTy A M N) θ₂) :=
    .wfTm_conv (.wfTm_homIntro (.wfTy_substTy hθ₂.wf hA)
        (.wfTmEq_trans (.wfTmEq_symm (.wfTmEq_resp hA hM.wf hδ.wf))
          (.wfTmEq_trans (.wfTmEq_mapEq hA hδ.wf hel) (.wfTmEq_resp hA hN.wf hδ.wf))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_idTy_subst hθ₂.wf hA hM.wf hN.wf))
  exact canEqTm_of_left hG (.substTy hG hD (.idTy hD hP hM hN) hθ₂) hlhs hrhs_wf
    (.eqTm_map_idTy hA hM.wf hN.wf hδ.wf hp.wf)

/-- Induction case `eqTm_map_el`. -/
theorem canCase_eqTm_map_el {Γ Δ G D c θ₁ θ₂ δ M}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hc : RedTm Δ .univ D (univFam D) c)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM : RedTm Γ (.el (.substTm Δ .univ c θ₁)) G (elFam G Γ (.substTm Δ .univ c θ₁)) M) :
    CanProp (.eqTm Γ (.map Δ (.el c) δ M)
      (coeU Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M)
      (.el (.substTm Δ .univ c θ₂))) := by
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPel := presentedByTyFamily_el hDp hc
  have hPu := presentedByTyFamily_univ hDp
  have hc1_raw := redTm_substTm hGp hDp hPu hθ₁ hc
  have hc2_raw := redTm_substTm hGp hDp hPu hθ₂ hc
  have huG := Judge.wfTy_univ hGp.wfCtx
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
  have hM1 : RedTm Γ (.substTy Δ (.el c) θ₁) G (substTyFam G Γ Δ (elFam D Δ c) θ₁) M := by
    rw [substTyFam_el hGp hDp hc hθ₁]
    exact redTm_of_eq hGp (presentedByTyFamily_el hGp hc1) hGp.wfCtx
      (.wfTy_substTy hθ₁.wf (.wfTy_el hc.wf)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)) hM
      (.wfTm_conv hM.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_el_subst hθ₁.wf hc.wf)))
      (.eqTm_refl hM.wf)
  have hlhs_raw := redTm_map hGp hDp hPel hθ₁ hθ₂ hδ hM1
  have hlhs : RedTm Γ (.el (.substTm Δ .univ c θ₂)) G (elFam G Γ (.substTm Δ .univ c θ₂))
      (.map Δ (.el c) δ M) :=
    (substTyFam_el hGp hDp hc hθ₂) ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp hDp hPel hθ₂)
      hGp.wfCtx (.wfTy_el hc2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf) hlhs_raw
      (.wfTm_conv hlhs_raw.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_el_subst hθ₂.wf hc.wf))
      (.eqTm_refl hlhs_raw.wf)
  have hresp : WfTmEq Γ (.resp Δ .univ c δ) (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) .univ :=
    .wfTmEq_conv (.wfTmEq_resp (.wfTy_univ hDp.wfCtx) hc.wf hδ.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_univ_subst hθ₂.wf)
      (.eqTm_conv (.eqTm_map_univ hδ.wf hc1.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_symm (.eqTy_univ_subst hθ₂.wf)))
      (.eqTm_refl (.wfTm_substTm hθ₂.wf (.wfTy_univ hDp.wfCtx) hc.wf))
  have hrhs_wf := wfTm_coeU hGp.wfCtx hc1.wf hc2.wf hresp hM.wf
  exact canEqTm_of_left hG (.el hG hc2) hlhs hrhs_wf (.eqTm_map_el hc.wf hδ.wf hM.wf)

/-- Induction case `eqTm_coeU_ua`. -/
theorem canCase_eqTm_coeU_ua {Γ G a b f g fg gf M Pf}
    (hG : PRelCtx Γ G)
    (ha : RedTm Γ .univ G (univFam G) a) (hb : RedTm Γ .univ G (univFam G) b)
    (hPf : PRelTy Γ G (arrTy Γ (.el a) (.el b)) Pf)
    (hf : RedTm Γ (arrTy Γ (.el a) (.el b)) G Pf f)
    (hg : WfTm Γ g (arrTy Γ (.el b) (.el a)))
    (hfg : WfTm Γ fg (uaRightInvTy Γ a b f g)) (hgf : WfTm Γ gf (uaLeftInvTy Γ a b f g))
    (hM : RedTm Γ (.el a) G (elFam G Γ a) M) :
    CanProp (.eqTm Γ (coeU Γ a b (.ua a b f g fg gf) M)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M) (.el b)) := by
  have hGp := pRelCtx_presented hG
  have hPa := presentedByTyFamily_el hGp ha; have hPb := presentedByTyFamily_el hGp hb
  have hwk := redSub_wk hGp hPa
  have hPf' : PRelTy Γ G (arrTy Γ (.el a) (.el b))
      (piFam G Γ (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) (elFam G Γ a)
        (substTyFam (extPres G Γ (.el a) (elFam G Γ a)) (.ext Γ (.el a)) Γ (elFam G Γ b)
          (.wk Γ (.el a)))) :=
    .pi hG (.el hG ha) (.substTy (.ext hG (.el hG ha)) hG (.el hG hb) hwk)
  have hPfeq := pRelTy_unique hPf hPf'
  subst hPfeq
  have hQb := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPa) hGp hPb hwk
  have hrhs_raw := redTm_app hGp hPa hQb hf hM
  have hPeq : substTyFam G Γ (.ext Γ (.el a))
        (substTyFam (extPres G Γ (.el a) (elFam G Γ a)) (.ext Γ (.el a)) Γ (elFam G Γ b)
          (.wk Γ (.el a)))
        (subSingle Γ (.el a) M) = elFam G Γ b :=
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPa)
        (redSub_subSingle hGp hPa hM) hwk.wf).trans
      ((substTyFam_eq_of_eq hGp (.eqCtx_refl hGp.wfCtx)
        (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hM.wf)).trans (substTyFam_id hGp hPb))
  have hty_r : EqTy Γ (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
      (subSingle Γ (.el a) M)) (.el b) :=
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el ha.wf) hM.wf)
        hwk.wf (.wfTy_el hb.wf))
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hGp.wfCtx)
          (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el ha.wf) hM.wf) (.eqTy_refl (.wfTy_el hb.wf)))
        (.eqTy_substTy_id (.wfTy_el hb.wf)))
  have hrhs : RedTm Γ (.el b) G (elFam G Γ b)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPa) hQb
        (redSub_subSingle hGp hPa hM))
      hGp.wfCtx (.wfTy_el hb.wf) (.eqCtx_refl hGp.wfCtx) hty_r
      hrhs_raw (.wfTm_conv hrhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_r)
      (.eqTm_refl hrhs_raw.wf)
  have hlhs_wf := wfTm_coeU hGp.wfCtx ha.wf hb.wf
    (.wfTmEq_ua ha.wf hb.wf hf.wf hg hfg hgf) hM.wf
  exact canEqTm_of_right hG (.el hG hb) hlhs_wf hrhs
    (.eqTm_coeU_ua ha.wf hb.wf hf.wf hg hfg hgf hM.wf)

/-- Induction case `eqTm_coeU_symm_ua`. -/
theorem canCase_eqTm_coeU_symm_ua {Γ G a b f g fg gf N Pg}
    (hG : PRelCtx Γ G)
    (ha : RedTm Γ .univ G (univFam G) a) (hb : RedTm Γ .univ G (univFam G) b)
    (hf : WfTm Γ f (arrTy Γ (.el a) (.el b)))
    (hPg : PRelTy Γ G (arrTy Γ (.el b) (.el a)) Pg)
    (hg : RedTm Γ (arrTy Γ (.el b) (.el a)) G Pg g)
    (hfg : WfTm Γ fg (uaRightInvTy Γ a b f g)) (hgf : WfTm Γ gf (uaLeftInvTy Γ a b f g))
    (hN : RedTm Γ (.el b) G (elFam G Γ b) N) :
    CanProp (.eqTm Γ (coeU Γ b a (.symm (.ua a b f g fg gf)) N)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N) (.el a)) := by
  have hGp := pRelCtx_presented hG
  have hPa := presentedByTyFamily_el hGp ha; have hPb := presentedByTyFamily_el hGp hb
  have hwk := redSub_wk hGp hPb
  have hPg' : PRelTy Γ G (arrTy Γ (.el b) (.el a))
      (piFam G Γ (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) (elFam G Γ b)
        (substTyFam (extPres G Γ (.el b) (elFam G Γ b)) (.ext Γ (.el b)) Γ (elFam G Γ a)
          (.wk Γ (.el b)))) :=
    .pi hG (.el hG hb) (.substTy (.ext hG (.el hG hb)) hG (.el hG ha) hwk)
  have hPgeq := pRelTy_unique hPg hPg'
  subst hPgeq
  have hQa := presentedByTyFamily_substTy (presentedByCtx_ext hGp hPb) hGp hPa hwk
  have hrhs_raw := redTm_app hGp hPb hQa hg hN
  have hPeq : substTyFam G Γ (.ext Γ (.el b))
        (substTyFam (extPres G Γ (.el b) (elFam G Γ b)) (.ext Γ (.el b)) Γ (elFam G Γ a)
          (.wk Γ (.el b)))
        (subSingle Γ (.el b) N) = elFam G Γ a :=
    (substTyFam_comp hGp (presentedByCtx_ext hGp hPb)
        (redSub_subSingle hGp hPb hN) hwk.wf).trans
      ((substTyFam_eq_of_eq hGp (.eqCtx_refl hGp.wfCtx)
        (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hN.wf)).trans (substTyFam_id hGp hPa))
  have hty_r : EqTy Γ (.substTy (.ext Γ (.el b)) (.substTy Γ (.el a) (.wk Γ (.el b)))
      (subSingle Γ (.el b) N)) (.el a) :=
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hGp.wfCtx (.wfTy_el hb.wf) hN.wf)
        hwk.wf (.wfTy_el ha.wf))
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hGp.wfCtx)
          (eqSub_subSingle_wk hGp.wfCtx (.wfTy_el hb.wf) hN.wf) (.eqTy_refl (.wfTy_el ha.wf)))
        (.eqTy_substTy_id (.wfTy_el ha.wf)))
  have hrhs : RedTm Γ (.el a) G (elFam G Γ a)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N) :=
    hPeq ▸ redTm_of_eq hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPb) hQa
        (redSub_subSingle hGp hPb hN))
      hGp.wfCtx (.wfTy_el ha.wf) (.eqCtx_refl hGp.wfCtx) hty_r
      hrhs_raw (.wfTm_conv hrhs_raw.wf (.eqCtx_refl hGp.wfCtx) hty_r)
      (.eqTm_refl hrhs_raw.wf)
  have hlhs_wf := wfTm_coeU hGp.wfCtx hb.wf ha.wf
    (.wfTmEq_symm (.wfTmEq_ua ha.wf hb.wf hf hg.wf hfg hgf)) hN.wf
  exact canEqTm_of_right hG (.el hG ha) hlhs_wf hrhs
    (.eqTm_coeU_symm_ua ha.wf hb.wf hf hg.wf hfg hgf hN.wf)

/-- Induction case `eqTm_pi_eta`. -/
theorem canCase_eqTm_pi_eta {Γ G A B P Q f}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hQ : PRelTy (.ext Γ A) (extPres G Γ A P) B Q)
    (hf : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f) :
    CanProp (.eqTm Γ (.lam A B (wkApp Γ A B f)) f (.pi A B)) :=
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  canEqTm_of_right hG (.pi hG hP hQ)
    (.wfTm_lam hPp.wfTy hQp.wfTy (wfTm_wkApp hGp.wfCtx hPp.wfTy hQp.wfTy hf.wf))
    hf (.eqTm_pi_eta hPp.wfTy hQp.wfTy hf.wf)

end

end Papers.arxiv_2308_09621
