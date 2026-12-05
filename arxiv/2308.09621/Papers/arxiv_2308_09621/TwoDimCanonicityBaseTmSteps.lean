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

public import Papers.arxiv_2308_09621.TwoDimCanonicitySubSteps
public import Papers.arxiv_2308_09621.TwoDimPresId

/-!
# Reducibility Steps for Structural, Boolean, Unit, Identity, and Universe Terms

Proves reducibility preservation for structural terms (`substTm`, `q`, `map`), booleans (`true`,
`false`, `boolInd`), unit (`tt`), identity introduction (`homIntro`), and universe codes
(`boolCode`, `unitCode`) in the Fundamental Theorem of 2DTT (`arXiv:2308.09621`, Theorem 27).

## Main results

* `Papers.arxiv_2308_09621.redTm_substTm`, `redTm_q`, `redTm_map`.
* `Papers.arxiv_2308_09621.redTm_true`, `redTm_false`, `redTm_boolInd`, `redTm_tt`.
* `Papers.arxiv_2308_09621.redTm_homIntro`, `redTm_boolCode`, `redTm_unitCode`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Structural Term Reducibility: `substTm`, `q`, `map` -/

/-- Substitution into a reducible term preserves reducibility (`substTm`). -/
theorem redTm_substTm {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ : RawSub} {M : RawTm}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ : RedSub Γ Δ G D θ) (hM : RedTm Δ A D P M) :
    RedTm Γ (.substTy Δ A θ) G (substTyFam G Γ Δ P θ) (.substTm Δ A M θ) := by
  have hA := hP.wfTy; have hAθ := Judge.wfTy_substTy hθ.wf hA
  have hMθ := Judge.wfTm_substTm hθ.wf hA hM.wf
  refine ⟨hMθ, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    rw [substTyFam_fiber_of_redSub hD hP hθ hσ]
    exact (hP.fiber_pres (hθ.obj hσ)).obj_resp
      (.wfTm_conv (.wfTm_substTm hσw hAθ hMθ) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp hσw hθ.wf hA))
      (.eqTm_symm (.eqTm_substTm_comp hσw hθ.wf hA hM.wf)) (hM.obj (hθ.obj hσ))
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    rw [substTyFam_fiber_of_redSub hD hP hθ h2]
    have hty1 := Judge.eqTy_substTy_comp h1w hθ.wf hA
    have hty2 := Judge.eqTy_substTy_comp h2w hθ.wf hA
    have hc1 := Judge.eqTm_substTm_comp h1w hθ.wf hA hM.wf
    have hc2 := Judge.eqTm_substTm_comp h2w hθ.wf hA hM.wf
    have hmap1 : EqTm .empty (.map Δ A (.compEq Γ δ (.refl θ)) (.substTm Δ A M (.comp Γ σ₁ θ)))
        (.map Γ (.substTy Δ A θ) δ (.substTm Γ (.substTy Δ A θ) (.substTm Δ A M θ) σ₁))
        (.substTy Δ A (.comp Γ σ₂ θ)) :=
      .eqTm_trans
        (.eqTm_map_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hA)
          (.eqSubEq_refl (.wfSubEq_compEq hδw (.wfSubEq_refl hθ.wf))) (.eqTm_symm hc1))
        (.eqTm_symm (.eqTm_map_substTy hθ.wf hA hδw
          (.wfTm_conv (.wfTm_substTm h1w hAθ hMθ) (.eqCtx_refl .wfCtx_empty) hty1)))
    have hresp_eq := Judge.eqTmEq_resp_subst hθ.wf hA hM.wf hδw
    have hm_wf := Judge.wfTm_map hAθ hδw (.wfTm_substTm h1w hAθ hMθ)
    have h2_wf := Judge.wfTm_substTm h2w hAθ hMθ
    exact (hP.fiber_pres (hθ.obj h2)).hom_resp
      (.wfTm_conv hm_wf (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv h2_wf (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_resp hAθ hMθ hδw) (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl hm_wf) (.eqTm_refl h2_wf))
      hmap1 (.eqTm_symm hc2) (.eqTmEq_symm hresp_eq) (hM.resp (hθ.hom hδ))

/-- The context variable projection `.q Γ A` is reducible. -/
theorem redTm_q {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P) :
    RedTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (extPres G Γ A P)
      (substTyFam (extPres G Γ A P) (.ext Γ A) Γ P (.wk Γ A)) (.q Γ A) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy
  have hwk := Judge.wfSub_wk hΓ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hq := Judge.wfTm_q hΓ hA
  have hrwk := redSub_wk hG hP
  have hGext := presentedByCtx_ext hG hP
  refine ⟨hq, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · rw [substTyFam_fiber_of_redSub hG hP hrwk hσ]
    exact hσ.2.2
  · have hσ2 := (hGext.hom_wf hδ).2.1
    obtain ⟨h1w, h2w, hδw, hwδ, _, hqeq⟩ := hδ
    have h2 := (hG.hom_wf hwδ).2.1
    rw [substTyFam_fiber_of_redSub hG hP hrwk hσ2]
    have hty1 := Judge.eqTy_substTy_comp h1w hwk hA
    have hty2 := Judge.eqTy_substTy_comp h2w hwk hA
    have hms := Judge.eqTm_map_substTy hwk hA hδw
      (.wfTm_conv (.wfTm_substTm h1w hAwk hq) (.eqCtx_refl .wfCtx_empty) hty1)
    have hrq := Judge.eqTmEq_resp_q hA hδw
    have hm_wf := Judge.wfTm_map hAwk hδw (.wfTm_substTm h1w hAwk hq)
    have h2_wf := Judge.wfTm_substTm h2w hAwk hq
    exact (hP.fiber_pres h2).hom_resp
      (.wfTm_conv hm_wf (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv h2_wf (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_resp hAwk hq hδw) (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl hm_wf) (.eqTm_refl h2_wf))
      (.eqTm_symm hms) (.eqTm_refl (.wfTm_conv h2_wf (.eqCtx_refl .wfCtx_empty) hty2))
      (.eqTmEq_symm hrq) hqeq

/-- Transport `.map Δ A δ M` along a reducible substitution equivalence preserves reducibility. -/
theorem redTm_map {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {M : RawTm}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M) :
    RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) (.map Δ A δ M) := by
  have hΓ := hG.wfCtx; have hΔ := hD.wfCtx; have hA := hP.wfTy
  have hA1 := Judge.wfTy_substTy hθ₁.wf hA
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA
  have hmap := Judge.wfTm_map hA hδ.wf hM.wf
  refine ⟨hmap, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ γ} hγ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    rw [substTyFam_fiber_of_redSub hD hP hθ₂ hσ]
    have hMσ := hM.obj hσ
    rw [substTyFam_fiber_of_redSub hD hP hθ₁ hσ] at hMσ
    have hobj := hP.map_obj (hδ.hom (hG.hom_refl hσ)) hMσ
    exact (hP.fiber_pres (hθ₂.obj hσ)).obj_resp
      (.wfTm_conv (.wfTm_substTm hσw hA2 hmap) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp hσw hθ₂.wf hA))
      (.eqTm_symm (.eqTm_map_subst hσw hA hδ.wf hM.wf)) hobj
  · obtain ⟨h1, h2, hγw⟩ := hG.hom_wf hγ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    rw [substTyFam_fiber_of_redSub hD hP hθ₂ h2]
    have hMr := hM.resp hγ
    rw [substTyFam_fiber_of_redSub hD hP hθ₁ h2] at hMr
    have hmh := hP.map_hom (hδ.hom (hG.hom_refl h2)) hMr
    have hty11 := Judge.eqTy_substTy_comp h1w hθ₁.wf hA
    have hty12 := Judge.eqTy_substTy_comp h1w hθ₂.wf hA
    have hty22 := Judge.eqTy_substTy_comp h2w hθ₂.wf hA
    have hM1w : WfTm .empty (.substTm Γ (.substTy Δ A θ₁) M σ₁) (.substTy Δ A (.comp Γ σ₁ θ₁)) :=
      .wfTm_conv (.wfTm_substTm h1w hA1 hM.wf) (.eqCtx_refl .wfCtx_empty) hty11
    have hsq_sub : EqSubEq .empty
        (.trans (.comp Γ σ₂ θ₁) (.compEq Γ γ (.refl θ₁)) (.compEq Γ (.refl σ₂) δ))
        (.trans (.comp Γ σ₁ θ₂) (.compEq Γ (.refl σ₁) δ) (.compEq Γ γ (.refl θ₂)))
        (.comp Γ σ₁ θ₁) (.comp Γ σ₂ θ₂) Δ :=
      .eqSubEq_trans
        (.eqSubEq_symm (.eqSubEq_compEq_interchange hγw (.wfSubEq_refl h2w)
          (.wfSubEq_refl hθ₁.wf) hδ.wf))
        (.eqSubEq_trans
          (.eqSubEq_compEq_cong (.eqCtx_refl hΓ) (.eqSubEq_trans_id hγw) (.eqSubEq_id_trans hδ.wf))
          (.eqSubEq_trans
            (.eqSubEq_compEq_cong (.eqCtx_refl hΓ) (.eqSubEq_symm (.eqSubEq_id_trans hγw))
              (.eqSubEq_symm (.eqSubEq_trans_id hδ.wf)))
            (.eqSubEq_compEq_interchange (.wfSubEq_refl h1w) hγw hδ.wf (.wfSubEq_refl hθ₂.wf))))
    have hms1 := Judge.eqTm_map_substTy hθ₁.wf hA hγw hM1w
    have hms2 := Judge.eqTm_map_substTy hθ₂.wf hA hγw
      (.wfTm_conv (.wfTm_substTm h1w hA2 hmap) (.eqCtx_refl .wfCtx_empty) hty12)
    have hmsub1 := Judge.eqTm_map_subst h1w hA hδ.wf hM.wf
    have hmsub2 := Judge.eqTm_map_subst h2w hA hδ.wf hM.wf
    have hlhs : EqTm .empty
        (.map Δ A (.compEq Γ (.refl σ₂) δ)
          (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ A θ₁) M σ₁)))
        (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁))
        (.substTy Δ A (.comp Γ σ₂ θ₂)) :=
      .eqTm_trans
        (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
          (.eqSubEq_refl (.wfSubEq_compEq (.wfSubEq_refl h2w) hδ.wf)) hms1)
        (.eqTm_trans
          (.eqTm_symm (.eqTm_map_trans hA (.wfSubEq_compEq hγw (.wfSubEq_refl hθ₁.wf))
            (.wfSubEq_compEq (.wfSubEq_refl h2w) hδ.wf) hM1w))
          (.eqTm_trans
            (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hsq_sub (.eqTm_refl hM1w))
            (.eqTm_trans
              (.eqTm_map_trans hA (.wfSubEq_compEq (.wfSubEq_refl h1w) hδ.wf)
                (.wfSubEq_compEq hγw (.wfSubEq_refl hθ₂.wf)) hM1w)
              (.eqTm_trans
                (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
                  (.eqSubEq_refl (.wfSubEq_compEq hγw (.wfSubEq_refl hθ₂.wf)))
                  (.eqTm_symm hmsub1))
                (.eqTm_symm hms2)))))
    have hresp_eq := Judge.eqTmEq_resp_map hγw hA hδ.wf hM.wf
    have htarget1 := Judge.wfTm_map hA2 hγw (.wfTm_substTm h1w hA2 hmap)
    have htarget2 := Judge.wfTm_substTm h2w hA2 hmap
    exact (hP.fiber_pres (hθ₂.obj h2)).hom_resp
      (.wfTm_conv htarget1 (.eqCtx_refl .wfCtx_empty) hty22)
      (.wfTm_conv htarget2 (.eqCtx_refl .wfCtx_empty) hty22)
      (.wfTmEq_conv (.wfTmEq_resp hA2 hmap hγw) (.eqCtx_refl .wfCtx_empty) hty22
        (.eqTm_refl htarget1) (.eqTm_refl htarget2))
      hlhs (.eqTm_symm hmsub2)
      (.eqTmEq_conv (.eqTmEq_symm hresp_eq) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy
        (.wfSub_comp h2w hθ₂.wf) hA)) (.eqTm_symm hlhs) hmsub2)
      hmh

/-! ### Booleans and Unit Term Reducibility -/

/-- `.true` is reducible in `boolFam G`. -/
theorem redTm_true {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedTm Γ .bool G (boolFam G) .true := by
  have hΓ := hG.wfCtx; have hb := Judge.wfTy_bool hΓ; have ht := Judge.wfTm_true hΓ
  refine ⟨ht, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    exact ⟨hσ, .wfTm_conv (.wfTm_substTm hσw hb ht) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_bool_subst hσw), Or.inl (.eqTm_true_subst hσw)⟩
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    have hsub1 := Judge.eqTm_true_subst h1w
    have hsub2 := Judge.eqTm_true_subst h2w
    have hm1 : WfTm .empty (.substTm Γ .bool .true σ₁) .bool :=
      .wfTm_conv (.wfTm_substTm h1w hb ht) (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h1w)
    have hm2 : WfTm .empty (.substTm Γ .bool .true σ₂) .bool :=
      .wfTm_conv (.wfTm_substTm h2w hb ht) (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h2w)
    have hmap1 : EqTm .empty (.map Γ .bool δ (.substTm Γ .bool .true σ₁)) .true .bool :=
      .eqTm_trans (.eqTm_map_bool hδw hm1) hsub1
    have hmap1w : WfTm .empty (.map Γ .bool δ (.substTm Γ .bool .true σ₁)) .bool :=
      .wfTm_conv (.wfTm_map hb hδw (.wfTm_substTm h1w hb ht)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_bool_subst h2w)
    exact ⟨h2, presentedByTy_bool.hom_resp hmap1w hm2
      (.wfTmEq_conv (.wfTmEq_resp hb ht hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h2w)
        (.eqTm_refl (.wfTm_map hb hδw (.wfTm_substTm h1w hb ht)))
        (.eqTm_refl (.wfTm_substTm h2w hb ht)))
      (.eqTm_symm hmap1) (.eqTm_symm hsub2) (.eqTmEq_symm (.eqTmEq_resp_true hδw))
      (presentedByTy_bool.hom_refl ⟨.wfTm_true .wfCtx_empty,
        Or.inl (.eqTm_refl (.wfTm_true .wfCtx_empty))⟩)⟩

/-- `.false` is reducible in `boolFam G`. -/
theorem redTm_false {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedTm Γ .bool G (boolFam G) .false := by
  have hΓ := hG.wfCtx; have hb := Judge.wfTy_bool hΓ; have hf := Judge.wfTm_false hΓ
  refine ⟨hf, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    exact ⟨hσ, .wfTm_conv (.wfTm_substTm hσw hb hf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_bool_subst hσw), Or.inr (.eqTm_false_subst hσw)⟩
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    have hsub1 := Judge.eqTm_false_subst h1w
    have hsub2 := Judge.eqTm_false_subst h2w
    have hm1 : WfTm .empty (.substTm Γ .bool .false σ₁) .bool :=
      .wfTm_conv (.wfTm_substTm h1w hb hf) (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h1w)
    have hm2 : WfTm .empty (.substTm Γ .bool .false σ₂) .bool :=
      .wfTm_conv (.wfTm_substTm h2w hb hf) (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h2w)
    have hmap1 : EqTm .empty (.map Γ .bool δ (.substTm Γ .bool .false σ₁)) .false .bool :=
      .eqTm_trans (.eqTm_map_bool hδw hm1) hsub1
    have hmap1w : WfTm .empty (.map Γ .bool δ (.substTm Γ .bool .false σ₁)) .bool :=
      .wfTm_conv (.wfTm_map hb hδw (.wfTm_substTm h1w hb hf)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_bool_subst h2w)
    exact ⟨h2, presentedByTy_bool.hom_resp hmap1w hm2
      (.wfTmEq_conv (.wfTmEq_resp hb hf hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h2w)
        (.eqTm_refl (.wfTm_map hb hδw (.wfTm_substTm h1w hb hf)))
        (.eqTm_refl (.wfTm_substTm h2w hb hf)))
      (.eqTm_symm hmap1) (.eqTm_symm hsub2) (.eqTmEq_symm (.eqTmEq_resp_false hδw))
      (presentedByTy_bool.hom_refl ⟨.wfTm_false .wfCtx_empty,
        Or.inr (.eqTm_refl (.wfTm_false .wfCtx_empty))⟩)⟩

/-- Helper: when `b[σ] ≡ v` (`v ∈ {true, false}`), `(boolInd C t f b)[σ] ≡ br[σ]`. -/
private theorem eqTm_boolInd_subst_val {Γ C t f b σ v br}
    (hΓ : WfCtx Γ) (hC : WfTy (.ext Γ .bool) C)
    (ht : WfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)))
    (hf : WfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)))
    (hb : WfTm Γ b .bool) (hσw : WfSub .empty σ Γ)
    (hvG : WfTm Γ v .bool) (hvE : WfTm .empty v .bool)
    (hvsub : EqTm .empty (.substTm Γ .bool v σ) v .bool)
    (hbv : EqTm .empty (.substTm Γ .bool b σ) v .bool)
    (hbeta_inst :
      let C' := RawTy.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ)
      let t' := RawTm.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)) t σ
      let f' := RawTm.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)) f σ
      EqTm .empty (.boolInd C' t' f' v)
        (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ)
        (.substTy (.ext .empty .bool) C' (subSingle .empty .bool v))) :
    EqTm .empty
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) σ)
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ)
      (.substTy (.ext Γ .bool) C (.comp Γ σ (subSingle Γ .bool v))) := by
  have hB := Judge.wfTy_bool hΓ; have hΓB := Judge.wfCtx_ext hΓ hB
  have hBsub := Judge.eqTy_bool_subst hσw
  have hlift := wfSub_liftSub .wfCtx_empty hB hσw
  have hClift : WfTy (.ext .empty .bool) (.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ)) :=
    .wfTy_conv (.wfTy_substTy hlift hC) (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hBsub)
  have hty_of : ∀ {w} (hwE : WfTm .empty w .bool),
      EqTy .empty (.substTy (.ext .empty .bool)
          (.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ)) (subSingle .empty .bool w))
        (.substTy (.ext Γ .bool) C (.ext Γ .bool σ w)) := fun {w} hwE ↦
    .eqTy_trans
      (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty (.wfTy_bool .wfCtx_empty) hwE)
        (.wfSub_conv hlift (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hBsub) (.eqCtx_refl hΓB)) hC)
      (.eqTy_substTy_cong (.eqCtx_refl hΓB)
        (.eqSub_trans (.eqSub_comp_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub))
            (eqSub_subSingle_cong .wfCtx_empty (.wfTy_bool .wfCtx_empty)
              (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub) (.eqTm_refl hwE))
            (.eqSub_refl (.wfSub_conv hlift (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hBsub)
              (.eqCtx_refl hΓB))))
          (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hB hσw
            (.wfTm_conv hwE (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))) (.eqTy_refl hC))
  have hv_comp : EqSub .empty (.comp Γ σ (subSingle Γ .bool v)) (.ext Γ .bool σ v) (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB hvG hσw)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
        (.eqTm_conv hvsub (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))
  have ht_comp : EqSub .empty (.comp Γ σ (subSingle Γ .bool .true)) (.ext Γ .bool σ .true)
      (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB (.wfTm_true hΓ) hσw)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
        (.eqTm_conv (.eqTm_true_subst hσw) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))
  have hf_comp : EqSub .empty (.comp Γ σ (subSingle Γ .bool .false)) (.ext Γ .bool σ .false)
      (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB (.wfTm_false hΓ) hσw)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
        (.eqTm_conv (.eqTm_false_subst hσw) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))
  have htσ : WfTm .empty (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)) t σ)
      (.substTy (.ext .empty .bool) (.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ))
        (subSingle .empty .bool .true)) :=
    .wfTm_conv (.wfTm_substTm hσw (.wfTy_substTy (wfSub_subSingle hΓ hB (.wfTm_true hΓ)) hC) ht)
      (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_substTy_comp hσw (wfSub_subSingle hΓ hB (.wfTm_true hΓ)) hC)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓB) ht_comp (.eqTy_refl hC))
          (.eqTy_symm (hty_of (.wfTm_true .wfCtx_empty)))))
  have hfσ : WfTm .empty (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)) f σ)
      (.substTy (.ext .empty .bool) (.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ))
        (subSingle .empty .bool .false)) :=
    .wfTm_conv (.wfTm_substTm hσw (.wfTy_substTy (wfSub_subSingle hΓ hB (.wfTm_false hΓ)) hC) hf)
      (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_substTy_comp hσw (wfSub_subSingle hΓ hB (.wfTm_false hΓ)) hC)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓB) hf_comp (.eqTy_refl hC))
          (.eqTy_symm (hty_of (.wfTm_false .wfCtx_empty)))))
  have hty_v := Judge.eqTy_trans (hty_of hvE)
    (.eqTy_substTy_cong (.eqCtx_refl hΓB) (.eqSub_symm hv_comp) (.eqTy_refl hC))
  exact .eqTm_trans
    (.eqTm_conv (.eqTm_boolInd_subst hσw hC ht hf hb) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_substTy_cong (.eqCtx_refl hΓB)
        (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
            (.eqTm_conv hbv (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))
          (.eqSub_symm hv_comp)) (.eqTy_refl hC)))
    (.eqTm_trans
      (.eqTm_conv (.eqTm_boolInd_cong (.eqTy_refl hClift) (.eqTm_refl htσ) (.eqTm_refl hfσ) hbv)
        (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty
            (.wfTy_bool .wfCtx_empty)))
          (eqSub_subSingle_cong .wfCtx_empty (.wfTy_bool .wfCtx_empty) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_bool .wfCtx_empty)) hbv) (.eqTy_refl hClift)) hty_v))
      (.eqTm_conv hbeta_inst (.eqCtx_refl .wfCtx_empty) hty_v))

/-- Helper: `resp` case of `redTm_boolInd` factored over a branch `v ∈ {true, false}`. -/
private theorem boolInd_resp_branch {Γ : RawCtx} {G : CtxPres} {C : RawTy} {Q : TyFamPres}
    {t f b v br : RawTm} {σ₁ σ₂ : RawSub} {δ : RawSubEq}
    (hG : PresentedByCtx Γ G)
    (hC : PresentedByTyFamily (.ext Γ .bool) (extPres G Γ .bool (boolFam G)) C Q)
    (ht : WfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)))
    (hf : WfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)))
    (hb : RedTm Γ .bool G (boolFam G) b)
    (hvG : WfTm Γ v .bool) (hv : RedTm Γ .bool G (boolFam G) v)
    (hbr : RedTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) G
      (substTyFam G Γ (.ext Γ .bool) Q (subSingle Γ .bool v)) br)
    (hδ : G.hom σ₁ σ₂ δ)
    (hbv1 : EqTm .empty (.substTm Γ .bool b σ₁) v .bool)
    (hbv2 : EqTm .empty (.substTm Γ .bool b σ₂) v .bool)
    (hvsub1 : EqTm .empty (.substTm Γ .bool v σ₁) v .bool)
    (hvsub2 : EqTm .empty (.substTm Γ .bool v σ₂) v .bool)
    (hbr_v : EqTmEq .empty (.resp Γ .bool b δ) (.refl v) v v .bool)
    (hrv_v : EqTmEq .empty (.resp Γ .bool v δ) (.refl v) v v .bool)
    (hind1 : EqTm .empty
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) σ₁)
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ₁)
      (.substTy (.ext Γ .bool) C (.comp Γ σ₁ (subSingle Γ .bool v))))
    (hind2 : EqTm .empty
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) σ₂)
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ₂)
      (.substTy (.ext Γ .bool) C (.comp Γ σ₂ (subSingle Γ .bool v))))
    (hreq : EqTmEq .empty
      (.resp Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) δ)
      (.resp Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br δ)
      (.map Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) δ
        (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ₁))
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ₂)
      (.substTy (.ext Γ .bool) C (.ext Γ .bool σ₂ v))) :
    ((substTyFam G Γ (.ext Γ .bool) Q (subSingle Γ .bool b)).fiber σ₂).hom
      (.map Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) δ
        (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) σ₁))
      (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) σ₂)
      (.resp Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) δ) := by
  have hΓ := hG.wfCtx; have hB := Judge.wfTy_bool hΓ; have hΓB := Judge.wfCtx_ext hΓ hB
  have hPB := presentedByTyFamily_bool hG; have hGext := presentedByCtx_ext hG hPB
  have hsubB := redSub_subSingle hG hPB hb
  have hsubV := redSub_subSingle hG hPB hv
  have hCb := Judge.wfTy_substTy hsubB.wf hC.wfTy
  have hCv := Judge.wfTy_substTy hsubV.wf hC.wfTy
  have hind := Judge.wfTm_boolInd hC.wfTy ht hf hb.wf
  obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
  have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
  rw [substTyFam_fiber_of_redSub hGext hC hsubB h2]
  have hv_comp1 : EqSub .empty (.comp Γ σ₁ (subSingle Γ .bool v)) (.ext Γ .bool σ₁ v)
      (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB hvG h1w)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl h1w)
        (.eqTm_conv hvsub1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_bool_subst h1w))))
  have hv_comp2 : EqSub .empty (.comp Γ σ₂ (subSingle Γ .bool v)) (.ext Γ .bool σ₂ v)
      (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB hvG h2w)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl h2w)
        (.eqTm_conv hvsub2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_bool_subst h2w))))
  have hsub_eq1 : EqSub .empty (.comp Γ σ₁ (subSingle Γ .bool b))
      (.comp Γ σ₁ (subSingle Γ .bool v)) (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB hb.wf h1w)
      (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl h1w)
          (.eqTm_conv hbv1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_bool_subst h1w))))
        (.eqSub_symm hv_comp1))
  have hsub_eq2 : EqSub .empty (.comp Γ σ₂ (subSingle Γ .bool b))
      (.comp Γ σ₂ (subSingle Γ .bool v)) (.ext Γ .bool) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hB hb.wf h2w)
      (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl h2w)
          (.eqTm_conv hbv2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_bool_subst h2w))))
        (.eqSub_symm hv_comp2))
  rw [hC.fiber_resp (hsubB.obj h2) (hsubV.obj h2) hsub_eq2]
  have hbr_resp := hbr.resp hδ
  rw [substTyFam_fiber_of_redSub hGext hC hsubV h2] at hbr_resp
  have hty_b2 : EqTy .empty (.substTy Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) σ₂)
      (.substTy (.ext Γ .bool) C (.comp Γ σ₂ (subSingle Γ .bool v))) :=
    .eqTy_trans (.eqTy_substTy_comp h2w hsubB.wf hC.wfTy)
      (.eqTy_substTy_cong (.eqCtx_refl hΓB) hsub_eq2 (.eqTy_refl hC.wfTy))
  have hty_v2 : EqTy .empty (.substTy (.ext Γ .bool) C (.ext Γ .bool σ₂ v))
      (.substTy (.ext Γ .bool) C (.comp Γ σ₂ (subSingle Γ .bool v))) :=
    .eqTy_substTy_cong (.eqCtx_refl hΓB) (.eqSub_symm hv_comp2) (.eqTy_refl hC.wfTy)
  have hmap_eq : EqTm .empty
      (.map Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) δ
        (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool v)) br σ₁))
      (.map Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) δ
        (.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) (.boolInd C t f b) σ₁))
      (.substTy (.ext Γ .bool) C (.comp Γ σ₂ (subSingle Γ .bool v))) := by
    have hm_v := Judge.eqTm_map_substTy hsubV.wf hC.wfTy hδw
      (.wfTm_conv (.wfTm_substTm h1w hCv hbr.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h1w hsubV.wf hC.wfTy))
    have hm_b := Judge.eqTm_map_substTy hsubB.wf hC.wfTy hδw
      (.wfTm_conv (.wfTm_substTm h1w hCb hind) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h1w hsubB.wf hC.wfTy))
    have hbv_eq1 : EqTm .empty (.substTm Γ .bool v σ₁) (.substTm Γ .bool b σ₁)
        (.substTy Γ .bool σ₁) :=
      .eqTm_conv (.eqTm_trans hvsub1 (.eqTm_symm hbv1)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_bool_subst h1w))
    have hbv_eq2 : EqTm .empty (.substTm Γ .bool v σ₂) (.substTm Γ .bool b σ₂)
        (.substTy Γ .bool σ₂) :=
      .eqTm_conv (.eqTm_trans hvsub2 (.eqTm_symm hbv2)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_bool_subst h2w))
    have hm_v1 : EqTm .empty (.map Γ .bool δ (.substTm Γ .bool v σ₁)) v .bool :=
      .eqTm_trans (.eqTm_map_bool hδw (.wfTm_conv (.wfTm_substTm h1w hB hvG)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst h1w))) hvsub1
    have hrv_eq : EqTmEq .empty (.resp Γ .bool v δ) (.resp Γ .bool b δ)
        (.map Γ .bool δ (.substTm Γ .bool v σ₁)) (.substTm Γ .bool v σ₂)
        (.substTy Γ .bool σ₂) :=
      .eqTmEq_conv (.eqTmEq_trans hrv_v (.eqTmEq_symm hbr_v)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_bool_subst h2w)) (.eqTm_symm hm_v1) (.eqTm_symm hvsub2)
    have hbridge1 := eqSubEq_extEq_comp_subSingle hΓ hB hvG h1w h2w hδw
      (.eqTm_refl (.wfTm_substTm h1w hB hvG)) (.eqTm_refl (.wfTm_substTm h2w hB hvG))
      (.eqTmEq_refl (.wfTmEq_resp hB hvG hδw))
    have hbridge2 := eqSubEq_extEq_comp_subSingle hΓ hB hb.wf h1w h2w hδw
      hbv_eq1 hbv_eq2 hrv_eq
    have hcomp_δ : EqSubEq .empty (.compEq Γ δ (.refl (subSingle Γ .bool v)))
        (.compEq Γ δ (.refl (subSingle Γ .bool b)))
        (.comp Γ σ₁ (subSingle Γ .bool v)) (.comp Γ σ₂ (subSingle Γ .bool v)) (.ext Γ .bool) :=
      .eqSubEq_conv (.eqSubEq_trans (.eqSubEq_symm hbridge1) hbridge2)
        (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓB)
        (.eqSub_symm (eqSub_comp_subSingle hΓ hB hvG h1w))
        (.eqSub_symm (eqSub_comp_subSingle hΓ hB hvG h2w))
    exact .eqTm_trans hm_v (.eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hΓB) (.eqTy_refl hC.wfTy) hcomp_δ (.eqTm_symm hind1))
      (.eqTm_conv (.eqTm_symm hm_b) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓB) hsub_eq2 (.eqTy_refl hC.wfTy))))
  exact (hC.fiber_pres (hsubV.obj h2)).hom_resp
    (.wfTm_conv (.wfTm_map hCb hδw (.wfTm_substTm h1w hCb hind)) (.eqCtx_refl .wfCtx_empty) hty_b2)
    (.wfTm_conv (.wfTm_substTm h2w hCb hind) (.eqCtx_refl .wfCtx_empty) hty_b2)
    (.wfTmEq_conv (.wfTmEq_resp hCb hind hδw) (.eqCtx_refl .wfCtx_empty) hty_b2
      (.eqTm_refl (.wfTm_map hCb hδw (.wfTm_substTm h1w hCb hind)))
      (.eqTm_refl (.wfTm_substTm h2w hCb hind)))
    hmap_eq (.eqTm_symm hind2)
    (.eqTmEq_symm (.eqTmEq_conv hreq (.eqCtx_refl .wfCtx_empty) hty_v2
      (.eqTm_refl (.wfTm_conv (.wfTm_map hCv hδw (.wfTm_substTm h1w hCv hbr.wf))
        (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp h2w hsubV.wf hC.wfTy) (.eqTy_symm hty_v2))))
      (.eqTm_refl (.wfTm_conv (.wfTm_substTm h2w hCv hbr.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp h2w hsubV.wf hC.wfTy) (.eqTy_symm hty_v2))))))
    hbr_resp

/-- Boolean eliminator `.boolInd C t f b` preserves reducibility. -/
theorem redTm_boolInd {Γ : RawCtx} {G : CtxPres} {C : RawTy} {Q : TyFamPres}
    {t f b : RawTm}
    (hG : PresentedByCtx Γ G)
    (hC : PresentedByTyFamily (.ext Γ .bool) (extPres G Γ .bool (boolFam G)) C Q)
    (ht : RedTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)) G
      (substTyFam G Γ (.ext Γ .bool) Q (subSingle Γ .bool .true)) t)
    (hf : RedTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)) G
      (substTyFam G Γ (.ext Γ .bool) Q (subSingle Γ .bool .false)) f)
    (hb : RedTm Γ .bool G (boolFam G) b) :
    RedTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)) G
      (substTyFam G Γ (.ext Γ .bool) Q (subSingle Γ .bool b)) (.boolInd C t f b) := by
  have hΓ := hG.wfCtx; have hB := Judge.wfTy_bool hΓ; have hΓB := Judge.wfCtx_ext hΓ hB
  have hPB := presentedByTyFamily_bool hG; have hGext := presentedByCtx_ext hG hPB
  have hsubT := redSub_subSingle hG hPB (redTm_true hG)
  have hsubF := redSub_subSingle hG hPB (redTm_false hG)
  have hsubB := redSub_subSingle hG hPB hb
  have hCb := Judge.wfTy_substTy hsubB.wf hC.wfTy
  have hind := Judge.wfTm_boolInd hC.wfTy ht.wf hf.wf hb.wf
  have hty_eval : ∀ {σ} (hσw : WfSub .empty σ Γ),
      let C' := RawTy.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ)
      let t' := RawTm.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)) t σ
      let f' := RawTm.substTm Γ (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)) f σ
      WfTy (.ext .empty .bool) C' ∧
      WfTm .empty t' (.substTy (.ext .empty .bool) C' (subSingle .empty .bool .true)) ∧
      WfTm .empty f' (.substTy (.ext .empty .bool) C' (subSingle .empty .bool .false)) := by
    intro σ hσw
    have hBsub := Judge.eqTy_bool_subst hσw
    have hlift := wfSub_liftSub .wfCtx_empty hB hσw
    have hClift : WfTy (.ext .empty .bool) (.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ)) :=
      .wfTy_conv (.wfTy_substTy hlift hC.wfTy) (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hBsub)
    have hty_of : ∀ {w} (hwE : WfTm .empty w .bool),
        EqTy .empty (.substTy (.ext .empty .bool)
            (.substTy (.ext Γ .bool) C (liftSub .empty Γ .bool σ)) (subSingle .empty .bool w))
          (.substTy (.ext Γ .bool) C (.ext Γ .bool σ w)) := fun {w} hwE ↦
      .eqTy_trans
        (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty (.wfTy_bool .wfCtx_empty) hwE)
          (.wfSub_conv hlift (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hBsub) (.eqCtx_refl hΓB))
          hC.wfTy)
        (.eqTy_substTy_cong (.eqCtx_refl hΓB)
          (.eqSub_trans (.eqSub_comp_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub))
              (eqSub_subSingle_cong .wfCtx_empty (.wfTy_bool .wfCtx_empty)
                (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub) (.eqTm_refl hwE))
              (.eqSub_refl (.wfSub_conv hlift (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hBsub)
                (.eqCtx_refl hΓB))))
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hB hσw
              (.wfTm_conv hwE (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))) (.eqTy_refl hC.wfTy))
    have ht_comp : EqSub .empty (.comp Γ σ (subSingle Γ .bool .true)) (.ext Γ .bool σ .true)
        (.ext Γ .bool) :=
      .eqSub_trans (eqSub_comp_subSingle hΓ hB (.wfTm_true hΓ) hσw)
        (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
          (.eqTm_conv (.eqTm_true_subst hσw) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))
    have hf_comp : EqSub .empty (.comp Γ σ (subSingle Γ .bool .false)) (.ext Γ .bool σ .false)
        (.ext Γ .bool) :=
      .eqSub_trans (eqSub_comp_subSingle hΓ hB (.wfTm_false hΓ) hσw)
        (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
          (.eqTm_conv (.eqTm_false_subst hσw) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hBsub)))
    exact ⟨hClift,
      .wfTm_conv (.wfTm_substTm hσw (.wfTy_substTy hsubT.wf hC.wfTy) ht.wf)
        (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp hσw hsubT.wf hC.wfTy)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓB) ht_comp (.eqTy_refl hC.wfTy))
            (.eqTy_symm (hty_of (.wfTm_true .wfCtx_empty))))),
      .wfTm_conv (.wfTm_substTm hσw (.wfTy_substTy hsubF.wf hC.wfTy) hf.wf)
        (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp hσw hsubF.wf hC.wfTy)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓB) hf_comp (.eqTy_refl hC.wfTy))
            (.eqTy_symm (hty_of (.wfTm_false .wfCtx_empty)))))⟩
  refine ⟨hind, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    rw [substTyFam_fiber_of_redSub hGext hC hsubB hσ]
    obtain ⟨hClift, htσ, hfσ⟩ := hty_eval hσw
    rcases (hb.obj hσ).2.2 with hbt | hbf
    · have hsub_eq : EqSub .empty (.comp Γ σ (subSingle Γ .bool b))
          (.comp Γ σ (subSingle Γ .bool .true)) (.ext Γ .bool) :=
        .eqSub_trans (eqSub_comp_subSingle hΓ hB hb.wf hσw)
          (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
              (.eqTm_conv hbt (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_bool_subst hσw))))
            (.eqSub_symm (.eqSub_trans (eqSub_comp_subSingle hΓ hB (.wfTm_true hΓ) hσw)
              (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
                (.eqTm_conv (.eqTm_true_subst hσw) (.eqCtx_refl .wfCtx_empty)
                  (.eqTy_symm (.eqTy_bool_subst hσw)))))))
      rw [hC.fiber_resp (hsubB.obj hσ) (hsubT.obj hσ) hsub_eq]
      have ht_obj := ht.obj hσ
      rw [substTyFam_fiber_of_redSub hGext hC hsubT hσ] at ht_obj
      have hred := eqTm_boolInd_subst_val hΓ hC.wfTy ht.wf hf.wf hb.wf hσw (.wfTm_true hΓ)
        (.wfTm_true .wfCtx_empty) (.eqTm_true_subst hσw) hbt (.eqTm_boolInd_true hClift htσ hfσ)
      exact (hC.fiber_pres (hsubT.obj hσ)).obj_resp
        (.wfTm_conv (.wfTm_substTm hσw hCb hind) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (.eqTy_substTy_comp hσw hsubB.wf hC.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hΓB) hsub_eq (.eqTy_refl hC.wfTy))))
        (.eqTm_symm hred) ht_obj
    · have hsub_eq : EqSub .empty (.comp Γ σ (subSingle Γ .bool b))
          (.comp Γ σ (subSingle Γ .bool .false)) (.ext Γ .bool) :=
        .eqSub_trans (eqSub_comp_subSingle hΓ hB hb.wf hσw)
          (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
              (.eqTm_conv hbf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_bool_subst hσw))))
            (.eqSub_symm (.eqSub_trans (eqSub_comp_subSingle hΓ hB (.wfTm_false hΓ) hσw)
              (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hB) (.eqSub_refl hσw)
                (.eqTm_conv (.eqTm_false_subst hσw) (.eqCtx_refl .wfCtx_empty)
                  (.eqTy_symm (.eqTy_bool_subst hσw)))))))
      rw [hC.fiber_resp (hsubB.obj hσ) (hsubF.obj hσ) hsub_eq]
      have hf_obj := hf.obj hσ
      rw [substTyFam_fiber_of_redSub hGext hC hsubF hσ] at hf_obj
      have hred := eqTm_boolInd_subst_val hΓ hC.wfTy ht.wf hf.wf hb.wf hσw (.wfTm_false hΓ)
        (.wfTm_false .wfCtx_empty) (.eqTm_false_subst hσw) hbf (.eqTm_boolInd_false hClift htσ hfσ)
      exact (hC.fiber_pres (hsubF.obj hσ)).obj_resp
        (.wfTm_conv (.wfTm_substTm hσw hCb hind) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (.eqTy_substTy_comp hσw hsubB.wf hC.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hΓB) hsub_eq (.eqTy_refl hC.wfTy))))
        (.eqTm_symm hred) hf_obj
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    obtain ⟨hC1, ht1, hf1⟩ := hty_eval h1w
    obtain ⟨hC2, ht2, hf2⟩ := hty_eval h2w
    obtain ⟨_, hbm1, _, hb1_cases, _, hbm_eq, hbreq⟩ := hb.resp hδ
    have hm1_eq : EqTm .empty (.map Γ .bool δ (.substTm Γ .bool b σ₁)) (.substTm Γ .bool b σ₁)
        .bool :=
      .eqTm_map_bool hδw (.wfTm_conv (.wfTm_substTm h1w hB hb.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_bool_subst h1w))
    have hb12_eq : EqTm .empty (.substTm Γ .bool b σ₁) (.substTm Γ .bool b σ₂) .bool :=
      .eqTm_trans (.eqTm_symm hm1_eq) hbm_eq
    rcases hb1_cases with hbt_map | hbf_map
    · have hbt1 : EqTm .empty (.substTm Γ .bool b σ₁) .true .bool :=
        .eqTm_trans (.eqTm_symm hm1_eq) hbt_map
      have hbt2 : EqTm .empty (.substTm Γ .bool b σ₂) .true .bool :=
        .eqTm_trans (.eqTm_symm hb12_eq) hbt1
      have hbr_t : EqTmEq .empty (.resp Γ .bool b δ) (.refl .true) .true .true .bool :=
        .eqTmEq_conv (.eqTmEq_trans hbreq (.eqTmEq_conv (.eqTmEq_refl_cong hbt_map)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_bool .wfCtx_empty))
            (.eqTm_refl hbm1) (.eqTm_symm hbt2)))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_bool .wfCtx_empty)) hbt_map hbt2
      exact boolInd_resp_branch hG hC ht.wf hf.wf hb (.wfTm_true hΓ) (redTm_true hG) ht hδ
        hbt1 hbt2 (.eqTm_true_subst h1w) (.eqTm_true_subst h2w) hbr_t (.eqTmEq_resp_true hδw)
        (eqTm_boolInd_subst_val hΓ hC.wfTy ht.wf hf.wf hb.wf h1w (.wfTm_true hΓ)
          (.wfTm_true .wfCtx_empty) (.eqTm_true_subst h1w) hbt1 (.eqTm_boolInd_true hC1 ht1 hf1))
        (eqTm_boolInd_subst_val hΓ hC.wfTy ht.wf hf.wf hb.wf h2w (.wfTm_true hΓ)
          (.wfTm_true .wfCtx_empty) (.eqTm_true_subst h2w) hbt2 (.eqTm_boolInd_true hC2 ht2 hf2))
        (.eqTmEq_resp_boolInd_true hδw hC.wfTy ht.wf hf.wf hb.wf hbt1 hbt2 hbr_t)
    · have hbf1 : EqTm .empty (.substTm Γ .bool b σ₁) .false .bool :=
        .eqTm_trans (.eqTm_symm hm1_eq) hbf_map
      have hbf2 : EqTm .empty (.substTm Γ .bool b σ₂) .false .bool :=
        .eqTm_trans (.eqTm_symm hb12_eq) hbf1
      have hbr_f : EqTmEq .empty (.resp Γ .bool b δ) (.refl .false) .false .false .bool :=
        .eqTmEq_conv (.eqTmEq_trans hbreq (.eqTmEq_conv (.eqTmEq_refl_cong hbf_map)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_bool .wfCtx_empty))
            (.eqTm_refl hbm1) (.eqTm_symm hbf2)))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_bool .wfCtx_empty)) hbf_map hbf2
      exact boolInd_resp_branch hG hC ht.wf hf.wf hb (.wfTm_false hΓ) (redTm_false hG) hf hδ
        hbf1 hbf2 (.eqTm_false_subst h1w) (.eqTm_false_subst h2w) hbr_f (.eqTmEq_resp_false hδw)
        (eqTm_boolInd_subst_val hΓ hC.wfTy ht.wf hf.wf hb.wf h1w (.wfTm_false hΓ)
          (.wfTm_false .wfCtx_empty) (.eqTm_false_subst h1w) hbf1 (.eqTm_boolInd_false hC1 ht1 hf1))
        (eqTm_boolInd_subst_val hΓ hC.wfTy ht.wf hf.wf hb.wf h2w (.wfTm_false hΓ)
          (.wfTm_false .wfCtx_empty) (.eqTm_false_subst h2w) hbf2 (.eqTm_boolInd_false hC2 ht2 hf2))
        (.eqTmEq_resp_boolInd_false hδw hC.wfTy ht.wf hf.wf hb.wf hbf1 hbf2 hbr_f)

/-- `.tt` is reducible in `unitFam G`. -/
theorem redTm_tt {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedTm Γ .unit G (unitFam G) .tt := by
  have hΓ := hG.wfCtx; have hu := Judge.wfTy_unit hΓ; have htt := Judge.wfTm_tt hΓ
  refine ⟨htt, fun {σ} hσ ↦ ⟨hσ, .wfTm_conv (.wfTm_substTm (hG.obj_wf hσ) hu htt)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst (hG.obj_wf hσ))⟩, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
  have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
  exact ⟨h2,
    .wfTm_conv (.wfTm_map hu hδw (.wfTm_substTm h1w hu htt)) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_unit_subst h2w),
    .wfTm_conv (.wfTm_substTm h2w hu htt) (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst h2w),
    .wfTmEq_conv (.wfTmEq_resp hu htt hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst h2w)
      (.eqTm_refl (.wfTm_map hu hδw (.wfTm_substTm h1w hu htt)))
      (.eqTm_refl (.wfTm_substTm h2w hu htt))⟩

/-! ### Identity Type and Universe Code Term Reducibility -/

/-- Identity introduction `.homIntro A M N α` preserves reducibility. -/
theorem redTm_homIntro {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {M N : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hM : RedTm Γ A G P M) (hN : RedTm Γ A G P N) (hα : RedTmEquiv Γ A G P α M N) :
    RedTm Γ (.idTy A M N) G (idTyFam G Γ A M N P) (.homIntro A M N α) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy
  have hid := Judge.wfTy_idTy hA hM.wf hN.wf
  have hhi := Judge.wfTm_homIntro hA hα.wf
  have hobj : ∀ {σ}, G.obj σ →
      (idTyFiber Γ A M N P σ).obj (.substTm Γ (.idTy A M N) (.homIntro A M N α) σ) := by
    intro σ hσ
    have hσw := hG.obj_wf hσ
    have hA' := Judge.wfTy_substTy hσw hA
    have hM' := Judge.wfTm_substTm hσw hA hM.wf
    have hN' := Judge.wfTm_substTm hσw hA hN.wf
    have hα' := Judge.wfTmEq_substTmEq hσw hA hα.wf
    have hsub := Judge.eqTm_homIntro_subst hσw hA hα.wf
    have hhi_wf := Judge.wfTm_substTm hσw hid hhi
    have hhi_id := Judge.wfTm_conv hhi_wf (.eqCtx_refl .wfCtx_empty)
      (.eqTy_idTy_subst hσw hA hM.wf hN.wf)
    refine ⟨hhi_wf, (hP.fiber_pres hσ).hom_resp hM' hN' (.wfTmEq_homElim hA' hM' hN' hhi_id)
      (.eqTm_refl hM') (.eqTm_refl hN')
      (.eqTmEq_symm (.eqTmEq_trans
        (.eqTmEq_homElim_cong (.eqTy_refl hA') (.eqTm_refl hM') (.eqTm_refl hN')
          (.eqTm_conv hsub (.eqCtx_refl .wfCtx_empty) (.eqTy_idTy_subst hσw hA hM.wf hN.wf)))
        (.eqTmEq_homElim_homIntro hA' hα')))
      (hα.hom hσ)⟩
  refine ⟨hhi, fun hσ ↦ ⟨hσ, hobj hσ⟩, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
  have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
  have ho2 := hobj h2
  have hm_eq := eqTm_map_idTy_homIntro .wfCtx_empty hΓ hA hM.wf hN.wf hα.wf h1w h2w hδw
  have ho1 := (presentedByTy_idTyFiber hG hP hM.wf hN.wf h2).obj_resp
    (.wfTm_map hid hδw (.wfTm_substTm h1w hid hhi)) (.eqTm_symm hm_eq) ho2
  have hresp_eq := Judge.eqTmEq_resp_homIntro hA hα.wf hδw
  exact ⟨h2, ho1.1, ho1.2, ho2.1, ho2.2, .wfTmEq_resp hid hhi hδw, hm_eq,
    .eqTmEq_conv (.eqTmEq_trans hresp_eq (.eqTmEq_conv (.eqTmEq_refl_cong (.eqTm_symm hm_eq))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy h2w hid))
      (.eqTm_refl ho2.1) hm_eq))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy h2w hid))
      (.eqTm_symm hm_eq) (.eqTm_refl ho2.1)⟩

/-- Universe code `.boolCode` is reducible in `univFam G`. -/
theorem redTm_boolCode {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedTm Γ .univ G (univFam G) .boolCode := by
  have hΓ := hG.wfCtx; have hu := Judge.wfTy_univ hΓ; have hbc := Judge.wfTm_boolCode hΓ
  refine ⟨hbc, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    exact ⟨hσ, .wfTm_conv (.wfTm_substTm hσw hu hbc) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_univ_subst hσw), Or.inl (.eqTm_boolCode_subst hσw)⟩
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    have hsub1 := Judge.eqTm_boolCode_subst h1w
    have hsub2 := Judge.eqTm_boolCode_subst h2w
    have hm1 : WfTm .empty (.substTm Γ .univ .boolCode σ₁) .univ :=
      .wfTm_conv (.wfTm_substTm h1w hu hbc) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst h1w)
    have hm2 : WfTm .empty (.substTm Γ .univ .boolCode σ₂) .univ :=
      .wfTm_conv (.wfTm_substTm h2w hu hbc) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst h2w)
    have hmap1 : EqTm .empty (.map Γ .univ δ (.substTm Γ .univ .boolCode σ₁)) .boolCode .univ :=
      .eqTm_trans (.eqTm_map_univ hδw hm1) hsub1
    have hmap1w : WfTm .empty (.map Γ .univ δ (.substTm Γ .univ .boolCode σ₁)) .univ :=
      .wfTm_conv (.wfTm_map hu hδw (.wfTm_substTm h1w hu hbc)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_univ_subst h2w)
    exact ⟨h2, presentedByTy_univ.hom_resp hmap1w hm2
      (.wfTmEq_conv (.wfTmEq_resp hu hbc hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst h2w)
        (.eqTm_refl (.wfTm_map hu hδw (.wfTm_substTm h1w hu hbc)))
        (.eqTm_refl (.wfTm_substTm h2w hu hbc)))
      (.eqTm_symm hmap1) (.eqTm_symm hsub2) (.eqTmEq_symm (.eqTmEq_resp_boolCode hδw))
      (presentedByTy_univ.hom_refl ⟨.wfTm_boolCode .wfCtx_empty,
        Or.inl (.eqTm_refl (.wfTm_boolCode .wfCtx_empty))⟩)⟩

/-- Universe code `.unitCode` is reducible in `univFam G`. -/
theorem redTm_unitCode {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedTm Γ .univ G (univFam G) .unitCode := by
  have hΓ := hG.wfCtx; have hu := Judge.wfTy_univ hΓ; have huc := Judge.wfTm_unitCode hΓ
  refine ⟨huc, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    exact ⟨hσ, .wfTm_conv (.wfTm_substTm hσw hu huc) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_univ_subst hσw), Or.inr (.eqTm_unitCode_subst hσw)⟩
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    have hsub1 := Judge.eqTm_unitCode_subst h1w
    have hsub2 := Judge.eqTm_unitCode_subst h2w
    have hm1 : WfTm .empty (.substTm Γ .univ .unitCode σ₁) .univ :=
      .wfTm_conv (.wfTm_substTm h1w hu huc) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst h1w)
    have hm2 : WfTm .empty (.substTm Γ .univ .unitCode σ₂) .univ :=
      .wfTm_conv (.wfTm_substTm h2w hu huc) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst h2w)
    have hmap1 : EqTm .empty (.map Γ .univ δ (.substTm Γ .univ .unitCode σ₁)) .unitCode .univ :=
      .eqTm_trans (.eqTm_map_univ hδw hm1) hsub1
    have hmap1w : WfTm .empty (.map Γ .univ δ (.substTm Γ .univ .unitCode σ₁)) .univ :=
      .wfTm_conv (.wfTm_map hu hδw (.wfTm_substTm h1w hu huc)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_univ_subst h2w)
    exact ⟨h2, presentedByTy_univ.hom_resp hmap1w hm2
      (.wfTmEq_conv (.wfTmEq_resp hu huc hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst h2w)
        (.eqTm_refl (.wfTm_map hu hδw (.wfTm_substTm h1w hu huc)))
        (.eqTm_refl (.wfTm_substTm h2w hu huc)))
      (.eqTm_symm hmap1) (.eqTm_symm hsub2) (.eqTmEq_symm (.eqTmEq_resp_unitCode hδw))
      (presentedByTy_univ.hom_refl ⟨.wfTm_unitCode .wfCtx_empty,
        Or.inr (.eqTm_refl (.wfTm_unitCode .wfCtx_empty))⟩)⟩

end

end Papers.arxiv_2308_09621
