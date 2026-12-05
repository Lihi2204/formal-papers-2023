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

public import Papers.arxiv_2308_09621.TwoDimPresExt

/-!
# Reducibility Step Lemmas for 2DTT Substitutions and Substitution Equivalences

Proves the reducibility preservation steps for all substitution constructors (`id`, `emp`, `wk`,
`ext`, `subSingle`) and substitution equivalence constructors (`refl`, `symm`, `trans`, `compEq`,
`empEq`, `extEq`, `subEqSingle`) used in the Fundamental Theorem of Two-Dimensional Type Theory
(Theorem 27 of Dmitry Filippov, *Canonicity and Computability in Homotopy Type Theory*,
`arXiv:2308.09621`, `main.tex:1137-1155`).

## Main results

* `Papers.«arxiv-2308.09621».redSub_id`, `redSub_emp`, `redSub_wk`, `redSub_ext`,
  `redSub_subSingle`.
* `Papers.«arxiv-2308.09621».redSubEquiv_refl`, `redSubEquiv_symm`, `redSubEquiv_trans`,
  `redSubEquiv_compEq`, `redSubEquiv_empEq`, `redSubEquiv_extEq`, `redSubEquiv_subEqSingle`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Reducibility Steps for Substitutions -/

/-- The identity substitution `.id Γ` is reducible. -/
theorem redSub_id {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedSub Γ Γ G G (.id Γ) := by
  have hid := Judge.wfSub_id hG.wfCtx
  refine ⟨hid, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · exact hG.obj_resp (.wfSub_comp (hG.obj_wf hσ) hid)
      (.eqSub_symm (.eqSub_comp_id (hG.obj_wf hσ))) hσ
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    exact hG.hom_resp (.wfSub_comp h1w hid) (.wfSub_comp h2w hid)
      (.wfSubEq_compEq hδwf (.wfSubEq_refl hid))
      (.eqSub_symm (.eqSub_comp_id h1w)) (.eqSub_symm (.eqSub_comp_id h2w))
      (.eqSubEq_symm (.eqSubEq_compEq_id_right hδwf)) hδ

/-- The terminal substitution `.emp Γ` is reducible. -/
theorem redSub_emp {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedSub Γ .empty G emptyPres (.emp Γ) := by
  have hemp := Judge.wfSub_emp hG.wfCtx
  exact ⟨hemp, fun hσ ↦ .wfSub_comp (hG.obj_wf hσ) hemp,
    fun hδ ↦ let ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
      ⟨.wfSub_comp (hG.obj_wf h1) hemp, .wfSub_comp (hG.obj_wf h2) hemp,
        .wfSubEq_compEq hδwf (.wfSubEq_refl hemp)⟩⟩

/-- The weakening substitution `.wk Γ A` is reducible. -/
theorem redSub_wk {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P) :
    RedSub (.ext Γ A) Γ (extPres G Γ A P) G (.wk Γ A) :=
  ⟨.wfSub_wk hG.wfCtx hP.wfTy, fun hσ ↦ hσ.2.1, fun hδ ↦ hδ.2.2.2.1⟩

/-- Context extension `.ext Δ A θ M` preserves reducibility. -/
theorem redSub_ext {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ : RawSub} {M : RawTm} (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hP : PresentedByTyFamily Δ D A P) (hθ : RedSub Γ Δ G D θ)
    (hM : RedTm Γ (.substTy Δ A θ) G (substTyFam G Γ Δ P θ) M) :
    RedSub Γ (.ext Δ A) G (extPres D Δ A P) (.ext Δ A θ M) := by
  have hΓ := hG.wfCtx; have hΔ := hD.wfCtx; have hA := hP.wfTy
  have hAθ := Judge.wfTy_substTy hθ.wf hA
  have hDext := presentedByCtx_ext hD hP
  have hext_wf := Judge.wfSub_ext hθ.wf hA hM.wf
  refine ⟨hext_wf, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    have hMσ := hM.obj hσ
    rw [substTyFam_fiber_of_redSub hD hP hθ hσ] at hMσ
    have hMσ_wf : WfTm .empty (.substTm Γ (.substTy Δ A θ) M σ) (.substTy Δ A (.comp Γ σ θ)) :=
      .wfTm_conv (.wfTm_substTm hσw hAθ hM.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp hσw hθ.wf hA)
    have hobj := extPres_ext_obj hD hP (hθ.obj hσ)
      ((hP.fiber_pres (hθ.obj hσ)).obj_resp hMσ_wf (.eqTm_refl hMσ_wf) hMσ)
    exact hDext.obj_resp (.wfSub_comp hσw hext_wf)
      (.eqSub_symm (.eqSub_ext_comp hσw hθ.wf hA hM.wf)) hobj
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    have hM1 := hM.obj h1
    rw [substTyFam_fiber_of_redSub hD hP hθ h1] at hM1
    have hMresp := hM.resp hδ
    rw [substTyFam_fiber_of_redSub hD hP hθ h2] at hMresp
    have hM1w : WfTm .empty (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTy Δ A (.comp Γ σ₁ θ)) :=
      .wfTm_conv (.wfTm_substTm h1w hAθ hM.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h1w hθ.wf hA)
    have hM2w : WfTm .empty (.substTm Γ (.substTy Δ A θ) M σ₂) (.substTy Δ A (.comp Γ σ₂ θ)) :=
      .wfTm_conv (.wfTm_substTm h2w hAθ hM.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h2w hθ.wf hA)
    have hty2 := Judge.eqTy_substTy_comp h2w hθ.wf hA
    have hms := Judge.eqTm_map_substTy hθ.wf hA hδwf hM1w
    have hresp_eq : (P.fiber (.comp Γ σ₂ θ)).hom
        (.map Δ A (.compEq Γ δ (.refl θ)) (.substTm Γ (.substTy Δ A θ) M σ₁))
        (.substTm Γ (.substTy Δ A θ) M σ₂) (.resp Γ (.substTy Δ A θ) M δ) :=
      (hP.fiber_pres (hθ.obj h2)).hom_resp
        (.wfTm_map hA (.wfSubEq_compEq hδwf (.wfSubEq_refl hθ.wf)) hM1w) hM2w
        (.wfTmEq_conv (.wfTmEq_resp hAθ hM.wf hδwf) (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
          (.eqTm_refl (.wfTm_substTm h2w hAθ hM.wf)))
        hms (.eqTm_refl hM2w)
        (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_resp hAθ hM.wf hδwf))
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hAθ hδwf (.wfTm_substTm h1w hAθ hM.wf)))
          (.eqTm_refl (.wfTm_substTm h2w hAθ hM.wf)))
        hMresp
    have hext_hom := extPres_extEq_hom hD hP (hθ.hom hδ) hM1 hresp_eq
    have he1 := Judge.eqSub_ext_comp h1w hθ.wf hA hM.wf
    have he2 := Judge.eqSub_ext_comp h2w hθ.wf hA hM.wf
    have heq := Judge.eqSubEq_ext_compEq hδwf hθ.wf hA hM.wf
    exact hDext.hom_resp (.wfSub_comp h1w hext_wf) (.wfSub_comp h2w hext_wf)
      (.wfSubEq_compEq hδwf (.wfSubEq_refl hext_wf))
      (.eqSub_symm he1) (.eqSub_symm he2)
      (.eqSubEq_conv (.eqSubEq_symm heq) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hDext.wfCtx)
        he1 he2)
      hext_hom

/-- Single-term substitution `subSingle Γ A a` is reducible when `a` is reducible. -/
theorem redSub_subSingle {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres} {a : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P) (ha : RedTm Γ A G P a) :
    RedSub Γ (.ext Γ A) G (extPres G Γ A P) (subSingle Γ A a) := by
  have hPa : RedTm Γ (.substTy Γ A (.id Γ)) G (substTyFam G Γ Γ P (.id Γ)) a := by
    rw [substTyFam_id hG hP]
    exact redTm_of_eq hG hP hG.wfCtx (.wfTy_substTy (.wfSub_id hG.wfCtx) hP.wfTy)
      (.eqCtx_refl hG.wfCtx) (.eqTy_symm (.eqTy_substTy_id hP.wfTy))
      ha (.wfTm_conv ha.wf (.eqCtx_refl hG.wfCtx) (.eqTy_symm (.eqTy_substTy_id hP.wfTy)))
      (.eqTm_refl ha.wf)
  exact redSub_ext hG hG hP (redSub_id hG) hPa

/-! ### Reducibility Steps for Substitution Equivalences -/

/-- Reflexivity `.refl θ` preserves reducibility. -/
theorem redSubEquiv_refl {Γ Δ : RawCtx} {G D : CtxPres} {θ : RawSub}
    (hθ : RedSub Γ Δ G D θ) :
    RedSubEquiv Γ Δ G D (.refl θ) θ θ :=
  ⟨.wfSubEq_refl hθ.wf, fun hδ' ↦ hθ.hom hδ'⟩

/-- Symmetry `.symm δ` preserves reducibility. -/
theorem redSubEquiv_symm {Γ Δ : RawCtx} {G D : CtxPres} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) :
    RedSubEquiv Γ Δ G D (.symm δ) θ₂ θ₁ := by
  refine ⟨.wfSubEq_symm hδ.wf, fun {σ₁ σ₂ δ'} hδ' ↦ ?_⟩
  obtain ⟨h1, h2, hδ'w⟩ := hG.hom_wf hδ'
  have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
  have hsym := hD.hom_symm (hδ.hom (hG.hom_symm hδ'))
  have heq : EqSubEq .empty (.symm (.compEq Γ (.symm δ') δ))
      (.compEq Γ δ' (.symm δ)) (.comp Γ σ₁ θ₂) (.comp Γ σ₂ θ₁) Δ :=
    .eqSubEq_trans
      (.eqSubEq_symm (eqSubEq_compEq_symm hG.wfCtx h2w h1w hθ₁ hθ₂ (.wfSubEq_symm hδ'w) hδ.wf))
      (.eqSubEq_compEq_cong (.eqCtx_refl hG.wfCtx) (eqSubEq_symm_symm h1w h2w hδ'w)
        (.eqSubEq_refl (.wfSubEq_symm hδ.wf)))
  exact hD.hom_resp (.wfSub_comp h1w hθ₂) (.wfSub_comp h2w hθ₁)
    (.wfSubEq_compEq hδ'w (.wfSubEq_symm hδ.wf))
    (.eqSub_refl (.wfSub_comp h1w hθ₂)) (.eqSub_refl (.wfSub_comp h2w hθ₁)) heq hsym

/-- Transitivity `.trans θ₂ δ₁ δ₂` preserves reducibility. -/
theorem redSubEquiv_trans {Γ Δ : RawCtx} {G D : CtxPres} {θ₁ θ₂ θ₃ : RawSub} {δ₁ δ₂ : RawSubEq}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₃ : WfSub Γ θ₃ Δ)
    (h1 : RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂) (h2 : RedSubEquiv Γ Δ G D δ₂ θ₂ θ₃) :
    RedSubEquiv Γ Δ G D (.trans θ₂ δ₁ δ₂) θ₁ θ₃ := by
  refine ⟨.wfSubEq_trans h1.wf h2.wf, fun {σ₁ σ₂ δ'} hδ' ↦ ?_⟩
  obtain ⟨hs1, hs2, hδ'w⟩ := hG.hom_wf hδ'
  have h1w := hG.obj_wf hs1; have h2w := hG.obj_wf hs2
  have htr := hD.hom_trans (h1.hom hδ') (h2.hom (hG.hom_refl hs2))
  have heq : EqSubEq .empty
      (.trans (.comp Γ σ₂ θ₂) (.compEq Γ δ' δ₁) (.compEq Γ (.refl σ₂) δ₂))
      (.compEq Γ δ' (.trans θ₂ δ₁ δ₂)) (.comp Γ σ₁ θ₁) (.comp Γ σ₂ θ₃) Δ :=
    .eqSubEq_trans
      (.eqSubEq_symm (.eqSubEq_compEq_interchange hδ'w (.wfSubEq_refl h2w) h1.wf h2.wf))
      (.eqSubEq_compEq_cong (.eqCtx_refl hG.wfCtx) (.eqSubEq_trans_id hδ'w)
        (.eqSubEq_refl (.wfSubEq_trans h1.wf h2.wf)))
  exact hD.hom_resp (.wfSub_comp h1w hθ₁) (.wfSub_comp h2w hθ₃)
    (.wfSubEq_compEq hδ'w (.wfSubEq_trans h1.wf h2.wf))
    (.eqSub_refl (.wfSub_comp h1w hθ₁)) (.eqSub_refl (.wfSub_comp h2w hθ₃)) heq htr

/-- Horizontal composition `.compEq Δ δ₁ δ₂` preserves reducibility. -/
theorem redSubEquiv_compEq {Γ Δ Ξ : RawCtx} {G D E : CtxPres}
    {θ₁ θ₂ σ₁ σ₂ : RawSub} {δ₁ δ₂ : RawSubEq}
    (hG : PresentedByCtx Γ G) (hE : PresentedByCtx Ξ E)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ) (hσ₁ : WfSub Δ σ₁ Ξ) (hσ₂ : WfSub Δ σ₂ Ξ)
    (h1 : RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂) (h2 : RedSubEquiv Δ Ξ D E δ₂ σ₁ σ₂) :
    RedSubEquiv Γ Ξ G E (.compEq Δ δ₁ δ₂) (.comp Δ θ₁ σ₁) (.comp Δ θ₂ σ₂) := by
  refine ⟨.wfSubEq_compEq h1.wf h2.wf, fun {ρ₁ ρ₂ δ'} hδ' ↦ ?_⟩
  obtain ⟨hr1, hr2, hδ'w⟩ := hG.hom_wf hδ'
  have hr1w := hG.obj_wf hr1; have hr2w := hG.obj_wf hr2
  have hc := h2.hom (h1.hom hδ')
  exact hE.hom_resp (.wfSub_comp hr1w (.wfSub_comp hθ₁ hσ₁))
    (.wfSub_comp hr2w (.wfSub_comp hθ₂ hσ₂))
    (.wfSubEq_compEq hδ'w (.wfSubEq_compEq h1.wf h2.wf))
    (.eqSub_comp_assoc hr1w hθ₁ hσ₁) (.eqSub_comp_assoc hr2w hθ₂ hσ₂)
    (.eqSubEq_compEq_assoc hδ'w h1.wf h2.wf) hc

/-- The empty substitution equivalence `.empEq Γ` is reducible. -/
theorem redSubEquiv_empEq {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    RedSubEquiv Γ .empty G emptyPres (.empEq Γ) (.emp Γ) (.emp Γ) :=
  ⟨.wfSubEq_empEq hG.wfCtx, fun hδ' ↦
    let ⟨h1, h2, hδ'w⟩ := hG.hom_wf hδ'
    ⟨.wfSub_comp (hG.obj_wf h1) (.wfSub_emp hG.wfCtx),
      .wfSub_comp (hG.obj_wf h2) (.wfSub_emp hG.wfCtx),
      .wfSubEq_compEq hδ'w (.wfSubEq_empEq hG.wfCtx)⟩⟩

/-- Context-extension equivalence `.extEq Δ A M₁ M₂ δ α` preserves reducibility. -/
theorem redSubEquiv_extEq {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ₁ θ₂ : RawSub} {M₁ M₂ : RawTm} {δ : RawSubEq} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM₁ : RedTm Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) M₁)
    (hM₂ : RedTm Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) M₂)
    (hα : RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂) α (.map Δ A δ M₁) M₂) :
    RedSubEquiv Γ (.ext Δ A) G (extPres D Δ A P)
      (.extEq Δ A M₁ M₂ δ α) (.ext Δ A θ₁ M₁) (.ext Δ A θ₂ M₂) := by
  have hΓ := hG.wfCtx; have hΔ := hD.wfCtx; have hA := hP.wfTy
  have hDext := presentedByCtx_ext hD hP
  have hext1 := Judge.wfSub_ext hθ₁.wf hA hM₁.wf
  have hext2 := Judge.wfSub_ext hθ₂.wf hA hM₂.wf
  have hextEq := Judge.wfSubEq_extEq hA hδ.wf hM₁.wf hM₂.wf hα.wf
  have hAθ₁ := Judge.wfTy_substTy hθ₁.wf hA
  have hAθ₂ := Judge.wfTy_substTy hθ₂.wf hA
  refine ⟨hextEq, fun {σ₁ σ₂ δ'} hδ' ↦ ?_⟩
  obtain ⟨hs1, hs2, hδ'w⟩ := hG.hom_wf hδ'
  have h1w := hG.obj_wf hs1; have h2w := hG.obj_wf hs2
  -- Split `δ' ◫ extEq δ α` as `(δ' ◫ refl (ext θ₁ M₁)) ≫ (refl σ₂ ◫ extEq δ α)`
  have hpart1 : (extPres D Δ A P).hom (.comp Γ σ₁ (.ext Δ A θ₁ M₁))
      (.comp Γ σ₂ (.ext Δ A θ₁ M₁)) (.compEq Γ δ' (.refl (.ext Δ A θ₁ M₁))) :=
    (redSub_ext hG hD hP hθ₁ hM₁).hom hδ'
  have hpart2 : (extPres D Δ A P).hom (.comp Γ σ₂ (.ext Δ A θ₁ M₁))
      (.comp Γ σ₂ (.ext Δ A θ₂ M₂))
      (.compEq Γ (.refl σ₂) (.extEq Δ A M₁ M₂ δ α)) := by
    have hM1_2 := hM₁.obj hs2
    rw [substTyFam_fiber_of_redSub hD hP hθ₁ hs2] at hM1_2
    have hα_2 := hα.hom hs2
    rw [substTyFam_fiber_of_redSub hD hP hθ₂ hs2] at hα_2
    have hM1_2w : WfTm .empty (.substTm Γ (.substTy Δ A θ₁) M₁ σ₂)
        (.substTy Δ A (.comp Γ σ₂ θ₁)) :=
      .wfTm_conv (.wfTm_substTm h2w hAθ₁ hM₁.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h2w hθ₁.wf hA)
    have hM2_2w : WfTm .empty (.substTm Γ (.substTy Δ A θ₂) M₂ σ₂)
        (.substTy Δ A (.comp Γ σ₂ θ₂)) :=
      .wfTm_conv (.wfTm_substTm h2w hAθ₂ hM₂.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h2w hθ₂.wf hA)
    have hty2 := Judge.eqTy_substTy_comp h2w hθ₂.wf hA
    have hmap_sub := Judge.eqTm_map_subst h2w hA hδ.wf hM₁.wf
    have hα_2' : (P.fiber (.comp Γ σ₂ θ₂)).hom
        (.map Δ A (.compEq Γ (.refl σ₂) δ) (.substTm Γ (.substTy Δ A θ₁) M₁ σ₂))
        (.substTm Γ (.substTy Δ A θ₂) M₂ σ₂)
        (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ₂) :=
      (hP.fiber_pres (hθ₂.obj hs2)).hom_resp
        (.wfTm_map hA (.wfSubEq_compEq (.wfSubEq_refl h2w) hδ.wf) hM1_2w) hM2_2w
        (.wfTmEq_conv (.wfTmEq_substTmEq h2w hAθ₂ hα.wf) (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_conv hmap_sub (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
          (.eqTm_refl (.wfTm_substTm h2w hAθ₂ hM₂.wf)))
        hmap_sub (.eqTm_refl hM2_2w)
        (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_substTmEq h2w hAθ₂ hα.wf))
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_substTm h2w hAθ₂ (.wfTm_map hA hδ.wf hM₁.wf)))
          (.eqTm_refl (.wfTm_substTm h2w hAθ₂ hM₂.wf)))
        hα_2
    have hext_h := extPres_extEq_hom hD hP (hδ.hom (hG.hom_refl hs2)) hM1_2 hα_2'
    have he1 := Judge.eqSub_ext_comp h2w hθ₁.wf hA hM₁.wf
    have he2 := Judge.eqSub_ext_comp h2w hθ₂.wf hA hM₂.wf
    have heq := Judge.eqSubEq_extEq_comp_left h2w hA hδ.wf hM₁.wf hM₂.wf hα.wf
    exact hDext.hom_resp (.wfSub_comp h2w hext1) (.wfSub_comp h2w hext2)
      (.wfSubEq_compEq (.wfSubEq_refl h2w) hextEq)
      (.eqSub_symm he1) (.eqSub_symm he2)
      (.eqSubEq_conv (.eqSubEq_symm heq) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hDext.wfCtx)
        he1 he2)
      hext_h
  have htr := hDext.hom_trans hpart1 hpart2
  have heq : EqSubEq .empty
      (.trans (.comp Γ σ₂ (.ext Δ A θ₁ M₁))
        (.compEq Γ δ' (.refl (.ext Δ A θ₁ M₁)))
        (.compEq Γ (.refl σ₂) (.extEq Δ A M₁ M₂ δ α)))
      (.compEq Γ δ' (.extEq Δ A M₁ M₂ δ α))
      (.comp Γ σ₁ (.ext Δ A θ₁ M₁)) (.comp Γ σ₂ (.ext Δ A θ₂ M₂)) (.ext Δ A) :=
    .eqSubEq_trans
      (.eqSubEq_symm (.eqSubEq_compEq_interchange hδ'w (.wfSubEq_refl h2w)
        (.wfSubEq_refl hext1) hextEq))
      (.eqSubEq_compEq_cong (.eqCtx_refl hΓ) (.eqSubEq_trans_id hδ'w) (.eqSubEq_id_trans hextEq))
  exact hDext.hom_resp (.wfSub_comp h1w hext1) (.wfSub_comp h2w hext2)
    (.wfSubEq_compEq hδ'w hextEq)
    (.eqSub_refl (.wfSub_comp h1w hext1)) (.eqSub_refl (.wfSub_comp h2w hext2)) heq htr

/-- Single-term substitution equivalence `subEqSingle Γ A a₁ a₂ β` is reducible. -/
theorem redSubEquiv_subEqSingle {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {a₁ a₂ : RawTm} {β : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (ha₁ : RedTm Γ A G P a₁) (ha₂ : RedTm Γ A G P a₂) (hβ : RedTmEquiv Γ A G P β a₁ a₂) :
    RedSubEquiv Γ (.ext Γ A) G (extPres G Γ A P)
      (subEqSingle Γ A a₁ a₂ β) (subSingle Γ A a₁) (subSingle Γ A a₂) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy
  have hid := Judge.wfSub_id hΓ
  have hAid := Judge.wfTy_substTy hid hA
  have hty := Judge.eqTy_substTy_id hA
  have ha₁' : RedTm Γ (.substTy Γ A (.id Γ)) G (substTyFam G Γ Γ P (.id Γ)) a₁ := by
    rw [substTyFam_id hG hP]
    exact redTm_of_eq hG hP hΓ hAid (.eqCtx_refl hΓ) (.eqTy_symm hty)
      ha₁ (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm hty)) (.eqTm_refl ha₁.wf)
  have ha₂' : RedTm Γ (.substTy Γ A (.id Γ)) G (substTyFam G Γ Γ P (.id Γ)) a₂ := by
    rw [substTyFam_id hG hP]
    exact redTm_of_eq hG hP hΓ hAid (.eqCtx_refl hΓ) (.eqTy_symm hty)
      ha₂ (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm hty)) (.eqTm_refl ha₂.wf)
  have hmap_a1 : EqTm Γ a₁ (.map Γ A (.refl (.id Γ)) a₁) A :=
    .eqTm_conv (.eqTm_symm (.eqTm_map_refl hid hA (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ)
      (.eqTy_symm hty)))) (.eqCtx_refl hΓ) hty
  have hβ' : RedTmEquiv Γ (.substTy Γ A (.id Γ)) G (substTyFam G Γ Γ P (.id Γ)) β
      (.map Γ A (.refl (.id Γ)) a₁) a₂ := by
    rw [substTyFam_id hG hP]
    exact redTmEquiv_of_eq hG hP hΓ hAid (.eqCtx_refl hΓ) (.eqTy_symm hty)
      (.wfTm_map hA (.wfSubEq_refl hid) (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm hty)))
      (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm hty))
      hmap_a1 (.eqTm_refl ha₂.wf) hβ
      (.wfTmEq_conv hβ.wf (.eqCtx_refl hΓ) (.eqTy_symm hty) hmap_a1 (.eqTm_refl ha₂.wf))
      (.eqTmEq_refl hβ.wf)
  exact redSubEquiv_extEq hG hG hP (redSub_id hG) (redSub_id hG)
    (redSubEquiv_refl (redSub_id hG)) ha₁' ha₂' hβ'

/-! ### Reusable Syntactic Bridge Lemmas for Term Reducibility -/

/-- Substituting `σ` into `a : A[id]` agrees with substituting `σ` into `a : A`. -/
theorem eqTm_substTm_substTy_id {Γ A a σ} (hΓ : WfCtx Γ) (hA : WfTy Γ A)
    (ha : WfTm Γ a A) (hσ : WfSub .empty σ Γ) :
    EqTm .empty (.substTm Γ (.substTy Γ A (.id Γ)) a σ) (.substTm Γ A a σ) (.substTy Γ A σ) :=
  .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_substTy_id hA) (.eqSub_refl hσ)
      (.eqTm_refl (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
    (.eqCtx_refl .wfCtx_empty)
    (.eqTy_trans (.eqTy_substTy_comp hσ (.wfSub_id hΓ) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_comp_id hσ) (.eqTy_refl hA)))

/-- `σ ≫ subSingle Γ A a ≡ ext Γ A σ a[σ]`. -/
theorem eqSub_comp_subSingle {Γ A a σ} (hΓ : WfCtx Γ) (hA : WfTy Γ A)
    (ha : WfTm Γ a A) (hσ : WfSub .empty σ Γ) :
    EqSub .empty (.comp Γ σ (subSingle Γ A a)) (.ext Γ A σ (.substTm Γ A a σ)) (.ext Γ A) :=
  .eqSub_trans (.eqSub_ext_comp hσ (.wfSub_id hΓ) hA
      (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))
    (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_comp_id hσ)
      (.eqTm_conv (eqTm_substTm_substTy_id hΓ hA ha hσ) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσ)) (.eqTy_refl hA))))

/-- Transporting along `subEqSingle β` in `B[liftSub σ]` equals transporting along
`extEq a₁ a₂ (refl σ) β` in `B`. -/
theorem eqTm_map_subSingle_liftSub {Γ A B σ a₁ a₂ β M}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B) (hσ : WfSub .empty σ Γ)
    (ha₁ : WfTm .empty a₁ (.substTy Γ A σ)) (ha₂ : WfTm .empty a₂ (.substTy Γ A σ))
    (hβ : WfTmEq .empty β a₁ a₂ (.substTy Γ A σ))
    (hM : WfTm .empty M (.substTy (.ext .empty (.substTy Γ A σ))
      (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
      (subSingle .empty (.substTy Γ A σ) a₁))) :
    EqTm .empty
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β) M)
      (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β) M)
      (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) := by
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hA' := Judge.wfTy_substTy hσ hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσ
  have hs1 := wfSub_subSingle .wfCtx_empty hA' ha₁
  have hsβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha₁ ha₂ hβ
  have hce1 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ ha₁
  have hce2 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ ha₂
  have hceβ := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσ ha₁ ha₂ hβ
  have hstep1 := Judge.eqTm_map_substTy hlift hB hsβ
    (.wfTm_conv hM (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hs1 hlift hB))
  have hM_ext : WfTm .empty M (.substTy (.ext Γ A) B (.ext Γ A σ a₁)) :=
    .wfTm_conv hM (.eqCtx_refl .wfCtx_empty) (eqTy_pi_fiber_subst hΓ hA hB hσ ha₁)
  exact .eqTm_trans
    (.eqTm_conv hstep1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)))
    (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ (.eqTm_refl hM_ext))

/-- `resp Γ A[id] a δ ≡ resp Γ A a δ` at endpoints `map δ a[σ₁]`, `a[σ₂]`. -/
theorem eqTmEq_resp_substTy_id {Γ A a σ₁ σ₂ δ}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha : WfTm Γ a A)
    (h1w : WfSub .empty σ₁ Γ) (h2w : WfSub .empty σ₂ Γ) (hδw : WfSubEq .empty δ σ₁ σ₂ Γ) :
    EqTmEq .empty (.resp Γ (.substTy Γ A (.id Γ)) a δ) (.resp Γ A a δ)
      (.map Γ A δ (.substTm Γ A a σ₁)) (.substTm Γ A a σ₂) (.substTy Γ A σ₂) := by
  have hAid := Judge.wfTy_substTy (.wfSub_id hΓ) hA
  have ha' : WfTm Γ a (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have hty1 : EqTy .empty (.substTy Γ (.substTy Γ A (.id Γ)) σ₁) (.substTy Γ A σ₁) :=
    .eqTy_trans (.eqTy_substTy_comp h1w (.wfSub_id hΓ) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_comp_id h1w) (.eqTy_refl hA))
  have hty2 : EqTy .empty (.substTy Γ (.substTy Γ A (.id Γ)) σ₂) (.substTy Γ A σ₂) :=
    .eqTy_trans (.eqTy_substTy_comp h2w (.wfSub_id hΓ) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_comp_id h2w) (.eqTy_refl hA))
  have hrc := Judge.eqTmEq_resp_cong (.eqCtx_refl hΓ) (.eqTy_substTy_id hA) (.eqTm_refl ha')
    (.eqSubEq_refl hδw)
  have hm1 : EqTm .empty
      (.map Γ (.substTy Γ A (.id Γ)) δ (.substTm Γ (.substTy Γ A (.id Γ)) a σ₁))
      (.map Γ A δ (.substTm Γ A a σ₁)) (.substTy Γ A σ₂) :=
    .eqTm_trans
      (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_substTy_id hA) (.eqSubEq_refl hδw)
          (.eqTm_refl (.wfTm_substTm h1w hAid ha'))) (.eqCtx_refl .wfCtx_empty) hty2)
      (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw)
        (eqTm_substTm_substTy_id hΓ hA ha h1w))
  exact .eqTmEq_conv hrc (.eqCtx_refl .wfCtx_empty) hty2
    (.eqTm_conv hm1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
    (.eqTm_conv (eqTm_substTm_substTy_id hΓ hA ha h2w) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))

/-- Bridge `extEq m₁ m₂ δ α ≡ compEq Γ δ (refl (subSingle Γ A a))` when `mᵢ ≡ a[σᵢ]` and
`α ≡ resp a δ`. -/
theorem eqSubEq_extEq_comp_subSingle {Γ A a σ₁ σ₂ δ m₁ m₂ α}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha : WfTm Γ a A)
    (h1w : WfSub .empty σ₁ Γ) (h2w : WfSub .empty σ₂ Γ) (hδw : WfSubEq .empty δ σ₁ σ₂ Γ)
    (he1 : EqTm .empty m₁ (.substTm Γ A a σ₁) (.substTy Γ A σ₁))
    (he2 : EqTm .empty m₂ (.substTm Γ A a σ₂) (.substTy Γ A σ₂))
    (hα : EqTmEq .empty α (.resp Γ A a δ)
      (.map Γ A δ m₁) m₂ (.substTy Γ A σ₂)) :
    EqSubEq .empty (.extEq Γ A m₁ m₂ δ α) (.compEq Γ δ (.refl (subSingle Γ A a)))
      (.ext Γ A σ₁ m₁) (.ext Γ A σ₂ m₂) (.ext Γ A) := by
  have hΓA := Judge.wfCtx_ext hΓ hA
  have ha' : WfTm Γ a (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have h2_ext := Judge.eqSubEq_ext_compEq hδw (.wfSub_id hΓ) hA ha'
  have hs1 : EqTm .empty m₁ (.substTm Γ (.substTy Γ A (.id Γ)) a σ₁) (.substTy Γ A σ₁) :=
    .eqTm_trans he1 (.eqTm_symm (eqTm_substTm_substTy_id hΓ hA ha h1w))
  have hs2 : EqTm .empty m₂ (.substTm Γ (.substTy Γ A (.id Γ)) a σ₂) (.substTy Γ A σ₂) :=
    .eqTm_trans he2 (.eqTm_symm (eqTm_substTm_substTy_id hΓ hA ha h2w))
  have hr_id := eqTmEq_resp_substTy_id hΓ hA ha h1w h2w hδw
  have hα' : EqTmEq .empty α (.resp Γ (.substTy Γ A (.id Γ)) a δ)
      (.map Γ A δ m₁) m₂ (.substTy Γ A σ₂) :=
    .eqTmEq_trans hα (.eqTmEq_conv (.eqTmEq_symm hr_id) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_refl (.wfTy_substTy h2w hA))
      (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw) (.eqTm_symm he1))
      (.eqTm_symm he2))
  have hcong := Judge.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
    hs1 hs2 (.eqSubEq_symm (.eqSubEq_compEq_id_right hδw)) hα'
  have he1_sub : EqSub .empty (.comp Γ σ₁ (subSingle Γ A a)) (.ext Γ A σ₁ m₁) (.ext Γ A) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hA ha h1w)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h1w) (.eqTm_symm he1))
  have he2_sub : EqSub .empty (.comp Γ σ₂ (subSingle Γ A a)) (.ext Γ A σ₂ m₂) (.ext Γ A) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hA ha h2w)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w) (.eqTm_symm he2))
  exact .eqSubEq_trans hcong
    (.eqSubEq_conv (.eqSubEq_symm h2_ext) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
      he1_sub he2_sub)

end

end Papers.arxiv_2308_09621
