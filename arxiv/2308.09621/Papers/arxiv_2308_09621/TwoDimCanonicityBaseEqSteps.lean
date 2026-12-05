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

public import Papers.arxiv_2308_09621.TwoDimCanonicityBaseTmSteps
public import Papers.arxiv_2308_09621.TwoDimCanonicitySigmaTmSteps

/-!
# Reducibility Steps for Structural, Pair, and Identity Term Equivalences

Proves reducibility preservation for structural term equivalences (`refl`, `symm`, `trans`,
`substTmEq`, `resp`, `mapEq`, `qEq`), dependent-pair equivalences (`pairEq`, `fstEq`, `sndEq`),
and identity elimination (`homElim`) in the Fundamental Theorem of 2DTT (`arXiv:2308.09621`,
Theorem 27, Clause 8).

## Main results

* `Papers.arxiv_2308_09621.redTmEquiv_refl`, `redTmEquiv_symm`, `redTmEquiv_trans`,
  `redTmEquiv_substTmEq`, `redTmEquiv_resp`, `redTmEquiv_mapEq`, `redTmEquiv_qEq`.
* `Papers.arxiv_2308_09621.redTmEquiv_pairEq`, `redTmEquiv_fstEq`, `redTmEquiv_sndEq`,
  `redTmEquiv_homElim`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Structural Term-Equivalence Reducibility -/

/-- Reflexivity `.refl M` preserves reducibility. -/
theorem redTmEquiv_refl {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres} {M : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P) (hM : RedTm Γ A G P M) :
    RedTmEquiv Γ A G P (.refl M) M M := by
  refine ⟨.wfTmEq_refl hM.wf, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hMσ := Judge.wfTm_substTm hσw hP.wfTy hM.wf
  exact (hP.fiber_pres hσ).hom_resp hMσ hMσ (.wfTmEq_substTmEq hσw hP.wfTy (.wfTmEq_refl hM.wf))
    (.eqTm_refl hMσ) (.eqTm_refl hMσ) (.eqTmEq_symm (.eqTmEq_substTmEq_refl hσw hP.wfTy hM.wf))
    ((hP.fiber_pres hσ).hom_refl (hM.obj hσ))

/-- Symmetry `.symm α` preserves reducibility. -/
theorem redTmEquiv_symm {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {M₁ M₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hM₁ : WfTm Γ M₁ A) (hM₂ : WfTm Γ M₂ A) (hα : RedTmEquiv Γ A G P α M₁ M₂) :
    RedTmEquiv Γ A G P (.symm α) M₂ M₁ := by
  refine ⟨.wfTmEq_symm hα.wf, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have h1 := Judge.wfTm_substTm hσw hP.wfTy hM₁
  have h2 := Judge.wfTm_substTm hσw hP.wfTy hM₂
  exact (hP.fiber_pres hσ).hom_resp h2 h1 (.wfTmEq_substTmEq hσw hP.wfTy (.wfTmEq_symm hα.wf))
    (.eqTm_refl h2) (.eqTm_refl h1) (.eqTmEq_symm (.eqTmEq_substTmEq_symm hσw hP.wfTy hα.wf))
    ((hP.fiber_pres hσ).hom_symm (hα.hom hσ))

/-- Transitivity `.trans M₂ α₁ α₂` preserves reducibility. -/
theorem redTmEquiv_trans {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {M₁ M₂ M₃ : RawTm} {α₁ α₂ : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hM₁ : WfTm Γ M₁ A) (hM₃ : WfTm Γ M₃ A)
    (h1 : RedTmEquiv Γ A G P α₁ M₁ M₂) (h2 : RedTmEquiv Γ A G P α₂ M₂ M₃) :
    RedTmEquiv Γ A G P (.trans M₂ α₁ α₂) M₁ M₃ := by
  refine ⟨.wfTmEq_trans h1.wf h2.wf, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hm1 := Judge.wfTm_substTm hσw hP.wfTy hM₁
  have hm3 := Judge.wfTm_substTm hσw hP.wfTy hM₃
  exact (hP.fiber_pres hσ).hom_resp hm1 hm3
    (.wfTmEq_substTmEq hσw hP.wfTy (.wfTmEq_trans h1.wf h2.wf))
    (.eqTm_refl hm1) (.eqTm_refl hm3)
    (.eqTmEq_symm (.eqTmEq_substTmEq_trans hσw hP.wfTy h1.wf h2.wf))
    ((hP.fiber_pres hσ).hom_trans (h1.hom hσ) (h2.hom hσ))

/-- Substitution `.substTmEq Δ A M₁ M₂ α θ` preserves reducibility. -/
theorem redTmEquiv_substTmEq {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ : RawSub} {M₁ M₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ : RedSub Γ Δ G D θ) (hM₁ : WfTm Δ M₁ A) (hM₂ : WfTm Δ M₂ A)
    (hα : RedTmEquiv Δ A D P α M₁ M₂) :
    RedTmEquiv Γ (.substTy Δ A θ) G (substTyFam G Γ Δ P θ)
      (.substTmEq Δ A M₁ M₂ α θ) (.substTm Δ A M₁ θ) (.substTm Δ A M₂ θ) := by
  have hA := hP.wfTy; have hAθ := Judge.wfTy_substTy hθ.wf hA
  have hαθ := Judge.wfTmEq_substTmEq hθ.wf hA hα.wf
  refine ⟨hαθ, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  rw [substTyFam_fiber_of_redSub hD hP hθ hσ]
  have hty := Judge.eqTy_substTy_comp hσw hθ.wf hA
  have h1 := Judge.wfTm_substTm hσw hAθ (.wfTm_substTm hθ.wf hA hM₁)
  have h2 := Judge.wfTm_substTm hσw hAθ (.wfTm_substTm hθ.wf hA hM₂)
  exact (hP.fiber_pres (hθ.obj hσ)).hom_resp
    (.wfTm_conv h1 (.eqCtx_refl .wfCtx_empty) hty)
    (.wfTm_conv h2 (.eqCtx_refl .wfCtx_empty) hty)
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hAθ hαθ) (.eqCtx_refl .wfCtx_empty) hty
      (.eqTm_refl h1) (.eqTm_refl h2))
    (.eqTm_symm (.eqTm_substTm_comp hσw hθ.wf hA hM₁))
    (.eqTm_symm (.eqTm_substTm_comp hσw hθ.wf hA hM₂))
    (.eqTmEq_symm (.eqTmEq_substTmEq_comp hσw hθ.wf hA hα.wf))
    (hα.hom (hθ.obj hσ))

/-- Action on morphisms `.resp Δ A M δ` preserves reducibility. -/
theorem redTmEquiv_resp {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {M : RawTm}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂) (hM : RedTm Δ A D P M) :
    RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂)
      (.resp Δ A M δ) (.map Δ A δ (.substTm Δ A M θ₁)) (.substTm Δ A M θ₂) := by
  have hA := hP.wfTy
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA
  have hr := Judge.wfTmEq_resp hA hM.wf hδ.wf
  refine ⟨hr, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  rw [substTyFam_fiber_of_redSub hD hP hθ₂ hσ]
  have hty2 := Judge.eqTy_substTy_comp hσw hθ₂.wf hA
  have h1 := Judge.wfTm_substTm hσw hA2 (.wfTm_map hA hδ.wf (.wfTm_substTm hθ₁.wf hA hM.wf))
  have h2 := Judge.wfTm_substTm hσw hA2 (.wfTm_substTm hθ₂.wf hA hM.wf)
  have hm1 : EqTm .empty (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Δ A M (.comp Γ σ θ₁)))
      (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ (.substTm Δ A M θ₁)) σ)
      (.substTy Δ A (.comp Γ σ θ₂)) :=
    .eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hA)
        (.eqSubEq_refl (.wfSubEq_compEq (.wfSubEq_refl hσw) hδ.wf))
        (.eqTm_symm (.eqTm_substTm_comp hσw hθ₁.wf hA hM.wf)))
      (.eqTm_symm (.eqTm_map_subst hσw hA hδ.wf (.wfTm_substTm hθ₁.wf hA hM.wf)))
  exact (hP.fiber_pres (hθ₂.obj hσ)).hom_resp
    (.wfTm_conv h1 (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv h2 (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hA2 hr) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl h1) (.eqTm_refl h2))
    hm1 (.eqTm_symm (.eqTm_substTm_comp hσw hθ₂.wf hA hM.wf))
    (.eqTmEq_symm (.eqTmEq_resp_subst_left hσw hA hM.wf hδ.wf))
    (hM.resp (hδ.hom (hG.hom_refl hσ)))

/-- Transport on equivalences `.mapEq Δ A δ M₁ M₂ α` preserves reducibility. -/
theorem redTmEquiv_mapEq {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {M₁ M₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (hδ : RedSubEquiv Γ Δ G D δ θ₁ θ₂)
    (hM₁ : WfTm Γ M₁ (.substTy Δ A θ₁)) (hM₂ : WfTm Γ M₂ (.substTy Δ A θ₁))
    (hα : RedTmEquiv Γ (.substTy Δ A θ₁) G (substTyFam G Γ Δ P θ₁) α M₁ M₂) :
    RedTmEquiv Γ (.substTy Δ A θ₂) G (substTyFam G Γ Δ P θ₂)
      (.mapEq Δ A δ M₁ M₂ α) (.map Δ A δ M₁) (.map Δ A δ M₂) := by
  have hA := hP.wfTy
  have hA2 := Judge.wfTy_substTy hθ₂.wf hA
  have hme := Judge.wfTmEq_mapEq hA hδ.wf hα.wf
  refine ⟨hme, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  rw [substTyFam_fiber_of_redSub hD hP hθ₂ hσ]
  have hασ := hα.hom hσ
  rw [substTyFam_fiber_of_redSub hD hP hθ₁ hσ] at hασ
  have hty2 := Judge.eqTy_substTy_comp hσw hθ₂.wf hA
  have h1 := Judge.wfTm_substTm hσw hA2 (.wfTm_map hA hδ.wf hM₁)
  have h2 := Judge.wfTm_substTm hσw hA2 (.wfTm_map hA hδ.wf hM₂)
  exact (hP.fiber_pres (hθ₂.obj hσ)).hom_resp
    (.wfTm_conv h1 (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv h2 (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hA2 hme) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl h1) (.eqTm_refl h2))
    (.eqTm_symm (.eqTm_map_subst hσw hA hδ.wf hM₁))
    (.eqTm_symm (.eqTm_map_subst hσw hA hδ.wf hM₂))
    (.eqTmEq_symm (.eqTmEq_mapEq_subst hσw hA hδ.wf hα.wf))
    (hP.map_hom (hδ.hom (hG.hom_refl hσ)) hασ)

/-- Dependent second projection `.qEq Δ A δ` preserves reducibility. -/
theorem redTmEquiv_qEq {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ₁ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₁)
    (hθ₂ : RedSub Γ (.ext Δ A) G (extPres D Δ A P) θ₂)
    (hδ : RedSubEquiv Γ (.ext Δ A) G (extPres D Δ A P) δ θ₁ θ₂) :
    RedTmEquiv Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) G
      (substTyFam G Γ Δ P (.comp (.ext Δ A) θ₂ (.wk Δ A)))
      (.qEq Δ A δ)
      (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) := by
  have hΔ := hD.wfCtx; have hA := hP.wfTy
  have hwk := Judge.wfSub_wk hΔ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hq := Judge.wfTm_q hΔ hA
  have hθ2w := redSub_comp hG hD hθ₂ (redSub_wk hD hP)
  have hA2 := Judge.wfTy_substTy hθ2w.wf hA
  have hqeq := Judge.wfTmEq_qEq hA hδ.wf
  refine ⟨hqeq, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  rw [substTyFam_fiber_of_redSub hD hP hθ2w hσ]
  have hδ_h := hδ.hom (hG.hom_refl hσ)
  have hq_hom := hδ_h.2.2.2.2.2
  have h1w := hG.obj_wf hσ
  have hassoc1 := Judge.eqSub_comp_assoc h1w hθ₁.wf hwk
  have hassoc2 := Judge.eqSub_comp_assoc h1w hθ₂.wf hwk
  have hwk_assoc : EqSubEq .empty
      (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
      (.compEq Γ (.refl σ) (wkEqSub Δ A δ))
      (.comp (.ext Δ A) (.comp Γ σ θ₁) (.wk Δ A))
      (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A)) Δ :=
    .eqSubEq_compEq_assoc (.wfSubEq_refl hσw) hδ.wf (.wfSubEq_refl hwk)
  rw [hP.fiber_resp (hD.hom_wf hδ_h.2.2.2.1).2.1 (hθ2w.obj hσ) hassoc2] at hq_hom
  have hty2 := Judge.eqTy_substTy_comp hσw hθ2w.wf hA
  have hty_q1 : EqTy .empty (.substTy Γ (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) σ)
      (.substTy Δ A (.comp Γ σ (.comp (.ext Δ A) θ₁ (.wk Δ A)))) :=
    .eqTy_substTy_comp hσw (.wfSub_comp hθ₁.wf hwk) hA
  have hq1_eq : EqTm .empty
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁))
      (.substTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A)))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁) σ)
      (.substTy Δ A (.comp Γ σ (.comp (.ext Δ A) θ₁ (.wk Δ A)))) :=
    .eqTm_symm (.eqTm_trans
      (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx)
          (.eqTy_symm (.eqTy_substTy_comp hθ₁.wf hwk hA)) (.eqSub_refl hσw)
          (.eqTm_refl (.wfTm_conv (.wfTm_substTm hθ₁.wf hAwk hq) (.eqCtx_refl hG.wfCtx)
            (.eqTy_substTy_comp hθ₁.wf hwk hA))))
        (.eqCtx_refl .wfCtx_empty) hty_q1)
      (.eqTm_conv (.eqTm_substTm_comp hσw hθ₁.wf hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hσw hθ₁.wf) hwk hA)
          (.eqTy_substTy_cong (.eqCtx_refl hΔ) hassoc1 (.eqTy_refl hA)))))
  have hq2_eq : EqTm .empty
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂))
      (.substTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) σ)
      (.substTy Δ A (.comp Γ σ (.comp (.ext Δ A) θ₂ (.wk Δ A)))) :=
    .eqTm_symm (.eqTm_trans
      (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx)
          (.eqTy_symm (.eqTy_substTy_comp hθ₂.wf hwk hA)) (.eqSub_refl hσw)
          (.eqTm_refl (.wfTm_conv (.wfTm_substTm hθ₂.wf hAwk hq) (.eqCtx_refl hG.wfCtx)
            (.eqTy_substTy_comp hθ₂.wf hwk hA))))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.eqTm_conv (.eqTm_substTm_comp hσw hθ₂.wf hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hσw hθ₂.wf) hwk hA)
          (.eqTy_substTy_cong (.eqCtx_refl hΔ) hassoc2 (.eqTy_refl hA)))))
  have hm1_eq : EqTm .empty
      (.map Δ A (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁)))
      (.substTm Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
        (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)) σ)
      (.substTy Δ A (.comp Γ σ (.comp (.ext Δ A) θ₂ (.wk Δ A)))) :=
    .eqTm_trans
      (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hwk_assoc
          (.eqTm_conv hq1_eq (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΔ) (.eqSub_symm hassoc1) (.eqTy_refl hA))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_cong (.eqCtx_refl hΔ) hassoc2 (.eqTy_refl hA)))
      (.eqTm_symm (.eqTm_map_subst hσw hA (wfSubEq_wkEqSub hΔ hA hδ.wf)
        (.wfTm_conv (.wfTm_substTm hθ₁.wf hAwk hq) (.eqCtx_refl hG.wfCtx)
          (.eqTy_substTy_comp hθ₁.wf hwk hA))))
  have h1_wf := Judge.wfTm_substTm hσw hA2
    (.wfTm_map hA (wfSubEq_wkEqSub hΔ hA hδ.wf)
      (.wfTm_conv (.wfTm_substTm hθ₁.wf hAwk hq) (.eqCtx_refl hG.wfCtx)
        (.eqTy_substTy_comp hθ₁.wf hwk hA)))
  have h2_wf := Judge.wfTm_substTm hσw hA2
    (.wfTm_conv (.wfTm_substTm hθ₂.wf hAwk hq) (.eqCtx_refl hG.wfCtx)
      (.eqTy_substTy_comp hθ₂.wf hwk hA))
  have hqs := Judge.eqTmEq_qEq_subst hσw hA hδ.wf
  exact (hP.fiber_pres (hθ2w.obj hσ)).hom_resp
    (.wfTm_conv h1_wf (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv h2_wf (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hA2 hqeq) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl h1_wf) (.eqTm_refl h2_wf))
    hm1_eq hq2_eq
    (.eqTmEq_symm (.eqTmEq_conv hqs (.eqCtx_refl .wfCtx_empty)
      (.eqTy_substTy_cong (.eqCtx_refl hΔ) hassoc2 (.eqTy_refl hA))
      (.eqTm_refl (.wfTm_map hA (wfSubEq_wkEqSub hΔ hA (.wfSubEq_compEq (.wfSubEq_refl hσw) hδ.wf))
        (.wfTm_conv (.wfTm_substTm (.wfSub_comp hσw hθ₁.wf) hAwk hq) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp (.wfSub_comp hσw hθ₁.wf) hwk hA))))
      (.eqTm_refl (.wfTm_conv (.wfTm_substTm (.wfSub_comp hσw hθ₂.wf) hAwk hq)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp (.wfSub_comp hσw hθ₂.wf) hwk hA)))))
    hq_hom

/-! ### Dependent Pair (`Σ`) and Identity Term-Equivalence Reducibility -/

/-- Pair equivalence `.pairEq A B a₁ a₂ b₁ b₂ α β` preserves reducibility. -/
theorem redTmEquiv_pairEq {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {a₁ a₂ b₁ b₂ : RawTm} {α β : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (ha₁ : RedTm Γ A G P a₁) (ha₂ : RedTm Γ A G P a₂) (hα : RedTmEquiv Γ A G P α a₁ a₂)
    (hb₁ : RedTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a₁)) b₁)
    (hb₂ : RedTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a₂)) b₂)
    (hβ : RedTmEquiv Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a₂)) β
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂) :
    RedTmEquiv Γ (.sigma A B) G (sigmaFam G Γ A B P Q)
      (.pairEq A B a₁ a₂ b₁ b₂ α β) (.pair A B a₁ b₁) (.pair A B a₂ b₂) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hGext := presentedByCtx_ext hG hP
  have hsig := Judge.wfTy_sigma hA hB
  have hsub1 := redSub_subSingle hG hP ha₁
  have hsub2 := redSub_subSingle hG hP ha₂
  have hBa1 := Judge.wfTy_substTy hsub1.wf hB
  have hBa2 := Judge.wfTy_substTy hsub2.wf hB
  have hp1 := redTm_pair hG hP hQ ha₁ hb₁
  have hp2 := redTm_pair hG hP hQ ha₂ hb₂
  have hpeq := Judge.wfTmEq_pairEq hA hB hα.wf hb₁.wf hb₂.wf hβ.wf
  refine ⟨hpeq, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσw hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσw
  have hB' := Judge.wfTy_substTy hlift hB
  have ha1σ := Judge.wfTm_substTm hσw hA ha₁.wf
  have ha2σ := Judge.wfTm_substTm hσw hA ha₂.wf
  have hασ := Judge.wfTmEq_substTmEq hσw hA hα.wf
  have hty1 := eqTy_pi_fiber_subst hΓ hA hB hσw ha1σ
  have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw ha2σ
  have hce1 := eqSub_comp_subSingle hΓ hA ha₁.wf hσw
  have hce2 := eqSub_comp_subSingle hΓ hA ha₂.wf hσw
  have hb1σ : WfTm .empty (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)
      (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subSingle .empty (.substTy Γ A σ) (.substTm Γ A a₁ σ))) :=
    .wfTm_conv (.wfTm_substTm hσw hBa1 hb₁.wf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_substTy_comp hσw hsub1.wf hB)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB)) (.eqTy_symm hty1)))
  have hb2σ : WfTm .empty (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
      (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subSingle .empty (.substTy Γ A σ) (.substTm Γ A a₂ σ))) :=
    .wfTm_conv (.wfTm_substTm hσw hBa2 hb₂.wf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_substTy_comp hσw hsub2.wf hB)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)) (.eqTy_symm hty2)))
  have hmap_sub_b1 : EqTm .empty
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) σ)
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
          (.substTmEq Γ A a₁ a₂ α σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
      (.substTy (.ext Γ A) B (.ext Γ A σ (.substTm Γ A a₂ σ))) := by
    have hms := Judge.eqTm_map_subst hσw hB (wfSubEq_subEqSingle hΓ hA ha₁.wf ha₂.wf hα.wf) hb₁.wf
    have hsub_s := Judge.eqSubEq_extEq_comp_left hσw hA (.wfSubEq_refl (.wfSub_id hΓ))
      (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      (.wfTmEq_conv hα.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
        (.eqTm_conv (.eqTm_symm (.eqTm_map_refl (.wfSub_id hΓ) hA
          (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
          (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))
        (.eqTm_refl ha₂.wf))
    have hty_id := Judge.eqTy_trans (.eqTy_substTy_comp hσw (.wfSub_id hΓ) hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_comp_id hσw) (.eqTy_refl hA))
    have hα_id : EqTmEq .empty
        (.substTmEq Γ (.substTy Γ A (.id Γ))
          (.map Γ A (.refl (.id Γ)) a₁) a₂ α σ)
        (.substTmEq Γ A a₁ a₂ α σ)
        (.map Γ A (.compEq Γ (.refl σ) (.refl (.id Γ)))
          (.substTm Γ (.substTy Γ A (.id Γ)) a₁ σ))
        (.substTm Γ (.substTy Γ A (.id Γ)) a₂ σ)
        (.substTy Γ A (.comp Γ σ (.id Γ))) := by
      have ha1_m : EqTm Γ (.map Γ A (.refl (.id Γ)) a₁) a₁ (.substTy Γ A (.id Γ)) :=
        .eqTm_map_refl (.wfSub_id hΓ) hA
          (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      have hsc := Judge.eqTmEq_substTmEq_cong (.eqCtx_refl hΓ) (.eqTy_substTy_id hA)
        ha1_m (.eqTm_refl (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))
        (.eqSub_refl hσw)
        (.eqTmEq_refl (.wfTmEq_conv hα.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
          (.eqTm_conv (.eqTm_symm ha1_m) (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))
          (.eqTm_refl ha₂.wf)))
      have hm1_e : EqTm .empty
          (.substTm Γ (.substTy Γ A (.id Γ)) (.map Γ A (.refl (.id Γ)) a₁) σ)
          (.map Γ A (.compEq Γ (.refl σ) (.refl (.id Γ)))
            (.substTm Γ (.substTy Γ A (.id Γ)) a₁ σ))
          (.substTy Γ A (.comp Γ σ (.id Γ))) :=
        .eqTm_map_subst hσw hA (.wfSubEq_refl (.wfSub_id hΓ))
          (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      exact .eqTmEq_conv hsc (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hσw (.wfSub_id hΓ) hA)
        (.eqTm_conv hm1_e (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_substTy_comp hσw (.wfSub_id hΓ) hA)))
        (.eqTm_refl (.wfTm_substTm hσw (.wfTy_substTy (.wfSub_id hΓ) hA)
          (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
    have hcomp_s : EqSubEq .empty
        (.compEq Γ (.refl σ) (subEqSingle Γ A a₁ a₂ α))
        (.extEq Γ A (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ) (.refl σ) (.substTmEq Γ A a₁ a₂ α σ))
        (.comp Γ σ (subSingle Γ A a₁)) (.comp Γ σ (subSingle Γ A a₂)) (.ext Γ A) :=
      .eqSubEq_trans hsub_s
        (.eqSubEq_conv (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
            (.eqTm_conv (eqTm_substTm_substTy_id hΓ hA ha₁.wf hσw) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσw))
                (.eqTy_refl hA)))
            (.eqTm_conv (eqTm_substTm_substTy_id hΓ hA ha₂.wf hσw) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσw))
                (.eqTy_refl hA)))
            (.eqSubEq_conv (.eqSubEq_compEq_id_right (.wfSubEq_refl hσw))
              (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσw))
              (.eqSub_symm (.eqSub_comp_id hσw)))
            hα_id)
          (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_symm (.eqSub_ext_comp hσw (.wfSub_id hΓ) hA
            (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
          (.eqSub_symm (.eqSub_ext_comp hσw (.wfSub_id hΓ) hA
            (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))))
    exact .eqTm_trans (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)))
      (.eqTm_trans
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_s
            (.eqTm_refl (.wfTm_conv (.wfTm_substTm hσw hBa1 hb₁.wf) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp hσw hsub1.wf hB))))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)))
        (.eqTm_symm (eqTm_map_subSingle_liftSub hΓ hA hB hσw ha1σ ha2σ hασ hb1σ)))
  have hβσ : WfTmEq .empty
      (.substTmEq Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ β σ)
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
          (.substTmEq Γ A a₁ a₂ α σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
      (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subSingle .empty (.substTy Γ A σ) (.substTm Γ A a₂ σ))) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hσw hBa2 hβ.wf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_substTy_comp hσw hsub2.wf hB)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)) (.eqTy_symm hty2)))
      (.eqTm_conv hmap_sub_b1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hce2) (.eqTy_refl hB))
          (.eqTy_symm (.eqTy_substTy_comp hσw hsub2.wf hB))))
      (.eqTm_refl (.wfTm_substTm hσw hBa2 hb₂.wf))
  have hpair1_w := Judge.wfTm_pair hA' hB' ha1σ hb1σ
  have hpair2_w := Judge.wfTm_pair hA' hB' ha2σ hb2σ
  have hpeq_w := Judge.wfTmEq_pairEq hA' hB' hασ hb1σ hb2σ hβσ
  have hfst1 := Judge.eqTm_sigma_beta1 hA' hB' ha1σ hb1σ
  have hfst2 := Judge.eqTm_sigma_beta1 hA' hB' ha2σ hb2σ
  have hsnd1 := Judge.eqTm_sigma_beta2 hA' hB' ha1σ hb1σ
  have hsnd2 := Judge.eqTm_sigma_beta2 hA' hB' ha2σ hb2σ
  have hfst_h : (P.fiber σ).hom
      (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)))
      (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)))
      (.fstEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))
        (.pairEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
          (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)
          (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
          (.substTmEq Γ A a₁ a₂ α σ)
          (.substTmEq Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
            (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ β σ))) :=
    (hP.fiber_pres hσ).hom_resp (.wfTm_fst hA' hB' hpair1_w) (.wfTm_fst hA' hB' hpair2_w)
      (.wfTmEq_fstEq hA' hB' hpeq_w) (.eqTm_symm hfst1) (.eqTm_symm hfst2)
      (.eqTmEq_symm (.eqTmEq_fstEq_pairEq hA' hB' hασ hb1σ hb2σ hβσ)) (hα.hom hσ)
  have hfib_p1 : (sigmaFiber Γ A B P Q σ).obj
      (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)) :=
    (presentedByTy_sigmaFiber hG hP hQ hσ).obj_resp
      (.wfTm_conv hpair1_w (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_sigma_subst hσw hA hB)))
      (.eqTm_pair_subst hσw hA hB ha₁.wf hb₁.wf) (hp1.obj hσ).2
  have hfib_p2 : (sigmaFiber Γ A B P Q σ).obj
      (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)) :=
    (presentedByTy_sigmaFiber hG hP hQ hσ).obj_resp
      (.wfTm_conv hpair2_w (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_sigma_subst hσw hA hB)))
      (.eqTm_pair_subst hσw hA hB ha₂.wf hb₂.wf) (hp2.obj hσ).2
  have hsnd_h : (Q.fiber (.ext Γ A σ (.fst (.substTy Γ A σ)
      (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
      (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))))).hom
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ)
          (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)))
          (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)))
          (.fstEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))
            (.pairEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
              (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)
              (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
              (.substTmEq Γ A a₁ a₂ α σ)
              (.substTmEq Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
                (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ β σ))))
        (.snd (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))))
      (.snd (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)))
      (.sndEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))
        (.pairEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
          (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)
          (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
          (.substTmEq Γ A a₁ a₂ α σ)
          (.substTmEq Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
            (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ β σ))) := by
    have hext_e : EqSub .empty
        (.ext Γ A σ (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))))
        (.comp Γ σ (subSingle Γ A a₂)) (.ext Γ A) :=
      .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw) hfst2)
        (.eqSub_symm hce2)
    rw [hQ.fiber_resp (extPres_ext_obj hG hP hσ hfib_p2.2.1) (hsub2.obj hσ) hext_e]
    have hβ_h := hβ.hom hσ
    rw [substTyFam_fiber_of_redSub hGext hQ hsub2 hσ] at hβ_h
    have hty_2c : EqTy .empty (.substTy (.ext Γ A) B (.ext Γ A σ (.substTm Γ A a₂ σ)))
        (.substTy (.ext Γ A) B (.comp Γ σ (subSingle Γ A a₂))) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hce2) (.eqTy_refl hB)
    have hty_p2 : EqTy .empty
        (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subSingle .empty (.substTy Γ A σ) (.fst (.substTy Γ A σ)
            (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)))))
        (.substTy (.ext Γ A) B (.comp Γ σ (subSingle Γ A a₂))) :=
      .eqTy_trans (eqTy_pi_fiber_subst hΓ hA hB hσw (.wfTm_fst hA' hB' hpair2_w))
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hext_e (.eqTy_refl hB))
    have hmap_e : EqTm .empty
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
          (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) σ)
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ)
            (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)))
            (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)))
            (.fstEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
              (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))
              (.pairEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
                (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)
                (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
                (.substTmEq Γ A a₁ a₂ α σ)
                (.substTmEq Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
                  (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ β σ))))
          (.snd (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))))
        (.substTy (.ext Γ A) B (.comp Γ σ (subSingle Γ A a₂))) :=
      .eqTm_trans (.eqTm_conv hmap_sub_b1 (.eqCtx_refl .wfCtx_empty) hty_2c)
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA')) (.eqTy_refl hB')
            (eqSubEq_subEqSingle_cong .wfCtx_empty hA' ha1σ ha2σ (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl hA') (.eqTm_symm hfst1) (.eqTm_symm hfst2)
              (.eqTmEq_symm (.eqTmEq_fstEq_pairEq hA' hB' hασ hb1σ hb2σ hβσ)))
            (.eqTm_symm hsnd1))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2 hty_2c))
    exact (hQ.fiber_pres (hsub2.obj hσ)).hom_resp
      (.wfTm_conv (.wfTm_map hB' (wfSubEq_subEqSingle .wfCtx_empty hA' (.wfTm_fst hA' hB' hpair1_w)
          (.wfTm_fst hA' hB' hpair2_w) (.wfTmEq_fstEq hA' hB' hpeq_w)) (.wfTm_snd hA' hB' hpair1_w))
        (.eqCtx_refl .wfCtx_empty) hty_p2)
      (.wfTm_conv (.wfTm_snd hA' hB' hpair2_w) (.eqCtx_refl .wfCtx_empty) hty_p2)
      (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' hpeq_w) (.eqCtx_refl .wfCtx_empty) hty_p2
        (.eqTm_refl (.wfTm_map hB' (wfSubEq_subEqSingle .wfCtx_empty hA'
          (.wfTm_fst hA' hB' hpair1_w) (.wfTm_fst hA' hB' hpair2_w) (.wfTmEq_fstEq hA' hB' hpeq_w))
          (.wfTm_snd hA' hB' hpair1_w)))
        (.eqTm_refl (.wfTm_snd hA' hB' hpair2_w)))
      hmap_e (.eqTm_symm (.eqTm_conv hsnd2 (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2 hty_2c)))
      (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_sndEq_pairEq hA' hB' hασ hb1σ hb2σ hβσ)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2 hty_2c)
        (.eqTm_conv (.eqTm_symm hmap_sub_b1) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
        (.eqTm_refl hb2σ)))
      hβ_h
  have hfib_hom : (sigmaFiber Γ A B P Q σ).hom
      (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a₁ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ))
      (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a₂ σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ))
      (.pairEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) b₁ σ)
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) b₂ σ)
        (.substTmEq Γ A a₁ a₂ α σ)
        (.substTmEq Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
          (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ β σ)) :=
    ⟨hfib_p1, hfib_p2, .wfTmEq_conv hpeq_w (.eqCtx_refl .wfCtx_empty)
      (.eqTy_symm (.eqTy_sigma_subst hσw hA hB)) (.eqTm_refl hpair1_w) (.eqTm_refl hpair2_w),
      hfst_h, hsnd_h⟩
  exact ⟨hσ, (presentedByTy_sigmaFiber hG hP hQ hσ).hom_resp
    (.wfTm_substTm hσw hsig hp1.wf) (.wfTm_substTm hσw hsig hp2.wf)
    (.wfTmEq_substTmEq hσw hsig hpeq)
    (.eqTm_symm (.eqTm_pair_subst hσw hA hB ha₁.wf hb₁.wf))
    (.eqTm_symm (.eqTm_pair_subst hσw hA hB ha₂.wf hb₂.wf))
    (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_pairEq_subst hσw hA hB hα.wf hb₁.wf hb₂.wf hβ.wf)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy hσw hsig))
      (.eqTm_pair_subst hσw hA hB ha₁.wf hb₁.wf) (.eqTm_pair_subst hσw hA hB ha₂.wf hb₂.wf)))
    hfib_hom⟩

/-- First projection equivalence `.fstEq A B p₁ p₂ α` preserves reducibility. -/
theorem redTmEquiv_fstEq {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {p₁ p₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hp₁ : WfTm Γ p₁ (.sigma A B)) (hp₂ : WfTm Γ p₂ (.sigma A B))
    (hα : RedTmEquiv Γ (.sigma A B) G (sigmaFam G Γ A B P Q) α p₁ p₂) :
    RedTmEquiv Γ A G P (.fstEq A B p₁ p₂ α) (.fst A B p₁) (.fst A B p₂) := by
  have hA := hP.wfTy; have hB := hQ.wfTy
  have hfe := Judge.wfTmEq_fstEq hA hB hα.wf
  refine ⟨hfe, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  exact (hP.fiber_pres hσ).hom_resp
    (.wfTm_substTm hσw hA (.wfTm_fst hA hB hp₁))
    (.wfTm_substTm hσw hA (.wfTm_fst hA hB hp₂))
    (.wfTmEq_substTmEq hσw hA hfe)
    (.eqTm_symm (.eqTm_fst_subst hσw hA hB hp₁))
    (.eqTm_symm (.eqTm_fst_subst hσw hA hB hp₂))
    (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_fstEq_subst hσw hA hB hα.wf)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy hσw hA))
      (.eqTm_fst_subst hσw hA hB hp₁) (.eqTm_fst_subst hσw hA hB hp₂)))
    (hα.hom hσ).2.2.2.2.1

/-- Second projection equivalence `.sndEq A B p₁ p₂ α` preserves reducibility. -/
theorem redTmEquiv_sndEq {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {p₁ p₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hp₁ : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p₁)
    (hp₂ : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p₂)
    (hα : RedTmEquiv Γ (.sigma A B) G (sigmaFam G Γ A B P Q) α p₁ p₂) :
    RedTmEquiv Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A (.fst A B p₂)))
      (.sndEq A B p₁ p₂ α)
      (.map (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α)) (.snd A B p₁))
      (.snd A B p₂) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hGext := presentedByCtx_ext hG hP
  have hsig := Judge.wfTy_sigma hA hB
  have hf1 := redTm_fst hG hP hQ hp₁
  have hf2 := redTm_fst hG hP hQ hp₂
  have hsub1 := redSub_subSingle hG hP hf1
  have hsub2 := redSub_subSingle hG hP hf2
  have hBf1 := Judge.wfTy_substTy hsub1.wf hB
  have hBf2 := Judge.wfTy_substTy hsub2.wf hB
  have hsnd1 := Judge.wfTm_snd hA hB hp₁.wf
  have hsnd2 := Judge.wfTm_snd hA hB hp₂.wf
  have hse := Judge.wfTmEq_sndEq hA hB hα.wf
  refine ⟨hse, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσw hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσw
  have hB' := Judge.wfTy_substTy hlift hB
  have hp1σ := Judge.wfTm_conv (.wfTm_substTm hσw hsig hp₁.wf) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst hσw hA hB)
  have hp2σ := Judge.wfTm_conv (.wfTm_substTm hσw hsig hp₂.wf) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst hσw hA hB)
  have hασ := Judge.wfTmEq_conv (.wfTmEq_substTmEq hσw hsig hα.wf) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst hσw hA hB)
    (.eqTm_refl (.wfTm_substTm hσw hsig hp₁.wf)) (.eqTm_refl (.wfTm_substTm hσw hsig hp₂.wf))
  have hcomp_ext2 : EqSub .empty (.comp Γ σ (subSingle Γ A (.fst A B p₂)))
      (.ext Γ A σ (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.sigma A B) p₂ σ))) (.ext Γ A) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hA hf2.wf hσw)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw)
        (.eqTm_fst_subst hσw hA hB hp₂.wf))
  rw [substTyFam_fiber_of_redSub hGext hQ hsub2 hσ]
  rw [hQ.fiber_resp (hsub2.obj hσ) (extPres_ext_obj hG hP hσ (hp₂.obj hσ).2.2.1) hcomp_ext2]
  have hty2 : EqTy .empty (.substTy Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) σ)
      (.substTy (.ext Γ A) B (.ext Γ A σ (.fst (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) (.substTm Γ (.sigma A B) p₂ σ)))) :=
    .eqTy_trans (.eqTy_substTy_comp hσw hsub2.wf hB)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA) hcomp_ext2 (.eqTy_refl hB))
  have hty_sub : EqTy .empty
      (.substTy (.ext Γ A) B (.ext Γ A σ (.substTm Γ A (.fst A B p₂) σ)))
      (.substTy (.ext Γ A) B (.ext Γ A σ (.fst (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) (.substTm Γ (.sigma A B) p₂ σ)))) :=
    .eqTy_substTy_cong (.eqCtx_refl hΓA)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw)
        (.eqTm_fst_subst hσw hA hB hp₂.wf)) (.eqTy_refl hB)
  have hmap_ext : EqTm .empty
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ)
          (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.sigma A B) p₁ σ))
          (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.sigma A B) p₂ σ))
          (.fstEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.sigma A B) p₁ σ) (.substTm Γ (.sigma A B) p₂ σ)
            (.substTmEq Γ (.sigma A B) p₁ p₂ α σ)))
        (.snd (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.sigma A B) p₁ σ)))
      (.map (.ext Γ A) B
        (.extEq Γ A (.substTm Γ A (.fst A B p₁) σ) (.substTm Γ A (.fst A B p₂) σ) (.refl σ)
          (.substTmEq Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₁))) (.snd A B p₁) σ))
      (.substTy (.ext Γ A) B (.ext Γ A σ (.fst (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) (.substTm Γ (.sigma A B) p₂ σ)))) := by
    have hstep1 := eqTm_map_subSingle_liftSub hΓ hA hB hσw (.wfTm_fst hA' hB' hp1σ)
      (.wfTm_fst hA' hB' hp2σ) (.wfTmEq_fstEq hA' hB' hασ) (.wfTm_snd hA' hB' hp1σ)
    have hfe_sub := Judge.eqTmEq_fstEq_subst hσw hA hB hα.wf
    have hext_eq : EqSubEq .empty
        (.extEq Γ A
          (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.sigma A B) p₁ σ))
          (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.sigma A B) p₂ σ))
          (.refl σ)
          (.fstEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.sigma A B) p₁ σ) (.substTm Γ (.sigma A B) p₂ σ)
            (.substTmEq Γ (.sigma A B) p₁ p₂ α σ)))
        (.extEq Γ A (.substTm Γ A (.fst A B p₁) σ) (.substTm Γ A (.fst A B p₂) σ) (.refl σ)
          (.substTmEq Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) σ))
        (.ext Γ A σ (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.sigma A B) p₁ σ)))
        (.ext Γ A σ (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.sigma A B) p₂ σ))) (.ext Γ A) :=
      .eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqTm_symm (.eqTm_fst_subst hσw hA hB hp₁.wf))
        (.eqTm_symm (.eqTm_fst_subst hσw hA hB hp₂.wf))
        (.eqSubEq_refl (.wfSubEq_refl hσw))
        (.eqTmEq_conv (.eqTmEq_symm hfe_sub) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA')
          (.eqTm_trans (.eqTm_fst_subst hσw hA hB hp₁.wf)
            (.eqTm_symm (.eqTm_map_refl hσw hA (.wfTm_fst hA' hB' hp1σ))))
          (.eqTm_fst_subst hσw hA hB hp₂.wf))
    have hsnd1_e : EqTm .empty
        (.snd (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.sigma A B) p₁ σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₁))) (.snd A B p₁) σ)
        (.substTy (.ext Γ A) B (.ext Γ A σ (.fst (.substTy Γ A σ)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) (.substTm Γ (.sigma A B) p₁ σ)))) :=
      .eqTm_conv (.eqTm_symm (.eqTm_snd_subst hσw hA hB hp₁.wf)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA)
          (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw)
            (.eqTm_fst_subst hσw hA hB hp₁.wf)) (.eqTy_refl hB))
    exact .eqTm_trans hstep1 (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hext_eq hsnd1_e)
  have hmap_sub : EqTm .empty
      (.map (.ext Γ A) B
        (.extEq Γ A (.substTm Γ A (.fst A B p₁) σ) (.substTm Γ A (.fst A B p₂) σ) (.refl σ)
          (.substTmEq Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₁))) (.snd A B p₁) σ))
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂)))
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁)) σ)
      (.substTy (.ext Γ A) B (.ext Γ A σ (.fst (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) (.substTm Γ (.sigma A B) p₂ σ)))) := by
    have hms := Judge.eqTm_map_subst hσw hB
      (wfSubEq_subEqSingle hΓ hA hf1.wf hf2.wf (.wfTmEq_fstEq hA hB hα.wf)) hsnd1
    have hsub_s := Judge.eqSubEq_extEq_comp_left hσw hA (.wfSubEq_refl (.wfSub_id hΓ))
      (.wfTm_conv hf1.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      (.wfTm_conv hf2.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      (.wfTmEq_conv (.wfTmEq_fstEq hA hB hα.wf) (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
        (.eqTm_conv (.eqTm_symm (.eqTm_map_refl (.wfSub_id hΓ) hA
          (.wfTm_conv hf1.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
          (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))
        (.eqTm_refl hf2.wf))
    have hα_id : EqTmEq .empty
        (.substTmEq Γ (.substTy Γ A (.id Γ))
          (.map Γ A (.refl (.id Γ)) (.fst A B p₁)) (.fst A B p₂) (.fstEq A B p₁ p₂ α) σ)
        (.substTmEq Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) σ)
        (.map Γ A (.compEq Γ (.refl σ) (.refl (.id Γ)))
          (.substTm Γ (.substTy Γ A (.id Γ)) (.fst A B p₁) σ))
        (.substTm Γ (.substTy Γ A (.id Γ)) (.fst A B p₂) σ)
        (.substTy Γ A (.comp Γ σ (.id Γ))) := by
      have hf1_m : EqTm Γ (.map Γ A (.refl (.id Γ)) (.fst A B p₁)) (.fst A B p₁)
          (.substTy Γ A (.id Γ)) :=
        .eqTm_map_refl (.wfSub_id hΓ) hA
          (.wfTm_conv hf1.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      have hsc := Judge.eqTmEq_substTmEq_cong (.eqCtx_refl hΓ) (.eqTy_substTy_id hA)
        hf1_m (.eqTm_refl (.wfTm_conv hf2.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))
        (.eqSub_refl hσw)
        (.eqTmEq_refl (.wfTmEq_conv (.wfTmEq_fstEq hA hB hα.wf) (.eqCtx_refl hΓ)
          (.eqTy_symm (.eqTy_substTy_id hA))
          (.eqTm_conv (.eqTm_symm hf1_m) (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))
          (.eqTm_refl hf2.wf)))
      have hm1_e : EqTm .empty
          (.substTm Γ (.substTy Γ A (.id Γ)) (.map Γ A (.refl (.id Γ)) (.fst A B p₁)) σ)
          (.map Γ A (.compEq Γ (.refl σ) (.refl (.id Γ)))
            (.substTm Γ (.substTy Γ A (.id Γ)) (.fst A B p₁) σ))
          (.substTy Γ A (.comp Γ σ (.id Γ))) :=
        .eqTm_map_subst hσw hA (.wfSubEq_refl (.wfSub_id hΓ))
          (.wfTm_conv hf1.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      exact .eqTmEq_conv hsc (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hσw (.wfSub_id hΓ) hA)
        (.eqTm_conv hm1_e (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_substTy_comp hσw (.wfSub_id hΓ) hA)))
        (.eqTm_refl (.wfTm_substTm hσw (.wfTy_substTy (.wfSub_id hΓ) hA)
          (.wfTm_conv hf2.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
    have hcomp_s : EqSubEq .empty
        (.compEq Γ (.refl σ) (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α)))
        (.extEq Γ A (.substTm Γ A (.fst A B p₁) σ) (.substTm Γ A (.fst A B p₂) σ) (.refl σ)
          (.substTmEq Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) σ))
        (.comp Γ σ (subSingle Γ A (.fst A B p₁)))
        (.comp Γ σ (subSingle Γ A (.fst A B p₂))) (.ext Γ A) :=
      .eqSubEq_trans hsub_s
        (.eqSubEq_conv (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
            (.eqTm_conv (eqTm_substTm_substTy_id hΓ hA hf1.wf hσw) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσw))
                (.eqTy_refl hA)))
            (.eqTm_conv (eqTm_substTm_substTy_id hΓ hA hf2.wf hσw) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσw))
                (.eqTy_refl hA)))
            (.eqSubEq_conv (.eqSubEq_compEq_id_right (.wfSubEq_refl hσw))
              (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_comp_id hσw))
              (.eqSub_symm (.eqSub_comp_id hσw)))
            hα_id)
          (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_symm (.eqSub_ext_comp hσw (.wfSub_id hΓ) hA
            (.wfTm_conv hf1.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
          (.eqSub_symm (.eqSub_ext_comp hσw (.wfSub_id hΓ) hA
            (.wfTm_conv hf2.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))))
    exact .eqTm_conv (.eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_conv (.eqSubEq_symm hcomp_s) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (eqSub_comp_subSingle hΓ hA hf1.wf hσw) (eqSub_comp_subSingle hΓ hA hf2.wf hσw))
        (.eqTm_refl (.wfTm_conv (.wfTm_substTm hσw hBf1 hsnd1) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (.eqTy_substTy_comp hσw hsub1.wf hB)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) (eqSub_comp_subSingle hΓ hA hf1.wf hσw)
              (.eqTy_refl hB))))))
      (.eqTm_conv (.eqTm_symm hms) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) (eqSub_comp_subSingle hΓ hA hf2.wf hσw)
          (.eqTy_refl hB))))
      (.eqCtx_refl .wfCtx_empty) hty_sub
  have hsnd2_e : EqTm .empty
      (.snd (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.sigma A B) p₂ σ))
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) (.snd A B p₂) σ)
      (.substTy (.ext Γ A) B (.ext Γ A σ (.fst (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) (.substTm Γ (.sigma A B) p₂ σ)))) :=
    .eqTm_conv (.eqTm_symm (.eqTm_snd_subst hσw hA hB hp₂.wf)) (.eqCtx_refl .wfCtx_empty) hty_sub
  have h1_wf := Judge.wfTm_substTm hσw hBf2 (.wfTm_map hB
    (wfSubEq_subEqSingle hΓ hA hf1.wf hf2.wf (.wfTmEq_fstEq hA hB hα.wf)) hsnd1)
  have h2_wf := Judge.wfTm_substTm hσw hBf2 hsnd2
  have hss := Judge.eqTmEq_sndEq_subst hσw hA hB hα.wf
  exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ (hp₂.obj hσ).2.2.1)).hom_resp
    (.wfTm_conv h1_wf (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv h2_wf (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hBf2 hse) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl h1_wf) (.eqTm_refl h2_wf))
    (.eqTm_trans hmap_ext hmap_sub) hsnd2_e
    (.eqTmEq_symm (.eqTmEq_conv hss (.eqCtx_refl .wfCtx_empty) hty_sub
      (.eqTm_conv (.eqTm_symm hmap_ext) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_sub))
      (.eqTm_conv (.eqTm_symm hsnd2_e) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_sub))))
    (hα.hom hσ).2.2.2.2.2

/-- Identity elimination `.homElim A M N p` preserves reducibility. -/
theorem redTmEquiv_homElim {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {M N p : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hM : WfTm Γ M A) (hN : WfTm Γ N A)
    (hp : RedTm Γ (.idTy A M N) G (idTyFam G Γ A M N P) p) :
    RedTmEquiv Γ A G P (.homElim A M N p) M N := by
  have hA := hP.wfTy
  have hhe := Judge.wfTmEq_homElim hA hM hN hp.wf
  refine ⟨hhe, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hM' := Judge.wfTm_substTm hσw hA hM
  have hN' := Judge.wfTm_substTm hσw hA hN
  exact (hP.fiber_pres hσ).hom_resp hM' hN' (.wfTmEq_substTmEq hσw hA hhe)
    (.eqTm_refl hM') (.eqTm_refl hN')
    (.eqTmEq_symm (.eqTmEq_homElim_subst hσw hA hM hN hp.wf))
    (hp.obj hσ).2.2

end

end Papers.arxiv_2308_09621
