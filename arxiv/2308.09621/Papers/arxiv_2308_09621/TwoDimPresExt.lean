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

public import Papers.arxiv_2308_09621.TwoDimPresBase

/-!
# Reducibility Invariance and Context Extension Lifting for 2DTT Canonicity

Proves invariance of reducibility under definitional equality (`redSub_of_eqSub`,
`redSub_of_eqCtx`, `redSubEquiv_of_eq`, `redTm_of_eq`, `redTmEquiv_of_eq`),
base family context-equality invariance (`substTyFam_eq_of_eqCtx`, `elFam_eq_of_eqCtx`),
and context-extension constructors (`extPres_ext_obj`, `extPres_extEq_hom`,
`extPres_extEq_refl_hom`, `eqSubEq_subEqSingle_comp_liftSub`, `redSub_liftSub`) for
Dmitry Filippov, *Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

## Main results

* `Papers.«arxiv-2308.09621».redSub_of_eqSub`, `redSubEquiv_of_eq`, `redTm_of_eq`,
  `redTmEquiv_of_eq`: definitional-equality invariance of reducibility.
* `Papers.«arxiv-2308.09621».extPres_ext_obj`, `extPres_extEq_hom`, `redSub_liftSub`:
  introduction and lifting rules for extended presented contexts.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Invariance of Reducibility and Base Type Families Under Definitional Equality -/

/-- `RedSub` is invariant under substitution definitional equality `θ₁ ≡ θ₂`. -/
theorem redSub_of_eqSub {Γ Δ : RawCtx} {G D : CtxPres} {θ₁ θ₂ : RawSub}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : WfSub Γ θ₂ Δ) (heq : EqSub Γ θ₁ θ₂ Δ) :
    RedSub Γ Δ G D θ₂ where
  wf := hθ₂
  obj {σ} hσ :=
    hD.obj_resp (.wfSub_comp (hG.obj_wf hσ) hθ₂)
      (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl (hG.obj_wf hσ)) heq)
      (hθ₁.obj hσ)
  hom {σ₁ σ₂ δ} hδ := by
    obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    exact hD.hom_resp (.wfSub_comp (hG.obj_wf h1) hθ₂) (.wfSub_comp (hG.obj_wf h2) hθ₂)
      (.wfSubEq_compEq hδwf (.wfSubEq_refl hθ₂))
      (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl (hG.obj_wf h1)) heq)
      (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl (hG.obj_wf h2)) heq)
      (.eqSubEq_compEq_cong (.eqCtx_refl hG.wfCtx) (.eqSubEq_refl hδwf)
        (.eqSubEq_conv (.eqSubEq_refl_cong heq) (.eqCtx_refl hG.wfCtx) (.eqCtx_refl hD.wfCtx)
          (.eqSub_refl hθ₁.wf) (.eqSub_symm heq)))
      (hθ₁.hom hδ)

/-- `RedSub` is invariant under context definitional equalities `Γ₁ ≡ Γ₂` and `Δ₁ ≡ Δ₂`. -/
theorem redSub_of_eqCtx {Γ₁ Γ₂ Δ₁ Δ₂ : RawCtx} {G D : CtxPres} {θ : RawSub}
    (hG : PresentedByCtx Γ₁ G) (hD : PresentedByCtx Δ₁ D)
    (hΓ₂ : WfCtx Γ₂) (hΓ : EqCtx Γ₁ Γ₂) (hΔ : EqCtx Δ₁ Δ₂)
    (hθ : RedSub Γ₁ Δ₁ G D θ) : RedSub Γ₂ Δ₂ G D θ := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  have hθ2 : WfSub Γ₂ θ Δ₂ := .wfSub_conv hθ.wf hΓ hΔ
  refine ⟨hθ2, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · exact hD.obj_resp (.wfSub_conv (.wfSub_comp (hG2.obj_wf hσ) hθ2)
        (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
      (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf hσ)) (.eqSub_refl hθ.wf))
      (hθ.obj hσ)
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hδwf2 := (hG2.hom_wf hδ).2.2
    exact hD.hom_resp
      (.wfSub_conv (.wfSub_comp (hG2.obj_wf h1) hθ2) (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
      (.wfSub_conv (.wfSub_comp (hG2.obj_wf h2) hθ2) (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
      (.wfSubEq_conv (.wfSubEq_compEq hδwf2 (.wfSubEq_refl hθ2)) (.eqCtx_refl .wfCtx_empty)
        (.eqCtx_symm hΔ) (.eqSub_refl (.wfSub_comp (hG2.obj_wf h1) hθ2))
        (.eqSub_refl (.wfSub_comp (hG2.obj_wf h2) hθ2)))
      (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf h1)) (.eqSub_refl hθ.wf))
      (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf h2)) (.eqSub_refl hθ.wf))
      (.eqSubEq_compEq_cong hΓ (.eqSubEq_refl hδwf) (.eqSubEq_refl (.wfSubEq_refl hθ.wf)))
      (hθ.hom hδ)

/-- `RedSubEquiv` is invariant under context, endpoint, and equivalence equalities. -/
theorem redSubEquiv_of_eq {Γ₁ Γ₂ Δ₁ Δ₂ : RawCtx} {G D : CtxPres} {δ₁ δ₂ : RawSubEq}
    {θ₁ θ₁' θ₂ θ₂' : RawSub} (hG : PresentedByCtx Γ₁ G) (hD : PresentedByCtx Δ₁ D)
    (hΓ₂ : WfCtx Γ₂) (hΓ : EqCtx Γ₁ Γ₂) (hΔ : EqCtx Δ₁ Δ₂)
    (hθ₁' : WfSub Γ₂ θ₁' Δ₂) (hθ₂' : WfSub Γ₂ θ₂' Δ₂)
    (e₁ : EqSub Γ₁ θ₁ θ₁' Δ₁) (e₂ : EqSub Γ₁ θ₂ θ₂' Δ₁)
    (hδ₁ : RedSubEquiv Γ₁ Δ₁ G D δ₁ θ₁ θ₂)
    (hδ₂ : WfSubEq Γ₂ δ₂ θ₁' θ₂' Δ₂) (heδ : EqSubEq Γ₁ δ₁ δ₂ θ₁ θ₂ Δ₁) :
    RedSubEquiv Γ₂ Δ₂ G D δ₂ θ₁' θ₂' := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  refine ⟨hδ₂, fun {σ₁ σ₂ δ'} hδ' ↦ ?_⟩
  obtain ⟨h1, h2, hδ'1⟩ := hG.hom_wf hδ'
  have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
  have hσ1' := hG2.obj_wf h1; have hσ2' := hG2.obj_wf h2
  have hδ'2 := (hG2.hom_wf hδ').2.2
  exact hD.hom_resp
    (.wfSub_conv (.wfSub_comp hσ1' hθ₁') (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
    (.wfSub_conv (.wfSub_comp hσ2' hθ₂') (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
    (.wfSubEq_conv (.wfSubEq_compEq hδ'2 hδ₂) (.eqCtx_refl .wfCtx_empty)
      (.eqCtx_symm hΔ) (.eqSub_refl (.wfSub_comp hσ1' hθ₁'))
      (.eqSub_refl (.wfSub_comp hσ2' hθ₂')))
    (.eqSub_comp_cong hΓ (.eqSub_refl hσ1) e₁)
    (.eqSub_comp_cong hΓ (.eqSub_refl hσ2) e₂)
    (.eqSubEq_compEq_cong hΓ (.eqSubEq_refl hδ'1) heδ)
    (hδ₁.hom hδ')

/-- `RedTm` is invariant under context, type, and term definitional equalities. -/
theorem redTm_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ : RawTy} {P : TyFamPres}
    {M₁ M₂ : RawTm} (hG : PresentedByCtx Γ₁ G) (hP : PresentedByTyFamily Γ₁ G A₁ P)
    (hΓ₂ : WfCtx Γ₂) (hA₂ : WfTy Γ₂ A₂) (hΓ : EqCtx Γ₁ Γ₂) (hA : EqTy Γ₁ A₁ A₂)
    (hM₁ : RedTm Γ₁ A₁ G P M₁) (hM₂ : WfTm Γ₂ M₂ A₂) (heM : EqTm Γ₁ M₁ M₂ A₁) :
    RedTm Γ₂ A₂ G P M₂ := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  refine ⟨hM₂, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσ1 := hG.obj_wf hσ; have hσ2 := hG2.obj_wf hσ
    have hty := Judge.eqTy_substTy_cong hΓ (.eqSub_refl hσ1) hA
    exact (hP.fiber_pres hσ).obj_resp
      (.wfTm_conv (.wfTm_substTm hσ2 hA₂ hM₂) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty))
      (.eqTm_substTm_cong hΓ hA (.eqSub_refl hσ1) heM) (hM₁.obj hσ)
  · obtain ⟨h1, h2, hδ1⟩ := hG.hom_wf hδ
    have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
    have hσ1' := hG2.obj_wf h1; have hσ2' := hG2.obj_wf h2
    have hδ2 := (hG2.hom_wf hδ).2.2
    have hty1 := Judge.eqTy_substTy_cong hΓ (.eqSub_refl hσ1) hA
    have hty2 := Judge.eqTy_substTy_cong hΓ (.eqSub_refl hσ2) hA
    have hm_s1 := Judge.wfTm_substTm hσ1' hA₂ hM₂
    have hm_s2 := Judge.wfTm_substTm hσ2' hA₂ hM₂
    exact (hP.fiber_pres h2).hom_resp
      (.wfTm_conv (.wfTm_map hA₂ hδ2 hm_s1) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
      (.wfTm_conv hm_s2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
      (.wfTmEq_conv (.wfTmEq_resp hA₂ hM₂ hδ2) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)
        (.eqTm_refl (.wfTm_map hA₂ hδ2 hm_s1)) (.eqTm_refl hm_s2))
      (.eqTm_map_cong hΓ hA (.eqSubEq_refl hδ1)
        (.eqTm_substTm_cong hΓ hA (.eqSub_refl hσ1) heM))
      (.eqTm_substTm_cong hΓ hA (.eqSub_refl hσ2) heM)
      (.eqTmEq_resp_cong hΓ hA heM (.eqSubEq_refl hδ1))
      (hM₁.resp hδ)

/-- `RedTmEquiv` is invariant under context, type, endpoint, and equivalence equalities. -/
theorem redTmEquiv_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ : RawTy} {P : TyFamPres}
    {M₁ M₁' M₂ M₂' : RawTm} {α₁ α₂ : RawTmEq}
    (hG : PresentedByCtx Γ₁ G) (hP : PresentedByTyFamily Γ₁ G A₁ P)
    (hΓ₂ : WfCtx Γ₂) (hA₂ : WfTy Γ₂ A₂) (hΓ : EqCtx Γ₁ Γ₂) (hA : EqTy Γ₁ A₁ A₂)
    (hM₁' : WfTm Γ₂ M₁' A₂) (hM₂' : WfTm Γ₂ M₂' A₂)
    (e₁ : EqTm Γ₁ M₁ M₁' A₁) (e₂ : EqTm Γ₁ M₂ M₂' A₁)
    (hα₁ : RedTmEquiv Γ₁ A₁ G P α₁ M₁ M₂)
    (hα₂ : WfTmEq Γ₂ α₂ M₁' M₂' A₂) (heα : EqTmEq Γ₁ α₁ α₂ M₁ M₂ A₁) :
    RedTmEquiv Γ₂ A₂ G P α₂ M₁' M₂' := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  refine ⟨hα₂, fun {σ} hσ ↦ ?_⟩
  have hσ1 := hG.obj_wf hσ; have hσ2 := hG2.obj_wf hσ
  have hty := Judge.eqTy_substTy_cong hΓ (.eqSub_refl hσ1) hA
  exact (hP.fiber_pres hσ).hom_resp
    (.wfTm_conv (.wfTm_substTm hσ2 hA₂ hM₁') (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty))
    (.wfTm_conv (.wfTm_substTm hσ2 hA₂ hM₂') (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty))
    (.wfTmEq_conv (.wfTmEq_substTmEq hσ2 hA₂ hα₂) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty)
      (.eqTm_refl (.wfTm_substTm hσ2 hA₂ hM₁')) (.eqTm_refl (.wfTm_substTm hσ2 hA₂ hM₂')))
    (.eqTm_substTm_cong hΓ hA (.eqSub_refl hσ1) e₁)
    (.eqTm_substTm_cong hΓ hA (.eqSub_refl hσ1) e₂)
    (.eqTmEq_substTmEq_cong hΓ hA e₁ e₂ (.eqSub_refl hσ1) heα)
    (hα₁.hom hσ)

/-- `substTyFam` is invariant under context definitional equality `Γ₁ ≡ Γ₂`. -/
theorem substTyFam_eq_of_eqCtx {Γ₁ Γ₂ Δ : RawCtx} {G : CtxPres} {P : TyFamPres} {θ : RawSub}
    (hG : PresentedByCtx Γ₁ G) (hΓ : EqCtx Γ₁ Γ₂) (hθ : WfSub Γ₁ θ Δ) :
    substTyFam G Γ₁ Δ P θ = substTyFam G Γ₂ Δ P θ := by
  ext σ M
  · constructor
    · rintro ⟨hσ, τ, hτ, hM⟩
      exact ⟨hσ, τ, .eqSub_trans hτ (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf hσ))
        (.eqSub_refl hθ)), hM⟩
    · rintro ⟨hσ, τ, hτ, hM⟩
      exact ⟨hσ, τ, .eqSub_trans hτ (.eqSub_symm (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf hσ))
        (.eqSub_refl hθ))), hM⟩
  · constructor
    · rintro ⟨hσ, τ, hτ, hα⟩
      exact ⟨hσ, τ, .eqSub_trans hτ (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf hσ))
        (.eqSub_refl hθ)), hα⟩
    · rintro ⟨hσ, τ, hτ, hα⟩
      exact ⟨hσ, τ, .eqSub_trans hτ (.eqSub_symm (.eqSub_comp_cong hΓ (.eqSub_refl (hG.obj_wf hσ))
        (.eqSub_refl hθ))), hα⟩

/-- `elFam` is invariant under context definitional equality `Γ₁ ≡ Γ₂`. -/
theorem elFam_eq_of_eqCtx {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {c : RawTm}
    (hG : PresentedByCtx Γ₁ G) (hΓ : EqCtx Γ₁ Γ₂) (hc : WfTm Γ₁ c .univ) :
    elFam G Γ₁ c = elFam G Γ₂ c := by
  have he : ∀ {σ}, G.obj σ →
      EqTm .empty (.substTm Γ₁ .univ c σ) (.substTm Γ₂ .univ c σ) .univ := fun {σ} hσ ↦
    .eqTm_conv (.eqTm_substTm_cong hΓ (.eqTy_refl (.wfTy_univ hG.wfCtx))
        (.eqSub_refl (hG.obj_wf hσ)) (.eqTm_refl hc))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf hσ))
  ext σ M
  · rw [elFam_fiber_obj, elFam_fiber_obj]
    constructor
    · rintro ⟨hσ, hM⟩; rw [elPresObj_eq_of_eqTm (he hσ)] at hM; exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩; rw [← elPresObj_eq_of_eqTm (he hσ)] at hM; exact ⟨hσ, hM⟩
  · rw [elFam_fiber_hom, elFam_fiber_hom]
    constructor
    · rintro ⟨hσ, hα⟩; rw [elPresObj_eq_of_eqTm (he hσ)] at hα; exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩; rw [← elPresObj_eq_of_eqTm (he hσ)] at hα; exact ⟨hσ, hα⟩

/-! ### Context Extension Constructors and `liftSub` Reducibility -/

/-- Introduction of objects in `extPres G Γ A P` from `σ ∈ G.obj` and `a ∈ (P.fiber σ).obj`. -/
theorem extPres_ext_obj {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {σ : RawSub} {a : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hσ : G.obj σ) (ha : (P.fiber σ).obj a) :
    (extPres G Γ A P).obj (.ext Γ A σ a) := by
  have hσwf := hG.obj_wf hσ
  have hawf := (hP.fiber_pres hσ).obj_wf ha
  have hext := Judge.wfSub_ext hσwf hP.wfTy hawf
  have hwk := Judge.wfSub_wk hG.wfCtx hP.wfTy
  have hweq := Judge.eqSub_ext_wk hσwf hP.wfTy hawf
  have hwobj : G.obj (.comp (.ext Γ A) (.ext Γ A σ a) (.wk Γ A)) :=
    hG.obj_resp (.wfSub_comp hext hwk) (.eqSub_symm hweq) hσ
  have hqwf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ a))
      (.substTy Γ A σ) :=
    .wfTm_conv (.wfTm_substTm hext (.wfTy_substTy hwk hP.wfTy) (.wfTm_q hG.wfCtx hP.wfTy))
      (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_substTy_comp hext hwk hP.wfTy)
        (.eqTy_substTy_cong (.eqCtx_refl hG.wfCtx) hweq (.eqTy_refl hP.wfTy)))
  have hqobj : (P.fiber (.comp (.ext Γ A) (.ext Γ A σ a) (.wk Γ A))).obj
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ a)) := by
    rw [hP.fiber_resp hwobj hσ hweq]
    exact (hP.fiber_pres hσ).obj_resp hqwf (.eqTm_symm (.eqTm_q_ext hσwf hP.wfTy hawf)) ha
  exact ⟨hext, hwobj, hqobj⟩

/-- Introduction of morphisms in `extPres G Γ A P` from `δ : σ₁ → σ₂` and
`α : map δ a₁ → a₂`. -/
theorem extPres_extEq_hom {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {σ₁ σ₂ : RawSub} {δ : RawSubEq} {a₁ a₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hδ : G.hom σ₁ σ₂ δ) (ha₁ : (P.fiber σ₁).obj a₁)
    (hα : (P.fiber σ₂).hom (.map Γ A δ a₁) a₂ α) :
    (extPres G Γ A P).hom (.ext Γ A σ₁ a₁) (.ext Γ A σ₂ a₂) (.extEq Γ A a₁ a₂ δ α) := by
  obtain ⟨hσ₁, hσ₂, hδwf⟩ := hG.hom_wf hδ
  have hσ₁wf := hG.obj_wf hσ₁; have hσ₂wf := hG.obj_wf hσ₂
  have ha₁wf := (hP.fiber_pres hσ₁).obj_wf ha₁
  obtain ⟨_, ha₂, hαwf⟩ := (hP.fiber_pres hσ₂).hom_wf hα
  have ha₂wf := (hP.fiber_pres hσ₂).obj_wf ha₂
  have he1 := Judge.wfSub_ext hσ₁wf hP.wfTy ha₁wf
  have he2 := Judge.wfSub_ext hσ₂wf hP.wfTy ha₂wf
  have hwk := Judge.wfSub_wk hG.wfCtx hP.wfTy
  have hAwk := Judge.wfTy_substTy hwk hP.wfTy
  have hq := Judge.wfTm_q hG.wfCtx hP.wfTy
  have heδ := Judge.wfSubEq_extEq hP.wfTy hδwf ha₁wf ha₂wf hαwf
  have hw1_eq := Judge.eqSub_ext_wk hσ₁wf hP.wfTy ha₁wf
  have hw2_eq := Judge.eqSub_ext_wk hσ₂wf hP.wfTy ha₂wf
  have hwδ_eq := Judge.eqSubEq_extEq_wk hP.wfTy hδwf ha₁wf ha₂wf hαwf
  have hwδ : G.hom (.comp (.ext Γ A) (.ext Γ A σ₁ a₁) (.wk Γ A))
      (.comp (.ext Γ A) (.ext Γ A σ₂ a₂) (.wk Γ A)) (wkEqSub Γ A (.extEq Γ A a₁ a₂ δ α)) :=
    hG.hom_resp (.wfSub_comp he1 hwk) (.wfSub_comp he2 hwk)
      (wfSubEq_wkEqSub hG.wfCtx hP.wfTy heδ) (.eqSub_symm hw1_eq) (.eqSub_symm hw2_eq)
      (.eqSubEq_symm hwδ_eq) hδ
  have hw2_obj := (hG.hom_wf hwδ).2.1
  have hq1_obj := (extPres_ext_obj hG hP hσ₁ ha₁).2.2
  have hty2 : EqTy .empty (.substTy Γ A σ₂)
      (.substTy Γ A (.comp (.ext Γ A) (.ext Γ A σ₂ a₂) (.wk Γ A))) :=
    .eqTy_substTy_cong (.eqCtx_refl hG.wfCtx) (.eqSub_symm hw2_eq) (.eqTy_refl hP.wfTy)
  have hm1_eq : EqTm .empty (.map Γ A δ a₁)
      (.map Γ A (wkEqSub Γ A (.extEq Γ A a₁ a₂ δ α))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ₁ a₁)))
      (.substTy Γ A σ₂) :=
    .eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
      (.eqSubEq_symm hwδ_eq) (.eqTm_symm (.eqTm_q_ext hσ₁wf hP.wfTy ha₁wf))
  have hm2_eq : EqTm .empty a₂
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ₂ a₂))
      (.substTy Γ A σ₂) :=
    .eqTm_symm (.eqTm_q_ext hσ₂wf hP.wfTy ha₂wf)
  have hqeq : (P.fiber (.comp (.ext Γ A) (.ext Γ A σ₂ a₂) (.wk Γ A))).hom
      (.map Γ A (wkEqSub Γ A (.extEq Γ A a₁ a₂ δ α))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ₁ a₁)))
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ₂ a₂))
      (.qEq Γ A (.extEq Γ A a₁ a₂ δ α)) := by
    rw [hP.fiber_resp hw2_obj hσ₂ hw2_eq]
    have hq1_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
        (.ext Γ A σ₁ a₁))
        (.substTy Γ A (.comp (.ext Γ A) (.ext Γ A σ₁ a₁) (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm he1 hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp he1 hwk hP.wfTy)
    have hq2_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
        (.ext Γ A σ₂ a₂))
        (.substTy Γ A (.comp (.ext Γ A) (.ext Γ A σ₂ a₂) (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm he2 hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp he2 hwk hP.wfTy)
    have hsrc_wf := Judge.wfTm_map hP.wfTy (wfSubEq_wkEqSub hG.wfCtx hP.wfTy heδ) hq1_wf
    exact (hP.fiber_pres hσ₂).hom_resp
      (.wfTm_conv hsrc_wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
      (.wfTm_conv hq2_wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
      (.wfTmEq_conv (.wfTmEq_qEq hP.wfTy heδ) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)
        (.eqTm_refl hsrc_wf) (.eqTm_refl hq2_wf))
      hm1_eq hm2_eq (.eqTmEq_symm (.eqTmEq_qEq_extEq hP.wfTy hδwf ha₁wf ha₂wf hαwf)) hα
  exact ⟨he1, he2, heδ, hwδ, hq1_obj, hqeq⟩

/-- Special case of `extPres_extEq_hom` over `refl σ` (fiber morphism `β : a₁ → a₂`). -/
theorem extPres_extEq_refl_hom {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    {σ : RawSub} {a₁ a₂ : RawTm} {β : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hσ : G.obj σ) (hβ : (P.fiber σ).hom a₁ a₂ β) :
    (extPres G Γ A P).hom (.ext Γ A σ a₁) (.ext Γ A σ a₂) (.extEq Γ A a₁ a₂ (.refl σ) β) := by
  obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres hσ).hom_wf hβ
  have ha₁wf := (hP.fiber_pres hσ).obj_wf ha₁
  have ha₂wf := (hP.fiber_pres hσ).obj_wf ha₂
  have hm := Judge.eqTm_map_refl (hG.obj_wf hσ) hP.wfTy ha₁wf
  have hβ' : (P.fiber σ).hom (.map Γ A (.refl σ) a₁) a₂ β :=
    (hP.fiber_pres hσ).hom_resp (.wfTm_map hP.wfTy (.wfSubEq_refl (hG.obj_wf hσ)) ha₁wf) ha₂wf
      (.wfTmEq_conv hβwf (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (hG.obj_wf hσ)
        hP.wfTy)) (.eqTm_symm hm) (.eqTm_refl ha₂wf))
      (.eqTm_symm hm) (.eqTm_refl ha₂wf) (.eqTmEq_refl hβwf) hβ
  exact extPres_extEq_hom hG hP (hG.hom_refl hσ) ha₁ hβ'

/-- `compEq (.ext Ξ A') (subEqSingle Ξ A' a₁ a₂ β) (refl (liftSub Ξ Γ A σ))`
is definitionally equal to `.extEq Γ A a₁ a₂ (refl σ) β`. -/
theorem eqSubEq_subEqSingle_comp_liftSub_gen {Ξ Γ A σ a₁ a₂ β}
    (hE : WfCtx Ξ) (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hσ : WfSub Ξ σ Γ)
    (ha₁ : WfTm Ξ a₁ (.substTy Γ A σ)) (ha₂ : WfTm Ξ a₂ (.substTy Γ A σ))
    (hβ : WfTmEq Ξ β a₁ a₂ (.substTy Γ A σ)) :
    EqSubEq Ξ
      (.compEq (.ext Ξ (.substTy Γ A σ)) (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β)
        (.refl (liftSub Ξ Γ A σ)))
      (.extEq Γ A a₁ a₂ (.refl σ) β)
      (.ext Γ A σ a₁) (.ext Γ A σ a₂) (.ext Γ A) := by
  have hA' := Judge.wfTy_substTy hσ hA
  have hEA' : WfCtx (.ext Ξ (.substTy Γ A σ)) := .wfCtx_ext hE hA'
  have hΓA : WfCtx (.ext Γ A) := .wfCtx_ext hΓ hA
  have hwk := Judge.wfSub_wk hΓ hA
  have hwk' := Judge.wfSub_wk hE hA'
  have hlift := wfSub_liftSub hE hA hσ
  have hs1 := wfSub_subSingle hE hA' ha₁
  have hs2 := wfSub_subSingle hE hA' ha₂
  have hsβ := wfSubEq_subEqSingle hE hA' ha₁ ha₂ hβ
  have hβ_map : WfTmEq Ξ β (.map Γ A (.refl σ) a₁) a₂ (.substTy Γ A σ) :=
    .wfTmEq_conv hβ (.eqCtx_refl hE) (.eqTy_refl hA')
      (.eqTm_symm (.eqTm_map_refl hσ hA ha₁)) (.eqTm_refl ha₂)
  have hδ_L := Judge.wfSubEq_compEq hsβ (.wfSubEq_refl hlift)
  have hδ_R := Judge.wfSubEq_extEq hA (.wfSubEq_refl hσ) ha₁ ha₂ hβ_map
  have he1 := eqSub_subSingle_comp_liftSub hE hΓ hA hσ ha₁
  have he2 := eqSub_subSingle_comp_liftSub hE hΓ hA hσ ha₂
  have hwk_L : EqSubEq Ξ (wkEqSub Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
      (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ))))
      (.refl σ) (.comp (.ext Γ A) (.ext Γ A σ a₁) (.wk Γ A))
      (.comp (.ext Γ A) (.ext Γ A σ a₂) (.wk Γ A)) Γ := by
    have h1 := Judge.eqSubEq_compEq_assoc hsβ (.wfSubEq_refl hlift) (.wfSubEq_refl hwk)
    have h2 : EqSubEq (.ext Ξ (.substTy Γ A σ))
        (.compEq (.ext Γ A) (.refl (liftSub Ξ Γ A σ)) (.refl (.wk Γ A)))
        (.refl (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ))
        (.comp (.ext Γ A) (liftSub Ξ Γ A σ) (.wk Γ A))
        (.comp (.ext Γ A) (liftSub Ξ Γ A σ) (.wk Γ A)) Γ :=
      .eqSubEq_trans (.eqSubEq_compEq_refl hlift hwk)
        (.eqSubEq_conv (.eqSubEq_refl_cong (eqSub_liftSub_wk hE hA hσ))
          (.eqCtx_refl hEA') (.eqCtx_refl hΓ)
          (.eqSub_refl (.wfSub_comp hlift hwk)) (.eqSub_symm (eqSub_liftSub_wk hE hA hσ)))
    have h3 : EqSubEq Ξ
        (.compEq (.ext Ξ (.substTy Γ A σ)) (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β)
          (.refl (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ)))
        (.compEq Ξ (wkEqSub Ξ (.substTy Γ A σ)
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β)) (.refl σ))
        (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
          (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ))
        (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₂)
          (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ)) Γ :=
      .eqSubEq_trans (.eqSubEq_compEq_cong (.eqCtx_refl hEA') (.eqSubEq_refl hsβ)
          (.eqSubEq_symm (.eqSubEq_compEq_refl hwk' hσ)))
        (.eqSubEq_conv (.eqSubEq_symm (.eqSubEq_compEq_assoc hsβ (.wfSubEq_refl hwk')
            (.wfSubEq_refl hσ))) (.eqCtx_refl hE) (.eqCtx_refl hΓ)
          (.eqSub_comp_assoc hs1 hwk' hσ) (.eqSub_comp_assoc hs2 hwk' hσ))
    have h4 : EqSubEq Ξ
        (.compEq Ξ (wkEqSub Ξ (.substTy Γ A σ)
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β)) (.refl σ))
        (.refl σ) (.comp Ξ (.id Ξ) σ) (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSubEq_trans (.eqSubEq_compEq_cong (.eqCtx_refl hE)
          (.eqSubEq_extEq_wk hA' (.wfSubEq_refl (.wfSub_id hE))
            (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
            (.wfTm_conv ha₂ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
            (.wfTmEq_conv hβ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))
              (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id hE) hA'
                (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
                (.eqCtx_refl hE) (.eqTy_substTy_id hA')))
              (.eqTm_refl ha₂)))
          (.eqSubEq_refl (.wfSubEq_refl hσ)))
        (.eqSubEq_conv (.eqSubEq_compEq_id_left (.wfSubEq_refl hσ)) (.eqCtx_refl hE)
          (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_id_comp hσ)) (.eqSub_symm (.eqSub_id_comp hσ)))
    have hcomp_eq1 : EqSub Ξ
        (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₁) (liftSub Ξ Γ A σ)) (.wk Γ A))
        (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he1 (.eqSub_refl hwk))
        (.eqSub_trans (.eqSub_ext_wk hσ hA ha₁) (.eqSub_symm (.eqSub_id_comp hσ)))
    have hcomp_eq2 : EqSub Ξ
        (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂) (liftSub Ξ Γ A σ)) (.wk Γ A))
        (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he2 (.eqSub_refl hwk))
        (.eqSub_trans (.eqSub_ext_wk hσ hA ha₂) (.eqSub_symm (.eqSub_id_comp hσ)))
    have hmid1 : EqSub Ξ
        (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
          (.comp (.ext Γ A) (liftSub Ξ Γ A σ) (.wk Γ A)))
        (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSub_trans (.eqSub_symm (.eqSub_comp_assoc hs1 hlift hwk)) hcomp_eq1
    have hmid2 : EqSub Ξ
        (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₂)
          (.comp (.ext Γ A) (liftSub Ξ Γ A σ) (.wk Γ A)))
        (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSub_trans (.eqSub_symm (.eqSub_comp_assoc hs2 hlift hwk)) hcomp_eq2
    have hmid1' : EqSub Ξ
        (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
          (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ))
        (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hEA') (.eqSub_refl hs1)
        (.eqSub_symm (eqSub_liftSub_wk hE hA hσ))) hmid1
    have hmid2' : EqSub Ξ
        (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₂)
          (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ))
        (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hEA') (.eqSub_refl hs2)
        (.eqSub_symm (eqSub_liftSub_wk hE hA hσ))) hmid2
    have hall : EqSubEq Ξ
        (wkEqSub Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ))))
        (.refl σ) (.comp Ξ (.id Ξ) σ) (.comp Ξ (.id Ξ) σ) Γ :=
      .eqSubEq_trans (.eqSubEq_conv h1 (.eqCtx_refl hE) (.eqCtx_refl hΓ) hcomp_eq1 hcomp_eq2)
        (.eqSubEq_trans (.eqSubEq_conv (.eqSubEq_compEq_cong (.eqCtx_refl hEA')
            (.eqSubEq_refl hsβ) h2) (.eqCtx_refl hE) (.eqCtx_refl hΓ) hmid1 hmid2)
          (.eqSubEq_trans (.eqSubEq_conv h3 (.eqCtx_refl hE) (.eqCtx_refl hΓ) hmid1' hmid2') h4))
    exact .eqSubEq_conv hall (.eqCtx_refl hE) (.eqCtx_refl hΓ)
      (.eqSub_trans (.eqSub_id_comp hσ) (.eqSub_symm (.eqSub_ext_wk hσ hA ha₁)))
      (.eqSub_trans (.eqSub_id_comp hσ) (.eqSub_symm (.eqSub_ext_wk hσ hA ha₂)))
  have hq_L : EqTmEq Ξ
      (.qEq Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
        (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ))))
      β (.map Γ A (.refl σ) a₁) a₂ (.substTy Γ A σ) := by
    have hAwk := Judge.wfTy_substTy hwk hA
    have hq := Judge.wfTm_q hΓ hA
    have hqlift : EqTm (.ext Ξ (.substTy Γ A σ))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ))
        (.q Ξ (.substTy Γ A σ))
        (.substTy Γ A (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ)) :=
      .eqTm_q_ext (.wfSub_comp hwk' hσ) hA
        (.wfTm_conv (.wfTm_q hE hA') (.eqCtx_refl hEA') (.eqTy_substTy_comp hwk' hσ hA))
    have hstep1 := Judge.eqTmEq_resp_q hA hδ_L
    have hstep2 := Judge.eqTmEq_resp_subst hlift hAwk hq hsβ
    have hty_q : EqTy (.ext Ξ (.substTy Γ A σ))
        (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
        (.substTy Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ))) :=
      .eqTy_trans (.eqTy_substTy_comp hlift hwk hA)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_liftSub_wk hE hA hσ)
          (.eqTy_refl hA)) (.eqTy_symm (.eqTy_substTy_comp hwk' hσ hA)))
    have hstep3 := Judge.eqTmEq_resp_cong (.eqCtx_refl hEA') hty_q
      (.eqTm_conv hqlift (.eqCtx_refl hEA')
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ)
          (.eqSub_symm (eqSub_liftSub_wk hE hA hσ)) (.eqTy_refl hA))
          (.eqTy_symm (.eqTy_substTy_comp hlift hwk hA))))
      (.eqSubEq_refl hsβ)
    have hstep4 := Judge.eqTmEq_resp_q hA' hsβ
    have hstep5 := Judge.eqTmEq_qEq_extEq hA' (.wfSubEq_refl (.wfSub_id hE))
      (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
      (.wfTm_conv ha₂ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
      (.wfTmEq_conv hβ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))
        (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id hE) hA'
          (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
          (.eqCtx_refl hE) (.eqTy_substTy_id hA')))
        (.eqTm_refl ha₂))
    -- Align all five steps onto the target endpoints `map (refl σ) a₁`, `a₂` at `A[σ]`
    have hty_end : EqTy Ξ
        (.substTy Γ A (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂) (liftSub Ξ Γ A σ)) (.wk Γ A)))
        (.substTy Γ A σ) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓ)
        (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he2 (.eqSub_refl hwk))
          (.eqSub_ext_wk hσ hA ha₂)) (.eqTy_refl hA)
    have hty_end' : EqTy Ξ
        (.substTy (.ext Ξ (.substTy Γ A σ))
          (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂)) (.substTy Γ A σ) :=
      .eqTy_trans (.eqTy_substTy_comp hs2 hlift hAwk)
        (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end)
    have hty_end'' : EqTy Ξ
        (.substTy Ξ (.substTy Γ A σ) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂) (.wk Ξ (.substTy Γ A σ))))
        (.substTy Γ A σ) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hE) (eqSub_subSingle_wk hE hA' ha₂)
        (.eqTy_refl hA')) (.eqTy_substTy_id hA')
    have hq2_eq : EqTm Ξ
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
          (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₂)
            (liftSub Ξ Γ A σ))) a₂ (.substTy Γ A σ) :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hAwk) he2
          (.eqTm_refl hq)) (.eqCtx_refl hE)
          (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end))
        (.eqTm_q_ext hσ hA ha₂)
    have hq1_eq : EqTm Ξ
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
          (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
            (liftSub Ξ Γ A σ))) a₁ (.substTy Γ A σ) :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hAwk) he1
          (.eqTm_refl hq)) (.eqCtx_refl hE)
          (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs1 hlift) hwk hA)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ)
              (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he1 (.eqSub_refl hwk))
                (.eqSub_ext_wk hσ hA ha₁)) (.eqTy_refl hA))))
        (.eqTm_q_ext hσ hA ha₁)
    have hm1_eq : EqTm Ξ
        (.map Γ A (wkEqSub Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ))))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
            (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
              (liftSub Ξ Γ A σ))))
        (.map Γ A (.refl σ) a₁) (.substTy Γ A σ) :=
      .eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (.eqSubEq_conv hwk_L (.eqCtx_refl hE) (.eqCtx_refl hΓ)
            (.eqSub_comp_cong (.eqCtx_refl hΓA) (.eqSub_symm he1) (.eqSub_refl hwk))
            (.eqSub_comp_cong (.eqCtx_refl hΓA) (.eqSub_symm he2) (.eqSub_refl hwk)))
          (.eqTm_conv hq1_eq (.eqCtx_refl hE)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ)
              (.eqSub_symm (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he1 (.eqSub_refl hwk))
                (.eqSub_ext_wk hσ hA ha₁))) (.eqTy_refl hA))))
        (.eqCtx_refl hE) hty_end
    have hstep1' := Judge.eqTmEq_conv (.eqTmEq_symm hstep1) (.eqCtx_refl hE) hty_end
      (.eqTm_conv hm1_eq (.eqCtx_refl hE) (.eqTy_symm hty_end))
      (.eqTm_conv hq2_eq (.eqCtx_refl hE) (.eqTy_symm hty_end))
    have hstep2_end1 : EqTm Ξ
        (.map (.ext Γ A) (.substTy Γ A (.wk Γ A))
          (.compEq (.ext Ξ (.substTy Γ A σ)) (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β)
            (.refl (liftSub Ξ Γ A σ)))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
            (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
              (liftSub Ξ Γ A σ))))
        (.map Γ A (.refl σ) a₁) (.substTy Γ A σ) :=
      .eqTm_trans (.eqTm_conv (.eqTm_map_substTy hwk hA hδ_L
          (.wfTm_conv (.wfTm_substTm (.wfSub_comp hs1 hlift) hAwk hq) (.eqCtx_refl hE)
            (.eqTy_substTy_comp (.wfSub_comp hs1 hlift) hwk hA))) (.eqCtx_refl hE) hty_end)
        hm1_eq
    have hstep2' := Judge.eqTmEq_conv (.eqTmEq_symm hstep2) (.eqCtx_refl hE)
      (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end)
      (.eqTm_conv hstep2_end1 (.eqCtx_refl hE)
        (.eqTy_symm (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end)))
      (.eqTm_conv hq2_eq (.eqCtx_refl hE)
        (.eqTy_symm (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end)))
    have hstep3_end1 : EqTm Ξ
        (.map (.ext Ξ (.substTy Γ A σ))
          (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β)
          (.substTm (.ext Ξ (.substTy Γ A σ))
            (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
            (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ))
            (subSingle Ξ (.substTy Γ A σ) a₁)))
        (.map Γ A (.refl σ) a₁) (.substTy Γ A σ) := by
      have hsub1 := Judge.eqTm_substTm_comp hs1 hlift hAwk hq
      have hms := Judge.eqTm_map_substTy hlift hAwk hsβ
        (.wfTm_conv (.wfTm_substTm (.wfSub_comp hs1 hlift) hAwk hq) (.eqCtx_refl hE)
          (.eqTy_refl (.wfTy_substTy (.wfSub_comp hs1 hlift) hAwk)))
      exact .eqTm_trans (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hEA')
          (.eqTy_refl (.wfTy_substTy hlift hAwk)) (.eqSubEq_refl hsβ)
          (.eqTm_conv hsub1 (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_comp hs1 hlift hAwk))))
          (.eqCtx_refl hE) hty_end')
        (.eqTm_trans (.eqTm_conv hms (.eqCtx_refl hE)
          (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end)) hstep2_end1)
    have hstep3_end2 : EqTm Ξ
        (.substTm (.ext Ξ (.substTy Γ A σ))
          (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂)) a₂ (.substTy Γ A σ) :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_comp hs2 hlift hAwk hq) (.eqCtx_refl hE)
        (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA) hty_end)) hq2_eq
    have hstep3' := Judge.eqTmEq_conv hstep3 (.eqCtx_refl hE) hty_end'
      (.eqTm_conv hstep3_end1 (.eqCtx_refl hE) (.eqTy_symm hty_end'))
      (.eqTm_conv hstep3_end2 (.eqCtx_refl hE) (.eqTy_symm hty_end'))
    have hstep4_end2 : EqTm Ξ
        (.substTm (.ext Ξ (.substTy Γ A σ)) (.substTy Ξ (.substTy Γ A σ)
          (.wk Ξ (.substTy Γ A σ))) (.q Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂)) a₂ (.substTy Γ A σ) :=
      .eqTm_conv (.eqTm_q_ext (.wfSub_id hE) hA'
        (.wfTm_conv ha₂ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
        (.eqCtx_refl hE) (.eqTy_substTy_id hA')
    have hstep4_end1 : EqTm Ξ
        (.map Ξ (.substTy Γ A σ)
          (wkEqSub Ξ (.substTy Γ A σ) (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β))
          (.substTm (.ext Ξ (.substTy Γ A σ))
            (.substTy Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ)))
            (.q Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)))
        (.map Γ A (.refl σ) a₁) (.substTy Γ A σ) := by
      have hwke := Judge.eqSubEq_extEq_wk hA' (.wfSubEq_refl (.wfSub_id hE))
        (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
        (.wfTm_conv ha₂ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
        (.wfTmEq_conv hβ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))
          (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id hE) hA'
            (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
            (.eqCtx_refl hE) (.eqTy_substTy_id hA')))
          (.eqTm_refl ha₂))
      have hq1' := Judge.eqTm_q_ext (.wfSub_id hE) hA'
        (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA')))
      have hm := Judge.eqTm_map_cong (.eqCtx_refl hE) (.eqTy_refl hA')
        (.eqSubEq_conv hwke (.eqCtx_refl hE) (.eqCtx_refl hE)
          (.eqSub_symm (eqSub_subSingle_wk hE hA' ha₁))
          (.eqSub_symm (eqSub_subSingle_wk hE hA' ha₂)))
        (.eqTm_conv hq1' (.eqCtx_refl hE)
          (.eqTy_substTy_cong (.eqCtx_refl hE) (.eqSub_symm (eqSub_subSingle_wk hE hA' ha₁))
            (.eqTy_refl hA')))
      exact .eqTm_trans (.eqTm_conv hm (.eqCtx_refl hE) hty_end'')
        (.eqTm_trans (.eqTm_conv (.eqTm_map_refl (.wfSub_id hE) hA'
          (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
          (.eqCtx_refl hE) (.eqTy_substTy_id hA'))
          (.eqTm_symm (.eqTm_map_refl hσ hA ha₁)))
    have hstep4' := Judge.eqTmEq_conv hstep4 (.eqCtx_refl hE) hty_end''
      (.eqTm_conv hstep4_end1 (.eqCtx_refl hE) (.eqTy_symm hty_end''))
      (.eqTm_conv hstep4_end2 (.eqCtx_refl hE) (.eqTy_symm hty_end''))
    have hstep5' := Judge.eqTmEq_conv hstep5 (.eqCtx_refl hE) (.eqTy_substTy_id hA')
      (.eqTm_trans (.eqTm_map_refl (.wfSub_id hE) hA'
          (.wfTm_conv ha₁ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
        (.eqTm_conv (.eqTm_symm (.eqTm_map_refl hσ hA ha₁)) (.eqCtx_refl hE)
          (.eqTy_symm (.eqTy_substTy_id hA'))))
      (.eqTm_refl (.wfTm_conv ha₂ (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hA'))))
    exact .eqTmEq_trans hstep1' (.eqTmEq_trans hstep2'
      (.eqTmEq_trans hstep3' (.eqTmEq_trans hstep4' hstep5')))
  have heta := Judge.eqSubEq_extEq_eta hA hδ_L
  have hext_eq : EqSubEq Ξ
      (.extEq Γ A
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
          (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
            (liftSub Ξ Γ A σ)))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
          (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₂)
            (liftSub Ξ Γ A σ)))
        (wkEqSub Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ))))
        (.qEq Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ)))))
      (.extEq Γ A a₁ a₂ (.refl σ) β)
      (.ext Γ A σ a₁) (.ext Γ A σ a₂) (.ext Γ A) := by
    have h1_eq : EqSub Ξ (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
        (subSingle Ξ (.substTy Γ A σ) a₁) (liftSub Ξ Γ A σ)) (.wk Γ A)) σ Γ :=
      .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he1 (.eqSub_refl hwk))
        (.eqSub_ext_wk hσ hA ha₁)
    have h2_eq : EqSub Ξ (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
        (subSingle Ξ (.substTy Γ A σ) a₂) (liftSub Ξ Γ A σ)) (.wk Γ A)) σ Γ :=
      .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓA) he2 (.eqSub_refl hwk))
        (.eqSub_ext_wk hσ hA ha₂)
    have hq1_eq : EqTm Ξ
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
          (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₁)
            (liftSub Ξ Γ A σ))) a₁
        (.substTy Γ A (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₁) (liftSub Ξ Γ A σ)) (.wk Γ A))) :=
      .eqTm_conv (.eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA)
          (.eqTy_refl (.wfTy_substTy hwk hA)) he1 (.eqTm_refl (.wfTm_q hΓ hA)))
          (.eqCtx_refl hE)
          (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs1 hlift) hwk hA)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) h1_eq (.eqTy_refl hA))))
        (.eqTm_q_ext hσ hA ha₁)) (.eqCtx_refl hE)
        (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm h1_eq) (.eqTy_refl hA))
    have hq2_eq : EqTm Ξ
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)
          (.comp (.ext Ξ (.substTy Γ A σ)) (subSingle Ξ (.substTy Γ A σ) a₂)
            (liftSub Ξ Γ A σ))) a₂
        (.substTy Γ A (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂) (liftSub Ξ Γ A σ)) (.wk Γ A))) :=
      .eqTm_conv (.eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA)
          (.eqTy_refl (.wfTy_substTy hwk hA)) he2 (.eqTm_refl (.wfTm_q hΓ hA)))
          (.eqCtx_refl hE)
          (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp hs2 hlift) hwk hA)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) h2_eq (.eqTy_refl hA))))
        (.eqTm_q_ext hσ hA ha₂)) (.eqCtx_refl hE)
        (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm h2_eq) (.eqTy_refl hA))
    have hty2 : EqTy Ξ (.substTy Γ A σ)
        (.substTy Γ A (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂) (liftSub Ξ Γ A σ)) (.wk Γ A))) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm h2_eq) (.eqTy_refl hA)
    have hwk_L' : EqSubEq Ξ
        (wkEqSub Γ A (.compEq (.ext Ξ (.substTy Γ A σ))
          (subEqSingle Ξ (.substTy Γ A σ) a₁ a₂ β) (.refl (liftSub Ξ Γ A σ))))
        (.refl σ)
        (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₁) (liftSub Ξ Γ A σ)) (.wk Γ A))
        (.comp (.ext Γ A) (.comp (.ext Ξ (.substTy Γ A σ))
          (subSingle Ξ (.substTy Γ A σ) a₂) (liftSub Ξ Γ A σ)) (.wk Γ A)) Γ :=
      .eqSubEq_conv hwk_L (.eqCtx_refl hE) (.eqCtx_refl hΓ)
        (.eqSub_comp_cong (.eqCtx_refl hΓA) (.eqSub_symm he1) (.eqSub_refl hwk))
        (.eqSub_comp_cong (.eqCtx_refl hΓA) (.eqSub_symm he2) (.eqSub_refl hwk))
    have hcong := Judge.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hq1_eq hq2_eq hwk_L'
      (.eqTmEq_conv hq_L (.eqCtx_refl hE) hty2
        (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (.eqSubEq_conv (.eqSubEq_symm hwk_L') (.eqCtx_refl hE) (.eqCtx_refl hΓ) h1_eq h2_eq)
          (.eqTm_conv (.eqTm_symm hq1_eq) (.eqCtx_refl hE)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) h1_eq (.eqTy_refl hA))))
        (.eqTm_conv (.eqTm_symm hq2_eq) (.eqCtx_refl hE) (.eqTy_symm hty2)))
    exact .eqSubEq_conv hcong (.eqCtx_refl hE) (.eqCtx_refl hΓA)
      (.eqSub_trans (.eqSub_ext_eta hA (.wfSub_comp hs1 hlift)) he1)
      (.eqSub_trans (.eqSub_ext_eta hA (.wfSub_comp hs2 hlift)) he2)
  exact .eqSubEq_trans (.eqSubEq_conv (.eqSubEq_symm heta) (.eqCtx_refl hE) (.eqCtx_refl hΓA)
    he1 he2) hext_eq


/-- Closed-context specialization of `eqSubEq_subEqSingle_comp_liftSub_gen`. -/
theorem eqSubEq_subEqSingle_comp_liftSub {Γ A σ a₁ a₂ β}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hσ : WfSub .empty σ Γ)
    (ha₁ : WfTm .empty a₁ (.substTy Γ A σ)) (ha₂ : WfTm .empty a₂ (.substTy Γ A σ))
    (hβ : WfTmEq .empty β a₁ a₂ (.substTy Γ A σ)) :
    EqSubEq .empty
      (.compEq (.ext .empty (.substTy Γ A σ)) (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
        (.refl (liftSub .empty Γ A σ)))
      (.extEq Γ A a₁ a₂ (.refl σ) β)
      (.ext Γ A σ a₁) (.ext Γ A σ a₂) (.ext Γ A) :=
  eqSubEq_subEqSingle_comp_liftSub_gen .wfCtx_empty hΓ hA hσ ha₁ ha₂ hβ
/-- Lifting a reducible substitution `θ : Γ → Δ` yields a reducible substitution
`liftSub Γ Δ A θ : (Γ, A[θ]) → (Δ, A)`. -/
theorem redSub_liftSub {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres} {θ : RawSub}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hP : PresentedByTyFamily Δ D A P) (hθ : RedSub Γ Δ G D θ) :
    RedSub (.ext Γ (.substTy Δ A θ)) (.ext Δ A)
      (extPres G Γ (.substTy Δ A θ) (substTyFam G Γ Δ P θ))
      (extPres D Δ A P) (liftSub Γ Δ A θ) := by
  have hAθ := Judge.wfTy_substTy hθ.wf hP.wfTy
  have hPθ := presentedByTyFamily_substTy hG hD hP hθ
  have hGext := presentedByCtx_ext hG hPθ
  have hDext := presentedByCtx_ext hD hP
  have hlift := wfSub_liftSub hG.wfCtx hP.wfTy hθ.wf
  have hwkG := Judge.wfSub_wk hG.wfCtx hAθ
  have hAwkG := Judge.wfTy_substTy hwkG hAθ
  have hqG := Judge.wfTm_q hG.wfCtx hAθ
  set AwkG := RawTy.substTy Γ (.substTy Δ A θ) (.wk Γ (.substTy Δ A θ))
  set qG := RawTm.q Γ (.substTy Δ A θ)
  refine ⟨hlift, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσwf := hσ.1
    have hσw := hσ.2.1
    have hσq := hσ.2.2
    rw [substTyFam_fiber_of_redSub hD hP hθ hσw] at hσq
    have hbase := hθ.obj hσw
    have hext := extPres_ext_obj hD hP hbase hσq
    have heq : EqSub .empty
        (.ext Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ (.wk Γ (.substTy Δ A θ))) θ)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ))
        (.comp (.ext Γ (.substTy Δ A θ)) σ (liftSub Γ Δ A θ)) (.ext Δ A) :=
      .eqSub_trans (.eqSub_symm (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy
        (.wfSub_comp hσwf hwkG) hθ.wf
        (.wfTm_conv (.wfTm_substTm hσwf hAwkG hqG) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp hσwf hwkG hAθ))))
        (.eqSub_comp_cong (.eqCtx_refl hGext.wfCtx) (.eqSub_ext_eta hAθ hσwf) (.eqSub_refl hlift))
    exact hDext.obj_resp (.wfSub_comp hσwf hlift) heq hext
  · obtain ⟨h1, h2, hδwf, hwδ, hq1, hqeq⟩ := hδ
    obtain ⟨hw1, hw2, _⟩ := hG.hom_wf hwδ
    rw [substTyFam_fiber_of_redSub hD hP hθ hw1] at hq1
    rw [substTyFam_fiber_of_redSub hD hP hθ hw2] at hqeq
    have hq1_wf : WfTm .empty (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₁)
        (.substTy Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₁ (.wk Γ (.substTy Δ A θ))) θ)) :=
      .wfTm_conv (.wfTm_substTm h1 hAwkG hqG) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp h1 hwkG hAθ)
          (.eqTy_substTy_comp (.wfSub_comp h1 hwkG) hθ.wf hP.wfTy))
    have hq2_wf : WfTm .empty (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂)
        (.substTy Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (.wk Γ (.substTy Δ A θ))) θ)) :=
      .wfTm_conv (.wfTm_substTm h2 hAwkG hqG) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp h2 hwkG hAθ)
          (.eqTy_substTy_comp (.wfSub_comp h2 hwkG) hθ.wf hP.wfTy))
    have hmap_eq := Judge.eqTm_map_substTy hθ.wf hP.wfTy (wfSubEq_wkEqSub hG.wfCtx hAθ hδwf) hq1_wf
    have hty_c2 := Judge.eqTy_substTy_comp (.wfSub_comp h2 hwkG) hθ.wf hP.wfTy
    have hq2_wf_g : WfTm .empty (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂)
        (.substTy Γ (.substTy Δ A θ)
          (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (.wk Γ (.substTy Δ A θ)))) :=
      .wfTm_conv hq2_wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_c2)
    have hqeq' : (P.fiber (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₂
        (.wk Γ (.substTy Δ A θ))) θ)).hom
        (.map Δ A (.compEq Γ (wkEqSub Γ (.substTy Δ A θ) δ) (.refl θ))
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₁))
        (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂) (.qEq Γ (.substTy Δ A θ) δ) :=
      (hP.fiber_pres (hθ.obj hw2)).hom_resp
        (.wfTm_map hP.wfTy (.wfSubEq_compEq (wfSubEq_wkEqSub hG.wfCtx hAθ hδwf)
          (.wfSubEq_refl hθ.wf)) hq1_wf) hq2_wf
        (.wfTmEq_conv (.wfTmEq_qEq hAθ hδwf) (.eqCtx_refl .wfCtx_empty) hty_c2
          (.eqTm_conv hmap_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_c2))
          (.eqTm_refl hq2_wf_g))
        hmap_eq (.eqTm_refl hq2_wf)
        (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_qEq hAθ hδwf)) (.eqCtx_refl .wfCtx_empty) hty_c2
          (.eqTm_refl (.wfTm_map hAθ (wfSubEq_wkEqSub hG.wfCtx hAθ hδwf)
            (.wfTm_conv hq1_wf (.eqCtx_refl .wfCtx_empty)
              (.eqTy_symm (.eqTy_substTy_comp (.wfSub_comp h1 hwkG) hθ.wf hP.wfTy)))))
          (.eqTm_refl hq2_wf_g))
        hqeq
    have hext_hom := extPres_extEq_hom hD hP (hθ.hom hwδ) hq1 hqeq'
    have hlift_eq := Judge.eqSubEq_ext_compEq hδwf (.wfSub_comp hwkG hθ.wf) hP.wfTy
      (.wfTm_conv hqG (.eqCtx_refl hGext.wfCtx) (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy))
    -- Align `liftSub` RHS with `extEq` via `compEq_assoc` and `resp_q`
    have he1 : EqSub .empty
        (.ext Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₁ (.wk Γ (.substTy Δ A θ))) θ)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₁))
        (.comp (.ext Γ (.substTy Δ A θ)) σ₁ (liftSub Γ Δ A θ)) (.ext Δ A) :=
      .eqSub_trans (.eqSub_symm (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy
        (.wfSub_comp h1 hwkG) hθ.wf
        (.wfTm_conv (.wfTm_substTm h1 hAwkG hqG) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp h1 hwkG hAθ))))
        (.eqSub_comp_cong (.eqCtx_refl hGext.wfCtx) (.eqSub_ext_eta hAθ h1) (.eqSub_refl hlift))
    have he2 : EqSub .empty
        (.ext Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (.wk Γ (.substTy Δ A θ))) θ)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂))
        (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (liftSub Γ Δ A θ)) (.ext Δ A) :=
      .eqSub_trans (.eqSub_symm (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy
        (.wfSub_comp h2 hwkG) hθ.wf
        (.wfTm_conv (.wfTm_substTm h2 hAwkG hqG) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp h2 hwkG hAθ))))
        (.eqSub_comp_cong (.eqCtx_refl hGext.wfCtx) (.eqSub_ext_eta hAθ h2) (.eqSub_refl hlift))
    have hcomp_eq : EqSubEq .empty
        (.extEq Δ A (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₁)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂)
          (.compEq Γ (wkEqSub Γ (.substTy Δ A θ) δ) (.refl θ)) (.qEq Γ (.substTy Δ A θ) δ))
        (.compEq (.ext Γ (.substTy Δ A θ)) δ (.refl (liftSub Γ Δ A θ)))
        (.ext Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₁ (.wk Γ (.substTy Δ A θ))) θ)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₁))
        (.ext Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (.wk Γ (.substTy Δ A θ))) θ)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂)) (.ext Δ A) := by
      have hbase_eq : EqSubEq .empty
          (.compEq (.ext Γ (.substTy Δ A θ)) δ (.refl (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)))
          (.compEq Γ (wkEqSub Γ (.substTy Δ A θ) δ) (.refl θ))
          (.comp (.ext Γ (.substTy Δ A θ)) σ₁ (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))
          (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) Δ :=
        .eqSubEq_trans (.eqSubEq_compEq_cong (.eqCtx_refl hGext.wfCtx) (.eqSubEq_refl hδwf)
            (.eqSubEq_symm (.eqSubEq_compEq_refl hwkG hθ.wf)))
          (.eqSubEq_conv (.eqSubEq_symm (.eqSubEq_compEq_assoc hδwf (.wfSubEq_refl hwkG)
              (.wfSubEq_refl hθ.wf))) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hD.wfCtx)
            (.eqSub_comp_assoc h1 hwkG hθ.wf) (.eqSub_comp_assoc h2 hwkG hθ.wf))
      have hassoc1 := Judge.eqSub_comp_assoc h1 hwkG hθ.wf
      have hassoc2 := Judge.eqSub_comp_assoc h2 hwkG hθ.wf
      have hty1 : EqTy .empty
          (.substTy Δ A (.comp (.ext Γ (.substTy Δ A θ)) σ₁ (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)))
          (.substTy Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₁
            (.wk Γ (.substTy Δ A θ))) θ)) :=
        .eqTy_substTy_cong (.eqCtx_refl hD.wfCtx) (.eqSub_symm hassoc1) (.eqTy_refl hP.wfTy)
      have hty2 : EqTy .empty
          (.substTy Δ A (.comp (.ext Γ (.substTy Δ A θ)) σ₂ (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)))
          (.substTy Δ A (.comp Γ (.comp (.ext Γ (.substTy Δ A θ)) σ₂
            (.wk Γ (.substTy Δ A θ))) θ)) :=
        .eqTy_substTy_cong (.eqCtx_refl hD.wfCtx) (.eqSub_symm hassoc2) (.eqTy_refl hP.wfTy)
      have hq1_c : EqTm .empty
          (.substTm (.ext Γ (.substTy Δ A θ))
            (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG σ₁)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₁)
          (.substTy Δ A (.comp (.ext Γ (.substTy Δ A θ)) σ₁
            (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))) :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hGext.wfCtx)
            (.eqTy_symm (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy)) (.eqSub_refl h1)
            (.eqTm_refl (.wfTm_conv hqG (.eqCtx_refl hGext.wfCtx)
              (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy))))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp h1 (.wfSub_comp hwkG hθ.wf) hP.wfTy)
      have hq2_c : EqTm .empty
          (.substTm (.ext Γ (.substTy Δ A θ))
            (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG σ₂)
          (.substTm (.ext Γ (.substTy Δ A θ)) AwkG qG σ₂)
          (.substTy Δ A (.comp (.ext Γ (.substTy Δ A θ)) σ₂
            (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))) :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hGext.wfCtx)
            (.eqTy_symm (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy)) (.eqSub_refl h2)
            (.eqTm_refl (.wfTm_conv hqG (.eqCtx_refl hGext.wfCtx)
              (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy))))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp h2 (.wfSub_comp hwkG hθ.wf) hP.wfTy)
      have hresp_eq : EqTmEq .empty
          (.resp (.ext Γ (.substTy Δ A θ))
            (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG δ)
          (.qEq Γ (.substTy Δ A θ) δ)
          (.map Δ A (.compEq (.ext Γ (.substTy Δ A θ)) δ
              (.refl (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)))
            (.substTm (.ext Γ (.substTy Δ A θ))
              (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG σ₁))
          (.substTm (.ext Γ (.substTy Δ A θ))
            (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG σ₂)
          (.substTy Δ A (.comp (.ext Γ (.substTy Δ A θ)) σ₂
            (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))) := by
        have hrc := Judge.eqTmEq_resp_cong (.eqCtx_refl hGext.wfCtx)
          (.eqTy_symm (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy))
          (.eqTm_refl (.wfTm_conv hqG (.eqCtx_refl hGext.wfCtx)
            (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy))) (.eqSubEq_refl hδwf)
        have hrq := Judge.eqTmEq_resp_q hAθ hδwf
        have hms := Judge.eqTm_map_substTy (.wfSub_comp hwkG hθ.wf) hP.wfTy hδwf
          (.wfTm_conv (.wfTm_substTm h1 (.wfTy_substTy (.wfSub_comp hwkG hθ.wf) hP.wfTy)
            (.wfTm_conv hqG (.eqCtx_refl hGext.wfCtx) (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h1 (.wfSub_comp hwkG hθ.wf) hP.wfTy))
        have hty_m : EqTy .empty (.substTy (.ext Γ (.substTy Δ A θ))
            (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) σ₂)
            (.substTy Δ A (.comp (.ext Γ (.substTy Δ A θ)) σ₂
              (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))) :=
          .eqTy_substTy_comp h2 (.wfSub_comp hwkG hθ.wf) hP.wfTy
        have hrq' : EqTmEq .empty (.resp (.ext Γ (.substTy Δ A θ)) AwkG qG δ)
            (.qEq Γ (.substTy Δ A θ) δ)
            (.map (.ext Γ (.substTy Δ A θ)) (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) δ
              (.substTm (.ext Γ (.substTy Δ A θ))
                (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG σ₁))
            (.substTm (.ext Γ (.substTy Δ A θ))
              (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) qG σ₂)
            (.substTy (.ext Γ (.substTy Δ A θ))
              (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) σ₂) :=
          .eqTmEq_conv hrq (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans (.eqTy_substTy_comp (.wfSub_comp h2 hwkG) hθ.wf hP.wfTy)
              (.eqTy_trans (.eqTy_symm hty2) (.eqTy_symm hty_m)))
            (.eqTm_trans (.eqTm_conv (.eqTm_map_substTy hθ.wf hP.wfTy
                (wfSubEq_wkEqSub hG.wfCtx hAθ hδwf) hq1_wf) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_symm (.eqTy_substTy_comp (.wfSub_comp h2 hwkG) hθ.wf hP.wfTy)))
              (.eqTm_conv (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hP.wfTy)
                (.eqSubEq_conv (.eqSubEq_symm hbase_eq) (.eqCtx_refl .wfCtx_empty)
                  (.eqCtx_refl hD.wfCtx) (.eqSub_symm hassoc1) (.eqSub_symm hassoc2))
                (.eqTm_conv (.eqTm_symm hq1_c) (.eqCtx_refl .wfCtx_empty) hty1))
                (.eqTm_conv (.eqTm_symm hms) (.eqCtx_refl .wfCtx_empty) hty2))
                (.eqCtx_refl .wfCtx_empty)
                (.eqTy_symm (.eqTy_substTy_comp (.wfSub_comp h2 hwkG) hθ.wf hP.wfTy))))
            (.eqTm_conv (.eqTm_symm hq2_c) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty2
                (.eqTy_symm (.eqTy_substTy_comp (.wfSub_comp h2 hwkG) hθ.wf hP.wfTy))))
        exact .eqTmEq_conv (.eqTmEq_trans hrc hrq') (.eqCtx_refl .wfCtx_empty) hty_m
          (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_m))
          (.eqTm_refl (.wfTm_substTm h2 (.wfTy_substTy (.wfSub_comp hwkG hθ.wf) hP.wfTy)
            (.wfTm_conv hqG (.eqCtx_refl hGext.wfCtx) (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy))))
      have hcong := Judge.eqSubEq_extEq_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hP.wfTy)
        hq1_c hq2_c hbase_eq hresp_eq
      have hqG_c : WfTm (.ext Γ (.substTy Δ A θ)) qG
          (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) :=
        .wfTm_conv hqG (.eqCtx_refl hGext.wfCtx) (.eqTy_substTy_comp hwkG hθ.wf hP.wfTy)
      have hcong' := Judge.eqSubEq_conv hcong (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hDext.wfCtx)
        (.eqSub_symm (.eqSub_ext_comp h1 (.wfSub_comp hwkG hθ.wf) hP.wfTy hqG_c))
        (.eqSub_symm (.eqSub_ext_comp h2 (.wfSub_comp hwkG hθ.wf) hP.wfTy hqG_c))
      exact .eqSubEq_symm (.eqSubEq_conv (.eqSubEq_trans hlift_eq hcong')
        (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hDext.wfCtx) (.eqSub_symm he1) (.eqSub_symm he2))
    exact hDext.hom_resp (.wfSub_comp h1 hlift) (.wfSub_comp h2 hlift)
      (.wfSubEq_compEq hδwf (.wfSubEq_refl hlift)) he1 he2 hcomp_eq hext_hom

/-- Fiber type identity `B[liftSub σ][subSingle a] ≡ B[ext σ a]`. -/
theorem eqTy_pi_fiber_subst {Γ A B σ a} (hΓ : WfCtx Γ) (hA : WfTy Γ A)
    (hB : WfTy (.ext Γ A) B) (hσ : WfSub .empty σ Γ) (ha : WfTm .empty a (.substTy Γ A σ)) :
    EqTy .empty
      (.substTy (.ext .empty (.substTy Γ A σ))
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subSingle .empty (.substTy Γ A σ) a))
      (.substTy (.ext Γ A) B (.ext Γ A σ a)) :=
  .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty (.wfTy_substTy hσ hA) ha)
      (wfSub_liftSub .wfCtx_empty hA hσ) hB)
    (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hA))
      (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ ha) (.eqTy_refl hB))

end

end Papers.arxiv_2308_09621
