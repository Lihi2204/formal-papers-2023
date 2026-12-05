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
# Presented Dependent Function (`Π`) Type Families for 2DTT Canonicity

Constructs the presented dependent function type family `piFam` (`Π(x : A). B`) and proves its
presentation (`presentedByTy_piFiber`, `presentedByTyFamily_pi`), congruence (`piFam_eq_of_eq`),
and substitution (`substTyFam_pi`) laws for Dmitry Filippov,
*Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

## Main definitions

* `Papers.«arxiv-2308.09621».piFiber`, `piFam`: presented dependent function type family
  `⟨Π(x : A). B⟩`.

## Main results

* `Papers.«arxiv-2308.09621».presentedByTyFamily_pi`, `piFam_eq_of_eq`, `substTyFam_pi`:
  presentation, congruence, and substitution laws for `piFam`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Presented Dependent Function Type Family `Π(x : A). B` -/

/-- Fiber carrier of the presented `Π`-type family `⟨Π(x : A). B⟩` at a closed substitution `σ`. -/
@[expose]
def piFiber (Γ : RawCtx) (A B : RawTy) (P Q : TyFamPres) (σ : RawSub) : TyPres :=
  let A' := RawTy.substTy Γ A σ
  let B' := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A σ)
  { obj := fun f ↦
      WfTm .empty f (.substTy Γ (.pi A B) σ) ∧
      (∀ a, (P.fiber σ).obj a → (Q.fiber (.ext Γ A σ a)).obj (.app A' B' f a)) ∧
      (∀ a₁ a₂ β, (P.fiber σ).hom a₁ a₂ β →
        (Q.fiber (.ext Γ A σ a₂)).hom
          (.map (.ext .empty A') B' (subEqSingle .empty A' a₁ a₂ β) (.app A' B' f a₁))
          (.app A' B' f a₂)
          (.appEq A' B' f f a₁ a₂ (.refl f) β))
    hom := fun f₁ f₂ α ↦
      (WfTm .empty f₁ (.substTy Γ (.pi A B) σ) ∧
        (∀ a, (P.fiber σ).obj a → (Q.fiber (.ext Γ A σ a)).obj (.app A' B' f₁ a)) ∧
        (∀ a₁ a₂ β, (P.fiber σ).hom a₁ a₂ β →
          (Q.fiber (.ext Γ A σ a₂)).hom
            (.map (.ext .empty A') B' (subEqSingle .empty A' a₁ a₂ β) (.app A' B' f₁ a₁))
            (.app A' B' f₁ a₂)
            (.appEq A' B' f₁ f₁ a₁ a₂ (.refl f₁) β))) ∧
      (WfTm .empty f₂ (.substTy Γ (.pi A B) σ) ∧
        (∀ a, (P.fiber σ).obj a → (Q.fiber (.ext Γ A σ a)).obj (.app A' B' f₂ a)) ∧
        (∀ a₁ a₂ β, (P.fiber σ).hom a₁ a₂ β →
          (Q.fiber (.ext Γ A σ a₂)).hom
            (.map (.ext .empty A') B' (subEqSingle .empty A' a₁ a₂ β) (.app A' B' f₂ a₁))
            (.app A' B' f₂ a₂)
            (.appEq A' B' f₂ f₂ a₁ a₂ (.refl f₂) β))) ∧
      WfTmEq .empty α f₁ f₂ (.substTy Γ (.pi A B) σ) ∧
      (∀ a₁ a₂ β, (P.fiber σ).hom a₁ a₂ β →
        (Q.fiber (.ext Γ A σ a₂)).hom
          (.map (.ext .empty A') B' (subEqSingle .empty A' a₁ a₂ β) (.app A' B' f₁ a₁))
          (.app A' B' f₂ a₂)
          (.appEq A' B' f₁ f₂ a₁ a₂ α β)) }

/-- Presented type family `⟨Π(x : A). B⟩` over `G`. -/
@[expose]
def piFam (G : CtxPres) (Γ : RawCtx) (A B : RawTy) (P Q : TyFamPres) : TyFamPres :=
  (TyFamPres.mk (piFiber Γ A B P Q)).restrict G

/-- `piFiber Γ A B P Q σ` is presented by `.substTy Γ (.pi A B) σ`. -/
theorem presentedByTy_piFiber {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {σ : RawSub} (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q) (hσ : G.obj σ) :
    PresentedByTy (.substTy Γ (.pi A B) σ) (piFiber Γ A B P Q σ) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hσwf := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσwf hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσwf
  have hB' := Judge.wfTy_substTy hlift hB
  have hpi_eq := Judge.eqTy_pi_subst hσwf hA hB
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hEA' := Judge.wfCtx_ext .wfCtx_empty hA'
  have hobj_resp : ∀ {f₁ f₂}, WfTm .empty f₂ (.substTy Γ (.pi A B) σ) →
      EqTm .empty f₁ f₂ (.substTy Γ (.pi A B) σ) →
      (piFiber Γ A B P Q σ).obj f₁ → (piFiber Γ A B P Q σ).obj f₂ := by
    intro f₁ f₂ hf2 heq hf1
    have hf1' : WfTm .empty f₁ (.pi (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))) :=
      .wfTm_conv hf1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf2' : WfTm .empty f₂ (.pi (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))) :=
      .wfTm_conv hf2 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have heq' := Judge.eqTm_conv heq (.eqCtx_refl .wfCtx_empty) hpi_eq
    refine ⟨hf2, fun a ha ↦ ?_, fun a₁ a₂ β hβ ↦ ?_⟩
    · have hawf := (hP.fiber_pres hσ).obj_wf ha
      have hty := eqTy_pi_fiber_subst hΓ hA hB hσwf hawf
      exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha)).obj_resp
        (.wfTm_conv (.wfTm_app hA' hB' hf2' hawf) (.eqCtx_refl .wfCtx_empty) hty)
        (.eqTm_conv (.eqTm_app_cong (.eqTy_refl hA') (.eqTy_refl hB') heq' (.eqTm_refl hawf))
          (.eqCtx_refl .wfCtx_empty) hty)
        (hf1.2.1 a ha)
    · obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres hσ).hom_wf hβ
      have ha₁wf := (hP.fiber_pres hσ).obj_wf ha₁; have ha₂wf := (hP.fiber_pres hσ).obj_wf ha₂
      have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσwf ha₂wf
      have hsubβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha₁wf ha₂wf hβwf
      exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
        (.wfTm_conv (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf2' ha₁wf))
          (.eqCtx_refl .wfCtx_empty) hty2)
        (.wfTm_conv (.wfTm_app hA' hB' hf2' ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
        (.wfTmEq_conv (.wfTmEq_appEq hA' hB' (.wfTmEq_refl hf2') hβwf)
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf2' ha₁wf)))
          (.eqTm_refl (.wfTm_app hA' hB' hf2' ha₂wf)))
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') (.eqSubEq_refl hsubβ)
            (.eqTm_app_cong (.eqTy_refl hA') (.eqTy_refl hB') heq' (.eqTm_refl ha₁wf)))
          (.eqCtx_refl .wfCtx_empty) hty2)
        (.eqTm_conv (.eqTm_app_cong (.eqTy_refl hA') (.eqTy_refl hB') heq' (.eqTm_refl ha₂wf))
          (.eqCtx_refl .wfCtx_empty) hty2)
        (.eqTmEq_conv (.eqTmEq_appEq_cong (.eqTy_refl hA') (.eqTy_refl hB') heq' heq'
            (.eqTm_refl ha₁wf) (.eqTm_refl ha₂wf)
            (.eqTmEq_conv (.eqTmEq_refl_cong heq') (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl (.wfTy_pi hA' hB')) (.eqTm_refl hf1') (.eqTm_symm heq'))
            (.eqTmEq_refl hβwf))
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1' ha₁wf)))
          (.eqTm_refl (.wfTm_app hA' hB' hf1' ha₂wf)))
        (hf1.2.2 a₁ a₂ β hβ)
  refine ⟨.wfTy_substTy hσwf (.wfTy_pi hA hB), fun h ↦ h.1, hobj_resp,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun {f₁ f₁' f₂ f₂' α₁ α₂} h1' h2' hα2 e1 e2 eα h ↦ ?_,
    fun {f} hf ↦ ⟨hf, hf, .wfTmEq_refl hf.1, hf.2.2⟩,
    fun {f₁ f₂ α} h ↦ ?_, fun {f₁ f₂ f₃ α₁ α₂} h1 h2 ↦ ?_⟩
  · have h1'_obj := hobj_resp h1' e1 h.1
    have h2'_obj := hobj_resp h2' e2 h.2.1
    have hf1p := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf2p := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf1'p := Judge.wfTm_conv h1' (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf2'p := Judge.wfTm_conv h2' (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hα2p : WfTmEq .empty α₂ f₁' f₂' (.pi (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))) :=
      .wfTmEq_conv hα2 (.eqCtx_refl .wfCtx_empty) hpi_eq (.eqTm_refl h1') (.eqTm_refl h2')
    refine ⟨h1'_obj, h2'_obj, hα2, fun a₁ a₂ β hβ ↦ ?_⟩
    obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres hσ).hom_wf hβ
    have ha₁wf := (hP.fiber_pres hσ).obj_wf ha₁; have ha₂wf := (hP.fiber_pres hσ).obj_wf ha₂
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσwf ha₂wf
    have hsubβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha₁wf ha₂wf hβwf
    exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
      (.wfTm_conv (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1'p ha₁wf))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv (.wfTm_app hA' hB' hf2'p ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_appEq hA' hB' hα2p hβwf) (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1'p ha₁wf)))
        (.eqTm_refl (.wfTm_app hA' hB' hf2'p ha₂wf)))
      (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') (.eqSubEq_refl hsubβ)
          (.eqTm_app_cong (.eqTy_refl hA') (.eqTy_refl hB')
            (.eqTm_conv e1 (.eqCtx_refl .wfCtx_empty) hpi_eq) (.eqTm_refl ha₁wf)))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.eqTm_conv (.eqTm_app_cong (.eqTy_refl hA') (.eqTy_refl hB')
          (.eqTm_conv e2 (.eqCtx_refl .wfCtx_empty) hpi_eq) (.eqTm_refl ha₂wf))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.eqTmEq_conv (.eqTmEq_appEq_cong (.eqTy_refl hA') (.eqTy_refl hB')
          (.eqTm_conv e1 (.eqCtx_refl .wfCtx_empty) hpi_eq)
          (.eqTm_conv e2 (.eqCtx_refl .wfCtx_empty) hpi_eq)
          (.eqTm_refl ha₁wf) (.eqTm_refl ha₂wf)
          (.eqTmEq_conv eα (.eqCtx_refl .wfCtx_empty) hpi_eq
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)) (.eqTmEq_refl hβwf))
        (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf)))
        (.eqTm_refl (.wfTm_app hA' hB' hf2p ha₂wf)))
      (h.2.2.2 a₁ a₂ β hβ)
  · refine ⟨h.2.1, h.1, .wfTmEq_symm h.2.2.1, fun a₁ a₂ β hβ ↦ ?_⟩
    obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres hσ).hom_wf hβ
    have ha₁wf := (hP.fiber_pres hσ).obj_wf ha₁; have ha₂wf := (hP.fiber_pres hσ).obj_wf ha₂
    have hf1p := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf2p := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hαp : WfTmEq .empty α f₁ f₂ (.pi (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))) :=
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hty1 := eqTy_pi_fiber_subst hΓ hA hB hσwf ha₁wf
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσwf ha₂wf
    have hsubβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha₁wf ha₂wf hβwf
    have hsubβs := wfSubEq_subEqSingle .wfCtx_empty hA' ha₂wf ha₁wf (.wfTmEq_symm hβwf)
    have hstep := hQ.map_hom (extPres_extEq_refl_hom hG hP hσ hβ)
      ((hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₁)).hom_symm
        (h.2.2.2 a₂ a₁ (.symm β) ((hP.fiber_pres hσ).hom_symm hβ)))
    have hδ_eq := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσwf ha₁wf ha₂wf hβwf
    have happ_s := eqTmEq_appEq_symm .wfCtx_empty hA' hB' hf1p hf2p ha₁wf ha₂wf hαp hβwf
    have hfa21 := Judge.wfTm_app hA' hB' hf2p ha₁wf
    have hfa12 := Judge.wfTm_app hA' hB' hf1p ha₂wf
    set fa21 := RawTm.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₁
    set fa12 := RawTm.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₂
    have hmap_src : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β) fa21)
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β) fa21)
        (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ_eq)
          (.eqTm_refl (.wfTm_conv hfa21 (.eqCtx_refl .wfCtx_empty) hty1)))
        (.eqTm_conv (.eqTm_symm (.eqTm_map_substTy hlift hB hsubβ
            (.wfTm_conv hfa21 (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' ha₁wf) hlift hB))))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσwf ha₂wf) (.eqTy_refl hB)))
    have hmap_tgt : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12))
        fa12 (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) := by
      have h1 : EqTm .empty
          (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
            (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12))
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
            (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12))
          (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
        .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ_eq)
            (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsubβs hfa12) (.eqCtx_refl .wfCtx_empty) hty1)))
          (.eqTm_conv (.eqTm_symm (.eqTm_map_substTy hlift hB hsubβ
              (.wfTm_conv (.wfTm_map hB' hsubβs hfa12) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' ha₁wf) hlift hB))))
            (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA)
              (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσwf ha₂wf) (.eqTy_refl hB)))
      have h2 := eqTm_map_symm_map hEA' hB' (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hsubβs hfa12
      have hδss : EqSubEq .empty (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
          (.symm (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)))
          (subSingle .empty (.substTy Γ A σ) a₁) (subSingle .empty (.substTy Γ A σ) a₂)
          (.ext .empty (.substTy Γ A σ)) :=
        .eqSubEq_trans (eqSubEq_subEqSingle_cong .wfCtx_empty hA' ha₁wf ha₂wf
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA') (.eqTm_refl ha₁wf) (.eqTm_refl ha₂wf)
            (.eqTmEq_symm (eqTmEq_symm_symm ha₁wf ha₂wf hβwf)))
          (eqSubEq_subEqSingle_symm .wfCtx_empty hA' ha₂wf ha₁wf (.wfTmEq_symm hβwf))
      exact .eqTm_trans h1 (.eqTm_conv (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEA')
          (.eqTy_refl hB') hδss (.eqTm_refl (.wfTm_map hB' hsubβs hfa12))) h2)
        (.eqCtx_refl .wfCtx_empty) hty2)
    have hmap_eq : EqTmEq .empty
        (.mapEq (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β) fa21
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12)
          (.symm (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            f₁ f₂ a₂ a₁ α (.symm β))))
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          f₂ f₁ a₁ a₂ (.symm α) β)
        (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β) fa21)
        (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12))
        (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) := by
      have h1 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ_eq)
        (.eqTm_refl (.wfTm_conv hfa21 (.eqCtx_refl .wfCtx_empty) hty1))
        (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsubβs hfa12) (.eqCtx_refl .wfCtx_empty) hty1))
        (.eqTmEq_refl (.wfTmEq_conv (.wfTmEq_symm (.wfTmEq_appEq hA' hB' hαp (.wfTmEq_symm hβwf)))
          (.eqCtx_refl .wfCtx_empty) hty1 (.eqTm_refl hfa21)
          (.eqTm_refl (.wfTm_map hB' hsubβs hfa12))))
      have h2 := Judge.eqTmEq_mapEq_substTy hlift hB hsubβ
        (.wfTmEq_conv (.wfTmEq_symm (.wfTmEq_appEq hA' hB' hαp (.wfTmEq_symm hβwf)))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' ha₁wf) hlift hB)
          (.eqTm_refl hfa21) (.eqTm_refl (.wfTm_map hB' hsubβs hfa12)))
      have hδ_eq' : EqSubEq .empty
          (.compEq (.ext .empty (.substTy Γ A σ)) (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
            (.refl (liftSub .empty Γ A σ)))
          (.extEq Γ A a₁ a₂ (.refl σ) β)
          (.comp (.ext .empty (.substTy Γ A σ)) (subSingle .empty (.substTy Γ A σ) a₁)
            (liftSub .empty Γ A σ))
          (.comp (.ext .empty (.substTy Γ A σ)) (subSingle .empty (.substTy Γ A σ) a₂)
            (liftSub .empty Γ A σ)) (.ext Γ A) :=
        .eqSubEq_conv hδ_eq (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_symm (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσwf ha₁wf))
          (.eqSub_symm (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσwf ha₂wf))
      have h12 : EqTmEq .empty
          (.mapEq (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β) fa21
            (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12)
            (.symm (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              f₁ f₂ a₂ a₁ α (.symm β))))
          (.mapEq (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β) fa21
            (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (subEqSingle .empty (.substTy Γ A σ) a₂ a₁ (.symm β)) fa12)
            (.symm (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              f₁ f₂ a₂ a₁ α (.symm β))))
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β) fa21)
          fa12 (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
        .eqTmEq_conv (.eqTmEq_trans h1
            (.eqTmEq_conv (.eqTmEq_symm h2) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓA)
                (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσwf ha₂wf) (.eqTy_refl hB))
              (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ_eq'
                (.eqTm_refl (.wfTm_conv hfa21 (.eqCtx_refl .wfCtx_empty)
                  (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' ha₁wf) hlift hB))))
              (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ_eq'
                (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsubβs hfa12) (.eqCtx_refl .wfCtx_empty)
                  (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' ha₁wf) hlift hB))))))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσwf hA ha₂wf) hB))
          hmap_src hmap_tgt
      exact .eqTmEq_conv (.eqTmEq_trans h12
          (.eqTmEq_conv (.eqTmEq_symm happ_s) (.eqCtx_refl .wfCtx_empty) hty2
            (.eqTm_refl (.wfTm_map hB' hsubβ hfa21)) (.eqTm_refl hfa12)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσwf hA ha₂wf) hB))
        (.eqTm_symm hmap_src) (.eqTm_symm hmap_tgt)
    exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
      (.wfTm_conv (.wfTm_map hB' hsubβ hfa21) (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv hfa12 (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_appEq hA' hB' (.wfTmEq_symm hαp) hβwf) (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map hB' hsubβ hfa21)) (.eqTm_refl hfa12))
      hmap_src hmap_tgt hmap_eq hstep
  · refine ⟨h1.1, h2.2.1, .wfTmEq_trans h1.2.2.1 h2.2.2.1, fun a₁ a₂ β hβ ↦ ?_⟩
    obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres hσ).hom_wf hβ
    have ha₁wf := (hP.fiber_pres hσ).obj_wf ha₁; have ha₂wf := (hP.fiber_pres hσ).obj_wf ha₂
    have hf1p := Judge.wfTm_conv h1.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf2p := Judge.wfTm_conv h1.2.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hf3p := Judge.wfTm_conv h2.2.1.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
    have hα1p : WfTmEq .empty α₁ f₁ f₂ (.pi (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))) :=
      .wfTmEq_conv h1.2.2.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
        (.eqTm_refl h1.1.1) (.eqTm_refl h1.2.1.1)
    have hα2p : WfTmEq .empty α₂ f₂ f₃ (.pi (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))) :=
      .wfTmEq_conv h2.2.2.1 (.eqCtx_refl .wfCtx_empty) hpi_eq
        (.eqTm_refl h1.2.1.1) (.eqTm_refl h2.2.1.1)
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσwf ha₂wf
    have hsubβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha₁wf ha₂wf hβwf
    have hsubr := wfSubEq_subEqSingle .wfCtx_empty hA' ha₂wf ha₂wf (.wfTmEq_refl ha₂wf)
    have hs1 := h1.2.2.2 a₁ a₂ β hβ
    have hs2 := h2.2.2.2 a₂ a₂ (.refl a₂) ((hP.fiber_pres hσ).hom_refl ha₂)
    have hm_r : EqTm .empty
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₂ a₂ (.refl a₂))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂)
        (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
      .eqTm_conv (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB')
          (eqSubEq_subEqSingle_refl .wfCtx_empty hA' ha₂wf)
          (.eqTm_refl (.wfTm_app hA' hB' hf2p ha₂wf)))
        (.eqTm_map_refl (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hB'
          (.wfTm_app hA' hB' hf2p ha₂wf))) (.eqCtx_refl .wfCtx_empty) hty2
    have hs2' : (Q.fiber (.ext Γ A σ a₂)).hom
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₃ a₂)
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          f₂ f₃ a₂ a₂ α₂ (.refl a₂)) :=
      (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
        (.wfTm_conv (.wfTm_app hA' hB' hf2p ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
        (.wfTm_conv (.wfTm_app hA' hB' hf3p ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
        (.wfTmEq_conv (.wfTmEq_appEq hA' hB' hα2p (.wfTmEq_refl ha₂wf)) (.eqCtx_refl .wfCtx_empty)
          hty2 (.eqTm_conv hm_r (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
          (.eqTm_refl (.wfTm_app hA' hB' hf3p ha₂wf)))
        hm_r (.eqTm_refl (.wfTm_conv (.wfTm_app hA' hB' hf3p ha₂wf)
          (.eqCtx_refl .wfCtx_empty) hty2))
        (.eqTmEq_refl (.wfTmEq_conv (.wfTmEq_appEq hA' hB' hα2p (.wfTmEq_refl ha₂wf))
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB' hsubr (.wfTm_app hA' hB' hf2p ha₂wf)))
          (.eqTm_refl (.wfTm_app hA' hB' hf3p ha₂wf)))) hs2
    have htr_mem := (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_trans hs1 hs2'
    have happ_tr := Judge.eqTmEq_appEq_trans hA' hB' hα1p hα2p hβwf (.wfTmEq_refl ha₂wf)
    have hβ_tr := Judge.eqTmEq_trans_id hβwf
    have hsub_tr : EqSubEq .empty
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ (.trans a₂ β (.refl a₂)))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
        (subSingle .empty (.substTy Γ A σ) a₁) (subSingle .empty (.substTy Γ A σ) a₂)
        (.ext .empty (.substTy Γ A σ)) :=
      eqSubEq_subEqSingle_cong .wfCtx_empty hA' ha₁wf ha₂wf (.eqCtx_refl .wfCtx_empty)
        (.eqTy_refl hA') (.eqTm_refl ha₁wf) (.eqTm_refl ha₂wf) hβ_tr
    have hm_lhs : EqTm .empty
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ (.trans a₂ β (.refl a₂)))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₁))
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₁))
        (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subSingle .empty (.substTy Γ A σ) a₂)) :=
      .eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') hsub_tr
        (.eqTm_refl (.wfTm_app hA' hB' hf1p ha₁wf))
    have hmap_r1 : EqTmEq .empty
        (.mapEq (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₂ a₂ (.refl a₂))
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
            (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₁))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂)
          (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            f₁ f₂ a₁ a₂ α₁ β))
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          f₁ f₂ a₁ a₂ α₁ β)
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₁))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂)
        (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subSingle .empty (.substTy Γ A σ) a₂)) :=
      .eqTmEq_trans (.eqTmEq_conv (.eqTmEq_mapEq_cong (.eqCtx_refl hEA') (.eqTy_refl hB')
          (eqSubEq_subEqSingle_refl .wfCtx_empty hA' ha₂wf)
          (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf)))
          (.eqTm_refl (.wfTm_app hA' hB' hf2p ha₂wf))
          (.eqTmEq_refl (.wfTmEq_appEq hA' hB' hα1p hβwf)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy
          (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hB'))
        (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB')
            (eqSubEq_subEqSingle_refl .wfCtx_empty hA' ha₂wf)
            (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf))))
          (.eqTm_map_refl (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hB'
            (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf))))
        (.eqTm_conv hm_r (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)))
        (.eqTmEq_mapEq_refl_sub (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hB'
          (.wfTmEq_appEq hA' hB' hα1p hβwf))
    have htr_eq : EqTmEq .empty
        (.trans (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂)
          (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            f₁ f₂ a₁ a₂ α₁ β)
          (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            f₂ f₃ a₂ a₂ α₂ (.refl a₂)))
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          f₁ f₃ a₁ a₂ (.trans f₂ α₁ α₂) β)
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₁))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₃ a₂)
        (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) := by
      have h12 : EqTmEq .empty
          (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            f₁ f₃ a₁ a₂ (.trans f₂ α₁ α₂) β)
          (.trans (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₂ a₂)
            (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              f₁ f₂ a₁ a₂ α₁ β)
            (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              f₂ f₃ a₂ a₂ α₂ (.refl a₂)))
          (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
            (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₁ a₁))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) f₃ a₂)
          (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (subSingle .empty (.substTy Γ A σ) a₂)) :=
        .eqTmEq_trans (.eqTmEq_appEq_cong (.eqTy_refl hA') (.eqTy_refl hB')
            (.eqTm_refl hf1p) (.eqTm_refl hf3p) (.eqTm_refl ha₁wf) (.eqTm_refl ha₂wf)
            (.eqTmEq_refl (.wfTmEq_trans hα1p hα2p)) (.eqTmEq_symm hβ_tr))
          (.eqTmEq_trans (.eqTmEq_conv happ_tr (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl (.wfTy_substTy (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hB'))
              hm_lhs (.eqTm_refl (.wfTm_app hA' hB' hf3p ha₂wf)))
            (.eqTmEq_trans_cong (.eqTm_conv hm_r (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
              (.eqTmEq_conv hmap_r1 (.eqCtx_refl .wfCtx_empty)
                (.eqTy_refl (.wfTy_substTy (wfSub_subSingle .wfCtx_empty hA' ha₂wf) hB'))
                (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf)))
                (.eqTm_symm (.eqTm_conv hm_r (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))))
              (.eqTmEq_refl (.wfTmEq_appEq hA' hB' hα2p (.wfTmEq_refl ha₂wf)))))
      exact .eqTmEq_conv (.eqTmEq_symm h12) (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf)))
        (.eqTm_refl (.wfTm_app hA' hB' hf3p ha₂wf))
    exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
      (.wfTm_conv (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv (.wfTm_app hA' hB' hf3p ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_appEq hA' hB' (.wfTmEq_trans hα1p hα2p) hβwf)
        (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf)))
        (.eqTm_refl (.wfTm_app hA' hB' hf3p ha₂wf)))
      (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsubβ (.wfTm_app hA' hB' hf1p ha₁wf))
        (.eqCtx_refl .wfCtx_empty) hty2))
      (.eqTm_refl (.wfTm_conv (.wfTm_app hA' hB' hf3p ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2))
      htr_eq htr_mem

private lemma piFam_map_hom_core {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {σ₁ σ₂ : RawSub} {δ : RawSubEq} {f₁ f₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hδ : G.hom σ₁ σ₂ δ) (hα : (piFiber Γ A B P Q σ₁).hom f₁ f₂ α) :
    ∀ a₁ a₂ β, (P.fiber σ₂).hom a₁ a₂ β →
      (Q.fiber (.ext Γ A σ₂ a₂)).hom
        (.map (.ext .empty (.substTy Γ A σ₂))
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ f₁) a₁))
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ f₂) a₂)
        (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ f₁) (.map Γ (.pi A B) δ f₂) a₁ a₂
          (.mapEq Γ (.pi A B) δ f₁ f₂ α) β) := by
  intro a₁ a₂ β hβ
  obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
  obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres h2).hom_wf hβ
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
  have hA1 := Judge.wfTy_substTy hσ1 hA; have hA2 := Judge.wfTy_substTy hσ2 hA
  have hlift1 := wfSub_liftSub .wfCtx_empty hA hσ1
  have hlift2 := wfSub_liftSub .wfCtx_empty hA hσ2
  have hB1 := Judge.wfTy_substTy hlift1 hB; have hB2 := Judge.wfTy_substTy hlift2 hB
  have ha₁wf := (hP.fiber_pres h2).obj_wf ha₁; have ha₂wf := (hP.fiber_pres h2).obj_wf ha₂
  have hδs := hG.hom_symm hδ
  have hβs := hP.map_hom hδs hβ
  have ha1s := hP.map_obj hδs ha₁; have ha2s := hP.map_obj hδs ha₂
  have hinner := hα.2.2.2 _ _ _ hβs
  have hma2 : EqTm .empty (.map Γ A δ (.map Γ A (.symm δ) a₂)) a₂ (.substTy Γ A σ₂) :=
    eqTm_map_map_symm hΓ hA hσ2 hδwf ha₂wf
  have hre2 : (P.fiber σ₂).hom (.map Γ A δ (.map Γ A (.symm δ) a₂)) a₂ (.refl a₂) :=
    (hP.fiber_pres h2).hom_resp (.wfTm_map hA hδwf (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf))
      ha₂wf (.wfTmEq_conv (.wfTmEq_refl ha₂wf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm hma2) (.eqTm_refl ha₂wf))
      (.eqTm_symm hma2) (.eqTm_refl ha₂wf) (.eqTmEq_refl (.wfTmEq_refl ha₂wf))
      ((hP.fiber_pres h2).hom_refl ha₂)
  have hextδ := extPres_extEq_hom hG hP hδ ha2s hre2
  have hstep := hQ.map_hom hextδ hinner
  have hme := Judge.eqTmEq_appEq_mapEq_pi hA hB hδwf hα.2.2.1 hβwf
  have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσ2 ha₂wf
  have hf1m := Judge.wfTm_conv (.wfTm_map (.wfTy_pi hA hB) hδwf hα.1.1)
    (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσ2 hA hB)
  have hf2m := Judge.wfTm_conv (.wfTm_map (.wfTy_pi hA hB) hδwf hα.2.1.1)
    (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσ2 hA hB)
  have hsubβ := wfSubEq_subEqSingle .wfCtx_empty hA2 ha₁wf ha₂wf hβwf
  have hsubβs := wfSubEq_subEqSingle .wfCtx_empty hA1
    (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf) (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)
    (.wfTmEq_mapEq hA (.wfSubEq_symm hδwf) hβwf)
  have hf1p := Judge.wfTm_conv hα.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσ1 hA hB)
  have hf2p := Judge.wfTm_conv hα.2.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσ1 hA hB)
  have hfa1_s := Judge.wfTm_app hA1 hB1 hf1p (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)
  have hfa2_s := Judge.wfTm_app hA1 hB1 hf2p (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)
  have hδ1 := Judge.wfSubEq_extEq hA hδwf (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf) ha₁wf
    (.wfTmEq_conv (.wfTmEq_refl ha₁wf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
      (.eqTm_symm (eqTm_map_map_symm hΓ hA hσ2 hδwf ha₁wf)) (.eqTm_refl ha₁wf))
  have hδ2 := Judge.wfSubEq_extEq hA hδwf (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf) ha₂wf
    (.wfTmEq_conv (.wfTmEq_refl ha₂wf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
      (.eqTm_symm hma2) (.eqTm_refl ha₂wf))
  have hδ12_wf : WfSubEq .empty (.extEq Γ A (.map Γ A (.symm δ) a₁) a₂ δ β)
      (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁)) (.ext Γ A σ₂ a₂) (.ext Γ A) :=
    .wfSubEq_extEq hA hδwf (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf) ha₂wf
      (.wfTmEq_conv hβwf (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm (eqTm_map_map_symm hΓ hA hσ2 hδwf ha₁wf)) (.eqTm_refl ha₂wf))
  -- Identify the two compositions `extEq (refl σ₁) (mapEq (symm δ) β) ≫ extEq δ (refl a₂)`
  -- and `extEq δ (refl a₁) ≫ extEq (refl σ₂) β` with `extEq δ β`
  have hcomp_R : EqSubEq .empty
      (.trans (.ext Γ A σ₁ (.map Γ A (.symm δ) a₂))
        (.extEq Γ A (.map Γ A (.symm δ) a₁) (.map Γ A (.symm δ) a₂) (.refl σ₁)
          (.mapEq Γ A (.symm δ) a₁ a₂ β))
        (.extEq Γ A (.map Γ A (.symm δ) a₂) a₂ δ (.refl a₂)))
      (.extEq Γ A (.map Γ A (.symm δ) a₁) a₂ δ β)
      (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁)) (.ext Γ A σ₂ a₂) (.ext Γ A) := by
    have htr := Judge.eqSubEq_extEq_trans hA (.wfSubEq_refl hσ1) hδwf
      (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf) (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf) ha₂wf
      (.wfTmEq_conv (.wfTmEq_mapEq hA (.wfSubEq_symm hδwf) hβwf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_refl hA1) (.eqTm_symm (.eqTm_map_refl hσ1 hA
          (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))
        (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)))
      (.wfTmEq_conv (.wfTmEq_refl ha₂wf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm hma2) (.eqTm_refl ha₂wf))
    have hmc : EqTmEq .empty
        (.mapEq Γ A δ (.map Γ A (.refl σ₁) (.map Γ A (.symm δ) a₁))
          (.map Γ A (.symm δ) a₂) (.mapEq Γ A (.symm δ) a₁ a₂ β))
        β (.map Γ A δ (.map Γ A (.refl σ₁) (.map Γ A (.symm δ) a₁)))
        (.map Γ A δ (.map Γ A (.symm δ) a₂)) (.substTy Γ A σ₂) := by
      have hm1 := eqTm_map_map_symm hΓ hA hσ2 hδwf ha₁wf
      have hmr := Judge.eqTm_map_refl hσ1 hA (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)
      have hcan := eqTmEq_mapEq_mapEq_symm .wfCtx_empty hΓ hA hσ1 hσ2 hδwf ha₁wf ha₂wf hβwf
      have hcong := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδwf)
        hmr (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf))
        (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_mapEq hA (.wfSubEq_symm hδwf) hβwf))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA1) (.eqTm_symm hmr)
          (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)))
      exact .eqTmEq_trans hcong (.eqTmEq_conv hcan (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_trans (.eqTm_symm hm1)
          (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδwf) (.eqTm_symm hmr)))
        (.eqTm_symm hma2))
    have htm_eq : EqTmEq .empty
        (.trans (.map Γ A δ (.map Γ A (.symm δ) a₂))
          (.mapEq Γ A δ (.map Γ A (.refl σ₁) (.map Γ A (.symm δ) a₁))
            (.map Γ A (.symm δ) a₂) (.mapEq Γ A (.symm δ) a₁ a₂ β))
          (.refl a₂)) β
        (.map Γ A (.trans σ₁ (.refl σ₁) δ) (.map Γ A (.symm δ) a₁)) a₂ (.substTy Γ A σ₂) :=
      .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_trans_cong hma2 hmc
            (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_refl ha₂wf)) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl hA2) (.eqTm_symm hma2) (.eqTm_refl ha₂wf)))
          (.eqTmEq_conv (.eqTmEq_trans_id hβwf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_trans (.eqTm_symm (eqTm_map_map_symm hΓ hA hσ2 hδwf ha₁wf))
              (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδwf)
                (.eqTm_symm (.eqTm_map_refl hσ1 hA (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))))
            (.eqTm_refl ha₂wf)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_trans hA (.wfSubEq_refl hσ1) hδwf
          (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))
        (.eqTm_refl ha₂wf)
    exact .eqSubEq_trans htr (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
      (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)) (.eqTm_refl ha₂wf)
      (.eqSubEq_id_trans hδwf) htm_eq)
  have hcomp_L : EqSubEq .empty
      (.trans (.ext Γ A σ₂ a₁)
        (.extEq Γ A (.map Γ A (.symm δ) a₁) a₁ δ (.refl a₁))
        (.extEq Γ A a₁ a₂ (.refl σ₂) β))
      (.extEq Γ A (.map Γ A (.symm δ) a₁) a₂ δ β)
      (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁)) (.ext Γ A σ₂ a₂) (.ext Γ A) := by
    have htr := Judge.eqSubEq_extEq_trans hA hδwf (.wfSubEq_refl hσ2)
      (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf) ha₁wf ha₂wf
      (.wfTmEq_conv (.wfTmEq_refl ha₁wf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm (eqTm_map_map_symm hΓ hA hσ2 hδwf ha₁wf)) (.eqTm_refl ha₁wf))
      (.wfTmEq_conv hβwf (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_refl hσ2 hA ha₁wf)) (.eqTm_refl ha₂wf))
    have hmr1 := Judge.eqTm_map_refl hσ2 hA ha₁wf
    have hm1 := eqTm_map_map_symm hΓ hA hσ2 hδwf ha₁wf
    have hmap_r : EqTmEq .empty
        (.mapEq Γ A (.refl σ₂) (.map Γ A δ (.map Γ A (.symm δ) a₁)) a₁ (.refl a₁))
        (.refl a₁) (.map Γ A (.refl σ₂) (.map Γ A δ (.map Γ A (.symm δ) a₁)))
        (.map Γ A (.refl σ₂) a₁) (.substTy Γ A σ₂) :=
      .eqTmEq_conv (.eqTmEq_mapEq_refl_sub hσ2 hA (.wfTmEq_conv (.wfTmEq_refl ha₁wf)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2) (.eqTm_symm hm1) (.eqTm_refl ha₁wf)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_refl hσ2 hA (.wfTm_map hA hδwf
          (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf))))
        (.eqTm_symm hmr1)
    have htm_eq : EqTmEq .empty
        (.trans (.map Γ A (.refl σ₂) a₁)
          (.mapEq Γ A (.refl σ₂) (.map Γ A δ (.map Γ A (.symm δ) a₁)) a₁ (.refl a₁)) β)
        β (.map Γ A (.trans σ₂ δ (.refl σ₂)) (.map Γ A (.symm δ) a₁)) a₂ (.substTy Γ A σ₂) :=
      .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_trans_cong hmr1 hmap_r
          (.eqTmEq_conv (.eqTmEq_refl hβwf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_symm hmr1) (.eqTm_refl ha₂wf)))
          (.eqTmEq_conv (.eqTmEq_id_trans hβwf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_trans (.eqTm_symm hm1)
              (.eqTm_symm (.eqTm_map_refl hσ2 hA (.wfTm_map hA hδwf
                (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))))
            (.eqTm_refl ha₂wf)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_symm (.eqTm_map_trans hA hδwf (.wfSubEq_refl hσ2)
          (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))
        (.eqTm_refl ha₂wf)
    exact .eqSubEq_trans htr (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
      (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)) (.eqTm_refl ha₂wf)
      (.eqSubEq_trans_id hδwf) htm_eq)
  set fa1_s := RawTm.app (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
    f₁ (.map Γ A (.symm δ) a₁)
  set fa2_s := RawTm.app (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
    f₂ (.map Γ A (.symm δ) a₂)
  have hsrc_R : EqTm .empty
      (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₂) a₂ δ (.refl a₂))
        (.map (.ext .empty (.substTy Γ A σ₁)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
          (subEqSingle .empty (.substTy Γ A σ₁) (.map Γ A (.symm δ) a₁) (.map Γ A (.symm δ) a₂)
            (.mapEq Γ A (.symm δ) a₁ a₂ β)) fa1_s))
      (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₁) a₂ δ β) fa1_s)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) := by
    have hδs1 := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσ1
      (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf) (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)
      (.wfTmEq_mapEq hA (.wfSubEq_symm hδwf) hβwf)
    have hms := Judge.eqTm_map_substTy hlift1 hB hsubβs
      (.wfTm_conv hfa1_s (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA1
          (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)) hlift1 hB))
    have hm_in : EqTm .empty
        (.map (.ext .empty (.substTy Γ A σ₁)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
          (subEqSingle .empty (.substTy Γ A σ₁) (.map Γ A (.symm δ) a₁) (.map Γ A (.symm δ) a₂)
            (.mapEq Γ A (.symm δ) a₁ a₂ β)) fa1_s)
        (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₁) (.map Γ A (.symm δ) a₂)
          (.refl σ₁) (.mapEq Γ A (.symm δ) a₁ a₂ β)) fa1_s)
        (.substTy (.ext Γ A) B (.ext Γ A σ₁ (.map Γ A (.symm δ) a₂))) :=
      .eqTm_trans (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ1
              (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)) (.eqTy_refl hB)))
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδs1
          (.eqTm_refl (.wfTm_conv hfa1_s (.eqCtx_refl .wfCtx_empty)
            (eqTy_pi_fiber_subst hΓ hA hB hσ1 (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))))
    exact .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_refl hδ2) hm_in)
      (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hB
          (.wfSubEq_extEq hA (.wfSubEq_refl hσ1) (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)
            (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf)
            (.wfTmEq_conv (.wfTmEq_mapEq hA (.wfSubEq_symm hδwf) hβwf) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl hA1) (.eqTm_symm (.eqTm_map_refl hσ1 hA
                (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))
              (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδwf) ha₂wf))))
          hδ2 (.wfTm_conv hfa1_s (.eqCtx_refl .wfCtx_empty)
            (eqTy_pi_fiber_subst hΓ hA hB hσ1 (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))))
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_R
          (.eqTm_refl (.wfTm_conv hfa1_s (.eqCtx_refl .wfCtx_empty)
            (eqTy_pi_fiber_subst hΓ hA hB hσ1 (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf))))))
  have hsrc_L : EqTm .empty
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ f₁) a₁))
      (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₁) a₂ δ β) fa1_s)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) := by
    have hδs2 := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσ2 ha₁wf ha₂wf hβwf
    have hpi1 := Judge.eqTm_map_pi_app hA hB hδwf hα.1.1 ha₁wf
    have hms := Judge.eqTm_map_substTy hlift2 hB hsubβ
      (.wfTm_conv (.wfTm_app hA2 hB2 hf1m ha₁wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA2 ha₁wf) hlift2 hB))
    have hm1 : EqTm .empty
        (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ f₁) a₁))
        (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ₂) β)
          (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₁) a₁ δ (.refl a₁)) fa1_s))
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) :=
      .eqTm_trans (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ2 ha₂wf) (.eqTy_refl hB)))
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδs2 hpi1)
    exact .eqTm_trans hm1 (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hB hδ1
        (.wfSubEq_extEq hA (.wfSubEq_refl hσ2) ha₁wf ha₂wf
          (.wfTmEq_conv hβwf (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_symm (.eqTm_map_refl hσ2 hA ha₁wf)) (.eqTm_refl ha₂wf)))
        (.wfTm_conv hfa1_s (.eqCtx_refl .wfCtx_empty)
          (eqTy_pi_fiber_subst hΓ hA hB hσ1 (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf)))))
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_L
        (.eqTm_refl (.wfTm_conv hfa1_s (.eqCtx_refl .wfCtx_empty)
          (eqTy_pi_fiber_subst hΓ hA hB hσ1 (.wfTm_map hA (.wfSubEq_symm hδwf) ha₁wf))))))
  have htgt_eq : EqTm .empty
      (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₂) a₂ δ (.refl a₂)) fa2_s)
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ f₂) a₂)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) :=
    .eqTm_symm (.eqTm_map_pi_app hA hB hδwf hα.2.1.1 ha₂wf)
  have hme_wf : WfTmEq .empty (.appEq (.substTy Γ A σ₂)
      (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
      (.map Γ (.pi A B) δ f₁) (.map Γ (.pi A B) δ f₂) a₁ a₂ (.mapEq Γ (.pi A B) δ f₁ f₂ α) β)
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ f₁) a₁))
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ f₂) a₂)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) :=
    .wfTmEq_conv (.wfTmEq_appEq hA2 hB2
        (.wfTmEq_conv (.wfTmEq_mapEq (.wfTy_pi hA hB) hδwf hα.2.2.1) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_pi_subst hσ2 hA hB) (.eqTm_refl (.wfTm_map (.wfTy_pi hA hB) hδwf hα.1.1))
          (.eqTm_refl (.wfTm_map (.wfTy_pi hA hB) hδwf hα.2.1.1))) hβwf)
      (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl (.wfTm_map hB2 hsubβ (.wfTm_app hA2 hB2 hf1m ha₁wf)))
      (.eqTm_refl (.wfTm_app hA2 hB2 hf2m ha₂wf))
  exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha₂)).hom_resp
    (.wfTm_conv (.wfTm_map hB2 hsubβ (.wfTm_app hA2 hB2 hf1m ha₁wf))
      (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv (.wfTm_app hA2 hB2 hf2m ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
    hme_wf (.eqTm_trans hsrc_R (.eqTm_symm hsrc_L)) htgt_eq
    (.eqTmEq_conv (.eqTmEq_symm hme) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσ2 hA ha₂wf) hB))
      (.eqTm_symm hsrc_R) (.eqTm_symm htgt_eq))
    hstep

/-- `piFam G Γ A B P Q` is presented by `.pi A B`. -/
theorem presentedByTyFamily_pi {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q) :
    PresentedByTyFamily Γ G (.pi A B) (piFam G Γ A B P Q) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hpi := Judge.wfTy_pi hA hB
  have hmap_obj : ∀ {σ₁ σ₂ δ f}, G.hom σ₁ σ₂ δ → (piFiber Γ A B P Q σ₁).obj f →
      (piFiber Γ A B P Q σ₂).obj (.map Γ (.pi A B) δ f) := by
    intro σ₁ σ₂ δ f hδ hf
    obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
    have hA2 := Judge.wfTy_substTy hσ2 hA
    have hB2 := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hA hσ2) hB
    have hfm := Judge.wfTm_map hpi hδwf hf.1
    have hfm' := Judge.wfTm_conv hfm (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσ2 hA hB)
    refine ⟨hfm, fun a ha ↦ ?_, fun a₁ a₂ β hβ ↦ ?_⟩
    · have hawf := (hP.fiber_pres h2).obj_wf ha
      have ha_s := hP.map_obj (hG.hom_symm hδ) ha
      have hinner := hf.2.1 _ ha_s
      have hma := eqTm_map_map_symm hΓ hA hσ2 hδwf hawf
      have hre : (P.fiber σ₂).hom (.map Γ A δ (.map Γ A (.symm δ) a)) a (.refl a) :=
        (hP.fiber_pres h2).hom_resp (.wfTm_map hA hδwf (.wfTm_map hA (.wfSubEq_symm hδwf) hawf))
          hawf (.wfTmEq_conv (.wfTmEq_refl hawf) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_symm hma) (.eqTm_refl hawf))
          (.eqTm_symm hma) (.eqTm_refl hawf) (.eqTmEq_refl (.wfTmEq_refl hawf))
          ((hP.fiber_pres h2).hom_refl ha)
      have hstep := hQ.map_obj (extPres_extEq_hom hG hP hδ ha_s hre) hinner
      have hty := eqTy_pi_fiber_subst hΓ hA hB hσ2 hawf
      exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha)).obj_resp
        (.wfTm_conv (.wfTm_app hA2 hB2 hfm' hawf) (.eqCtx_refl .wfCtx_empty) hty)
        (.eqTm_symm (.eqTm_map_pi_app hA hB hδwf hf.1 hawf)) hstep
    · have hcore := piFam_map_hom_core hG hP hQ hδ
        ((presentedByTy_piFiber hG hP hQ h1).hom_refl hf) a₁ a₂ β hβ
      obtain ⟨ha₁, ha₂, hβwf⟩ := (hP.fiber_pres h2).hom_wf hβ
      have ha₁wf := (hP.fiber_pres h2).obj_wf ha₁; have ha₂wf := (hP.fiber_pres h2).obj_wf ha₂
      have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσ2 ha₂wf
      have hsubβ := wfSubEq_subEqSingle .wfCtx_empty hA2 ha₁wf ha₂wf hβwf
      have hmr := Judge.eqTmEq_mapEq_refl_tm hpi hδwf hf.1
      exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha₂)).hom_resp
        (.wfTm_conv (.wfTm_map hB2 hsubβ (.wfTm_app hA2 hB2 hfm' ha₁wf))
          (.eqCtx_refl .wfCtx_empty) hty2)
        (.wfTm_conv (.wfTm_app hA2 hB2 hfm' ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2)
        (.wfTmEq_conv (.wfTmEq_appEq hA2 hB2 (.wfTmEq_refl hfm') hβwf)
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB2 hsubβ (.wfTm_app hA2 hB2 hfm' ha₁wf)))
          (.eqTm_refl (.wfTm_app hA2 hB2 hfm' ha₂wf)))
        (.eqTm_refl (.wfTm_conv (.wfTm_map hB2 hsubβ (.wfTm_app hA2 hB2 hfm' ha₁wf))
          (.eqCtx_refl .wfCtx_empty) hty2))
        (.eqTm_refl (.wfTm_conv (.wfTm_app hA2 hB2 hfm' ha₂wf) (.eqCtx_refl .wfCtx_empty) hty2))
        (.eqTmEq_conv (.eqTmEq_appEq_cong (.eqTy_refl hA2) (.eqTy_refl hB2)
            (.eqTm_refl hfm') (.eqTm_refl hfm') (.eqTm_refl ha₁wf) (.eqTm_refl ha₂wf)
            (.eqTmEq_conv hmr (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσ2 hA hB)
              (.eqTm_refl hfm) (.eqTm_refl hfm))
            (.eqTmEq_refl hβwf))
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB2 hsubβ (.wfTm_app hA2 hB2 hfm' ha₁wf)))
          (.eqTm_refl (.wfTm_app hA2 hB2 hfm' ha₂wf)))
        hcore
  refine ⟨hpi, (TyFamPres.restrict_restrict G _).symm, fun {σ} hσ ↦ ?_,
    fun {σ₁ σ₂} h1 h2 heq ↦ ?_, fun {σ₁ σ₂ δ f} hδ hf ↦ ?_,
    fun {σ₁ σ₂ δ f₁ f₂ α} hδ hα ↦ ?_⟩
  · have heq : (piFam G Γ A B P Q).fiber σ = piFiber Γ A B P Q σ := by
      ext M <;> simp [piFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hσ]
    rw [heq]
    exact presentedByTy_piFiber hG hP hQ hσ
  · have hdir : ∀ {sa sb} (hsa : G.obj sa) (hsb : G.obj sb), EqSub .empty sa sb Γ →
        (∀ f, (piFiber Γ A B P Q sa).obj f → (piFiber Γ A B P Q sb).obj f) ∧
        (∀ f₁ f₂ α, (piFiber Γ A B P Q sa).hom f₁ f₂ α → (piFiber Γ A B P Q sb).hom f₁ f₂ α) := by
      intro sa sb hsa hsb he
      have hsaw := hG.obj_wf hsa; have hsbw := hG.obj_wf hsb
      have hAa := Judge.wfTy_substTy hsaw hA; have hAb := Judge.wfTy_substTy hsbw hA
      have hBa := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hA hsaw) hB
      have hBb := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hA hsbw) hB
      have hAeq : EqTy .empty (.substTy Γ A sa) (.substTy Γ A sb) :=
        .eqTy_substTy_cong (.eqCtx_refl hΓ) he (.eqTy_refl hA)
      have hBeq : EqTy (.ext .empty (.substTy Γ A sa))
          (.substTy (.ext Γ A) B (liftSub .empty Γ A sa))
          (.substTy (.ext Γ A) B (liftSub .empty Γ A sb)) :=
        .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hA))
          (eqSub_liftSub_cong .wfCtx_empty hA hsaw (.eqCtx_refl .wfCtx_empty)
            (.eqCtx_refl hΓ) (.eqTy_refl hA) he)
          (.eqTy_refl hB)
      have hPieq : EqTy .empty (.substTy Γ (.pi A B) sa) (.substTy Γ (.pi A B) sb) :=
        .eqTy_substTy_cong (.eqCtx_refl hΓ) he (.eqTy_refl hpi)
      have hPf := hP.fiber_resp hsa hsb he
      have hobj : ∀ f, (piFiber Γ A B P Q sa).obj f → (piFiber Γ A B P Q sb).obj f := by
        intro f hf
        have hfb := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty) hPieq
        have hfa' := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsaw hA hB)
        have hfb' := Judge.wfTm_conv hfb (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsbw hA hB)
        refine ⟨hfb, fun a ha ↦ ?_, fun a₁ a₂ β hβ ↦ ?_⟩
        · have ha_a : (P.fiber sa).obj a := hPf ▸ ha
          have haw_a := (hP.fiber_pres hsa).obj_wf ha_a
          have haw_b := (hP.fiber_pres hsb).obj_wf ha
          have hext_eq : EqSub .empty (.ext Γ A sa a) (.ext Γ A sb a) (.ext Γ A) :=
            .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he (.eqTm_refl haw_a)
          rw [← hQ.fiber_resp (extPres_ext_obj hG hP hsa ha_a)
            (extPres_ext_obj hG hP hsb ha) hext_eq]
          have hty_a := eqTy_pi_fiber_subst hΓ hA hB hsaw haw_a
          have hty_b := eqTy_pi_fiber_subst hΓ hA hB hsbw haw_b
          exact (hQ.fiber_pres (extPres_ext_obj hG hP hsa ha_a)).obj_resp
            (.wfTm_conv (.wfTm_app hAb hBb hfb' haw_b) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty_b (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hA))
                (.eqSub_symm hext_eq) (.eqTy_refl hB))))
            (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl haw_a))
              (.eqCtx_refl .wfCtx_empty) hty_a)
            (hf.2.1 a ha_a)
        · have hβ_a : (P.fiber sa).hom a₁ a₂ β := hPf ▸ hβ
          obtain ⟨ha1_a, ha2_a, hβw_a⟩ := (hP.fiber_pres hsa).hom_wf hβ_a
          obtain ⟨ha1_b, ha2_b, hβw_b⟩ := (hP.fiber_pres hsb).hom_wf hβ
          have haw1_a := (hP.fiber_pres hsa).obj_wf ha1_a
          have haw2_a := (hP.fiber_pres hsa).obj_wf ha2_a
          have haw1_b := (hP.fiber_pres hsb).obj_wf ha1_b
          have haw2_b := (hP.fiber_pres hsb).obj_wf ha2_b
          have hext2 : EqSub .empty (.ext Γ A sa a₂) (.ext Γ A sb a₂) (.ext Γ A) :=
            .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he (.eqTm_refl haw2_a)
          rw [← hQ.fiber_resp (extPres_ext_obj hG hP hsa ha2_a)
            (extPres_ext_obj hG hP hsb ha2_b) hext2]
          have hty2_a := eqTy_pi_fiber_subst hΓ hA hB hsaw haw2_a
          have hty2_b := eqTy_pi_fiber_subst hΓ hA hB hsbw haw2_b
          have hty_ab : EqTy .empty (.substTy (.ext Γ A) B (.ext Γ A sb a₂))
              (.substTy (.ext Γ A) B (.ext Γ A sa a₂)) :=
            .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hA)) (.eqSub_symm hext2) (.eqTy_refl hB)
          have hsub_b := wfSubEq_subEqSingle .wfCtx_empty hAb haw1_b haw2_b hβw_b
          have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hAa haw1_a haw2_a
            (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1_a) (.eqTm_refl haw2_a)
            (.eqTmEq_refl hβw_a)
          exact (hQ.fiber_pres (extPres_ext_obj hG hP hsa ha2_a)).hom_resp
            (.wfTm_conv (.wfTm_map hBb hsub_b (.wfTm_app hAb hBb hfb' haw1_b))
              (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab))
            (.wfTm_conv (.wfTm_app hAb hBb hfb' haw2_b) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty2_b hty_ab))
            (.wfTmEq_conv (.wfTmEq_appEq hAb hBb (.wfTmEq_refl hfb') hβw_b)
              (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab)
              (.eqTm_refl (.wfTm_map hBb hsub_b (.wfTm_app hAb hBb hfb' haw1_b)))
              (.eqTm_refl (.wfTm_app hAb hBb hfb' haw2_b)))
            (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
                (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl haw1_a)))
              (.eqCtx_refl .wfCtx_empty) hty2_a)
            (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl haw2_a))
              (.eqCtx_refl .wfCtx_empty) hty2_a)
            (.eqTmEq_conv (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl hfa')
                (.eqTm_refl haw1_a) (.eqTm_refl haw2_a) (.eqTmEq_refl (.wfTmEq_refl hfa'))
                (.eqTmEq_refl hβw_a)) (.eqCtx_refl .wfCtx_empty) hty2_a
              (.eqTm_refl (.wfTm_map hBa (wfSubEq_subEqSingle .wfCtx_empty hAa haw1_a haw2_a hβw_a)
                (.wfTm_app hAa hBa hfa' haw1_a)))
              (.eqTm_refl (.wfTm_app hAa hBa hfa' haw2_a)))
            (hf.2.2 a₁ a₂ β hβ_a)
      refine ⟨hobj, fun f₁ f₂ α h ↦ ⟨hobj f₁ h.1, hobj f₂ h.2.1,
        .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hPieq
          (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1), fun a₁ a₂ β hβ ↦ ?_⟩⟩
      have hβ_a : (P.fiber sa).hom a₁ a₂ β := hPf ▸ hβ
      obtain ⟨ha1_a, ha2_a, hβw_a⟩ := (hP.fiber_pres hsa).hom_wf hβ_a
      obtain ⟨ha1_b, ha2_b, hβw_b⟩ := (hP.fiber_pres hsb).hom_wf hβ
      have haw1_a := (hP.fiber_pres hsa).obj_wf ha1_a
      have haw2_a := (hP.fiber_pres hsa).obj_wf ha2_a
      have haw1_b := (hP.fiber_pres hsb).obj_wf ha1_b
      have haw2_b := (hP.fiber_pres hsb).obj_wf ha2_b
      have hext2 : EqSub .empty (.ext Γ A sa a₂) (.ext Γ A sb a₂) (.ext Γ A) :=
        .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he (.eqTm_refl haw2_a)
      rw [← hQ.fiber_resp (extPres_ext_obj hG hP hsa ha2_a)
        (extPres_ext_obj hG hP hsb ha2_b) hext2]
      have hty2_a := eqTy_pi_fiber_subst hΓ hA hB hsaw haw2_a
      have hty2_b := eqTy_pi_fiber_subst hΓ hA hB hsbw haw2_b
      have hty_ab : EqTy .empty (.substTy (.ext Γ A) B (.ext Γ A sb a₂))
          (.substTy (.ext Γ A) B (.ext Γ A sa a₂)) :=
        .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓ hA)) (.eqSub_symm hext2) (.eqTy_refl hB)
      have hf1a := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsaw hA hB)
      have hf2a := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsaw hA hB)
      have hf1b := Judge.wfTm_conv (.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) hPieq)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsbw hA hB)
      have hf2b := Judge.wfTm_conv (.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) hPieq)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsbw hA hB)
      have hαa : WfTmEq .empty α f₁ f₂ (.pi (.substTy Γ A sa)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A sa))) :=
        .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hsaw hA hB)
          (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
      have hαb : WfTmEq .empty α f₁ f₂ (.pi (.substTy Γ A sb)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A sb))) :=
        .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hPieq (.eqTy_pi_subst hsbw hA hB))
          (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
      have hsub_b := wfSubEq_subEqSingle .wfCtx_empty hAb haw1_b haw2_b hβw_b
      have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hAa haw1_a haw2_a
        (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1_a) (.eqTm_refl haw2_a)
        (.eqTmEq_refl hβw_a)
      exact (hQ.fiber_pres (extPres_ext_obj hG hP hsa ha2_a)).hom_resp
        (.wfTm_conv (.wfTm_map hBb hsub_b (.wfTm_app hAb hBb hf1b haw1_b))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab))
        (.wfTm_conv (.wfTm_app hAb hBb hf2b haw2_b) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2_b hty_ab))
        (.wfTmEq_conv (.wfTmEq_appEq hAb hBb hαb hβw_b)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab)
          (.eqTm_refl (.wfTm_map hBb hsub_b (.wfTm_app hAb hBb hf1b haw1_b)))
          (.eqTm_refl (.wfTm_app hAb hBb hf2b haw2_b)))
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
            (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf1a) (.eqTm_refl haw1_a)))
          (.eqCtx_refl .wfCtx_empty) hty2_a)
        (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf2a) (.eqTm_refl haw2_a))
          (.eqCtx_refl .wfCtx_empty) hty2_a)
        (.eqTmEq_conv (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hf1a) (.eqTm_refl hf2a)
            (.eqTm_refl haw1_a) (.eqTm_refl haw2_a) (.eqTmEq_refl hαa) (.eqTmEq_refl hβw_a))
          (.eqCtx_refl .wfCtx_empty) hty2_a
          (.eqTm_refl (.wfTm_map hBa (wfSubEq_subEqSingle .wfCtx_empty hAa haw1_a haw2_a hβw_a)
            (.wfTm_app hAa hBa hf1a haw1_a)))
          (.eqTm_refl (.wfTm_app hAa hBa hf2a haw2_a)))
        (h.2.2.2 a₁ a₂ β hβ_a)
    have hd1 := hdir h1 h2 heq
    have hd2 := hdir h2 h1 (.eqSub_symm heq)
    ext M
    · simp only [piFam, TyFamPres.restrict_fiber_obj]
      exact ⟨fun h ↦ ⟨h2, hd1.1 M h.2⟩, fun h ↦ ⟨h1, hd2.1 M h.2⟩⟩
    · simp only [piFam, TyFamPres.restrict_fiber_hom]
      exact ⟨fun h ↦ ⟨h2, hd1.2 _ _ _ h.2⟩, fun h ↦ ⟨h1, hd2.2 _ _ _ h.2⟩⟩
  · exact ⟨(hG.hom_wf hδ).2.1, hmap_obj hδ hf.2⟩
  · exact ⟨(hG.hom_wf hδ).2.1, hmap_obj hδ hα.2.1, hmap_obj hδ hα.2.2.1,
      .wfTmEq_mapEq hpi (hG.hom_wf hδ).2.2 hα.2.2.2.1,
      piFam_map_hom_core hG hP hQ hδ hα.2⟩

/-- `piFam` respects context and type definitional equalities `Γ₁ ≡ Γ₂`, `A₁ ≡ A₂`, `B₁ ≡ B₂`. -/
theorem piFam_eq_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ B₁ B₂ : RawTy} {P Q : TyFamPres}
    (hG : PresentedByCtx Γ₁ G) (hΓ₂ : WfCtx Γ₂) (hΓ : EqCtx Γ₁ Γ₂)
    (hP1 : PresentedByTyFamily Γ₁ G A₁ P) (hA₂ : WfTy Γ₂ A₂) (hA : EqTy Γ₁ A₁ A₂)
    (hQ1 : PresentedByTyFamily (.ext Γ₁ A₁) (extPres G Γ₁ A₁ P) B₁ Q)
    (hB₂ : WfTy (.ext Γ₂ A₂) B₂) (hB : EqTy (.ext Γ₁ A₁) B₁ B₂) :
    piFam G Γ₁ A₁ B₁ P Q = piFam G Γ₂ A₂ B₂ P Q := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  have hP2 := presentedByTyFamily_of_eq hG hP1 hΓ₂ hA₂ hΓ hA
  have hExtEq := extPres_eq_of_eq hG hP1 hΓ₂ hA₂ hΓ hA
  have hQ2 : PresentedByTyFamily (.ext Γ₂ A₂) (extPres G Γ₂ A₂ P) B₂ Q :=
    hExtEq ▸ presentedByTyFamily_of_eq (presentedByCtx_ext hG hP1) hQ1
      (.wfCtx_ext hΓ₂ hA₂) hB₂ (.eqCtx_ext hΓ hA) hB
  have hdir : ∀ {Γa Γb : RawCtx} {Aa Ab Ba Bb : RawTy}
      (hGa : PresentedByCtx Γa G) (hGb : PresentedByCtx Γb G)
      (hPa : PresentedByTyFamily Γa G Aa P) (hPb : PresentedByTyFamily Γb G Ab P)
      (hQa : PresentedByTyFamily (.ext Γa Aa) (extPres G Γa Aa P) Ba Q)
      (_hQb : PresentedByTyFamily (.ext Γb Ab) (extPres G Γb Ab P) Bb Q),
      EqCtx Γa Γb → EqTy Γa Aa Ab → EqTy (.ext Γa Aa) Ba Bb →
      ∀ σ, G.obj σ →
      (∀ f, (piFiber Γa Aa Ba P Q σ).obj f → (piFiber Γb Ab Bb P Q σ).obj f) ∧
      (∀ f₁ f₂ α, (piFiber Γa Aa Ba P Q σ).hom f₁ f₂ α →
        (piFiber Γb Ab Bb P Q σ).hom f₁ f₂ α) := by
    intro Γa Γb Aa Ab Ba Bb hGa hGb hPa hPb hQa _hQb eΓ eA eB σ hσ
    have hσa := hGa.obj_wf hσ; have hσb := hGb.obj_wf hσ
    have hAa' := Judge.wfTy_substTy hσa hPa.wfTy; have hAb' := Judge.wfTy_substTy hσb hPb.wfTy
    have hBa' := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hPa.wfTy hσa) hQa.wfTy
    have hBb' := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hPb.wfTy hσb) _hQb.wfTy
    have hAeq : EqTy .empty (.substTy Γa Aa σ) (.substTy Γb Ab σ) :=
      .eqTy_substTy_cong eΓ (.eqSub_refl hσa) eA
    have hBeq : EqTy (.ext .empty (.substTy Γa Aa σ))
        (.substTy (.ext Γa Aa) Ba (liftSub .empty Γa Aa σ))
        (.substTy (.ext Γb Ab) Bb (liftSub .empty Γb Ab σ)) :=
      .eqTy_substTy_cong (.eqCtx_ext eΓ eA)
        (eqSub_liftSub_cong .wfCtx_empty hPa.wfTy hσa (.eqCtx_refl .wfCtx_empty) eΓ eA
          (.eqSub_refl hσa)) eB
    have hPieq : EqTy .empty (.substTy Γa (.pi Aa Ba) σ) (.substTy Γb (.pi Ab Bb) σ) :=
      .eqTy_substTy_cong eΓ (.eqSub_refl hσa) (.eqTy_pi_cong eA eB)
    have hEeq := extPres_eq_of_eq hGa hPa hGb.wfCtx hPb.wfTy eΓ eA
    have hobj : ∀ f, (piFiber Γa Aa Ba P Q σ).obj f → (piFiber Γb Ab Bb P Q σ).obj f := by
      intro f hf
      have hfb := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty) hPieq
      have hfa' := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_pi_subst hσa hPa.wfTy hQa.wfTy)
      have hfb' := Judge.wfTm_conv hfb (.eqCtx_refl .wfCtx_empty)
        (.eqTy_pi_subst hσb hPb.wfTy _hQb.wfTy)
      refine ⟨hfb, fun a ha ↦ ?_, fun a₁ a₂ β hβ ↦ ?_⟩
      · have haw_a := (hPa.fiber_pres hσ).obj_wf ha
        have haw_b := (hPb.fiber_pres hσ).obj_wf ha
        have hext_eq : EqSub .empty (.ext Γa Aa σ a) (.ext Γb Ab σ a) (.ext Γa Aa) :=
          .eqSub_ext_cong eΓ eA (.eqSub_refl hσa) (.eqTm_refl haw_a)
        have hobj_b : (extPres G Γa Aa P).obj (.ext Γb Ab σ a) :=
          hEeq ▸ extPres_ext_obj hGb hPb hσ ha
        rw [← hQa.fiber_resp (extPres_ext_obj hGa hPa hσ ha) hobj_b hext_eq]
        have hty_a := eqTy_pi_fiber_subst hGa.wfCtx hPa.wfTy hQa.wfTy hσa haw_a
        have hty_b := eqTy_pi_fiber_subst hGb.wfCtx hPb.wfTy _hQb.wfTy hσb haw_b
        have hty_ab : EqTy .empty (.substTy (.ext Γb Ab) Bb (.ext Γb Ab σ a))
            (.substTy (.ext Γa Aa) Ba (.ext Γa Aa σ a)) :=
          .eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext eΓ eA) hext_eq eB)
        exact (hQa.fiber_pres (extPres_ext_obj hGa hPa hσ ha)).obj_resp
          (.wfTm_conv (.wfTm_app hAb' hBb' hfb' haw_b) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty_b hty_ab))
          (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl haw_a))
            (.eqCtx_refl .wfCtx_empty) hty_a)
          (hf.2.1 a ha)
      · obtain ⟨ha1, ha2, hβwa⟩ := (hPa.fiber_pres hσ).hom_wf hβ
        have hβwb := (hPb.fiber_pres hσ).hom_wf hβ |>.2.2
        have haw1_a := (hPa.fiber_pres hσ).obj_wf ha1; have haw2_a := (hPa.fiber_pres hσ).obj_wf ha2
        have haw1_b := (hPb.fiber_pres hσ).obj_wf ha1; have haw2_b := (hPb.fiber_pres hσ).obj_wf ha2
        have hext2 : EqSub .empty (.ext Γa Aa σ a₂) (.ext Γb Ab σ a₂) (.ext Γa Aa) :=
          .eqSub_ext_cong eΓ eA (.eqSub_refl hσa) (.eqTm_refl haw2_a)
        have hobj_b : (extPres G Γa Aa P).obj (.ext Γb Ab σ a₂) :=
          hEeq ▸ extPres_ext_obj hGb hPb hσ ha2
        rw [← hQa.fiber_resp (extPres_ext_obj hGa hPa hσ ha2) hobj_b hext2]
        have hty2_a := eqTy_pi_fiber_subst hGa.wfCtx hPa.wfTy hQa.wfTy hσa haw2_a
        have hty2_b := eqTy_pi_fiber_subst hGb.wfCtx hPb.wfTy _hQb.wfTy hσb haw2_b
        have hty_ab : EqTy .empty (.substTy (.ext Γb Ab) Bb (.ext Γb Ab σ a₂))
            (.substTy (.ext Γa Aa) Ba (.ext Γa Aa σ a₂)) :=
          .eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext eΓ eA) hext2 eB)
        have hsub_b := wfSubEq_subEqSingle .wfCtx_empty hAb' haw1_b haw2_b hβwb
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hAa' haw1_a haw2_a
          (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1_a) (.eqTm_refl haw2_a)
          (.eqTmEq_refl hβwa)
        exact (hQa.fiber_pres (extPres_ext_obj hGa hPa hσ ha2)).hom_resp
          (.wfTm_conv (.wfTm_map hBb' hsub_b (.wfTm_app hAb' hBb' hfb' haw1_b))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab))
          (.wfTm_conv (.wfTm_app hAb' hBb' hfb' haw2_b) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty2_b hty_ab))
          (.wfTmEq_conv (.wfTmEq_appEq hAb' hBb' (.wfTmEq_refl hfb') hβwb)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab)
            (.eqTm_refl (.wfTm_map hBb' hsub_b (.wfTm_app hAb' hBb' hfb' haw1_b)))
            (.eqTm_refl (.wfTm_app hAb' hBb' hfb' haw2_b)))
          (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
              (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl haw1_a)))
            (.eqCtx_refl .wfCtx_empty) hty2_a)
          (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl haw2_a))
            (.eqCtx_refl .wfCtx_empty) hty2_a)
          (.eqTmEq_conv (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hfa') (.eqTm_refl hfa')
              (.eqTm_refl haw1_a) (.eqTm_refl haw2_a) (.eqTmEq_refl (.wfTmEq_refl hfa'))
              (.eqTmEq_refl hβwa)) (.eqCtx_refl .wfCtx_empty) hty2_a
            (.eqTm_refl (.wfTm_map hBa' (wfSubEq_subEqSingle .wfCtx_empty hAa' haw1_a haw2_a hβwa)
              (.wfTm_app hAa' hBa' hfa' haw1_a)))
            (.eqTm_refl (.wfTm_app hAa' hBa' hfa' haw2_a)))
          (hf.2.2 a₁ a₂ β hβ)
    refine ⟨hobj, fun f₁ f₂ α h ↦ ⟨hobj f₁ h.1, hobj f₂ h.2.1,
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hPieq
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1), fun a₁ a₂ β hβ ↦ ?_⟩⟩
    obtain ⟨ha1, ha2, hβwa⟩ := (hPa.fiber_pres hσ).hom_wf hβ
    have hβwb := (hPb.fiber_pres hσ).hom_wf hβ |>.2.2
    have haw1_a := (hPa.fiber_pres hσ).obj_wf ha1; have haw2_a := (hPa.fiber_pres hσ).obj_wf ha2
    have haw1_b := (hPb.fiber_pres hσ).obj_wf ha1; have haw2_b := (hPb.fiber_pres hσ).obj_wf ha2
    have hext2 : EqSub .empty (.ext Γa Aa σ a₂) (.ext Γb Ab σ a₂) (.ext Γa Aa) :=
      .eqSub_ext_cong eΓ eA (.eqSub_refl hσa) (.eqTm_refl haw2_a)
    have hobj_b : (extPres G Γa Aa P).obj (.ext Γb Ab σ a₂) :=
      hEeq ▸ extPres_ext_obj hGb hPb hσ ha2
    rw [← hQa.fiber_resp (extPres_ext_obj hGa hPa hσ ha2) hobj_b hext2]
    have hty2_a := eqTy_pi_fiber_subst hGa.wfCtx hPa.wfTy hQa.wfTy hσa haw2_a
    have hty2_b := eqTy_pi_fiber_subst hGb.wfCtx hPb.wfTy _hQb.wfTy hσb haw2_b
    have hty_ab : EqTy .empty (.substTy (.ext Γb Ab) Bb (.ext Γb Ab σ a₂))
        (.substTy (.ext Γa Aa) Ba (.ext Γa Aa σ a₂)) :=
      .eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext eΓ eA) hext2 eB)
    have hf1a := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_pi_subst hσa hPa.wfTy hQa.wfTy)
    have hf2a := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_pi_subst hσa hPa.wfTy hQa.wfTy)
    have hf1b := Judge.wfTm_conv (.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) hPieq)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσb hPb.wfTy _hQb.wfTy)
    have hf2b := Judge.wfTm_conv (.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) hPieq)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσb hPb.wfTy _hQb.wfTy)
    have hαa : WfTmEq .empty α f₁ f₂ (.pi (.substTy Γa Aa σ)
        (.substTy (.ext Γa Aa) Ba (liftSub .empty Γa Aa σ))) :=
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσa hPa.wfTy hQa.wfTy)
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hαb : WfTmEq .empty α f₁ f₂ (.pi (.substTy Γb Ab σ)
        (.substTy (.ext Γb Ab) Bb (liftSub .empty Γb Ab σ))) :=
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans hPieq (.eqTy_pi_subst hσb hPb.wfTy _hQb.wfTy))
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hsub_b := wfSubEq_subEqSingle .wfCtx_empty hAb' haw1_b haw2_b hβwb
    have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hAa' haw1_a haw2_a
      (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1_a) (.eqTm_refl haw2_a)
      (.eqTmEq_refl hβwa)
    exact (hQa.fiber_pres (extPres_ext_obj hGa hPa hσ ha2)).hom_resp
      (.wfTm_conv (.wfTm_map hBb' hsub_b (.wfTm_app hAb' hBb' hf1b haw1_b))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab))
      (.wfTm_conv (.wfTm_app hAb' hBb' hf2b haw2_b) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans hty2_b hty_ab))
      (.wfTmEq_conv (.wfTmEq_appEq hAb' hBb' hαb hβwb)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2_b hty_ab)
        (.eqTm_refl (.wfTm_map hBb' hsub_b (.wfTm_app hAb' hBb' hf1b haw1_b)))
        (.eqTm_refl (.wfTm_app hAb' hBb' hf2b haw2_b)))
      (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
          (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf1a) (.eqTm_refl haw1_a)))
        (.eqCtx_refl .wfCtx_empty) hty2_a)
      (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf2a) (.eqTm_refl haw2_a))
        (.eqCtx_refl .wfCtx_empty) hty2_a)
      (.eqTmEq_conv (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hf1a) (.eqTm_refl hf2a)
          (.eqTm_refl haw1_a) (.eqTm_refl haw2_a) (.eqTmEq_refl hαa) (.eqTmEq_refl hβwa))
        (.eqCtx_refl .wfCtx_empty) hty2_a
        (.eqTm_refl (.wfTm_map hBa' (wfSubEq_subEqSingle .wfCtx_empty hAa' haw1_a haw2_a hβwa)
          (.wfTm_app hAa' hBa' hf1a haw1_a)))
        (.eqTm_refl (.wfTm_app hAa' hBa' hf2a haw2_a)))
      (h.2.2.2 a₁ a₂ β hβ)
  ext σ M
  · simp only [piFam, TyFamPres.restrict_fiber_obj]
    exact ⟨fun ⟨hσ, hM⟩ ↦ ⟨hσ, (hdir hG hG2 hP1 hP2 hQ1 hQ2 hΓ hA hB σ hσ).1 M hM⟩,
      fun ⟨hσ, hM⟩ ↦ ⟨hσ, (hdir hG2 hG hP2 hP1 hQ2 hQ1 (.eqCtx_symm hΓ)
        (.eqTy_conv (.eqTy_symm hA) hΓ) (.eqTy_conv (.eqTy_symm hB) (.eqCtx_ext hΓ hA)) σ hσ).1
        M hM⟩⟩
  · simp only [piFam, TyFamPres.restrict_fiber_hom]
    exact ⟨fun ⟨hσ, hα⟩ ↦ ⟨hσ, (hdir hG hG2 hP1 hP2 hQ1 hQ2 hΓ hA hB σ hσ).2 _ _ _ hα⟩,
      fun ⟨hσ, hα⟩ ↦ ⟨hσ, (hdir hG2 hG hP2 hP1 hQ2 hQ1 (.eqCtx_symm hΓ)
        (.eqTy_conv (.eqTy_symm hA) hΓ) (.eqTy_conv (.eqTy_symm hB) (.eqCtx_ext hΓ hA)) σ hσ).2
        _ _ _ hα⟩⟩

/-- Substitution law `substTyFam` distributes over `piFam` on the nose. -/
theorem substTyFam_pi {Γ Δ : RawCtx} {G D : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {θ : RawSub} (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hP : PresentedByTyFamily Δ D A P)
    (hQ : PresentedByTyFamily (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (piFam D Δ A B P Q) θ =
      piFam G Γ (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (substTyFam G Γ Δ P θ)
        (substTyFam (extPres G Γ (.substTy Δ A θ) (substTyFam G Γ Δ P θ))
          (.ext Γ (.substTy Δ A θ)) (.ext Δ A) Q (liftSub Γ Δ A θ)) := by
  have hPpi := presentedByTyFamily_pi hD hP hQ
  have hAθ := Judge.wfTy_substTy hθ.wf hP.wfTy
  have hPθ := presentedByTyFamily_substTy hG hD hP hθ
  have hGext := presentedByCtx_ext hG hPθ
  have hDext := presentedByCtx_ext hD hP
  have hlift := redSub_liftSub hG hD hP hθ
  have hBθ := Judge.wfTy_substTy hlift.wf hQ.wfTy
  set Aθ := RawTy.substTy Δ A θ
  set Bθ := RawTy.substTy (.ext Δ A) B (liftSub Γ Δ A θ)
  set Pθ := substTyFam G Γ Δ P θ
  set Qθ := substTyFam (extPres G Γ Aθ Pθ) (.ext Γ Aθ) (.ext Δ A) Q (liftSub Γ Δ A θ)
  have hfiber : ∀ {σ}, G.obj σ →
      (piFiber Δ A B P Q (.comp Γ σ θ)) = (piFiber Γ Aθ Bθ Pθ Qθ σ) := by
    intro σ hσ
    have hσw := hG.obj_wf hσ
    have hσθ := hθ.obj hσ
    have hσθw := hD.obj_wf hσθ
    have hA_R := Judge.wfTy_substTy hσw hAθ
    have hA_L := Judge.wfTy_substTy hσθw hP.wfTy
    have hB_R := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hAθ hσw) hBθ
    have hB_L := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hP.wfTy hσθw) hQ.wfTy
    have hAeq : EqTy .empty (.substTy Γ Aθ σ) (.substTy Δ A (.comp Γ σ θ)) :=
      .eqTy_substTy_comp hσw hθ.wf hP.wfTy
    have hBeq : EqTy (.ext .empty (.substTy Γ Aθ σ))
        (.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ))
        (.substTy (.ext Δ A) B (liftSub .empty Δ A (.comp Γ σ θ))) :=
      .eqTy_trans (.eqTy_substTy_comp (wfSub_liftSub .wfCtx_empty hAθ hσw) hlift.wf hQ.wfTy)
        (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
          (eqSub_comp_liftSub_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf)
          (.eqTy_refl hQ.wfTy))
    have hPieq : EqTy .empty (.substTy Γ (.pi Aθ Bθ) σ)
        (.substTy Δ (.pi A B) (.comp Γ σ θ)) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl hσw)
          (.eqTy_symm (.eqTy_pi_subst hθ.wf hP.wfTy hQ.wfTy)))
        (.eqTy_substTy_comp hσw hθ.wf (.wfTy_pi hP.wfTy hQ.wfTy))
    have hPf : Pθ.fiber σ = P.fiber (.comp Γ σ θ) := substTyFam_fiber_of_redSub hD hP hθ hσ
    have hQf : ∀ {a}, (P.fiber (.comp Γ σ θ)).obj a →
        Qθ.fiber (.ext Γ Aθ σ a) = Q.fiber (.ext Δ A (.comp Γ σ θ) a) := by
      intro a ha
      have ha' : (Pθ.fiber σ).obj a := hPf.symm ▸ ha
      have hext := extPres_ext_obj hG hPθ hσ ha'
      rw [substTyFam_fiber_of_redSub hDext hQ hlift hext]
      exact hQ.fiber_resp (hlift.obj hext) (extPres_ext_obj hD hP hσθ ha)
        (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf
          ((hPθ.fiber_pres hσ).obj_wf ha'))
    -- Reduce both directions cleanly using `eqTm_app_cong` and `eqTmEq_appEq_cong`
    have hfwd_obj : ∀ f, (piFiber Δ A B P Q (.comp Γ σ θ)).obj f →
        (piFiber Γ Aθ Bθ Pθ Qθ σ).obj f := by
      intro f hf
      have hfR := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hPieq)
      have hfRp := Judge.wfTm_conv hfR (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hAθ hBθ)
      have hfLp := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_pi_subst hσθw hP.wfTy hQ.wfTy)
      refine ⟨hfR, fun a ha ↦ ?_, fun a₁ a₂ β hβ ↦ ?_⟩
      · have haL : (P.fiber (.comp Γ σ θ)).obj a := hPf ▸ ha
        rw [hQf haL]
        have hawR := (hPθ.fiber_pres hσ).obj_wf ha
        have hawL := (hP.fiber_pres hσθ).obj_wf haL
        have htyL := eqTy_pi_fiber_subst hD.wfCtx hP.wfTy hQ.wfTy hσθw hawL
        have htyR := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw hawR
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ a))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a)) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ hawR) hlift.wf hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf hawR)
              (.eqTy_refl hQ.wfTy))
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ haL)).obj_resp
          (.wfTm_conv (.wfTm_app hA_R hB_R hfRp hawR) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans htyR htyRL))
          (.eqTm_conv (.eqTm_symm (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl hawR)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans htyR htyRL))
          (hf.2.1 a haL)
      · have hβL : (P.fiber (.comp Γ σ θ)).hom a₁ a₂ β := hPf ▸ hβ
        obtain ⟨ha1L, ha2L, hβwL⟩ := (hP.fiber_pres hσθ).hom_wf hβL
        obtain ⟨ha1R, ha2R, hβwR⟩ := (hPθ.fiber_pres hσ).hom_wf hβ
        rw [hQf ha2L]
        have haw1R := (hPθ.fiber_pres hσ).obj_wf ha1R; have haw2R := (hPθ.fiber_pres hσ).obj_wf ha2R
        have hty2R := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw haw2R
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ a₂))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a₂)) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ haw2R) hlift.wf hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf haw2R)
              (.eqTy_refl hQ.wfTy))
        have hsubR := wfSubEq_subEqSingle .wfCtx_empty hA_R haw1R haw2R hβwR
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA_R haw1R haw2R
          (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1R) (.eqTm_refl haw2R)
          (.eqTmEq_refl hβwR)
        have hm_eq : EqTm .empty
            (.map (.ext .empty (.substTy Γ Aθ σ)) (.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ))
              (subEqSingle .empty (.substTy Γ Aθ σ) a₁ a₂ β)
              (.app (.substTy Γ Aθ σ) (.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ)) f a₁))
            (.map (.ext .empty (.substTy Δ A (.comp Γ σ θ)))
              (.substTy (.ext Δ A) B (liftSub .empty Δ A (.comp Γ σ θ)))
              (subEqSingle .empty (.substTy Δ A (.comp Γ σ θ)) a₁ a₂ β)
              (.app (.substTy Δ A (.comp Γ σ θ))
                (.substTy (.ext Δ A) B (liftSub .empty Δ A (.comp Γ σ θ))) f a₁))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a₂)) :=
          .eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
              (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl haw1R)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
        have ha2_eq : EqTm .empty
            (.app (.substTy Γ Aθ σ) (.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ)) f a₂)
            (.app (.substTy Δ A (.comp Γ σ θ))
              (.substTy (.ext Δ A) B (liftSub .empty Δ A (.comp Γ σ θ))) f a₂)
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a₂)) :=
          .eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl haw2R))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ ha2L)).hom_resp
          (.wfTm_conv (.wfTm_map hB_R hsubR (.wfTm_app hA_R hB_R hfRp haw1R))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL))
          (.wfTm_conv (.wfTm_app hA_R hB_R hfRp haw2R) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty2R htyRL))
          (.wfTmEq_conv (.wfTmEq_appEq hA_R hB_R (.wfTmEq_refl hfRp) hβwR)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
            (.eqTm_refl (.wfTm_map hB_R hsubR (.wfTm_app hA_R hB_R hfRp haw1R)))
            (.eqTm_refl (.wfTm_app hA_R hB_R hfRp haw2R)))
          (.eqTm_symm hm_eq) (.eqTm_symm ha2_eq)
          (.eqTmEq_conv (.eqTmEq_symm (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hfRp)
              (.eqTm_refl hfRp) (.eqTm_refl haw1R) (.eqTm_refl haw2R)
              (.eqTmEq_refl (.wfTmEq_refl hfRp)) (.eqTmEq_refl hβwR)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
            (.eqTm_conv hm_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_trans hty2R htyRL)))
            (.eqTm_conv ha2_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_trans hty2R htyRL))))
          (hf.2.2 a₁ a₂ β hβL)
    have hbwd_obj : ∀ f, (piFiber Γ Aθ Bθ Pθ Qθ σ).obj f →
        (piFiber Δ A B P Q (.comp Γ σ θ)).obj f := by
      intro f hf
      have hfL := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty) hPieq
      have hfRp := Judge.wfTm_conv hf.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hAθ hBθ)
      have hfLp := Judge.wfTm_conv hfL (.eqCtx_refl .wfCtx_empty)
        (.eqTy_pi_subst hσθw hP.wfTy hQ.wfTy)
      refine ⟨hfL, fun a haL ↦ ?_, fun a₁ a₂ β hβL ↦ ?_⟩
      · have ha : (Pθ.fiber σ).obj a := hPf.symm ▸ haL
        have hmem := hf.2.1 a ha
        rw [hQf haL] at hmem
        have hawR := (hPθ.fiber_pres hσ).obj_wf ha
        have hawL := (hP.fiber_pres hσθ).obj_wf haL
        have htyL := eqTy_pi_fiber_subst hD.wfCtx hP.wfTy hQ.wfTy hσθw hawL
        have htyR := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw hawR
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ a))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a)) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ hawR) hlift.wf hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf hawR)
              (.eqTy_refl hQ.wfTy))
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ haL)).obj_resp
          (.wfTm_conv (.wfTm_app hA_L hB_L hfLp hawL) (.eqCtx_refl .wfCtx_empty) htyL)
          (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl hawR))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans htyR htyRL))
          hmem
      · have hβ : (Pθ.fiber σ).hom a₁ a₂ β := hPf.symm ▸ hβL
        obtain ⟨ha1L, ha2L, hβwL⟩ := (hP.fiber_pres hσθ).hom_wf hβL
        obtain ⟨ha1R, ha2R, hβwR⟩ := (hPθ.fiber_pres hσ).hom_wf hβ
        have hmem := hf.2.2 a₁ a₂ β hβ
        rw [hQf ha2L] at hmem
        have haw1R := (hPθ.fiber_pres hσ).obj_wf ha1R; have haw2R := (hPθ.fiber_pres hσ).obj_wf ha2R
        have haw1L := (hP.fiber_pres hσθ).obj_wf ha1L; have haw2L := (hP.fiber_pres hσθ).obj_wf ha2L
        have hty2L := eqTy_pi_fiber_subst hD.wfCtx hP.wfTy hQ.wfTy hσθw haw2L
        have hty2R := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw haw2R
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ a₂))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a₂)) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ haw2R) hlift.wf hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf haw2R)
              (.eqTy_refl hQ.wfTy))
        have hsubL := wfSubEq_subEqSingle .wfCtx_empty hA_L haw1L haw2L hβwL
        have hsubR := wfSubEq_subEqSingle .wfCtx_empty hA_R haw1R haw2R hβwR
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA_R haw1R haw2R
          (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1R) (.eqTm_refl haw2R)
          (.eqTmEq_refl hβwR)
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ ha2L)).hom_resp
          (.wfTm_conv (.wfTm_map hB_L hsubL (.wfTm_app hA_L hB_L hfLp haw1L))
            (.eqCtx_refl .wfCtx_empty) hty2L)
          (.wfTm_conv (.wfTm_app hA_L hB_L hfLp haw2L) (.eqCtx_refl .wfCtx_empty) hty2L)
          (.wfTmEq_conv (.wfTmEq_appEq hA_L hB_L (.wfTmEq_refl hfLp) hβwL)
            (.eqCtx_refl .wfCtx_empty) hty2L
            (.eqTm_refl (.wfTm_map hB_L hsubL (.wfTm_app hA_L hB_L hfLp haw1L)))
            (.eqTm_refl (.wfTm_app hA_L hB_L hfLp haw2L)))
          (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
              (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl haw1R)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL))
          (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl haw2R))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL))
          (.eqTmEq_conv (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hfRp) (.eqTm_refl hfRp)
              (.eqTm_refl haw1R) (.eqTm_refl haw2R) (.eqTmEq_refl (.wfTmEq_refl hfRp))
              (.eqTmEq_refl hβwR)) (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
            (.eqTm_refl (.wfTm_map hB_R hsubR (.wfTm_app hA_R hB_R hfRp haw1R)))
            (.eqTm_refl (.wfTm_app hA_R hB_R hfRp haw2R)))
          hmem
    ext f
    · exact ⟨hfwd_obj f, hbwd_obj f⟩
    · constructor
      · intro h
        have h1R := hfwd_obj _ h.1; have h2R := hfwd_obj _ h.2.1
        have hf1Rp := Judge.wfTm_conv h1R.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hAθ hBθ)
        have hf2Rp := Judge.wfTm_conv h2R.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hAθ hBθ)
        have hαR : WfTmEq .empty _ _ _ (.substTy Γ (.pi Aθ Bθ) σ) :=
          .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hPieq)
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
        have hαRp : WfTmEq .empty _ _ _ (.pi (.substTy Γ Aθ σ)
            (.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ))) :=
          .wfTmEq_conv hαR (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hAθ hBθ)
            (.eqTm_refl h1R.1) (.eqTm_refl h2R.1)
        refine ⟨h1R, h2R, hαR, fun a₁ a₂ β hβ ↦ ?_⟩
        have hβL : (P.fiber (.comp Γ σ θ)).hom a₁ a₂ β := hPf ▸ hβ
        obtain ⟨ha1L, ha2L, _⟩ := (hP.fiber_pres hσθ).hom_wf hβL
        obtain ⟨ha1R, ha2R, hβwR⟩ := (hPθ.fiber_pres hσ).hom_wf hβ
        rw [hQf ha2L]
        have haw1R := (hPθ.fiber_pres hσ).obj_wf ha1R; have haw2R := (hPθ.fiber_pres hσ).obj_wf ha2R
        have hty2R := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw haw2R
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ a₂))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a₂)) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ haw2R) hlift.wf hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf haw2R)
              (.eqTy_refl hQ.wfTy))
        have hsubR := wfSubEq_subEqSingle .wfCtx_empty hA_R haw1R haw2R hβwR
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA_R haw1R haw2R
          (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1R) (.eqTm_refl haw2R)
          (.eqTmEq_refl hβwR)
        have hm_eq := Judge.eqTm_conv
          (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
            (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf1Rp) (.eqTm_refl haw1R)))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
        have ha2_eq := Judge.eqTm_conv
          (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf2Rp) (.eqTm_refl haw2R))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ ha2L)).hom_resp
          (.wfTm_conv (.wfTm_map hB_R hsubR (.wfTm_app hA_R hB_R hf1Rp haw1R))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL))
          (.wfTm_conv (.wfTm_app hA_R hB_R hf2Rp haw2R) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty2R htyRL))
          (.wfTmEq_conv (.wfTmEq_appEq hA_R hB_R hαRp hβwR)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
            (.eqTm_refl (.wfTm_map hB_R hsubR (.wfTm_app hA_R hB_R hf1Rp haw1R)))
            (.eqTm_refl (.wfTm_app hA_R hB_R hf2Rp haw2R)))
          (.eqTm_symm hm_eq) (.eqTm_symm ha2_eq)
          (.eqTmEq_conv (.eqTmEq_symm (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hf1Rp)
              (.eqTm_refl hf2Rp) (.eqTm_refl haw1R) (.eqTm_refl haw2R)
              (.eqTmEq_refl hαRp) (.eqTmEq_refl hβwR)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
            (.eqTm_conv hm_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_trans hty2R htyRL)))
            (.eqTm_conv ha2_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (.eqTy_trans hty2R htyRL))))
          (h.2.2.2 a₁ a₂ β hβL)
      · intro h
        have h1L := hbwd_obj _ h.1; have h2L := hbwd_obj _ h.2.1
        have hf1Rp := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_pi_subst hσw hAθ hBθ)
        have hf2Rp := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_pi_subst hσw hAθ hBθ)
        have hf1Lp := Judge.wfTm_conv h1L.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_pi_subst hσθw hP.wfTy hQ.wfTy)
        have hf2Lp := Judge.wfTm_conv h2L.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_pi_subst hσθw hP.wfTy hQ.wfTy)
        have hαL : WfTmEq .empty _ _ _ (.substTy Δ (.pi A B) (.comp Γ σ θ)) :=
          .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hPieq
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
        have hαRp : WfTmEq .empty _ _ _ (.pi (.substTy Γ Aθ σ)
            (.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ))) :=
          .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hAθ hBθ)
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
        have hαLp : WfTmEq .empty _ _ _ (.pi (.substTy Δ A (.comp Γ σ θ))
            (.substTy (.ext Δ A) B (liftSub .empty Δ A (.comp Γ σ θ)))) :=
          .wfTmEq_conv hαL (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσθw hP.wfTy hQ.wfTy)
            (.eqTm_refl h1L.1) (.eqTm_refl h2L.1)
        refine ⟨h1L, h2L, hαL, fun a₁ a₂ β hβL ↦ ?_⟩
        have hβ : (Pθ.fiber σ).hom a₁ a₂ β := hPf.symm ▸ hβL
        obtain ⟨ha1L, ha2L, hβwL⟩ := (hP.fiber_pres hσθ).hom_wf hβL
        obtain ⟨ha1R, ha2R, hβwR⟩ := (hPθ.fiber_pres hσ).hom_wf hβ
        have hmem := h.2.2.2 a₁ a₂ β hβ
        rw [hQf ha2L] at hmem
        have haw1R := (hPθ.fiber_pres hσ).obj_wf ha1R; have haw2R := (hPθ.fiber_pres hσ).obj_wf ha2R
        have haw1L := (hP.fiber_pres hσθ).obj_wf ha1L; have haw2L := (hP.fiber_pres hσθ).obj_wf ha2L
        have hty2L := eqTy_pi_fiber_subst hD.wfCtx hP.wfTy hQ.wfTy hσθw haw2L
        have hty2R := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw haw2R
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ a₂))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) a₂)) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ haw2R) hlift.wf hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf haw2R)
              (.eqTy_refl hQ.wfTy))
        have hsubL := wfSubEq_subEqSingle .wfCtx_empty hA_L haw1L haw2L hβwL
        have hsubR := wfSubEq_subEqSingle .wfCtx_empty hA_R haw1R haw2R hβwR
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA_R haw1R haw2R
          (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl haw1R) (.eqTm_refl haw2R)
          (.eqTmEq_refl hβwR)
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ ha2L)).hom_resp
          (.wfTm_conv (.wfTm_map hB_L hsubL (.wfTm_app hA_L hB_L hf1Lp haw1L))
            (.eqCtx_refl .wfCtx_empty) hty2L)
          (.wfTm_conv (.wfTm_app hA_L hB_L hf2Lp haw2L) (.eqCtx_refl .wfCtx_empty) hty2L)
          (.wfTmEq_conv (.wfTmEq_appEq hA_L hB_L hαLp hβwL) (.eqCtx_refl .wfCtx_empty) hty2L
            (.eqTm_refl (.wfTm_map hB_L hsubL (.wfTm_app hA_L hB_L hf1Lp haw1L)))
            (.eqTm_refl (.wfTm_app hA_L hB_L hf2Lp haw2L)))
          (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
              (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf1Rp) (.eqTm_refl haw1R)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL))
          (.eqTm_conv (.eqTm_app_cong hAeq hBeq (.eqTm_refl hf2Rp) (.eqTm_refl haw2R))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL))
          (.eqTmEq_conv (.eqTmEq_appEq_cong hAeq hBeq (.eqTm_refl hf1Rp) (.eqTm_refl hf2Rp)
              (.eqTm_refl haw1R) (.eqTm_refl haw2R) (.eqTmEq_refl hαRp) (.eqTmEq_refl hβwR))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
            (.eqTm_refl (.wfTm_map hB_R hsubR (.wfTm_app hA_R hB_R hf1Rp haw1R)))
            (.eqTm_refl (.wfTm_app hA_R hB_R hf2Rp haw2R)))
          hmem
  ext σ M
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPpi hθ hσ] at h
      simp only [piFam, TyFamPres.restrict_fiber_obj] at h ⊢
      exact ⟨hσ, hfiber hσ ▸ h.2⟩
    · intro h
      simp only [piFam, TyFamPres.restrict_fiber_obj] at h
      rw [substTyFam_fiber_of_redSub hD hPpi hθ h.1]
      simp only [piFam, TyFamPres.restrict_fiber_obj]
      exact ⟨hθ.obj h.1, (hfiber h.1).symm ▸ h.2⟩
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPpi hθ hσ] at h
      simp only [piFam, TyFamPres.restrict_fiber_hom] at h ⊢
      exact ⟨hσ, hfiber hσ ▸ h.2⟩
    · intro h
      simp only [piFam, TyFamPres.restrict_fiber_hom] at h
      rw [substTyFam_fiber_of_redSub hD hPpi hθ h.1]
      simp only [piFam, TyFamPres.restrict_fiber_hom]
      exact ⟨hθ.obj h.1, (hfiber h.1).symm ▸ h.2⟩

end

end Papers.arxiv_2308_09621
