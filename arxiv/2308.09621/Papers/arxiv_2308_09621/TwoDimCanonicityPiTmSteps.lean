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

public import Papers.arxiv_2308_09621.TwoDimCanonicitySubSteps
public import Papers.arxiv_2308_09621.TwoDimPresPi

/-!
# Reducibility Steps for Dependent Function (`Π`) Terms

Proves reducibility preservation for lambda abstraction (`lam`) and application (`app`) in the
Fundamental Theorem of Two-Dimensional Type Theory (`arXiv:2308.09621`, Theorem 27).

## Main results

* `Papers.«arxiv-2308.09621».redTm_lam`: lambda abstraction preserves reducibility.
* `Papers.«arxiv-2308.09621».redTm_app`: dependent application preserves reducibility.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Lambda abstraction `.lam A B b` preserves reducibility. -/
theorem redTm_lam {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres} {b : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hb : RedTm (.ext Γ A) B (extPres G Γ A P) Q b) :
    RedTm Γ (.pi A B) G (piFam G Γ A B P Q) (.lam A B b) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hpi := Judge.wfTy_pi hA hB
  have hlam := Judge.wfTm_lam hA hB hb.wf
  have hpiFam := presentedByTyFamily_pi hG hP hQ
  have hobj : ∀ {σ}, G.obj σ → (piFiber Γ A B P Q σ).obj (.substTm Γ (.pi A B) (.lam A B b) σ) := by
    intro σ hσ
    have hσw := hG.obj_wf hσ
    have hA' := Judge.wfTy_substTy hσw hA
    have hlift := wfSub_liftSub .wfCtx_empty hA hσw
    have hB' := Judge.wfTy_substTy hlift hB
    have hb' := Judge.wfTm_substTm hlift hB hb.wf
    have hlam' : WfTm .empty (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) (.substTy Γ (.pi A B) σ) :=
      .wfTm_conv (.wfTm_lam hA' hB' hb') (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_pi_subst hσw hA hB))
    have hfib : (piFiber Γ A B P Q σ).obj
        (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) := by
      refine ⟨hlam', fun a ha ↦ ?_, fun a₁ a₂ β hβ ↦ ?_⟩
      · have haw := (hP.fiber_pres hσ).obj_wf ha
        have hty := eqTy_pi_fiber_subst hΓ hA hB hσw haw
        have hsub := wfSub_subSingle .wfCtx_empty hA' haw
        have hcomp_eq := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw haw
        have hred : EqTm .empty
            (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) a)
            (.substTm (.ext Γ A) B b (.ext Γ A σ a))
            (.substTy (.ext Γ A) B (.ext Γ A σ a)) :=
          .eqTm_trans (.eqTm_conv (.eqTm_pi_beta hA' hB' hb' haw) (.eqCtx_refl .wfCtx_empty) hty)
            (.eqTm_trans
              (.eqTm_conv (.eqTm_substTm_comp hsub hlift hB hb.wf) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hcomp_eq (.eqTy_refl hB)))
              (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_eq
                  (.eqTm_refl hb.wf)) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hcomp_eq (.eqTy_refl hB))))
        exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha)).obj_resp
          (.wfTm_conv (.wfTm_app hA' hB' (.wfTm_lam hA' hB' hb') haw)
            (.eqCtx_refl .wfCtx_empty) hty)
          (.eqTm_symm hred) (hb.obj (extPres_ext_obj hG hP hσ ha))
      · obtain ⟨ha₁, ha₂, hβw⟩ := (hP.fiber_pres hσ).hom_wf hβ
        have ha1w := (hP.fiber_pres hσ).obj_wf ha₁; have ha2w := (hP.fiber_pres hσ).obj_wf ha₂
        have hsub1 := wfSub_subSingle .wfCtx_empty hA' ha1w
        have hsub2 := wfSub_subSingle .wfCtx_empty hA' ha2w
        have hsβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha1w ha2w hβw
        have hty1 := eqTy_pi_fiber_subst hΓ hA hB hσw ha1w
        have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw ha2w
        have hce1 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw ha1w
        have hce2 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw ha2w
        have hceβ := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσw ha1w ha2w hβw
        have happ1_eq : EqTm .empty
            (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) a₁)
            (.substTm (.ext Γ A) B b (.ext Γ A σ a₁))
            (.substTy (.ext Γ A) B (.ext Γ A σ a₁)) :=
          .eqTm_trans (.eqTm_conv (.eqTm_pi_beta hA' hB' hb' ha1w) (.eqCtx_refl .wfCtx_empty) hty1)
            (.eqTm_trans
              (.eqTm_conv (.eqTm_substTm_comp hsub1 hlift hB hb.wf) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB)))
              (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce1
                  (.eqTm_refl hb.wf)) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))))
        have happ2_eq : EqTm .empty
            (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) a₂)
            (.substTm (.ext Γ A) B b (.ext Γ A σ a₂))
            (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
          .eqTm_trans (.eqTm_conv (.eqTm_pi_beta hA' hB' hb' ha2w) (.eqCtx_refl .wfCtx_empty) hty2)
            (.eqTm_trans
              (.eqTm_conv (.eqTm_substTm_comp hsub2 hlift hB hb.wf) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)))
              (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce2
                  (.eqTm_refl hb.wf)) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB))))
        have hlhs_eq : EqTm .empty
            (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
              (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                  (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) a₁))
            (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
              (.substTm (.ext Γ A) B b (.ext Γ A σ a₁)))
            (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
          .eqTm_trans
            (eqTm_map_subSingle_liftSub hΓ hA hB hσw ha1w ha2w hβw
              (.wfTm_app hA' hB' (.wfTm_lam hA' hB' hb') ha1w))
            (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
              (.eqSubEq_refl (.wfSubEq_extEq hA (.wfSubEq_refl hσw) ha1w ha2w
                (.wfTmEq_conv hβw (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA')
                  (.eqTm_symm (.eqTm_map_refl hσw hA ha1w)) (.eqTm_refl ha2w))))
              happ1_eq)
        have hstep1 := Judge.eqTmEq_appEq_refl_lam hA' hB' hb' hβw
        have hstep2 := Judge.eqTmEq_resp_subst hlift hB hb.wf hsβ
        have hstep3 := Judge.eqTmEq_resp_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqTm_refl hb.wf)
          hceβ
        have hchain : EqTmEq .empty
            (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ)))
              (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ))) a₁ a₂
              (.refl (.lam (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
                (.substTm (.ext Γ A) B b (liftSub .empty Γ A σ)))) β)
            (.resp (.ext Γ A) B b (.extEq Γ A a₁ a₂ (.refl σ) β))
            (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
              (.substTm (.ext Γ A) B b (.ext Γ A σ a₁)))
            (.substTm (.ext Γ A) B b (.ext Γ A σ a₂))
            (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) :=
          .eqTmEq_trans
            (.eqTmEq_conv hstep1 (.eqCtx_refl .wfCtx_empty) hty2
              (.eqTm_conv hlhs_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
              (.eqTm_conv happ2_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)))
            (.eqTmEq_trans
              (.eqTmEq_conv hstep2 (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB))
                (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
                  (.eqSubEq_conv hceβ (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
                    (.eqSub_symm hce1) (.eqSub_symm hce2))
                  (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce1 (.eqTm_refl hb.wf)))
                (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce2 (.eqTm_refl hb.wf)))
              (.eqTmEq_conv hstep3 (.eqCtx_refl .wfCtx_empty)
                (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσw hA ha2w) hB))
                (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
                  (.eqTm_refl (.wfTm_substTm (.wfSub_ext hσw hA ha1w) hB hb.wf)))
                (.eqTm_refl (.wfTm_substTm (.wfSub_ext hσw hA ha2w) hB hb.wf))))
        exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
          (.wfTm_conv (.wfTm_map hB' hsβ (.wfTm_app hA' hB' (.wfTm_lam hA' hB' hb') ha1w))
            (.eqCtx_refl .wfCtx_empty) hty2)
          (.wfTm_conv (.wfTm_app hA' hB' (.wfTm_lam hA' hB' hb') ha2w)
            (.eqCtx_refl .wfCtx_empty) hty2)
          (.wfTmEq_conv (.wfTmEq_appEq hA' hB' (.wfTmEq_refl (.wfTm_lam hA' hB' hb')) hβw)
            (.eqCtx_refl .wfCtx_empty) hty2
            (.eqTm_refl (.wfTm_map hB' hsβ (.wfTm_app hA' hB' (.wfTm_lam hA' hB' hb') ha1w)))
            (.eqTm_refl (.wfTm_app hA' hB' (.wfTm_lam hA' hB' hb') ha2w)))
          (.eqTm_symm hlhs_eq) (.eqTm_symm happ2_eq) (.eqTmEq_symm hchain)
          (hb.resp (extPres_extEq_refl_hom hG hP hσ hβ))
    exact (presentedByTy_piFiber hG hP hQ hσ).obj_resp
      (.wfTm_substTm hσw hpi hlam) (.eqTm_symm (.eqTm_lam_subst hσw hA hB hb.wf)) hfib
  refine ⟨hlam, fun hσ ↦ ⟨hσ, hobj hσ⟩, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
  have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
  have hA1 := Judge.wfTy_substTy h1w hA; have hA2 := Judge.wfTy_substTy h2w hA
  have hlift1 := wfSub_liftSub .wfCtx_empty hA h1w
  have hlift2 := wfSub_liftSub .wfCtx_empty hA h2w
  have hB1 := Judge.wfTy_substTy hlift1 hB; have hB2 := Judge.wfTy_substTy hlift2 hB
  have hobj1 := (hpiFam.map_obj hδ ⟨h1, hobj h1⟩).2
  have hobj2 := hobj h2
  have hf1_wf : WfTm .empty (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
      (.pi (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))) :=
    .wfTm_conv (.wfTm_map hpi hδw (.wfTm_substTm h1w hpi hlam))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h2w hA hB)
  have hf2_wf : WfTm .empty (.substTm Γ (.pi A B) (.lam A B b) σ₂)
      (.pi (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))) :=
    .wfTm_conv (.wfTm_substTm h2w hpi hlam) (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h2w hA hB)
  have hresp_wf : WfTmEq .empty (.resp Γ (.pi A B) (.lam A B b) δ)
      (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
      (.substTm Γ (.pi A B) (.lam A B b) σ₂)
      (.pi (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))) :=
    .wfTmEq_conv (.wfTmEq_resp hpi hlam hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h2w hA hB)
      (.eqTm_refl (.wfTm_map hpi hδw (.wfTm_substTm h1w hpi hlam)))
      (.eqTm_refl (.wfTm_substTm h2w hpi hlam))
  refine ⟨h2, hobj1, hobj2, .wfTmEq_resp hpi hlam hδw, fun a₁ a₂ β hβ ↦ ?_⟩
  obtain ⟨ha₁, ha₂, hβw⟩ := (hP.fiber_pres h2).hom_wf hβ
  have ha1w := (hP.fiber_pres h2).obj_wf ha₁; have ha2w := (hP.fiber_pres h2).obj_wf ha₂
  have hty1 := eqTy_pi_fiber_subst hΓ hA hB h2w ha1w
  have hty2 := eqTy_pi_fiber_subst hΓ hA hB h2w ha2w
  have hma1 : (P.fiber σ₁).obj (.map Γ A (.symm δ) a₁) := hP.map_obj (hG.hom_symm hδ) ha₁
  have hma1w := (hP.fiber_pres h1).obj_wf hma1
  have hma1_inv : EqTm .empty (.map Γ A δ (.map Γ A (.symm δ) a₁)) a₁ (.substTy Γ A σ₂) :=
    .eqTm_trans (.eqTm_symm (.eqTm_map_trans hA (.wfSubEq_symm hδw) hδw ha1w))
      (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_symm_trans hδw)
          (.eqTm_refl ha1w))
        (.eqTm_map_refl h2w hA ha1w))
  have hδ_ext : (extPres G Γ A P).hom (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁)) (.ext Γ A σ₂ a₁)
      (.extEq Γ A (.map Γ A (.symm δ) a₁) a₁ δ (.refl a₁)) :=
    extPres_extEq_hom hG hP hδ hma1
      ((hP.fiber_pres h2).hom_resp (.wfTm_map hA hδw hma1w) ha1w
        (.wfTmEq_conv (.wfTmEq_refl ha1w) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm hma1_inv) (.eqTm_refl ha1w))
        (.eqTm_symm hma1_inv) (.eqTm_refl ha1w)
        (.eqTmEq_refl (.wfTmEq_refl ha1w)) ((hP.fiber_pres h2).hom_refl ha₁))
  have hb_step1 := hb.resp hδ_ext
  have hrl := Judge.eqTmEq_appEq_resp_lam hA hB hb.wf hδw ha1w
  have hsub1 := wfSub_subSingle .wfCtx_empty hA2 ha1w
  have hsβ := wfSubEq_subEqSingle .wfCtx_empty hA2 ha1w ha2w hβw
  have hpart1_end1 : EqTm .empty
      (.map (.ext Γ A) B (.extEq Γ A (.map Γ A (.symm δ) a₁) a₁ δ (.refl a₁))
        (.substTm (.ext Γ A) B b (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁))))
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₁)) := by
    have hm_pi := Judge.eqTm_map_pi_app hA hB hδw (.wfTm_substTm h1w hpi hlam) ha1w
    have hlam1 := Judge.eqTm_lam_subst h1w hA hB hb.wf
    have hbeta1 := Judge.eqTm_pi_beta hA1 hB1 (.wfTm_substTm hlift1 hB hb.wf) hma1w
    have hce1 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA h1w hma1w
    have hty1_m := eqTy_pi_fiber_subst hΓ hA hB h1w hma1w
    have happ_eq : EqTm .empty
        (.app (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
          (.substTm Γ (.pi A B) (.lam A B b) σ₁) (.map Γ A (.symm δ) a₁))
        (.substTm (.ext Γ A) B b (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁)))
        (.substTy (.ext Γ A) B (.ext Γ A σ₁ (.map Γ A (.symm δ) a₁))) :=
      .eqTm_trans
        (.eqTm_conv (.eqTm_app_cong (.eqTy_refl hA1) (.eqTy_refl hB1)
            (.eqTm_conv hlam1 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h1w hA hB))
            (.eqTm_refl hma1w)) (.eqCtx_refl .wfCtx_empty) hty1_m)
        (.eqTm_trans (.eqTm_conv hbeta1 (.eqCtx_refl .wfCtx_empty) hty1_m)
          (.eqTm_trans
            (.eqTm_conv (.eqTm_substTm_comp (wfSub_subSingle .wfCtx_empty hA1 hma1w)
                hlift1 hB hb.wf)
              (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB)))
            (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce1
                (.eqTm_refl hb.wf)) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB)))))
    exact .eqTm_symm (.eqTm_trans hm_pi
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_refl (.wfSubEq_extEq hA hδw hma1w ha1w
          (.wfTmEq_conv (.wfTmEq_refl ha1w) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_symm hma1_inv) (.eqTm_refl ha1w))))
        happ_eq))
  have hpart1_end2 : EqTm .empty
      (.substTm (.ext Γ A) B b (.ext Γ A σ₂ a₁))
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₁)) := by
    have hlam2 := Judge.eqTm_lam_subst h2w hA hB hb.wf
    have hbeta2 := Judge.eqTm_pi_beta hA2 hB2 (.wfTm_substTm hlift2 hB hb.wf) ha1w
    have hce2 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA h2w ha1w
    exact .eqTm_symm (.eqTm_trans
      (.eqTm_conv (.eqTm_app_cong (.eqTy_refl hA2) (.eqTy_refl hB2)
          (.eqTm_conv hlam2 (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h2w hA hB))
          (.eqTm_refl ha1w)) (.eqCtx_refl .wfCtx_empty) hty1)
      (.eqTm_trans (.eqTm_conv hbeta2 (.eqCtx_refl .wfCtx_empty) hty1)
        (.eqTm_trans
          (.eqTm_conv (.eqTm_substTm_comp hsub1 hlift2 hB hb.wf) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)))
          (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce2
              (.eqTm_refl hb.wf)) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB))))))
  have hpart1 : (Q.fiber (.ext Γ A σ₂ a₁)).hom
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁)
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
      (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
        (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₁
        (.resp Γ (.pi A B) (.lam A B b) δ) (.refl a₁)) :=
    (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha₁)).hom_resp
      (.wfTm_conv (.wfTm_app hA2 hB2 hf1_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1)
      (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1)
      (.wfTmEq_conv (.wfTmEq_appEq hA2 hB2 hresp_wf (.wfTmEq_refl ha1w))
        (.eqCtx_refl .wfCtx_empty) hty1
        (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA2)) (.eqTy_refl hB2)
            (eqSubEq_subEqSingle_refl .wfCtx_empty hA2 ha1w)
            (.eqTm_refl (.wfTm_app hA2 hB2 hf1_wf ha1w)))
          (.eqTm_map_refl hsub1 hB2 (.wfTm_app hA2 hB2 hf1_wf ha1w)))
        (.eqTm_refl (.wfTm_app hA2 hB2 hf2_wf ha1w)))
      hpart1_end1 hpart1_end2 (.eqTmEq_symm hrl) hb_step1
  have hce1 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA h2w ha1w
  have hce2 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA h2w ha2w
  have hceβ := eqSubEq_subEqSingle_comp_liftSub hΓ hA h2w ha1w ha2w hβw
  have hpart1_push_raw := hQ.map_hom (extPres_extEq_refl_hom hG hP h2 hβ) hpart1
  have hm_sub_f1 := Judge.eqTm_symm (eqTm_map_subSingle_liftSub hΓ hA hB h2w ha1w ha2w hβw
    (.wfTm_app hA2 hB2 hf1_wf ha1w))
  have hm_sub_f2 := Judge.eqTm_symm (eqTm_map_subSingle_liftSub hΓ hA hB h2w ha1w ha2w hβw
    (.wfTm_app hA2 hB2 hf2_wf ha1w))
  have hmap_refl_f1 : EqTm .empty
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₁ (.refl a₁))
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁)
      (.substTy (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subSingle .empty (.substTy Γ A σ₂) a₁)) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA2)) (.eqTy_refl hB2)
        (eqSubEq_subEqSingle_refl .wfCtx_empty hA2 ha1w)
        (.eqTm_refl (.wfTm_app hA2 hB2 hf1_wf ha1w)))
      (.eqTm_map_refl hsub1 hB2 (.wfTm_app hA2 hB2 hf1_wf ha1w))
  have hme_sub : EqTmEq .empty
      (.mapEq (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ₂) β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
        (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₁
          (.resp Γ (.pi A B) (.lam A B b) δ) (.refl a₁)))
      (.mapEq (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₁ (.refl a₁))
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
        (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₁
          (.resp Γ (.pi A B) (.lam A B b) δ) (.refl a₁)))
      (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ₂) β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
      (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ₂) β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁))
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) := by
    have hα_comp : WfTmEq .empty
        (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₁
          (.resp Γ (.pi A B) (.lam A B b) δ) (.refl a₁))
        (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₁ (.refl a₁))
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
        (.substTy (.ext Γ A) B (.comp (.ext .empty (.substTy Γ A σ₂))
          (subSingle .empty (.substTy Γ A σ₂) a₁) (liftSub .empty Γ A σ₂))) :=
      .wfTmEq_conv (.wfTmEq_appEq hA2 hB2 hresp_wf (.wfTmEq_refl ha1w))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift2 hB)
        (.eqTm_refl (.wfTm_map hB2 (wfSubEq_subEqSingle .wfCtx_empty hA2 ha1w ha1w
          (.wfTmEq_refl ha1w)) (.wfTm_app hA2 hB2 hf1_wf ha1w)))
        (.eqTm_refl (.wfTm_app hA2 hB2 hf2_wf ha1w))
    have h1 := Judge.eqTmEq_mapEq_substTy hlift2 hB hsβ hα_comp
    have h2 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
      (.eqTm_conv hmap_refl_f1 (.eqCtx_refl .wfCtx_empty) hty1)
      (.eqTm_refl (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1))
      (.eqTmEq_refl (.wfTmEq_conv hα_comp (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))
        (.eqTm_refl (.wfTm_conv (.wfTm_map hB2 (wfSubEq_subEqSingle .wfCtx_empty hA2 ha1w ha1w
          (.wfTmEq_refl ha1w)) (.wfTm_app hA2 hB2 hf1_wf ha1w))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift2 hB)))
        (.eqTm_refl (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha1w)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift2 hB)))))
    exact .eqTmEq_symm (.eqTmEq_conv (.eqTmEq_trans
      (.eqTmEq_conv h1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB))
        (.eqTm_refl (.wfTm_map hB (.wfSubEq_compEq hsβ (.wfSubEq_refl hlift2))
          (.wfTm_conv (.wfTm_map hB2 (wfSubEq_subEqSingle .wfCtx_empty hA2 ha1w ha1w
            (.wfTmEq_refl ha1w)) (.wfTm_app hA2 hB2 hf1_wf ha1w))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift2 hB))))
        (.eqTm_refl (.wfTm_map hB (.wfSubEq_compEq hsβ (.wfSubEq_refl hlift2))
          (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha1w)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift2 hB))))) h2)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_ext h2w hA ha2w) hB))
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
        (.eqTm_conv hmap_refl_f1 (.eqCtx_refl .wfCtx_empty) hty1))
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
        (.eqTm_refl (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1))))
  have hpart1_push : (Q.fiber (.ext Γ A σ₂ a₂)).hom
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁))
      (.mapEq (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₁ (.refl a₁))
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
        (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₁
          (.resp Γ (.pi A B) (.lam A B b) δ) (.refl a₁))) :=
    (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha₂)).hom_resp
      (.wfTm_conv (.wfTm_map hB2 hsβ (.wfTm_app hA2 hB2 hf1_wf ha1w))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv (.wfTm_map hB2 hsβ (.wfTm_app hA2 hB2 hf2_wf ha1w))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_mapEq hB2 hsβ (.wfTmEq_appEq hA2 hB2 hresp_wf (.wfTmEq_refl ha1w)))
        (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA2)) (.eqTy_refl hB2)
          (.eqSubEq_refl hsβ) hmap_refl_f1)
        (.eqTm_refl (.wfTm_map hB2 hsβ (.wfTm_app hA2 hB2 hf2_wf ha1w))))
      hm_sub_f1 hm_sub_f2 hme_sub hpart1_push_raw
  have htr := (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha₂)).hom_trans
    hpart1_push (hobj2.2.2 a₁ a₂ β hβ)
  have htrans_app := Judge.eqTmEq_appEq_trans hA2 hB2 hresp_wf (.wfTmEq_refl hf2_wf)
    (.wfTmEq_refl ha1w) hβw
  have hcong_app := Judge.eqTmEq_appEq_cong (.eqTy_refl hA2) (.eqTy_refl hB2)
    (.eqTm_refl hf1_wf) (.eqTm_refl hf2_wf) (.eqTm_refl ha1w) (.eqTm_refl ha2w)
    (.eqTmEq_trans_id hresp_wf) (.eqTmEq_id_trans hβw)
  have hfinal_eq : EqTmEq .empty
      (.trans
        (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁))
        (.mapEq (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
          (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₁ (.refl a₁))
            (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
              (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁)
          (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
            (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₁
            (.resp Γ (.pi A B) (.lam A B b) δ) (.refl a₁)))
        (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.pi A B) (.lam A B b) σ₂) (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₂
          (.refl (.substTm Γ (.pi A B) (.lam A B b) σ₂)) β))
      (.appEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁))
        (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₁ a₂
        (.resp Γ (.pi A B) (.lam A B b) δ) β)
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂) a₁ a₂ β)
        (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) (.lam A B b) σ₁)) a₁))
      (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.pi A B) (.lam A B b) σ₂) a₂)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ a₂)) :=
    .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm htrans_app) hcong_app)
      (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA2)) (.eqTy_refl hB2)
        (eqSubEq_subEqSingle_cong .wfCtx_empty hA2 ha1w ha2w (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl hA2) (.eqTm_refl ha1w) (.eqTm_refl ha2w) (.eqTmEq_id_trans hβw))
        (.eqTm_refl (.wfTm_app hA2 hB2 hf1_wf ha1w)))
      (.eqTm_refl (.wfTm_app hA2 hB2 hf2_wf ha2w))
  exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 ha₂)).hom_resp
    (.wfTm_conv (.wfTm_map hB2 hsβ (.wfTm_app hA2 hB2 hf1_wf ha1w))
      (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha2w) (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_appEq hA2 hB2 hresp_wf hβw) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl (.wfTm_map hB2 hsβ (.wfTm_app hA2 hB2 hf1_wf ha1w)))
      (.eqTm_refl (.wfTm_app hA2 hB2 hf2_wf ha2w)))
    (.eqTm_refl (.wfTm_conv (.wfTm_map hB2 hsβ (.wfTm_app hA2 hB2 hf1_wf ha1w))
      (.eqCtx_refl .wfCtx_empty) hty2))
    (.eqTm_refl (.wfTm_conv (.wfTm_app hA2 hB2 hf2_wf ha2w) (.eqCtx_refl .wfCtx_empty) hty2))
    hfinal_eq htr

/-- Application `.app A B f a` preserves reducibility. -/
theorem redTm_app {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres} {f a : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hf : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f) (ha : RedTm Γ A G P a) :
    RedTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a)) (.app A B f a) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hGext := presentedByCtx_ext hG hP
  have hsubA := redSub_subSingle hG hP ha
  have hBa := Judge.wfTy_substTy hsubA.wf hB
  have happ := Judge.wfTm_app hA hB hf.wf ha.wf
  refine ⟨happ, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    rw [substTyFam_fiber_of_redSub hGext hQ hsubA hσ]
    rw [hQ.fiber_resp (hsubA.obj hσ) (extPres_ext_obj hG hP hσ (ha.obj hσ))
      (eqSub_comp_subSingle hΓ hA ha.wf hσw)]
    exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ (ha.obj hσ))).obj_resp
      (.wfTm_conv (.wfTm_substTm hσw hBa happ) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp hσw hsubA.wf hB)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA) (eqSub_comp_subSingle hΓ hA ha.wf hσw)
            (.eqTy_refl hB))))
      (.eqTm_symm (.eqTm_app_subst hσw hA hB hf.wf ha.wf))
      ((hf.obj hσ).2.2.1 _ (ha.obj hσ))
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    rw [substTyFam_fiber_of_redSub hGext hQ hsubA h2]
    rw [hQ.fiber_resp (hsubA.obj h2) (extPres_ext_obj hG hP h2 (ha.obj h2))
      (eqSub_comp_subSingle hΓ hA ha.wf h2w)]
    have hA1 := Judge.wfTy_substTy h1w hA; have hA2 := Judge.wfTy_substTy h2w hA
    have hlift1 := wfSub_liftSub .wfCtx_empty hA h1w
    have hlift2 := wfSub_liftSub .wfCtx_empty hA h2w
    have hB1 := Judge.wfTy_substTy hlift1 hB; have hB2 := Judge.wfTy_substTy hlift2 hB
    have hf1_wf : WfTm .empty (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) f σ₁))
        (.pi (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))) :=
      .wfTm_conv (.wfTm_map (.wfTy_pi hA hB) hδw (.wfTm_substTm h1w (.wfTy_pi hA hB) hf.wf))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h2w hA hB)
    have ha1_m := Judge.wfTm_map hA hδw (.wfTm_substTm h1w hA ha.wf)
    have ha2w := Judge.wfTm_substTm h2w hA ha.wf
    have hresp_a := Judge.wfTmEq_resp hA ha.wf hδw
    have hhom := (hf.resp hδ).2.2.2.2 _ _ _ (ha.resp hδ)
    have hty_2 := Judge.eqTy_trans (.eqTy_substTy_comp h2w hsubA.wf hB)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA) (eqSub_comp_subSingle hΓ hA ha.wf h2w) (.eqTy_refl hB))
    have hred_app2 := Judge.eqTm_app_subst h2w hA hB hf.wf ha.wf
    have hred_app1 : EqTm .empty
        (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (subEqSingle .empty (.substTy Γ A σ₂) (.map Γ A δ (.substTm Γ A a σ₁))
            (.substTm Γ A a σ₂) (.resp Γ A a δ))
          (.app (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.pi A B) δ (.substTm Γ (.pi A B) f σ₁)) (.map Γ A δ (.substTm Γ A a σ₁))))
        (.map Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) δ
          (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) (.app A B f a) σ₁))
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.substTm Γ A a σ₂))) := by
      have hm1 := Judge.eqTm_map_pi_app hA hB hδw (.wfTm_substTm h1w (.wfTy_pi hA hB) hf.wf) ha1_m
      have hm_inv : EqTm .empty (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁)))
          (.substTm Γ A a σ₁) (.substTy Γ A σ₁) :=
        .eqTm_trans (.eqTm_symm (.eqTm_map_trans hA hδw (.wfSubEq_symm hδw)
            (.wfTm_substTm h1w hA ha.wf)))
          (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_trans_symm hδw)
              (.eqTm_refl (.wfTm_substTm h1w hA ha.wf)))
            (.eqTm_map_refl h1w hA (.wfTm_substTm h1w hA ha.wf)))
      have hstep_sub := eqTm_map_subSingle_liftSub hΓ hA hB h2w ha1_m ha2w hresp_a
        (.wfTm_app hA2 hB2 hf1_wf ha1_m)
      have hma_inv2 : EqTm .empty
          (.map Γ A δ (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁))))
          (.map Γ A δ (.substTm Γ A a σ₁)) (.substTy Γ A σ₂) :=
        .eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw) hm_inv
      have h1_ext := Judge.eqSubEq_extEq_trans hA hδw (.wfSubEq_refl h2w)
        (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m) ha1_m ha2w
        (.wfTmEq_conv (.wfTmEq_refl ha1_m) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm hma_inv2) (.eqTm_refl ha1_m))
        (.wfTmEq_conv hresp_a (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_refl h2w hA ha1_m)) (.eqTm_refl ha2w))
      have hm_r := Judge.eqTmEq_mapEq_refl_sub h2w hA
        (.wfTmEq_conv (.wfTmEq_refl ha1_m) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm hma_inv2) (.eqTm_refl ha1_m))
      have htr_r : EqTmEq .empty
          (.trans (.map Γ A (.refl σ₂) (.map Γ A δ (.substTm Γ A a σ₁)))
            (.mapEq Γ A (.refl σ₂)
              (.map Γ A δ (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁))))
              (.map Γ A δ (.substTm Γ A a σ₁)) (.refl (.map Γ A δ (.substTm Γ A a σ₁))))
            (.resp Γ A a δ))
          (.resp Γ A a δ)
          (.map Γ A (.trans σ₂ δ (.refl σ₂))
            (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁))))
          (.substTm Γ A a σ₂) (.substTy Γ A σ₂) :=
        .eqTmEq_conv (.eqTmEq_trans
          (.eqTmEq_conv (.eqTmEq_trans_cong (.eqTm_map_refl h2w hA ha1_m)
              (.eqTmEq_conv hm_r (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
                (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_map hA hδw
                  (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m))))
                (.eqTm_symm (.eqTm_map_refl h2w hA ha1_m)))
              (.eqTmEq_conv (.eqTmEq_refl hresp_a) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
                (.eqTm_symm (.eqTm_map_refl h2w hA ha1_m)) (.eqTm_refl ha2w)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_trans (.eqTm_map_refl h2w hA (.wfTm_map hA hδw
              (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m))) hma_inv2) (.eqTm_refl ha2w))
          (.eqTmEq_id_trans hresp_a))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_trans_id hδw)
            hm_inv))
          (.eqTm_refl ha2w)
      have hbridge := eqSubEq_extEq_comp_subSingle hΓ hA ha.wf h1w h2w hδw hm_inv
        (.eqTm_refl ha2w)
        (.eqTmEq_conv (.eqTmEq_refl hresp_a) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm hma_inv2) (.eqTm_refl ha2w))
      have hcomp_δ : EqSubEq .empty
          (.trans (.ext Γ A σ₂ (.map Γ A δ (.substTm Γ A a σ₁)))
            (.extEq Γ A (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁)))
              (.map Γ A δ (.substTm Γ A a σ₁)) δ (.refl (.map Γ A δ (.substTm Γ A a σ₁))))
            (.extEq Γ A (.map Γ A δ (.substTm Γ A a σ₁)) (.substTm Γ A a σ₂) (.refl σ₂)
              (.resp Γ A a δ)))
          (.compEq Γ δ (.refl (subSingle Γ A a)))
          (.ext Γ A σ₁ (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁))))
          (.ext Γ A σ₂ (.substTm Γ A a σ₂)) (.ext Γ A) :=
        .eqSubEq_trans h1_ext (.eqSubEq_trans
          (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
            (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m)) (.eqTm_refl ha2w)
            (.eqSubEq_trans_id hδw) htr_r) hbridge)
      have happ1_c : EqTm .empty
          (.app (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.pi A B) f σ₁) (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁))))
          (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) (.app A B f a) σ₁)
          (.substTy (.ext Γ A) B
            (.ext Γ A σ₁ (.map Γ A (.symm δ) (.map Γ A δ (.substTm Γ A a σ₁))))) :=
        .eqTm_conv (.eqTm_trans
            (.eqTm_conv (.eqTm_app_cong (.eqTy_refl hA1) (.eqTy_refl hB1)
                (.eqTm_refl (.wfTm_conv (.wfTm_substTm h1w (.wfTy_pi hA hB) hf.wf)
                  (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h1w hA hB))) hm_inv)
              (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans (eqTy_pi_fiber_subst hΓ hA hB h1w
                  (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m))
                (.eqTy_substTy_cong (.eqCtx_refl hΓA)
                  (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h1w) hm_inv)
                  (.eqTy_refl hB))))
            (.eqTm_symm (.eqTm_app_subst h1w hA hB hf.wf ha.wf)))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h1w) (.eqTm_symm hm_inv))
            (.eqTy_refl hB))
      have hm_sub_b := Judge.eqTm_map_substTy hsubA.wf hB hδw
        (.wfTm_conv (.wfTm_substTm h1w hBa happ) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp h1w hsubA.wf hB))
      exact .eqTm_trans hstep_sub (.eqTm_trans
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
          (.eqSubEq_refl (.wfSubEq_extEq hA (.wfSubEq_refl h2w) ha1_m ha2w
            (.wfTmEq_conv hresp_a (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
              (.eqTm_symm (.eqTm_map_refl h2w hA ha1_m)) (.eqTm_refl ha2w)))) hm1)
        (.eqTm_trans
          (.eqTm_symm (.eqTm_map_trans hB
            (.wfSubEq_extEq hA hδw (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m) ha1_m
              (.wfTmEq_conv (.wfTmEq_refl ha1_m) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
                (.eqTm_symm hma_inv2) (.eqTm_refl ha1_m)))
            (.wfSubEq_extEq hA (.wfSubEq_refl h2w) ha1_m ha2w
              (.wfTmEq_conv hresp_a (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
                (.eqTm_symm (.eqTm_map_refl h2w hA ha1_m)) (.eqTm_refl ha2w)))
            (.wfTm_conv (.wfTm_app hA1 hB1 (.wfTm_conv (.wfTm_substTm h1w (.wfTy_pi hA hB) hf.wf)
                (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst h1w hA hB))
              (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m))
              (.eqCtx_refl .wfCtx_empty)
              (eqTy_pi_fiber_subst hΓ hA hB h1w (.wfTm_map hA (.wfSubEq_symm hδw) ha1_m)))))
          (.eqTm_trans
            (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_δ happ1_c)
            (.eqTm_conv (.eqTm_symm hm_sub_b) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓA) (eqSub_comp_subSingle hΓ hA ha.wf h2w)
                (.eqTy_refl hB))))))
    have hresp_eq := Judge.eqTmEq_resp_app hA hB hf.wf ha.wf hδw
    exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 (ha.obj h2))).hom_resp
      (.wfTm_conv (.wfTm_map hBa hδw (.wfTm_substTm h1w hBa happ)) (.eqCtx_refl .wfCtx_empty) hty_2)
      (.wfTm_conv (.wfTm_substTm h2w hBa happ) (.eqCtx_refl .wfCtx_empty) hty_2)
      (.wfTmEq_conv (.wfTmEq_resp hBa happ hδw) (.eqCtx_refl .wfCtx_empty) hty_2
        (.eqTm_refl (.wfTm_map hBa hδw (.wfTm_substTm h1w hBa happ)))
        (.eqTm_refl (.wfTm_substTm h2w hBa happ)))
      hred_app1 (.eqTm_symm hred_app2)
      (.eqTmEq_symm (.eqTmEq_conv hresp_eq (.eqCtx_refl .wfCtx_empty)
        (.eqTy_refl (.wfTy_substTy (.wfSub_ext h2w hA ha2w) hB))
        (.eqTm_symm hred_app1) hred_app2))
      hhom

end

end Papers.arxiv_2308_09621
