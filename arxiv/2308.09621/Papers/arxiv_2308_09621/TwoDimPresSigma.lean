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
# Presented Dependent Pair (`Σ`) Type Families for 2DTT Canonicity

Constructs the presented dependent pair type family `sigmaFam` (`Σ(x : A). B`) and proves its
presentation (`presentedByTy_sigmaFiber`, `presentedByTyFamily_sigma`), congruence
(`sigmaFam_eq_of_eq`), and substitution (`substTyFam_sigma`) laws for Dmitry Filippov,
*Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

## Main definitions

* `Papers.«arxiv-2308.09621».sigmaFiber`, `sigmaFam`: presented dependent pair type family
  `⟨Σ(x : A). B⟩`.

## Main results

* `Papers.«arxiv-2308.09621».presentedByTyFamily_sigma`, `sigmaFam_eq_of_eq`,
  `substTyFam_sigma`: presentation, congruence, and substitution laws for `sigmaFam`.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Fiber carrier of the presented `Σ`-type family `⟨Σ(x : A). B⟩` at a closed substitution `σ`. -/
@[expose]
def sigmaFiber (Γ : RawCtx) (A B : RawTy) (P Q : TyFamPres) (σ : RawSub) : TyPres :=
  let A' := RawTy.substTy Γ A σ
  let B' := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A σ)
  { obj := fun p ↦
      WfTm .empty p (.substTy Γ (.sigma A B) σ) ∧
      (P.fiber σ).obj (.fst A' B' p) ∧
      (Q.fiber (.ext Γ A σ (.fst A' B' p))).obj (.snd A' B' p)
    hom := fun p₁ p₂ α ↦
      (WfTm .empty p₁ (.substTy Γ (.sigma A B) σ) ∧
        (P.fiber σ).obj (.fst A' B' p₁) ∧
        (Q.fiber (.ext Γ A σ (.fst A' B' p₁))).obj (.snd A' B' p₁)) ∧
      (WfTm .empty p₂ (.substTy Γ (.sigma A B) σ) ∧
        (P.fiber σ).obj (.fst A' B' p₂) ∧
        (Q.fiber (.ext Γ A σ (.fst A' B' p₂))).obj (.snd A' B' p₂)) ∧
      WfTmEq .empty α p₁ p₂ (.substTy Γ (.sigma A B) σ) ∧
      (P.fiber σ).hom (.fst A' B' p₁) (.fst A' B' p₂) (.fstEq A' B' p₁ p₂ α) ∧
      (Q.fiber (.ext Γ A σ (.fst A' B' p₂))).hom
        (.map (.ext .empty A') B'
          (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂) (.fstEq A' B' p₁ p₂ α))
          (.snd A' B' p₁))
        (.snd A' B' p₂)
        (.sndEq A' B' p₁ p₂ α) }

/-- Presented type family `⟨Σ(x : A). B⟩` over `G`. -/
@[expose]
def sigmaFam (G : CtxPres) (Γ : RawCtx) (A B : RawTy) (P Q : TyFamPres) : TyFamPres :=
  (TyFamPres.mk (sigmaFiber Γ A B P Q)).restrict G

/-- `sigmaFiber Γ A B P Q σ` is presented by `.substTy Γ (.sigma A B) σ`. -/
theorem presentedByTy_sigmaFiber {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {σ : RawSub} (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q) (hσ : G.obj σ) :
    PresentedByTy (.substTy Γ (.sigma A B) σ) (sigmaFiber Γ A B P Q σ) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hσw := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσw hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσw
  have hB' := Judge.wfTy_substTy hlift hB
  have hsig_eq := Judge.eqTy_sigma_subst hσw hA hB
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hEA' := Judge.wfCtx_ext .wfCtx_empty hA'
  set A' := RawTy.substTy Γ A σ
  set B' := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A σ)
  have hobj_resp : ∀ {p₁ p₂}, WfTm .empty p₂ (.substTy Γ (.sigma A B) σ) →
      EqTm .empty p₁ p₂ (.substTy Γ (.sigma A B) σ) →
      (sigmaFiber Γ A B P Q σ).obj p₁ → (sigmaFiber Γ A B P Q σ).obj p₂ := by
    intro p₁ p₂ hp2 heq hp1
    have hp1s := Judge.wfTm_conv hp1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp2s := Judge.wfTm_conv hp2 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have heqs := Judge.eqTm_conv heq (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hf_eq : EqTm .empty (.fst A' B' p₁) (.fst A' B' p₂) A' :=
      .eqTm_fst_cong (.eqTy_refl hA') (.eqTy_refl hB') heqs
    have hf2 : (P.fiber σ).obj (.fst A' B' p₂) :=
      (hP.fiber_pres hσ).obj_resp (.wfTm_fst hA' hB' hp2s) hf_eq hp1.2.1
    have hext_eq : EqSub .empty (.ext Γ A σ (.fst A' B' p₁)) (.ext Γ A σ (.fst A' B' p₂))
        (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw) hf_eq
    have hty1 := eqTy_pi_fiber_subst hΓ hA hB hσw (.wfTm_fst hA' hB' hp1s)
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw (.wfTm_fst hA' hB' hp2s)
    have hs2 : (Q.fiber (.ext Γ A σ (.fst A' B' p₂))).obj (.snd A' B' p₂) := by
      rw [← hQ.fiber_resp (extPres_ext_obj hG hP hσ hp1.2.1)
        (extPres_ext_obj hG hP hσ hf2) hext_eq]
      exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ hp1.2.1)).obj_resp
        (.wfTm_conv (.wfTm_snd hA' hB' hp2s) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2 (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (.eqSub_symm hext_eq) (.eqTy_refl hB))))
        (.eqTm_conv (.eqTm_snd_cong (.eqTy_refl hA') (.eqTy_refl hB') heqs)
          (.eqCtx_refl .wfCtx_empty) hty1)
        hp1.2.2
    exact ⟨hp2, hf2, hs2⟩
  refine ⟨.wfTy_substTy hσw (.wfTy_sigma hA hB), fun h ↦ h.1, hobj_resp,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun {p₁ p₁' p₂ p₂' α₁ α₂} h1' h2' hα2 e1 e2 eα h ↦ ?_,
    fun {p} hp ↦ ?_, fun {p₁ p₂ α} h ↦ ?_, fun {p₁ p₂ p₃ α₁ α₂} h1 h2 ↦ ?_⟩
  · have h1'_obj := hobj_resp h1' e1 h.1
    have h2'_obj := hobj_resp h2' e2 h.2.1
    have hp1s := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp2s := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp1's := Judge.wfTm_conv h1' (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp2's := Judge.wfTm_conv h2' (.eqCtx_refl .wfCtx_empty) hsig_eq
    have e1s := Judge.eqTm_conv e1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have e2s := Judge.eqTm_conv e2 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hα2s : WfTmEq .empty α₂ p₁' p₂' (.sigma A' B') :=
      .wfTmEq_conv hα2 (.eqCtx_refl .wfCtx_empty) hsig_eq (.eqTm_refl h1') (.eqTm_refl h2')
    have eαs := Judge.eqTmEq_conv eα (.eqCtx_refl .wfCtx_empty) hsig_eq
      (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hf1_eq := Judge.eqTm_fst_cong (.eqTy_refl hA') (.eqTy_refl hB') e1s
    have hf2_eq := Judge.eqTm_fst_cong (.eqTy_refl hA') (.eqTy_refl hB') e2s
    have hfeq_eq := Judge.eqTmEq_fstEq_cong (.eqTy_refl hA') (.eqTy_refl hB') e1s e2s eαs
    have hfeq2 : (P.fiber σ).hom (.fst A' B' p₁') (.fst A' B' p₂') (.fstEq A' B' p₁' p₂' α₂) :=
      (hP.fiber_pres hσ).hom_resp (.wfTm_fst hA' hB' hp1's) (.wfTm_fst hA' hB' hp2's)
        (.wfTmEq_fstEq hA' hB' hα2s) hf1_eq hf2_eq hfeq_eq h.2.2.2.1
    have hext2 : EqSub .empty (.ext Γ A σ (.fst A' B' p₂)) (.ext Γ A σ (.fst A' B' p₂'))
        (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw) hf2_eq
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw (.wfTm_fst hA' hB' hp2s)
    have hty2' := eqTy_pi_fiber_subst hΓ hA hB hσw (.wfTm_fst hA' hB' hp2's)
    have hty_ba : EqTy .empty (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₂')))
        (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₂))) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hext2) (.eqTy_refl hB)
    have hsub1 := wfSubEq_subEqSingle .wfCtx_empty hA' (.wfTm_fst hA' hB' hp1s)
      (.wfTm_fst hA' hB' hp2s) (.wfTmEq_fstEq hA' hB'
        (.wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
          (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)))
    have hsub2 := wfSubEq_subEqSingle .wfCtx_empty hA' (.wfTm_fst hA' hB' hp1's)
      (.wfTm_fst hA' hB' hp2's) (.wfTmEq_fstEq hA' hB' hα2s)
    have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA' (.wfTm_fst hA' hB' hp1s)
      (.wfTm_fst hA' hB' hp2s) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA') hf1_eq hf2_eq hfeq_eq
    have hseq2 : (Q.fiber (.ext Γ A σ (.fst A' B' p₂'))).hom
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁') (.fst A' B' p₂')
          (.fstEq A' B' p₁' p₂' α₂)) (.snd A' B' p₁'))
        (.snd A' B' p₂') (.sndEq A' B' p₁' p₂' α₂) := by
      rw [← hQ.fiber_resp (extPres_ext_obj hG hP hσ h.2.1.2.1)
        (extPres_ext_obj hG hP hσ h2'_obj.2.1) hext2]
      exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ h.2.1.2.1)).hom_resp
        (.wfTm_conv (.wfTm_map hB' hsub2 (.wfTm_snd hA' hB' hp1's)) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2' hty_ba))
        (.wfTm_conv (.wfTm_snd hA' hB' hp2's) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2' hty_ba))
        (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' hα2s) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2' hty_ba)
          (.eqTm_refl (.wfTm_map hB' hsub2 (.wfTm_snd hA' hB' hp1's)))
          (.eqTm_refl (.wfTm_snd hA' hB' hp2's)))
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') hsub_eq
            (.eqTm_snd_cong (.eqTy_refl hA') (.eqTy_refl hB') e1s))
          (.eqCtx_refl .wfCtx_empty) hty2)
        (.eqTm_conv (.eqTm_snd_cong (.eqTy_refl hA') (.eqTy_refl hB') e2s)
          (.eqCtx_refl .wfCtx_empty) hty2)
        (.eqTmEq_conv (.eqTmEq_sndEq_cong (.eqTy_refl hA') (.eqTy_refl hB') e1s e2s eαs)
          (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB' hsub1 (.wfTm_snd hA' hB' hp1s)))
          (.eqTm_refl (.wfTm_snd hA' hB' hp2s)))
        h.2.2.2.2
    exact ⟨h1'_obj, h2'_obj, hα2, hfeq2, hseq2⟩
  · have hps := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hfp := Judge.wfTm_fst hA' hB' hps
    have hsp := Judge.wfTm_snd hA' hB' hps
    have hty := eqTy_pi_fiber_subst hΓ hA hB hσw hfp
    have hfr := Judge.eqTmEq_fstEq_refl hA' hB' hps
    have hsr := Judge.eqTmEq_sndEq_refl hA' hB' hps
    have hfe : (P.fiber σ).hom (.fst A' B' p) (.fst A' B' p) (.fstEq A' B' p p (.refl p)) :=
      (hP.fiber_pres hσ).hom_resp hfp hfp (.wfTmEq_fstEq hA' hB' (.wfTmEq_refl hps))
        (.eqTm_refl hfp) (.eqTm_refl hfp) (.eqTmEq_symm hfr)
        ((hP.fiber_pres hσ).hom_refl hp.2.1)
    have hsub := wfSubEq_subEqSingle .wfCtx_empty hA' hfp hfp
      (.wfTmEq_fstEq hA' hB' (.wfTmEq_refl hps))
    have hsub_r : EqSubEq .empty (subEqSingle .empty A' (.fst A' B' p) (.fst A' B' p)
        (.fstEq A' B' p p (.refl p))) (.refl (subSingle .empty A' (.fst A' B' p)))
        (subSingle .empty A' (.fst A' B' p)) (subSingle .empty A' (.fst A' B' p))
        (.ext .empty A') :=
      .eqSubEq_trans (eqSubEq_subEqSingle_cong .wfCtx_empty hA' hfp hfp
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA') (.eqTm_refl hfp) (.eqTm_refl hfp) hfr)
        (eqSubEq_subEqSingle_refl .wfCtx_empty hA' hfp)
    have hm_r : EqTm .empty (.map (.ext .empty A') B'
        (subEqSingle .empty A' (.fst A' B' p) (.fst A' B' p) (.fstEq A' B' p p (.refl p)))
        (.snd A' B' p)) (.snd A' B' p) (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p))) :=
      .eqTm_conv (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') hsub_r
          (.eqTm_refl hsp)) (.eqTm_map_refl (wfSub_subSingle .wfCtx_empty hA' hfp) hB' hsp))
        (.eqCtx_refl .wfCtx_empty) hty
    have hse : (Q.fiber (.ext Γ A σ (.fst A' B' p))).hom
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p) (.fst A' B' p)
          (.fstEq A' B' p p (.refl p))) (.snd A' B' p))
        (.snd A' B' p) (.sndEq A' B' p p (.refl p)) :=
      (hQ.fiber_pres (extPres_ext_obj hG hP hσ hp.2.1)).hom_resp
        (.wfTm_conv (.wfTm_map hB' hsub hsp) (.eqCtx_refl .wfCtx_empty) hty)
        (.wfTm_conv hsp (.eqCtx_refl .wfCtx_empty) hty)
        (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' (.wfTmEq_refl hps)) (.eqCtx_refl .wfCtx_empty) hty
          (.eqTm_refl (.wfTm_map hB' hsub hsp)) (.eqTm_refl hsp))
        (.eqTm_symm hm_r) (.eqTm_refl (.wfTm_conv hsp (.eqCtx_refl .wfCtx_empty) hty))
        (.eqTmEq_conv (.eqTmEq_symm hsr) (.eqCtx_refl .wfCtx_empty) hty
          (.eqTm_refl hsp) (.eqTm_refl hsp))
        ((hQ.fiber_pres (extPres_ext_obj hG hP hσ hp.2.1)).hom_refl hp.2.2)
    exact ⟨hp, hp, .wfTmEq_refl hp.1, hfe, hse⟩
  · have hp1s := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp2s := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hαs : WfTmEq .empty α p₁ p₂ (.sigma A' B') :=
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hf1 := Judge.wfTm_fst hA' hB' hp1s; have hf2 := Judge.wfTm_fst hA' hB' hp2s
    have hs1 := Judge.wfTm_snd hA' hB' hp1s; have hs2 := Judge.wfTm_snd hA' hB' hp2s
    have hty1 := eqTy_pi_fiber_subst hΓ hA hB hσw hf1
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw hf2
    have hfs_eq := eqTmEq_fstEq_symm hA' hB' hp1s hp2s hαs
    have hfs : (P.fiber σ).hom (.fst A' B' p₂) (.fst A' B' p₁) (.fstEq A' B' p₂ p₁ (.symm α)) :=
      (hP.fiber_pres hσ).hom_resp hf2 hf1 (.wfTmEq_fstEq hA' hB' (.wfTmEq_symm hαs))
        (.eqTm_refl hf2) (.eqTm_refl hf1) (.eqTmEq_symm hfs_eq)
        ((hP.fiber_pres hσ).hom_symm h.2.2.2.1)
    have hstep := hQ.map_hom (extPres_extEq_refl_hom hG hP hσ ((hP.fiber_pres hσ).hom_symm
      h.2.2.2.1)) ((hQ.fiber_pres (extPres_ext_obj hG hP hσ h.2.1.2.1)).hom_symm h.2.2.2.2)
    have hδ_eq := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσw hf2 hf1
      (.wfTmEq_symm (.wfTmEq_fstEq hA' hB' hαs))
    have hsub_f := wfSubEq_subEqSingle .wfCtx_empty hA' hf1 hf2 (.wfTmEq_fstEq hA' hB' hαs)
    have hsub_s := wfSubEq_subEqSingle .wfCtx_empty hA' hf2 hf1
      (.wfTmEq_symm (.wfTmEq_fstEq hA' hB' hαs))
    have hsub_fs := wfSubEq_subEqSingle .wfCtx_empty hA' hf2 hf1
      (.wfTmEq_fstEq hA' hB' (.wfTmEq_symm hαs))
    have hsub_fs_eq : EqSubEq .empty
        (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₁) (.symm (.fstEq A' B' p₁ p₂ α)))
        (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₁) (.fstEq A' B' p₂ p₁ (.symm α)))
        (subSingle .empty A' (.fst A' B' p₂)) (subSingle .empty A' (.fst A' B' p₁))
        (.ext .empty A') :=
      eqSubEq_subEqSingle_cong .wfCtx_empty hA' hf2 hf1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_refl hA') (.eqTm_refl hf2) (.eqTm_refl hf1) (.eqTmEq_symm hfs_eq)
    have hsrc : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₁) (.refl σ)
          (.symm (.fstEq A' B' p₁ p₂ α))) (.snd A' B' p₂))
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₁)
          (.fstEq A' B' p₂ p₁ (.symm α))) (.snd A' B' p₂))
        (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₁))) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ_eq)
          (.eqTm_refl (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty) hty2)))
        (.eqTm_trans (.eqTm_conv (.eqTm_symm (.eqTm_map_substTy hlift hB hsub_s
            (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf1) (.eqTy_refl hB)))
          (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') hsub_fs_eq
            (.eqTm_refl hs2)) (.eqCtx_refl .wfCtx_empty) hty1))
    have htgt : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₁) (.refl σ)
          (.symm (.fstEq A' B' p₁ p₂ α)))
          (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
            (.fstEq A' B' p₁ p₂ α)) (.snd A' B' p₁)))
        (.snd A' B' p₁) (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₁))) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ_eq)
          (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub_f hs1) (.eqCtx_refl .wfCtx_empty) hty2)))
        (.eqTm_trans (.eqTm_conv (.eqTm_symm (.eqTm_map_substTy hlift hB hsub_s
            (.wfTm_conv (.wfTm_map hB' hsub_f hs1) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf1) (.eqTy_refl hB)))
          (.eqTm_conv (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB')
              (eqSubEq_subEqSingle_symm .wfCtx_empty hA' hf1 hf2 (.wfTmEq_fstEq hA' hB' hαs))
              (.eqTm_refl (.wfTm_map hB' hsub_f hs1)))
            (eqTm_map_symm_map hEA' hB' (wfSub_subSingle .wfCtx_empty hA' hf1) hsub_f hs1))
            (.eqCtx_refl .wfCtx_empty) hty1))
    have hδ_eq' : EqSubEq .empty
        (.compEq (.ext .empty A') (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₁)
          (.symm (.fstEq A' B' p₁ p₂ α))) (.refl (liftSub .empty Γ A σ)))
        (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₁) (.refl σ) (.symm (.fstEq A' B' p₁ p₂ α)))
        (.comp (.ext .empty A') (subSingle .empty A' (.fst A' B' p₂)) (liftSub .empty Γ A σ))
        (.comp (.ext .empty A') (subSingle .empty A' (.fst A' B' p₁)) (liftSub .empty Γ A σ))
        (.ext Γ A) :=
      .eqSubEq_conv hδ_eq (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
        (.eqSub_symm (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf2))
        (.eqSub_symm (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf1))
    have hme1 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ_eq)
      (.eqTm_refl (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty) hty2))
      (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub_f hs1) (.eqCtx_refl .wfCtx_empty) hty2))
      (.eqTmEq_refl (.wfTmEq_conv (.wfTmEq_symm (.wfTmEq_sndEq hA' hB' hαs))
        (.eqCtx_refl .wfCtx_empty) hty2 (.eqTm_refl hs2) (.eqTm_refl (.wfTm_map hB' hsub_f hs1))))
    have hme2 := Judge.eqTmEq_mapEq_substTy hlift hB hsub_s
      (.wfTmEq_conv (.wfTmEq_symm (.wfTmEq_sndEq hA' hB' hαs)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB)
        (.eqTm_refl hs2) (.eqTm_refl (.wfTm_map hB' hsub_f hs1)))
    have hme12 : EqTmEq .empty
        (.mapEq (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₁) (.refl σ)
          (.symm (.fstEq A' B' p₁ p₂ α)))
          (.snd A' B' p₂)
          (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
            (.fstEq A' B' p₁ p₂ α)) (.snd A' B' p₁))
          (.symm (.sndEq A' B' p₁ p₂ α)))
        (.sndEq A' B' p₂ p₁ (.symm α))
        (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₁) (.refl σ)
          (.symm (.fstEq A' B' p₁ p₂ α))) (.snd A' B' p₂))
        (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₁) (.refl σ)
          (.symm (.fstEq A' B' p₁ p₂ α)))
          (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
            (.fstEq A' B' p₁ p₂ α)) (.snd A' B' p₁)))
        (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₁))) :=
      .eqTmEq_trans hme1 (.eqTmEq_trans
        (.eqTmEq_conv (.eqTmEq_symm hme2) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf1) (.eqTy_refl hB))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ_eq'
            (.eqTm_refl (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ_eq'
            (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub_f hs1) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB)))))
        (.eqTmEq_conv (.eqTmEq_symm (eqTmEq_sndEq_symm .wfCtx_empty hA' hB' hp1s hp2s hαs))
          (.eqCtx_refl .wfCtx_empty) hty1
          (.eqTm_conv (.eqTm_symm hsrc) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1))
          (.eqTm_conv (.eqTm_symm htgt) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1))))
    have hss : (Q.fiber (.ext Γ A σ (.fst A' B' p₁))).hom
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₁)
          (.fstEq A' B' p₂ p₁ (.symm α))) (.snd A' B' p₂))
        (.snd A' B' p₁) (.sndEq A' B' p₂ p₁ (.symm α)) :=
      (hQ.fiber_pres (extPres_ext_obj hG hP hσ h.1.2.1)).hom_resp
        (.wfTm_conv (.wfTm_map hB' hsub_fs hs2) (.eqCtx_refl .wfCtx_empty) hty1)
        (.wfTm_conv hs1 (.eqCtx_refl .wfCtx_empty) hty1)
        (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' (.wfTmEq_symm hαs)) (.eqCtx_refl .wfCtx_empty) hty1
          (.eqTm_refl (.wfTm_map hB' hsub_fs hs2)) (.eqTm_refl hs1))
        hsrc htgt hme12 hstep
    exact ⟨h.2.1, h.1, .wfTmEq_symm h.2.2.1, hfs, hss⟩
  · have hp1s := Judge.wfTm_conv h1.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp2s := Judge.wfTm_conv h1.2.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hp3s := Judge.wfTm_conv h2.2.1.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
    have hα1s : WfTmEq .empty α₁ p₁ p₂ (.sigma A' B') :=
      .wfTmEq_conv h1.2.2.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
        (.eqTm_refl h1.1.1) (.eqTm_refl h1.2.1.1)
    have hα2s : WfTmEq .empty α₂ p₂ p₃ (.sigma A' B') :=
      .wfTmEq_conv h2.2.2.1 (.eqCtx_refl .wfCtx_empty) hsig_eq
        (.eqTm_refl h1.2.1.1) (.eqTm_refl h2.2.1.1)
    have hf1 := Judge.wfTm_fst hA' hB' hp1s; have hf2 := Judge.wfTm_fst hA' hB' hp2s
    have hf3 := Judge.wfTm_fst hA' hB' hp3s
    have hs1 := Judge.wfTm_snd hA' hB' hp1s; have hs2 := Judge.wfTm_snd hA' hB' hp2s
    have hs3 := Judge.wfTm_snd hA' hB' hp3s
    have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw hf2
    have hty3 := eqTy_pi_fiber_subst hΓ hA hB hσw hf3
    have hftr_eq := Judge.eqTmEq_fstEq_trans hA' hB' hα1s hα2s
    have hftr : (P.fiber σ).hom (.fst A' B' p₁) (.fst A' B' p₃)
        (.fstEq A' B' p₁ p₃ (.trans p₂ α₁ α₂)) :=
      (hP.fiber_pres hσ).hom_resp hf1 hf3 (.wfTmEq_fstEq hA' hB' (.wfTmEq_trans hα1s hα2s))
        (.eqTm_refl hf1) (.eqTm_refl hf3) (.eqTmEq_symm hftr_eq)
        ((hP.fiber_pres hσ).hom_trans h1.2.2.2.1 h2.2.2.2.1)
    have hsub1 := wfSubEq_subEqSingle .wfCtx_empty hA' hf1 hf2 (.wfTmEq_fstEq hA' hB' hα1s)
    have hsub2 := wfSubEq_subEqSingle .wfCtx_empty hA' hf2 hf3 (.wfTmEq_fstEq hA' hB' hα2s)
    have hsub13 := wfSubEq_subEqSingle .wfCtx_empty hA' hf1 hf3
      (.wfTmEq_fstEq hA' hB' (.wfTmEq_trans hα1s hα2s))
    have hδ2 := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσw hf2 hf3 (.wfTmEq_fstEq hA' hB' hα2s)
    have hδ2' : EqSubEq .empty
        (.compEq (.ext .empty A') (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₃)
          (.fstEq A' B' p₂ p₃ α₂)) (.refl (liftSub .empty Γ A σ)))
        (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₃) (.refl σ) (.fstEq A' B' p₂ p₃ α₂))
        (.comp (.ext .empty A') (subSingle .empty A' (.fst A' B' p₂)) (liftSub .empty Γ A σ))
        (.comp (.ext .empty A') (subSingle .empty A' (.fst A' B' p₃)) (liftSub .empty Γ A σ))
        (.ext Γ A) :=
      .eqSubEq_conv hδ2 (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
        (.eqSub_symm (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf2))
        (.eqSub_symm (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf3))
    have hstep1 := hQ.map_hom (extPres_extEq_refl_hom hG hP hσ h2.2.2.2.1) h1.2.2.2.2
    have hmid_eq : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₃) (.refl σ)
          (.fstEq A' B' p₂ p₃ α₂)) (.snd A' B' p₂))
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₃)
          (.fstEq A' B' p₂ p₃ α₂)) (.snd A' B' p₂))
        (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₃))) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ2)
          (.eqTm_refl (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty) hty2)))
        (.eqTm_conv (.eqTm_symm (.eqTm_map_substTy hlift hB hsub2
            (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf3) (.eqTy_refl hB)))
    have hsrc_eq : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₃) (.refl σ)
          (.fstEq A' B' p₂ p₃ α₂))
          (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
            (.fstEq A' B' p₁ p₂ α₁)) (.snd A' B' p₁)))
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₃)
          (.fstEq A' B' p₁ p₃ (.trans p₂ α₁ α₂))) (.snd A' B' p₁))
        (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₃))) := by
      have h1_s : EqTm .empty
          (.map (.ext Γ A) B (.extEq Γ A (.fst A' B' p₂) (.fst A' B' p₃) (.refl σ)
            (.fstEq A' B' p₂ p₃ α₂))
            (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
              (.fstEq A' B' p₁ p₂ α₁)) (.snd A' B' p₁)))
          (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₃)
            (.fstEq A' B' p₂ p₃ α₂))
            (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
              (.fstEq A' B' p₁ p₂ α₁)) (.snd A' B' p₁)))
          (.substTy (.ext Γ A) B (.ext Γ A σ (.fst A' B' p₃))) :=
        .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ2)
            (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub1 hs1) (.eqCtx_refl .wfCtx_empty) hty2)))
          (.eqTm_conv (.eqTm_symm (.eqTm_map_substTy hlift hB hsub2
              (.wfTm_conv (.wfTm_map hB' hsub1 hs1) (.eqCtx_refl .wfCtx_empty)
                (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))
            (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA)
              (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf3) (.eqTy_refl hB)))
      have h2_s : EqSubEq .empty
          (.trans (subSingle .empty A' (.fst A' B' p₂))
            (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂) (.fstEq A' B' p₁ p₂ α₁))
            (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₃) (.fstEq A' B' p₂ p₃ α₂)))
          (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₃)
            (.fstEq A' B' p₁ p₃ (.trans p₂ α₁ α₂)))
          (subSingle .empty A' (.fst A' B' p₁)) (subSingle .empty A' (.fst A' B' p₃))
          (.ext .empty A') :=
        .eqSubEq_trans (eqSubEq_subEqSingle_trans .wfCtx_empty hA' hf1 hf2 hf3
            (.wfTmEq_fstEq hA' hB' hα1s) (.wfTmEq_fstEq hA' hB' hα2s))
          (eqSubEq_subEqSingle_cong .wfCtx_empty hA' hf1 hf3 (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl hA') (.eqTm_refl hf1) (.eqTm_refl hf3) (.eqTmEq_symm hftr_eq))
      exact .eqTm_trans h1_s (.eqTm_conv (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hB' hsub1 hsub2
          hs1)) (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB') h2_s (.eqTm_refl hs1)))
        (.eqCtx_refl .wfCtx_empty) hty3)
    have hstep1' : (Q.fiber (.ext Γ A σ (.fst A' B' p₃))).hom
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₃)
          (.fstEq A' B' p₁ p₃ (.trans p₂ α₁ α₂))) (.snd A' B' p₁))
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₃)
          (.fstEq A' B' p₂ p₃ α₂)) (.snd A' B' p₂))
        (.mapEq (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₂) (.fst A' B' p₃)
          (.fstEq A' B' p₂ p₃ α₂))
          (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₂)
            (.fstEq A' B' p₁ p₂ α₁)) (.snd A' B' p₁))
          (.snd A' B' p₂) (.sndEq A' B' p₁ p₂ α₁)) := by
      have hme1 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_symm hδ2)
        (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub1 hs1) (.eqCtx_refl .wfCtx_empty) hty2))
        (.eqTm_refl (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty) hty2))
        (.eqTmEq_refl (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' hα1s) (.eqCtx_refl .wfCtx_empty) hty2
          (.eqTm_refl (.wfTm_map hB' hsub1 hs1)) (.eqTm_refl hs2)))
      have hme2 := Judge.eqTmEq_mapEq_substTy hlift hB hsub2
        (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' hα1s) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB)
          (.eqTm_refl (.wfTm_map hB' hsub1 hs1)) (.eqTm_refl hs2))
      exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ h2.2.1.2.1)).hom_resp
        (.wfTm_conv (.wfTm_map hB' hsub13 hs1) (.eqCtx_refl .wfCtx_empty) hty3)
        (.wfTm_conv (.wfTm_map hB' hsub2 hs2) (.eqCtx_refl .wfCtx_empty) hty3)
        (.wfTmEq_conv (.wfTmEq_mapEq hB' hsub2 (.wfTmEq_sndEq hA' hB' hα1s))
          (.eqCtx_refl .wfCtx_empty) hty3
          (.eqTm_conv (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hB' hsub1 hsub2 hs1))
            (.eqTm_map_cong (.eqCtx_refl hEA') (.eqTy_refl hB')
              (.eqSubEq_trans (eqSubEq_subEqSingle_trans .wfCtx_empty hA' hf1 hf2 hf3
                (.wfTmEq_fstEq hA' hB' hα1s) (.wfTmEq_fstEq hA' hB' hα2s))
                (eqSubEq_subEqSingle_cong .wfCtx_empty hA' hf1 hf3 (.eqCtx_refl .wfCtx_empty)
                  (.eqTy_refl hA') (.eqTm_refl hf1) (.eqTm_refl hf3) (.eqTmEq_symm hftr_eq)))
              (.eqTm_refl hs1))) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_substTy (wfSub_subSingle .wfCtx_empty hA' hf3) hB')))
          (.eqTm_refl (.wfTm_map hB' hsub2 hs2)))
        hsrc_eq hmid_eq
        (.eqTmEq_trans hme1 (.eqTmEq_conv (.eqTmEq_symm hme2) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw hf3) (.eqTy_refl hB))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ2'
            (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub1 hs1) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ2'
            (.eqTm_refl (.wfTm_conv hs2 (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA' hf2) hlift hB))))))
        hstep1
    have htr_mem := (hQ.fiber_pres (extPres_ext_obj hG hP hσ h2.2.1.2.1)).hom_trans
      hstep1' h2.2.2.2.2
    have hstr : (Q.fiber (.ext Γ A σ (.fst A' B' p₃))).hom
        (.map (.ext .empty A') B' (subEqSingle .empty A' (.fst A' B' p₁) (.fst A' B' p₃)
          (.fstEq A' B' p₁ p₃ (.trans p₂ α₁ α₂))) (.snd A' B' p₁))
        (.snd A' B' p₃) (.sndEq A' B' p₁ p₃ (.trans p₂ α₁ α₂)) :=
      (hQ.fiber_pres (extPres_ext_obj hG hP hσ h2.2.1.2.1)).hom_resp
        (.wfTm_conv (.wfTm_map hB' hsub13 hs1) (.eqCtx_refl .wfCtx_empty) hty3)
        (.wfTm_conv hs3 (.eqCtx_refl .wfCtx_empty) hty3)
        (.wfTmEq_conv (.wfTmEq_sndEq hA' hB' (.wfTmEq_trans hα1s hα2s)) (.eqCtx_refl .wfCtx_empty)
          hty3 (.eqTm_refl (.wfTm_map hB' hsub13 hs1)) (.eqTm_refl hs3))
        (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsub13 hs1) (.eqCtx_refl .wfCtx_empty) hty3))
        (.eqTm_refl (.wfTm_conv hs3 (.eqCtx_refl .wfCtx_empty) hty3))
        (.eqTmEq_conv (.eqTmEq_symm (.eqTmEq_sndEq_trans hA' hB' hα1s hα2s))
          (.eqCtx_refl .wfCtx_empty) hty3
          (.eqTm_refl (.wfTm_map hB' hsub13 hs1)) (.eqTm_refl hs3))
        htr_mem
    exact ⟨h1.1, h2.2.1, .wfTmEq_trans h1.2.2.1 h2.2.2.1, hftr, hstr⟩

/-- `sigmaFam G Γ A B P Q` is presented by `.sigma A B`. -/
theorem presentedByTyFamily_sigma {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q) :
    PresentedByTyFamily Γ G (.sigma A B) (sigmaFam G Γ A B P Q) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hsig := Judge.wfTy_sigma hA hB
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hmap_obj : ∀ {σ₁ σ₂ δ p}, G.hom σ₁ σ₂ δ → (sigmaFiber Γ A B P Q σ₁).obj p →
      (sigmaFiber Γ A B P Q σ₂).obj (.map Γ (.sigma A B) δ p) := by
    intro σ₁ σ₂ δ p hδ hp
    obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
    have hA1 := Judge.wfTy_substTy hσ1 hA; have hA2 := Judge.wfTy_substTy hσ2 hA
    have hB1 := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hA hσ1) hB
    have hB2 := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hA hσ2) hB
    have hpm := Judge.wfTm_map hsig hδwf hp.1
    have hpm' := Judge.wfTm_conv hpm (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ2 hA hB)
    have hmf_eq := Judge.eqTm_map_sigma_fst hA hB hδwf hp.1
    have hmf : (P.fiber σ₂).obj (.fst (.substTy Γ A σ₂)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)) (.map Γ (.sigma A B) δ p)) :=
      (hP.fiber_pres h2).obj_resp (.wfTm_fst hA2 hB2 hpm') (.eqTm_symm hmf_eq)
        (hP.map_obj hδ hp.2.1)
    have hfp1 := (hP.fiber_pres h1).obj_wf hp.2.1
    have hstep := hQ.map_obj (extPres_extEq_hom hG hP hδ hp.2.1
      ((hP.fiber_pres h2).hom_refl (hP.map_obj hδ hp.2.1))) hp.2.2
    have hext_eq : EqSub .empty
        (.ext Γ A σ₂ (.map Γ A δ (.fst (.substTy Γ A σ₁)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) p)))
        (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)) (.map Γ (.sigma A B) δ p)))
        (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2) (.eqTm_symm hmf_eq)
    have hms : (Q.fiber (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)) (.map Γ (.sigma A B) δ p)))).obj
        (.snd (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.sigma A B) δ p)) := by
      rw [← hQ.fiber_resp (extPres_ext_obj hG hP h2 (hP.map_obj hδ hp.2.1))
        (extPres_ext_obj hG hP h2 hmf) hext_eq]
      exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 (hP.map_obj hδ hp.2.1))).obj_resp
        (.wfTm_conv (.wfTm_snd hA2 hB2 hpm') (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (eqTy_pi_fiber_subst hΓ hA hB hσ2 (.wfTm_fst hA2 hB2 hpm'))
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hext_eq) (.eqTy_refl hB))))
        (.eqTm_symm (.eqTm_map_sigma_snd hA hB hδwf hp.1)) hstep
    exact ⟨hpm, hmf, hms⟩
  refine ⟨hsig, (TyFamPres.restrict_restrict G _).symm, fun {σ} hσ ↦ ?_,
    fun {σ₁ σ₂} h1 h2 heq ↦ ?_, fun {σ₁ σ₂ δ p} hδ hp ↦ ⟨(hG.hom_wf hδ).2.1, hmap_obj hδ hp.2⟩,
    fun {σ₁ σ₂ δ p₁ p₂ α} hδ hα ↦ ?_⟩
  · have heq : (sigmaFam G Γ A B P Q).fiber σ = sigmaFiber Γ A B P Q σ := by
      ext M <;> simp [sigmaFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hσ]
    rw [heq]
    exact presentedByTy_sigmaFiber hG hP hQ hσ
  · have hdir : ∀ {sa sb} (hsa : G.obj sa) (hsb : G.obj sb), EqSub .empty sa sb Γ →
        (∀ p, (sigmaFiber Γ A B P Q sa).obj p → (sigmaFiber Γ A B P Q sb).obj p) ∧
        (∀ p₁ p₂ α, (sigmaFiber Γ A B P Q sa).hom p₁ p₂ α →
          (sigmaFiber Γ A B P Q sb).hom p₁ p₂ α) := by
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
        .eqTy_substTy_cong (.eqCtx_refl hΓA)
          (eqSub_liftSub_cong .wfCtx_empty hA hsaw (.eqCtx_refl .wfCtx_empty)
            (.eqCtx_refl hΓ) (.eqTy_refl hA) he) (.eqTy_refl hB)
      have hSigeq : EqTy .empty (.substTy Γ (.sigma A B) sa) (.substTy Γ (.sigma A B) sb) :=
        .eqTy_substTy_cong (.eqCtx_refl hΓ) he (.eqTy_refl hsig)
      have hPf := hP.fiber_resp hsa hsb he
      set Aa := RawTy.substTy Γ A sa; set Ab := RawTy.substTy Γ A sb
      set Ba := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A sa)
      set Bb := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A sb)
      have hobj : ∀ p, (sigmaFiber Γ A B P Q sa).obj p → (sigmaFiber Γ A B P Q sb).obj p := by
        intro p hp
        have hpb := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hSigeq
        have hpa' := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsaw hA hB)
        have hpb' := Judge.wfTm_conv hpb (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsbw hA hB)
        have hfeq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hpa')
        have hfb : (P.fiber sb).obj (.fst Ab Bb p) := by
          rw [← hPf]
          exact (hP.fiber_pres hsa).obj_resp
            (.wfTm_conv (.wfTm_fst hAb hBb hpb') (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
            hfeq hp.2.1
        have hext_eq : EqSub .empty (.ext Γ A sa (.fst Aa Ba p)) (.ext Γ A sb (.fst Ab Bb p))
            (.ext Γ A) :=
          .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he hfeq
        have hsb_m : (Q.fiber (.ext Γ A sb (.fst Ab Bb p))).obj (.snd Ab Bb p) := by
          rw [← hQ.fiber_resp (extPres_ext_obj hG hP hsa hp.2.1)
            (extPres_ext_obj hG hP hsb hfb) hext_eq]
          exact (hQ.fiber_pres (extPres_ext_obj hG hP hsa hp.2.1)).obj_resp
            (.wfTm_conv (.wfTm_snd hAb hBb hpb') (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans (eqTy_pi_fiber_subst hΓ hA hB hsbw (.wfTm_fst hAb hBb hpb'))
                (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hext_eq) (.eqTy_refl hB))))
            (.eqTm_conv (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hpa')) (.eqCtx_refl .wfCtx_empty)
              (eqTy_pi_fiber_subst hΓ hA hB hsaw (.wfTm_fst hAa hBa hpa')))
            hp.2.2
        exact ⟨hpb, hfb, hsb_m⟩
      refine ⟨hobj, fun p₁ p₂ α h ↦ ?_⟩
      have h1b := hobj p₁ h.1; have h2b := hobj p₂ h.2.1
      have hαb : WfTmEq .empty α p₁ p₂ (.substTy Γ (.sigma A B) sb) :=
        .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hSigeq
          (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
      have hp1a := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsaw hA hB)
      have hp2a := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsaw hA hB)
      have hp1b := Judge.wfTm_conv h1b.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsbw hA hB)
      have hp2b := Judge.wfTm_conv h2b.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsbw hA hB)
      have hαa' : WfTmEq .empty α p₁ p₂ (.sigma Aa Ba) :=
        .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsaw hA hB)
          (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
      have hαb' : WfTmEq .empty α p₁ p₂ (.sigma Ab Bb) :=
        .wfTmEq_conv hαb (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hsbw hA hB)
          (.eqTm_refl h1b.1) (.eqTm_refl h2b.1)
      have hf1_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp1a)
      have hf2_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp2a)
      have hfe_eq := Judge.eqTmEq_fstEq_cong hAeq hBeq (.eqTm_refl hp1a) (.eqTm_refl hp2a)
        (.eqTmEq_refl hαa')
      have hfeb : (P.fiber sb).hom (.fst Ab Bb p₁) (.fst Ab Bb p₂) (.fstEq Ab Bb p₁ p₂ α) := by
        rw [← hPf]
        exact (hP.fiber_pres hsa).hom_resp
          (.wfTm_conv (.wfTm_fst hAb hBb hp1b) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
          (.wfTm_conv (.wfTm_fst hAb hBb hp2b) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
          (.wfTmEq_conv (.wfTmEq_fstEq hAb hBb hαb') (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq)
            (.eqTm_refl (.wfTm_fst hAb hBb hp1b)) (.eqTm_refl (.wfTm_fst hAb hBb hp2b)))
          hf1_eq hf2_eq hfe_eq h.2.2.2.1
      have hext2 : EqSub .empty (.ext Γ A sa (.fst Aa Ba p₂)) (.ext Γ A sb (.fst Ab Bb p₂))
          (.ext Γ A) :=
        .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he hf2_eq
      have hty2a := eqTy_pi_fiber_subst hΓ hA hB hsaw (.wfTm_fst hAa hBa hp2a)
      have hty2b := eqTy_pi_fiber_subst hΓ hA hB hsbw (.wfTm_fst hAb hBb hp2b)
      have hty_ba : EqTy .empty (.substTy (.ext Γ A) B (.ext Γ A sb (.fst Ab Bb p₂)))
          (.substTy (.ext Γ A) B (.ext Γ A sa (.fst Aa Ba p₂))) :=
        .eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hext2) (.eqTy_refl hB)
      have hsub_a := wfSubEq_subEqSingle .wfCtx_empty hAa (.wfTm_fst hAa hBa hp1a)
        (.wfTm_fst hAa hBa hp2a) (.wfTmEq_fstEq hAa hBa hαa')
      have hsub_b := wfSubEq_subEqSingle .wfCtx_empty hAb (.wfTm_fst hAb hBb hp1b)
        (.wfTm_fst hAb hBb hp2b) (.wfTmEq_fstEq hAb hBb hαb')
      have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hAa (.wfTm_fst hAa hBa hp1a)
        (.wfTm_fst hAa hBa hp2a) (.eqCtx_refl .wfCtx_empty) hAeq hf1_eq hf2_eq hfe_eq
      have hseb : (Q.fiber (.ext Γ A sb (.fst Ab Bb p₂))).hom
          (.map (.ext .empty Ab) Bb (subEqSingle .empty Ab (.fst Ab Bb p₁) (.fst Ab Bb p₂)
            (.fstEq Ab Bb p₁ p₂ α)) (.snd Ab Bb p₁))
          (.snd Ab Bb p₂) (.sndEq Ab Bb p₁ p₂ α) := by
        rw [← hQ.fiber_resp (extPres_ext_obj hG hP hsa h.2.1.2.1)
          (extPres_ext_obj hG hP hsb h2b.2.1) hext2]
        exact (hQ.fiber_pres (extPres_ext_obj hG hP hsa h.2.1.2.1)).hom_resp
          (.wfTm_conv (.wfTm_map hBb hsub_b (.wfTm_snd hAb hBb hp1b)) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty2b hty_ba))
          (.wfTm_conv (.wfTm_snd hAb hBb hp2b) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty2b hty_ba))
          (.wfTmEq_conv (.wfTmEq_sndEq hAb hBb hαb') (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans hty2b hty_ba)
            (.eqTm_refl (.wfTm_map hBb hsub_b (.wfTm_snd hAb hBb hp1b)))
            (.eqTm_refl (.wfTm_snd hAb hBb hp2b)))
          (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
              (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp1a)))
            (.eqCtx_refl .wfCtx_empty) hty2a)
          (.eqTm_conv (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp2a))
            (.eqCtx_refl .wfCtx_empty) hty2a)
          (.eqTmEq_conv (.eqTmEq_sndEq_cong hAeq hBeq (.eqTm_refl hp1a) (.eqTm_refl hp2a)
              (.eqTmEq_refl hαa')) (.eqCtx_refl .wfCtx_empty) hty2a
            (.eqTm_refl (.wfTm_map hBa hsub_a (.wfTm_snd hAa hBa hp1a)))
            (.eqTm_refl (.wfTm_snd hAa hBa hp2a)))
          h.2.2.2.2
      exact ⟨h1b, h2b, hαb, hfeb, hseb⟩
    have hd1 := hdir h1 h2 heq
    have hd2 := hdir h2 h1 (.eqSub_symm heq)
    ext M
    · simp only [sigmaFam, TyFamPres.restrict_fiber_obj]
      exact ⟨fun h ↦ ⟨h2, hd1.1 M h.2⟩, fun h ↦ ⟨h1, hd2.1 M h.2⟩⟩
    · simp only [sigmaFam, TyFamPres.restrict_fiber_hom]
      exact ⟨fun h ↦ ⟨h2, hd1.2 _ _ _ h.2⟩, fun h ↦ ⟨h1, hd2.2 _ _ _ h.2⟩⟩
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
    have hA1 := Judge.wfTy_substTy hσ1 hA; have hA2 := Judge.wfTy_substTy hσ2 hA
    have hlift1 := wfSub_liftSub .wfCtx_empty hA hσ1
    have hlift2 := wfSub_liftSub .wfCtx_empty hA hσ2
    have hB1 := Judge.wfTy_substTy hlift1 hB; have hB2 := Judge.wfTy_substTy hlift2 hB
    set A1 := RawTy.substTy Γ A σ₁; set A2 := RawTy.substTy Γ A σ₂
    set B1 := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)
    set B2 := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)
    have h1m := hmap_obj hδ hα.2.1; have h2m := hmap_obj hδ hα.2.2.1
    have hpm1 := Judge.wfTm_conv h1m.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ2 hA hB)
    have hpm2 := Judge.wfTm_conv h2m.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ2 hA hB)
    have hp1s := Judge.wfTm_conv hα.2.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ1 hA hB)
    have hp2s := Judge.wfTm_conv hα.2.2.1.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ1 hA hB)
    have hαs : WfTmEq .empty α p₁ p₂ (.sigma A1 B1) :=
      .wfTmEq_conv hα.2.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ1 hA hB)
        (.eqTm_refl hα.2.1.1) (.eqTm_refl hα.2.2.1.1)
    have hαm := Judge.wfTmEq_mapEq hsig hδwf hα.2.2.2.1
    have hαm' : WfTmEq .empty (.mapEq Γ (.sigma A B) δ p₁ p₂ α)
        (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂) (.sigma A2 B2) :=
      .wfTmEq_conv hαm (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσ2 hA hB)
        (.eqTm_refl h1m.1) (.eqTm_refl h2m.1)
    have hf1_eq := Judge.eqTm_map_sigma_fst hA hB hδwf hα.2.1.1
    have hf2_eq := Judge.eqTm_map_sigma_fst hA hB hδwf hα.2.2.1.1
    have hfe_eq := Judge.eqTmEq_fstEq_mapEq_sigma hA hB hδwf hα.2.2.2.1
    have hfe_m : (P.fiber σ₂).hom (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
        (.fst A2 B2 (.map Γ (.sigma A B) δ p₂))
        (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
          (.mapEq Γ (.sigma A B) δ p₁ p₂ α)) :=
      (hP.fiber_pres h2).hom_resp (.wfTm_fst hA2 hB2 hpm1) (.wfTm_fst hA2 hB2 hpm2)
        (.wfTmEq_fstEq hA2 hB2 hαm') (.eqTm_symm hf1_eq) (.eqTm_symm hf2_eq)
        (.eqTmEq_symm hfe_eq) (hP.map_hom hδ hα.2.2.2.2.1)
    have hf1w := Judge.wfTm_fst hA1 hB1 hp1s; have hf2w := Judge.wfTm_fst hA1 hB1 hp2s
    have hs1w := Judge.wfTm_snd hA1 hB1 hp1s; have hs2w := Judge.wfTm_snd hA1 hB1 hp2s
    have hsub1 := wfSubEq_subEqSingle .wfCtx_empty hA1 hf1w hf2w (.wfTmEq_fstEq hA1 hB1 hαs)
    have hsub2 := wfSubEq_subEqSingle .wfCtx_empty hA2 (.wfTm_fst hA2 hB2 hpm1)
      (.wfTm_fst hA2 hB2 hpm2) (.wfTmEq_fstEq hA2 hB2 hαm')
    have hstep := hQ.map_hom (extPres_extEq_hom hG hP hδ hα.2.2.1.2.1
      ((hP.fiber_pres h2).hom_refl (hP.map_obj hδ hα.2.2.1.2.1))) hα.2.2.2.2.2
    have hext2 : EqSub .empty (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂)))
        (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₂))) (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2) (.eqTm_symm hf2_eq)
    have hty_2m := eqTy_pi_fiber_subst hΓ hA hB hσ2 (.wfTm_fst hA2 hB2 hpm2)
    have hty_2m' : EqTy .empty (.substTy (.ext Γ A) B
          (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₂))))
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂)))) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hext2) (.eqTy_refl hB)
    have hδ1 := Judge.wfSubEq_extEq hA hδwf hf1w (.wfTm_map hA hδwf hf1w)
      (.wfTmEq_refl (.wfTm_map hA hδwf hf1w))
    have hδ2 := Judge.wfSubEq_extEq hA hδwf hf2w (.wfTm_map hA hδwf hf2w)
      (.wfTmEq_refl (.wfTm_map hA hδwf hf2w))
    have hcomp_R : EqSubEq .empty
        (.trans (.ext Γ A σ₁ (.fst A1 B1 p₂))
          (.extEq Γ A (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.refl σ₁) (.fstEq A1 B1 p₁ p₂ α))
          (.extEq Γ A (.fst A1 B1 p₂) (.map Γ A δ (.fst A1 B1 p₂)) δ
            (.refl (.map Γ A δ (.fst A1 B1 p₂)))))
        (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₂)) δ
          (.mapEq Γ A δ (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.fstEq A1 B1 p₁ p₂ α)))
        (.ext Γ A σ₁ (.fst A1 B1 p₁)) (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂))) (.ext Γ A) := by
      have htr := Judge.eqSubEq_extEq_trans hA (.wfSubEq_refl hσ1) hδwf hf1w hf2w
        (.wfTm_map hA hδwf hf2w)
        (.wfTmEq_conv (.wfTmEq_fstEq hA1 hB1 hαs) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA1)
          (.eqTm_symm (.eqTm_map_refl hσ1 hA hf1w)) (.eqTm_refl hf2w))
        (.wfTmEq_refl (.wfTm_map hA hδwf hf2w))
      have hmr1 := Judge.eqTm_map_refl hσ1 hA hf1w
      have htm_eq : EqTmEq .empty
          (.trans (.map Γ A δ (.fst A1 B1 p₂))
            (.mapEq Γ A δ (.map Γ A (.refl σ₁) (.fst A1 B1 p₁)) (.fst A1 B1 p₂)
              (.fstEq A1 B1 p₁ p₂ α))
            (.refl (.map Γ A δ (.fst A1 B1 p₂))))
          (.mapEq Γ A δ (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.fstEq A1 B1 p₁ p₂ α))
          (.map Γ A (.trans σ₁ (.refl σ₁) δ) (.fst A1 B1 p₁))
          (.map Γ A δ (.fst A1 B1 p₂)) (.substTy Γ A σ₂) :=
        .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_trans_id (.wfTmEq_mapEq hA hδwf
            (.wfTmEq_conv (.wfTmEq_fstEq hA1 hB1 hαs) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA1)
              (.eqTm_symm hmr1) (.eqTm_refl hf2w))))
            (.eqTmEq_mapEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδwf) hmr1
              (.eqTm_refl hf2w) (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_fstEq hA1 hB1 hαs))
                (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA1) (.eqTm_symm hmr1) (.eqTm_refl hf2w))))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_trans hA (.wfSubEq_refl hσ1) hδwf hf1w))
          (.eqTm_refl (.wfTm_map hA hδwf hf2w))
      exact .eqSubEq_trans htr (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqTm_refl hf1w) (.eqTm_refl (.wfTm_map hA hδwf hf2w))
        (.eqSubEq_id_trans hδwf) htm_eq)
    have hcomp_L : EqSubEq .empty
        (.trans (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₁)))
          (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₁)) δ
            (.refl (.map Γ A δ (.fst A1 B1 p₁))))
          (.extEq Γ A (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
            (.fst A2 B2 (.map Γ (.sigma A B) δ p₂)) (.refl σ₂)
            (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
              (.mapEq Γ (.sigma A B) δ p₁ p₂ α))))
        (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₂)) δ
          (.mapEq Γ A δ (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.fstEq A1 B1 p₁ p₂ α)))
        (.ext Γ A σ₁ (.fst A1 B1 p₁)) (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂))) (.ext Γ A) := by
      have hfe_m_wf : WfTmEq .empty
          (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
            (.mapEq Γ (.sigma A B) δ p₁ p₂ α))
          (.map Γ A (.refl σ₂) (.map Γ A δ (.fst A1 B1 p₁)))
          (.map Γ A δ (.fst A1 B1 p₂)) (.substTy Γ A σ₂) :=
        .wfTmEq_conv (.wfTmEq_fstEq hA2 hB2 hαm') (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_trans hf1_eq (.eqTm_symm (.eqTm_map_refl hσ2 hA (.wfTm_map hA hδwf hf1w))))
          hf2_eq
      have htr := Judge.eqSubEq_extEq_trans hA hδwf (.wfSubEq_refl hσ2) hf1w
        (.wfTm_map hA hδwf hf1w) (.wfTm_map hA hδwf hf2w)
        (.wfTmEq_refl (.wfTm_map hA hδwf hf1w)) hfe_m_wf
      have hconv_tr : EqSubEq .empty
          (.trans (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₁)))
            (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₁)) δ
              (.refl (.map Γ A δ (.fst A1 B1 p₁))))
            (.extEq Γ A (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
              (.fst A2 B2 (.map Γ (.sigma A B) δ p₂)) (.refl σ₂)
              (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
                (.mapEq Γ (.sigma A B) δ p₁ p₂ α))))
          (.trans (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₁)))
            (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₁)) δ
              (.refl (.map Γ A δ (.fst A1 B1 p₁))))
            (.extEq Γ A (.map Γ A δ (.fst A1 B1 p₁)) (.map Γ A δ (.fst A1 B1 p₂)) (.refl σ₂)
              (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
                (.mapEq Γ (.sigma A B) δ p₁ p₂ α))))
          (.ext Γ A σ₁ (.fst A1 B1 p₁)) (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂))) (.ext Γ A) :=
        .eqSubEq_trans_cong (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2)
            hf1_eq)
          (.eqSubEq_conv (.eqSubEq_refl hδ1) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
            (.eqSub_refl (.wfSub_ext hσ1 hA hf1w))
            (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2)
              (.eqTm_symm hf1_eq)))
          (.eqSubEq_conv (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hf1_eq hf2_eq
              (.eqSubEq_refl (.wfSubEq_refl hσ2))
              (.eqTmEq_refl (.wfTmEq_conv (.wfTmEq_fstEq hA2 hB2 hαm') (.eqCtx_refl .wfCtx_empty)
                (.eqTy_refl hA2) (.eqTm_symm (.eqTm_map_refl hσ2 hA (.wfTm_fst hA2 hB2 hpm1)))
                (.eqTm_refl (.wfTm_fst hA2 hB2 hpm2)))))
            (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
            (.eqSub_refl (.wfSub_ext hσ2 hA (.wfTm_fst hA2 hB2 hpm1)))
            (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2) hf2_eq))
      have hmr := Judge.eqTm_map_refl hσ2 hA (.wfTm_map hA hδwf hf1w)
      have htm_eq : EqTmEq .empty
          (.trans (.map Γ A (.refl σ₂) (.map Γ A δ (.fst A1 B1 p₁)))
            (.mapEq Γ A (.refl σ₂) (.map Γ A δ (.fst A1 B1 p₁)) (.map Γ A δ (.fst A1 B1 p₁))
              (.refl (.map Γ A δ (.fst A1 B1 p₁))))
            (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
              (.mapEq Γ (.sigma A B) δ p₁ p₂ α)))
          (.mapEq Γ A δ (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.fstEq A1 B1 p₁ p₂ α))
          (.map Γ A (.trans σ₂ δ (.refl σ₂)) (.fst A1 B1 p₁))
          (.map Γ A δ (.fst A1 B1 p₂)) (.substTy Γ A σ₂) :=
        .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_trans_cong hmr
            (.eqTmEq_conv (.eqTmEq_mapEq_refl_sub hσ2 hA (.wfTmEq_refl (.wfTm_map hA hδwf hf1w)))
              (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2) (.eqTm_symm hmr) (.eqTm_symm hmr))
            (.eqTmEq_conv hfe_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
              (.eqTm_symm hmr) (.eqTm_refl (.wfTm_map hA hδwf hf2w))))
          (.eqTmEq_conv (.eqTmEq_id_trans (.wfTmEq_mapEq hA hδwf (.wfTmEq_fstEq hA1 hB1 hαs)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2) (.eqTm_symm hmr)
            (.eqTm_refl (.wfTm_map hA hδwf hf2w))))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_trans hA hδwf (.wfSubEq_refl hσ2) hf1w))
          (.eqTm_refl (.wfTm_map hA hδwf hf2w))
      exact .eqSubEq_trans hconv_tr (.eqSubEq_trans htr (.eqSubEq_extEq_cong (.eqCtx_refl hΓ)
        (.eqTy_refl hA) (.eqTm_refl hf1w) (.eqTm_refl (.wfTm_map hA hδwf hf2w))
        (.eqSubEq_trans_id hδwf) htm_eq))
    have hsrc_R : EqTm .empty
        (.map (.ext Γ A) B (.extEq Γ A (.fst A1 B1 p₂) (.map Γ A δ (.fst A1 B1 p₂)) δ
          (.refl (.map Γ A δ (.fst A1 B1 p₂))))
          (.map (.ext .empty A1) B1 (subEqSingle .empty A1 (.fst A1 B1 p₁) (.fst A1 B1 p₂)
            (.fstEq A1 B1 p₁ p₂ α)) (.snd A1 B1 p₁)))
        (.map (.ext Γ A) B (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₂)) δ
          (.mapEq Γ A δ (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.fstEq A1 B1 p₁ p₂ α)))
          (.snd A1 B1 p₁))
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂)))) := by
      have hδs1 := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσ1 hf1w hf2w
        (.wfTmEq_fstEq hA1 hB1 hαs)
      have hms := Judge.eqTm_map_substTy hlift1 hB hsub1
        (.wfTm_conv hs1w (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA1 hf1w) hlift1 hB))
      have hm_in : EqTm .empty
          (.map (.ext .empty A1) B1 (subEqSingle .empty A1 (.fst A1 B1 p₁) (.fst A1 B1 p₂)
            (.fstEq A1 B1 p₁ p₂ α)) (.snd A1 B1 p₁))
          (.map (.ext Γ A) B (.extEq Γ A (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.refl σ₁)
            (.fstEq A1 B1 p₁ p₂ α)) (.snd A1 B1 p₁))
          (.substTy (.ext Γ A) B (.ext Γ A σ₁ (.fst A1 B1 p₂))) :=
        .eqTm_trans (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA)
              (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ1 hf2w) (.eqTy_refl hB)))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδs1
            (.eqTm_refl (.wfTm_conv hs1w (.eqCtx_refl .wfCtx_empty)
              (eqTy_pi_fiber_subst hΓ hA hB hσ1 hf1w))))
      exact .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_refl hδ2) hm_in)
        (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hB
            (.wfSubEq_extEq hA (.wfSubEq_refl hσ1) hf1w hf2w
              (.wfTmEq_conv (.wfTmEq_fstEq hA1 hB1 hαs) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA1)
                (.eqTm_symm (.eqTm_map_refl hσ1 hA hf1w)) (.eqTm_refl hf2w)))
            hδ2 (.wfTm_conv hs1w (.eqCtx_refl .wfCtx_empty)
              (eqTy_pi_fiber_subst hΓ hA hB hσ1 hf1w))))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_R
            (.eqTm_refl (.wfTm_conv hs1w (.eqCtx_refl .wfCtx_empty)
              (eqTy_pi_fiber_subst hΓ hA hB hσ1 hf1w)))))
    have hsrc_L : EqTm .empty
        (.map (.ext .empty A2) B2 (subEqSingle .empty A2 (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
          (.fst A2 B2 (.map Γ (.sigma A B) δ p₂))
          (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
            (.mapEq Γ (.sigma A B) δ p₁ p₂ α)))
          (.snd A2 B2 (.map Γ (.sigma A B) δ p₁)))
        (.map (.ext Γ A) B (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₂)) δ
          (.mapEq Γ A δ (.fst A1 B1 p₁) (.fst A1 B1 p₂) (.fstEq A1 B1 p₁ p₂ α)))
          (.snd A1 B1 p₁))
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂)))) := by
      have hδs2 := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσ2 (.wfTm_fst hA2 hB2 hpm1)
        (.wfTm_fst hA2 hB2 hpm2) (.wfTmEq_fstEq hA2 hB2 hαm')
      have hs1_eq := Judge.eqTm_map_sigma_snd hA hB hδwf hα.2.1.1
      have hms := Judge.eqTm_map_substTy hlift2 hB hsub2
        (.wfTm_conv (.wfTm_snd hA2 hB2 hpm1) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty hA2 (.wfTm_fst hA2 hB2 hpm1))
            hlift2 hB))
      have hm1 : EqTm .empty
          (.map (.ext .empty A2) B2 (subEqSingle .empty A2 (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
            (.fst A2 B2 (.map Γ (.sigma A B) δ p₂))
            (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
              (.mapEq Γ (.sigma A B) δ p₁ p₂ α)))
            (.snd A2 B2 (.map Γ (.sigma A B) δ p₁)))
          (.map (.ext Γ A) B (.extEq Γ A (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
            (.fst A2 B2 (.map Γ (.sigma A B) δ p₂)) (.refl σ₂)
            (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
              (.mapEq Γ (.sigma A B) δ p₁ p₂ α)))
            (.map (.ext Γ A) B (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₁)) δ
              (.refl (.map Γ A δ (.fst A1 B1 p₁)))) (.snd A1 B1 p₁)))
          (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂)))) :=
        .eqTm_conv (.eqTm_trans (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA)
              (eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσ2 (.wfTm_fst hA2 hB2 hpm2))
              (.eqTy_refl hB)))
          (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδs2
            (.eqTm_conv hs1_eq (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_cong (.eqCtx_refl hΓA)
                (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2)
                  (.eqTm_symm hf1_eq)) (.eqTy_refl hB)))))
          (.eqCtx_refl .wfCtx_empty) hty_2m'
      have hδ1' : WfSubEq .empty (.extEq Γ A (.fst A1 B1 p₁) (.map Γ A δ (.fst A1 B1 p₁)) δ
            (.refl (.map Γ A δ (.fst A1 B1 p₁))))
          (.ext Γ A σ₁ (.fst A1 B1 p₁))
          (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))) (.ext Γ A) :=
        .wfSubEq_conv hδ1 (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_refl (.wfSub_ext hσ1 hA hf1w))
          (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2) (.eqTm_symm hf1_eq))
      have hδ2' : WfSubEq .empty (.extEq Γ A (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
            (.fst A2 B2 (.map Γ (.sigma A B) δ p₂)) (.refl σ₂)
            (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
              (.mapEq Γ (.sigma A B) δ p₁ p₂ α)))
          (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₁)))
          (.ext Γ A σ₂ (.map Γ A δ (.fst A1 B1 p₂))) (.ext Γ A) :=
        .wfSubEq_conv (.wfSubEq_extEq hA (.wfSubEq_refl hσ2) (.wfTm_fst hA2 hB2 hpm1)
            (.wfTm_fst hA2 hB2 hpm2)
            (.wfTmEq_conv (.wfTmEq_fstEq hA2 hB2 hαm') (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
              (.eqTm_symm (.eqTm_map_refl hσ2 hA (.wfTm_fst hA2 hB2 hpm1)))
              (.eqTm_refl (.wfTm_fst hA2 hB2 hpm2))))
          (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_refl (.wfSub_ext hσ2 hA (.wfTm_fst hA2 hB2 hpm1)))
          (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσ2) hf2_eq)
      exact .eqTm_trans hm1 (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hB hδ1' hδ2'
          (.wfTm_conv hs1w (.eqCtx_refl .wfCtx_empty) (eqTy_pi_fiber_subst hΓ hA hB hσ1 hf1w))))
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_L
          (.eqTm_refl (.wfTm_conv hs1w (.eqCtx_refl .wfCtx_empty)
            (eqTy_pi_fiber_subst hΓ hA hB hσ1 hf1w)))))
    have htgt_eq := Judge.eqTm_symm (.eqTm_map_sigma_snd hA hB hδwf hα.2.2.1.1)
    have hse_eq := Judge.eqTmEq_sndEq_mapEq_sigma hA hB hδwf hα.2.2.2.1
    have hse_m : (Q.fiber (.ext Γ A σ₂ (.fst A2 B2 (.map Γ (.sigma A B) δ p₂)))).hom
        (.map (.ext .empty A2) B2 (subEqSingle .empty A2 (.fst A2 B2 (.map Γ (.sigma A B) δ p₁))
          (.fst A2 B2 (.map Γ (.sigma A B) δ p₂))
          (.fstEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
            (.mapEq Γ (.sigma A B) δ p₁ p₂ α)))
          (.snd A2 B2 (.map Γ (.sigma A B) δ p₁)))
        (.snd A2 B2 (.map Γ (.sigma A B) δ p₂))
        (.sndEq A2 B2 (.map Γ (.sigma A B) δ p₁) (.map Γ (.sigma A B) δ p₂)
          (.mapEq Γ (.sigma A B) δ p₁ p₂ α)) := by
      rw [← hQ.fiber_resp (extPres_ext_obj hG hP h2 (hP.map_obj hδ hα.2.2.1.2.1))
        (extPres_ext_obj hG hP h2 h2m.2.1) hext2]
      exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 (hP.map_obj hδ hα.2.2.1.2.1))).hom_resp
        (.wfTm_conv (.wfTm_map hB2 hsub2 (.wfTm_snd hA2 hB2 hpm1)) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty_2m hty_2m'))
        (.wfTm_conv (.wfTm_snd hA2 hB2 hpm2) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty_2m hty_2m'))
        (.wfTmEq_conv (.wfTmEq_sndEq hA2 hB2 hαm') (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty_2m hty_2m')
          (.eqTm_refl (.wfTm_map hB2 hsub2 (.wfTm_snd hA2 hB2 hpm1)))
          (.eqTm_refl (.wfTm_snd hA2 hB2 hpm2)))
        (.eqTm_trans hsrc_R (.eqTm_symm hsrc_L)) htgt_eq
        (.eqTmEq_conv (.eqTmEq_symm hse_eq) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσ2 hA (.wfTm_map hA hδwf hf2w)) hB))
          (.eqTm_symm hsrc_R) (.eqTm_symm htgt_eq))
        hstep
    exact ⟨h2, h1m, h2m, hαm, hfe_m, hse_m⟩

/-- `sigmaFam` respects `Γ₁ ≡ Γ₂`, `A₁ ≡ A₂`, `B₁ ≡ B₂`. -/
theorem sigmaFam_eq_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ B₁ B₂ : RawTy} {P Q : TyFamPres}
    (hG : PresentedByCtx Γ₁ G) (hΓ₂ : WfCtx Γ₂) (hΓ : EqCtx Γ₁ Γ₂)
    (hP1 : PresentedByTyFamily Γ₁ G A₁ P) (hA₂ : WfTy Γ₂ A₂) (hA : EqTy Γ₁ A₁ A₂)
    (hQ1 : PresentedByTyFamily (.ext Γ₁ A₁) (extPres G Γ₁ A₁ P) B₁ Q)
    (hB₂ : WfTy (.ext Γ₂ A₂) B₂) (hB : EqTy (.ext Γ₁ A₁) B₁ B₂) :
    sigmaFam G Γ₁ A₁ B₁ P Q = sigmaFam G Γ₂ A₂ B₂ P Q := by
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
      (hQb : PresentedByTyFamily (.ext Γb Ab) (extPres G Γb Ab P) Bb Q),
      EqCtx Γa Γb → EqTy Γa Aa Ab → EqTy (.ext Γa Aa) Ba Bb →
      ∀ σ, G.obj σ →
      (∀ p, (sigmaFiber Γa Aa Ba P Q σ).obj p → (sigmaFiber Γb Ab Bb P Q σ).obj p) ∧
      (∀ p₁ p₂ α, (sigmaFiber Γa Aa Ba P Q σ).hom p₁ p₂ α →
        (sigmaFiber Γb Ab Bb P Q σ).hom p₁ p₂ α) := by
    intro Γa Γb Aa Ab Ba Bb hGa hGb hPa hPb hQa hQb eΓ eA eB σ hσ
    have hσa := hGa.obj_wf hσ; have hσb := hGb.obj_wf hσ
    have hAa' := Judge.wfTy_substTy hσa hPa.wfTy; have hAb' := Judge.wfTy_substTy hσb hPb.wfTy
    have hBa' := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hPa.wfTy hσa) hQa.wfTy
    have hBb' := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hPb.wfTy hσb) hQb.wfTy
    have hAeq : EqTy .empty (.substTy Γa Aa σ) (.substTy Γb Ab σ) :=
      .eqTy_substTy_cong eΓ (.eqSub_refl hσa) eA
    have hBeq : EqTy (.ext .empty (.substTy Γa Aa σ))
        (.substTy (.ext Γa Aa) Ba (liftSub .empty Γa Aa σ))
        (.substTy (.ext Γb Ab) Bb (liftSub .empty Γb Ab σ)) :=
      .eqTy_substTy_cong (.eqCtx_ext eΓ eA)
        (eqSub_liftSub_cong .wfCtx_empty hPa.wfTy hσa (.eqCtx_refl .wfCtx_empty) eΓ eA
          (.eqSub_refl hσa)) eB
    have hSigeq : EqTy .empty (.substTy Γa (.sigma Aa Ba) σ) (.substTy Γb (.sigma Ab Bb) σ) :=
      .eqTy_substTy_cong eΓ (.eqSub_refl hσa) (.eqTy_sigma_cong eA eB)
    have hEeq := extPres_eq_of_eq hGa hPa hGb.wfCtx hPb.wfTy eΓ eA
    set Aa' := RawTy.substTy Γa Aa σ; set Ab' := RawTy.substTy Γb Ab σ
    set Ba' := RawTy.substTy (.ext Γa Aa) Ba (liftSub .empty Γa Aa σ)
    set Bb' := RawTy.substTy (.ext Γb Ab) Bb (liftSub .empty Γb Ab σ)
    have hobj : ∀ p, (sigmaFiber Γa Aa Ba P Q σ).obj p → (sigmaFiber Γb Ab Bb P Q σ).obj p := by
      intro p hp
      have hpb := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hSigeq
      have hpa' := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_sigma_subst hσa hPa.wfTy hQa.wfTy)
      have hpb' := Judge.wfTm_conv hpb (.eqCtx_refl .wfCtx_empty)
        (.eqTy_sigma_subst hσb hPb.wfTy hQb.wfTy)
      have hfeq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hpa')
      have hfb : (P.fiber σ).obj (.fst Ab' Bb' p) :=
        (hPa.fiber_pres hσ).obj_resp
          (.wfTm_conv (.wfTm_fst hAb' hBb' hpb') (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
          hfeq hp.2.1
      have hext_eq : EqSub .empty (.ext Γa Aa σ (.fst Aa' Ba' p)) (.ext Γb Ab σ (.fst Ab' Bb' p))
          (.ext Γa Aa) :=
        .eqSub_ext_cong eΓ eA (.eqSub_refl hσa) hfeq
      have hobj_b : (extPres G Γa Aa P).obj (.ext Γb Ab σ (.fst Ab' Bb' p)) :=
        hEeq ▸ extPres_ext_obj hGb hPb hσ hfb
      have hsb_m : (Q.fiber (.ext Γb Ab σ (.fst Ab' Bb' p))).obj (.snd Ab' Bb' p) := by
        rw [← hQa.fiber_resp (extPres_ext_obj hGa hPa hσ hp.2.1) hobj_b hext_eq]
        exact (hQa.fiber_pres (extPres_ext_obj hGa hPa hσ hp.2.1)).obj_resp
          (.wfTm_conv (.wfTm_snd hAb' hBb' hpb') (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans (eqTy_pi_fiber_subst hGb.wfCtx hPb.wfTy hQb.wfTy hσb
                (.wfTm_fst hAb' hBb' hpb'))
              (.eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext eΓ eA) hext_eq eB))))
          (.eqTm_conv (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hpa')) (.eqCtx_refl .wfCtx_empty)
            (eqTy_pi_fiber_subst hGa.wfCtx hPa.wfTy hQa.wfTy hσa (.wfTm_fst hAa' hBa' hpa')))
          hp.2.2
      exact ⟨hpb, hfb, hsb_m⟩
    refine ⟨hobj, fun p₁ p₂ α h ↦ ?_⟩
    have h1b := hobj p₁ h.1; have h2b := hobj p₂ h.2.1
    have hαb : WfTmEq .empty α p₁ p₂ (.substTy Γb (.sigma Ab Bb) σ) :=
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hSigeq
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hp1a := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_sigma_subst hσa hPa.wfTy hQa.wfTy)
    have hp2a := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_sigma_subst hσa hPa.wfTy hQa.wfTy)
    have hp1b := Judge.wfTm_conv h1b.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_sigma_subst hσb hPb.wfTy hQb.wfTy)
    have hp2b := Judge.wfTm_conv h2b.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_sigma_subst hσb hPb.wfTy hQb.wfTy)
    have hαa' : WfTmEq .empty α p₁ p₂ (.sigma Aa' Ba') :=
      .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσa hPa.wfTy hQa.wfTy)
        (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
    have hαb' : WfTmEq .empty α p₁ p₂ (.sigma Ab' Bb') :=
      .wfTmEq_conv hαb (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσb hPb.wfTy hQb.wfTy)
        (.eqTm_refl h1b.1) (.eqTm_refl h2b.1)
    have hf1_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp1a)
    have hf2_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp2a)
    have hfe_eq := Judge.eqTmEq_fstEq_cong hAeq hBeq (.eqTm_refl hp1a) (.eqTm_refl hp2a)
      (.eqTmEq_refl hαa')
    have hfeb : (P.fiber σ).hom (.fst Ab' Bb' p₁) (.fst Ab' Bb' p₂) (.fstEq Ab' Bb' p₁ p₂ α) :=
      (hPa.fiber_pres hσ).hom_resp
        (.wfTm_conv (.wfTm_fst hAb' hBb' hp1b) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
        (.wfTm_conv (.wfTm_fst hAb' hBb' hp2b) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
        (.wfTmEq_conv (.wfTmEq_fstEq hAb' hBb' hαb') (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq)
          (.eqTm_refl (.wfTm_fst hAb' hBb' hp1b)) (.eqTm_refl (.wfTm_fst hAb' hBb' hp2b)))
        hf1_eq hf2_eq hfe_eq h.2.2.2.1
    have hext2 : EqSub .empty (.ext Γa Aa σ (.fst Aa' Ba' p₂)) (.ext Γb Ab σ (.fst Ab' Bb' p₂))
        (.ext Γa Aa) :=
      .eqSub_ext_cong eΓ eA (.eqSub_refl hσa) hf2_eq
    have hobj_b : (extPres G Γa Aa P).obj (.ext Γb Ab σ (.fst Ab' Bb' p₂)) :=
      hEeq ▸ extPres_ext_obj hGb hPb hσ h2b.2.1
    have hty2a := eqTy_pi_fiber_subst hGa.wfCtx hPa.wfTy hQa.wfTy hσa (.wfTm_fst hAa' hBa' hp2a)
    have hty2b := eqTy_pi_fiber_subst hGb.wfCtx hPb.wfTy hQb.wfTy hσb (.wfTm_fst hAb' hBb' hp2b)
    have hty_ba : EqTy .empty (.substTy (.ext Γb Ab) Bb (.ext Γb Ab σ (.fst Ab' Bb' p₂)))
        (.substTy (.ext Γa Aa) Ba (.ext Γa Aa σ (.fst Aa' Ba' p₂))) :=
      .eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext eΓ eA) hext2 eB)
    have hsub_a := wfSubEq_subEqSingle .wfCtx_empty hAa' (.wfTm_fst hAa' hBa' hp1a)
      (.wfTm_fst hAa' hBa' hp2a) (.wfTmEq_fstEq hAa' hBa' hαa')
    have hsub_b := wfSubEq_subEqSingle .wfCtx_empty hAb' (.wfTm_fst hAb' hBb' hp1b)
      (.wfTm_fst hAb' hBb' hp2b) (.wfTmEq_fstEq hAb' hBb' hαb')
    have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hAa' (.wfTm_fst hAa' hBa' hp1a)
      (.wfTm_fst hAa' hBa' hp2a) (.eqCtx_refl .wfCtx_empty) hAeq hf1_eq hf2_eq hfe_eq
    have hseb : (Q.fiber (.ext Γb Ab σ (.fst Ab' Bb' p₂))).hom
        (.map (.ext .empty Ab') Bb' (subEqSingle .empty Ab' (.fst Ab' Bb' p₁) (.fst Ab' Bb' p₂)
          (.fstEq Ab' Bb' p₁ p₂ α)) (.snd Ab' Bb' p₁))
        (.snd Ab' Bb' p₂) (.sndEq Ab' Bb' p₁ p₂ α) := by
      rw [← hQa.fiber_resp (extPres_ext_obj hGa hPa hσ h.2.1.2.1) hobj_b hext2]
      exact (hQa.fiber_pres (extPres_ext_obj hGa hPa hσ h.2.1.2.1)).hom_resp
        (.wfTm_conv (.wfTm_map hBb' hsub_b (.wfTm_snd hAb' hBb' hp1b)) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2b hty_ba))
        (.wfTm_conv (.wfTm_snd hAb' hBb' hp2b) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2b hty_ba))
        (.wfTmEq_conv (.wfTmEq_sndEq hAb' hBb' hαb') (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty2b hty_ba)
          (.eqTm_refl (.wfTm_map hBb' hsub_b (.wfTm_snd hAb' hBb' hp1b)))
          (.eqTm_refl (.wfTm_snd hAb' hBb' hp2b)))
        (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
            (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp1a)))
          (.eqCtx_refl .wfCtx_empty) hty2a)
        (.eqTm_conv (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp2a)) (.eqCtx_refl .wfCtx_empty) hty2a)
        (.eqTmEq_conv (.eqTmEq_sndEq_cong hAeq hBeq (.eqTm_refl hp1a) (.eqTm_refl hp2a)
            (.eqTmEq_refl hαa')) (.eqCtx_refl .wfCtx_empty) hty2a
          (.eqTm_refl (.wfTm_map hBa' hsub_a (.wfTm_snd hAa' hBa' hp1a)))
          (.eqTm_refl (.wfTm_snd hAa' hBa' hp2a)))
        h.2.2.2.2
    exact ⟨h1b, h2b, hαb, hfeb, hseb⟩
  ext σ M
  · simp only [sigmaFam, TyFamPres.restrict_fiber_obj]
    exact ⟨fun ⟨hσ, hM⟩ ↦ ⟨hσ, (hdir hG hG2 hP1 hP2 hQ1 hQ2 hΓ hA hB σ hσ).1 M hM⟩,
      fun ⟨hσ, hM⟩ ↦ ⟨hσ, (hdir hG2 hG hP2 hP1 hQ2 hQ1 (.eqCtx_symm hΓ)
        (.eqTy_conv (.eqTy_symm hA) hΓ) (.eqTy_conv (.eqTy_symm hB) (.eqCtx_ext hΓ hA)) σ hσ).1
        M hM⟩⟩
  · simp only [sigmaFam, TyFamPres.restrict_fiber_hom]
    exact ⟨fun ⟨hσ, hα⟩ ↦ ⟨hσ, (hdir hG hG2 hP1 hP2 hQ1 hQ2 hΓ hA hB σ hσ).2 _ _ _ hα⟩,
      fun ⟨hσ, hα⟩ ↦ ⟨hσ, (hdir hG2 hG hP2 hP1 hQ2 hQ1 (.eqCtx_symm hΓ)
        (.eqTy_conv (.eqTy_symm hA) hΓ) (.eqTy_conv (.eqTy_symm hB) (.eqCtx_ext hΓ hA)) σ hσ).2
        _ _ _ hα⟩⟩

/-- Substitution law `substTyFam` distributes over `sigmaFam` on the nose. -/
theorem substTyFam_sigma {Γ Δ : RawCtx} {G D : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {θ : RawSub} (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hP : PresentedByTyFamily Δ D A P)
    (hQ : PresentedByTyFamily (.ext Δ A) (extPres D Δ A P) B Q)
    (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (sigmaFam D Δ A B P Q) θ =
      sigmaFam G Γ (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (substTyFam G Γ Δ P θ)
        (substTyFam (extPres G Γ (.substTy Δ A θ) (substTyFam G Γ Δ P θ))
          (.ext Γ (.substTy Δ A θ)) (.ext Δ A) Q (liftSub Γ Δ A θ)) := by
  have hPsig := presentedByTyFamily_sigma hD hP hQ
  have hAθ := Judge.wfTy_substTy hθ.wf hP.wfTy
  have hPθ := presentedByTyFamily_substTy hG hD hP hθ
  have hDext := presentedByCtx_ext hD hP
  have hlift := redSub_liftSub hG hD hP hθ
  have hBθ := Judge.wfTy_substTy hlift.wf hQ.wfTy
  set Aθ := RawTy.substTy Δ A θ
  set Bθ := RawTy.substTy (.ext Δ A) B (liftSub Γ Δ A θ)
  set Pθ := substTyFam G Γ Δ P θ
  set Qθ := substTyFam (extPres G Γ Aθ Pθ) (.ext Γ Aθ) (.ext Δ A) Q (liftSub Γ Δ A θ)
  have hfiber : ∀ {σ}, G.obj σ →
      sigmaFiber Δ A B P Q (.comp Γ σ θ) = sigmaFiber Γ Aθ Bθ Pθ Qθ σ := by
    intro σ hσ
    have hσw := hG.obj_wf hσ; have hσθ := hθ.obj hσ; have hσθw := hD.obj_wf hσθ
    have hA_R := Judge.wfTy_substTy hσw hAθ; have hA_L := Judge.wfTy_substTy hσθw hP.wfTy
    have hB_R := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hAθ hσw) hBθ
    have hB_L := Judge.wfTy_substTy (wfSub_liftSub .wfCtx_empty hP.wfTy hσθw) hQ.wfTy
    set A_R := RawTy.substTy Γ Aθ σ; set A_L := RawTy.substTy Δ A (.comp Γ σ θ)
    set B_R := RawTy.substTy (.ext Γ Aθ) Bθ (liftSub .empty Γ Aθ σ)
    set B_L := RawTy.substTy (.ext Δ A) B (liftSub .empty Δ A (.comp Γ σ θ))
    have hAeq : EqTy .empty A_R A_L := .eqTy_substTy_comp hσw hθ.wf hP.wfTy
    have hBeq : EqTy (.ext .empty A_R) B_R B_L :=
      .eqTy_trans (.eqTy_substTy_comp (wfSub_liftSub .wfCtx_empty hAθ hσw) hlift.wf hQ.wfTy)
        (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
          (eqSub_comp_liftSub_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf)
          (.eqTy_refl hQ.wfTy))
    have hSigeq : EqTy .empty (.substTy Γ (.sigma Aθ Bθ) σ)
        (.substTy Δ (.sigma A B) (.comp Γ σ θ)) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl hσw)
          (.eqTy_symm (.eqTy_sigma_subst hθ.wf hP.wfTy hQ.wfTy)))
        (.eqTy_substTy_comp hσw hθ.wf (.wfTy_sigma hP.wfTy hQ.wfTy))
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
    have hfwd_obj : ∀ p, (sigmaFiber Δ A B P Q (.comp Γ σ θ)).obj p →
        (sigmaFiber Γ Aθ Bθ Pθ Qθ σ).obj p := by
      intro p hp
      have hpR := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hSigeq)
      have hpRp := Judge.wfTm_conv hpR (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσw hAθ hBθ)
      have hfeq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hpRp)
      have hfR_L : (P.fiber (.comp Γ σ θ)).obj (.fst A_R B_R p) :=
        (hP.fiber_pres hσθ).obj_resp (.wfTm_conv (.wfTm_fst hA_R hB_R hpRp)
          (.eqCtx_refl .wfCtx_empty) hAeq)
          (.eqTm_conv (.eqTm_symm hfeq) (.eqCtx_refl .wfCtx_empty) hAeq) hp.2.1
      have hfR : (Pθ.fiber σ).obj (.fst A_R B_R p) := hPf.symm ▸ hfR_L
      have hext_eq : EqSub .empty (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p))
          (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p)) (.ext Δ A) :=
        .eqSub_ext_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hP.wfTy) (.eqSub_refl hσθw)
          (.eqTm_conv hfeq (.eqCtx_refl .wfCtx_empty) hAeq)
      have htyR := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw (.wfTm_fst hA_R hB_R hpRp)
      have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ (.fst A_R B_R p)))
          (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p))) :=
        .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ (.wfTm_fst hA_R hB_R hpRp)) hlift.wf
            hQ.wfTy)
          (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
            (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf
              (.wfTm_fst hA_R hB_R hpRp)) (.eqTy_refl hQ.wfTy))
      have hsR : (Qθ.fiber (.ext Γ Aθ σ (.fst A_R B_R p))).obj (.snd A_R B_R p) := by
        rw [hQf hfR_L, hQ.fiber_resp (extPres_ext_obj hD hP hσθ hfR_L)
          (extPres_ext_obj hD hP hσθ hp.2.1) hext_eq]
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ hp.2.1)).obj_resp
          (.wfTm_conv (.wfTm_snd hA_R hB_R hpRp) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans htyR (.eqTy_trans htyRL
              (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx) hext_eq (.eqTy_refl hQ.wfTy)))))
          (.eqTm_conv (.eqTm_symm (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hpRp)))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_trans htyR (.eqTy_trans htyRL
              (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx) hext_eq (.eqTy_refl hQ.wfTy)))))
          hp.2.2
      exact ⟨hpR, hfR, hsR⟩
    have hbwd_obj : ∀ p, (sigmaFiber Γ Aθ Bθ Pθ Qθ σ).obj p →
        (sigmaFiber Δ A B P Q (.comp Γ σ θ)).obj p := by
      intro p hp
      have hpL := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hSigeq
      have hpRp := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσw hAθ hBθ)
      have hpLp := Judge.wfTm_conv hpL (.eqCtx_refl .wfCtx_empty)
        (.eqTy_sigma_subst hσθw hP.wfTy hQ.wfTy)
      have hfR_L : (P.fiber (.comp Γ σ θ)).obj (.fst A_R B_R p) := hPf ▸ hp.2.1
      have hfeq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hpRp)
      have hfL : (P.fiber (.comp Γ σ θ)).obj (.fst A_L B_L p) :=
        (hP.fiber_pres hσθ).obj_resp (.wfTm_fst hA_L hB_L hpLp)
          (.eqTm_conv hfeq (.eqCtx_refl .wfCtx_empty) hAeq) hfR_L
      have hext_eq : EqSub .empty (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p))
          (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p)) (.ext Δ A) :=
        .eqSub_ext_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hP.wfTy) (.eqSub_refl hσθw)
          (.eqTm_conv hfeq (.eqCtx_refl .wfCtx_empty) hAeq)
      have htyR := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw (.wfTm_fst hA_R hB_R hpRp)
      have htyL := eqTy_pi_fiber_subst hD.wfCtx hP.wfTy hQ.wfTy hσθw (.wfTm_fst hA_L hB_L hpLp)
      have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ (.fst A_R B_R p)))
          (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p))) :=
        .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ (.wfTm_fst hA_R hB_R hpRp)) hlift.wf
            hQ.wfTy)
          (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
            (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf
              (.wfTm_fst hA_R hB_R hpRp)) (.eqTy_refl hQ.wfTy))
      have hs_mem := hp.2.2; rw [hQf hfR_L] at hs_mem
      have hsL : (Q.fiber (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p))).obj (.snd A_L B_L p) := by
        rw [← hQ.fiber_resp (extPres_ext_obj hD hP hσθ hfR_L)
          (extPres_ext_obj hD hP hσθ hfL) hext_eq]
        exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ hfR_L)).obj_resp
          (.wfTm_conv (.wfTm_snd hA_L hB_L hpLp) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans htyL (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (.eqSub_symm hext_eq) (.eqTy_refl hQ.wfTy))))
          (.eqTm_conv (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hpRp)) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans htyR htyRL))
          hs_mem
      exact ⟨hpL, hfL, hsL⟩
    ext p₁ p₂ α
    · exact ⟨hfwd_obj p₁, hbwd_obj p₁⟩
    · constructor
      · intro h
        have h1R := hfwd_obj p₁ h.1; have h2R := hfwd_obj p₂ h.2.1
        have hαR : WfTmEq .empty α p₁ p₂ (.substTy Γ (.sigma Aθ Bθ) σ) :=
          .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hSigeq)
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
        have hp1Rp := Judge.wfTm_conv h1R.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_sigma_subst hσw hAθ hBθ)
        have hp2Rp := Judge.wfTm_conv h2R.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_sigma_subst hσw hAθ hBθ)
        have hαRp : WfTmEq .empty α p₁ p₂ (.sigma A_R B_R) :=
          .wfTmEq_conv hαR (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσw hAθ hBθ)
            (.eqTm_refl h1R.1) (.eqTm_refl h2R.1)
        have hf1_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp1Rp)
        have hf2_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp2Rp)
        have hfe_eq := Judge.eqTmEq_fstEq_cong hAeq hBeq (.eqTm_refl hp1Rp) (.eqTm_refl hp2Rp)
          (.eqTmEq_refl hαRp)
        have hfeR : (Pθ.fiber σ).hom (.fst A_R B_R p₁) (.fst A_R B_R p₂)
            (.fstEq A_R B_R p₁ p₂ α) := by
          rw [hPf]
          exact (hP.fiber_pres hσθ).hom_resp
            (.wfTm_conv (.wfTm_fst hA_R hB_R hp1Rp) (.eqCtx_refl .wfCtx_empty) hAeq)
            (.wfTm_conv (.wfTm_fst hA_R hB_R hp2Rp) (.eqCtx_refl .wfCtx_empty) hAeq)
            (.wfTmEq_conv (.wfTmEq_fstEq hA_R hB_R hαRp) (.eqCtx_refl .wfCtx_empty) hAeq
              (.eqTm_refl (.wfTm_fst hA_R hB_R hp1Rp)) (.eqTm_refl (.wfTm_fst hA_R hB_R hp2Rp)))
            (.eqTm_conv (.eqTm_symm hf1_eq) (.eqCtx_refl .wfCtx_empty) hAeq)
            (.eqTm_conv (.eqTm_symm hf2_eq) (.eqCtx_refl .wfCtx_empty) hAeq)
            (.eqTmEq_conv (.eqTmEq_symm hfe_eq) (.eqCtx_refl .wfCtx_empty) hAeq hf1_eq hf2_eq)
            h.2.2.2.1
        have hf2R_L : (P.fiber (.comp Γ σ θ)).obj (.fst A_R B_R p₂) := hPf ▸ h2R.2.1
        have hext2 : EqSub .empty (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p₂))
            (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p₂)) (.ext Δ A) :=
          .eqSub_ext_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hP.wfTy) (.eqSub_refl hσθw)
            (.eqTm_conv hf2_eq (.eqCtx_refl .wfCtx_empty) hAeq)
        have hty2R := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw (.wfTm_fst hA_R hB_R hp2Rp)
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ (.fst A_R B_R p₂)))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p₂))) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ (.wfTm_fst hA_R hB_R hp2Rp)) hlift.wf
              hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf
                (.wfTm_fst hA_R hB_R hp2Rp)) (.eqTy_refl hQ.wfTy))
        have hty_all : EqTy .empty (.substTy (.ext .empty A_R) B_R (subSingle .empty A_R
              (.fst A_R B_R p₂)))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p₂))) :=
          .eqTy_trans hty2R (.eqTy_trans htyRL
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx) hext2 (.eqTy_refl hQ.wfTy)))
        have hsubR := wfSubEq_subEqSingle .wfCtx_empty hA_R (.wfTm_fst hA_R hB_R hp1Rp)
          (.wfTm_fst hA_R hB_R hp2Rp) (.wfTmEq_fstEq hA_R hB_R hαRp)
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA_R (.wfTm_fst hA_R hB_R hp1Rp)
          (.wfTm_fst hA_R hB_R hp2Rp) (.eqCtx_refl .wfCtx_empty) hAeq hf1_eq hf2_eq hfe_eq
        have hm_eq := Judge.eqTm_conv
          (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
            (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp1Rp))) (.eqCtx_refl .wfCtx_empty) hty_all
        have hs2_eq := Judge.eqTm_conv
          (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp2Rp)) (.eqCtx_refl .wfCtx_empty) hty_all
        have hseR : (Qθ.fiber (.ext Γ Aθ σ (.fst A_R B_R p₂))).hom
            (.map (.ext .empty A_R) B_R (subEqSingle .empty A_R (.fst A_R B_R p₁)
              (.fst A_R B_R p₂) (.fstEq A_R B_R p₁ p₂ α)) (.snd A_R B_R p₁))
            (.snd A_R B_R p₂) (.sndEq A_R B_R p₁ p₂ α) := by
          rw [hQf hf2R_L, hQ.fiber_resp (extPres_ext_obj hD hP hσθ hf2R_L)
            (extPres_ext_obj hD hP hσθ h.2.1.2.1) hext2]
          exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ h.2.1.2.1)).hom_resp
            (.wfTm_conv (.wfTm_map hB_R hsubR (.wfTm_snd hA_R hB_R hp1Rp))
              (.eqCtx_refl .wfCtx_empty) hty_all)
            (.wfTm_conv (.wfTm_snd hA_R hB_R hp2Rp) (.eqCtx_refl .wfCtx_empty) hty_all)
            (.wfTmEq_conv (.wfTmEq_sndEq hA_R hB_R hαRp) (.eqCtx_refl .wfCtx_empty) hty_all
              (.eqTm_refl (.wfTm_map hB_R hsubR (.wfTm_snd hA_R hB_R hp1Rp)))
              (.eqTm_refl (.wfTm_snd hA_R hB_R hp2Rp)))
            (.eqTm_symm hm_eq) (.eqTm_symm hs2_eq)
            (.eqTmEq_conv (.eqTmEq_symm (.eqTmEq_sndEq_cong hAeq hBeq (.eqTm_refl hp1Rp)
                (.eqTm_refl hp2Rp) (.eqTmEq_refl hαRp))) (.eqCtx_refl .wfCtx_empty) hty_all
              (.eqTm_conv hm_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_all))
              (.eqTm_conv hs2_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_all)))
            h.2.2.2.2
        exact ⟨h1R, h2R, hαR, hfeR, hseR⟩
      · intro h
        have h1L := hbwd_obj p₁ h.1; have h2L := hbwd_obj p₂ h.2.1
        have hαL : WfTmEq .empty α p₁ p₂ (.substTy Δ (.sigma A B) (.comp Γ σ θ)) :=
          .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) hSigeq
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
        have hp1Rp := Judge.wfTm_conv h.1.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_sigma_subst hσw hAθ hBθ)
        have hp2Rp := Judge.wfTm_conv h.2.1.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_sigma_subst hσw hAθ hBθ)
        have hp1Lp := Judge.wfTm_conv h1L.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_sigma_subst hσθw hP.wfTy hQ.wfTy)
        have hp2Lp := Judge.wfTm_conv h2L.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_sigma_subst hσθw hP.wfTy hQ.wfTy)
        have hαRp : WfTmEq .empty α p₁ p₂ (.sigma A_R B_R) :=
          .wfTmEq_conv h.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσw hAθ hBθ)
            (.eqTm_refl h.1.1) (.eqTm_refl h.2.1.1)
        have hαLp : WfTmEq .empty α p₁ p₂ (.sigma A_L B_L) :=
          .wfTmEq_conv hαL (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst hσθw hP.wfTy hQ.wfTy)
            (.eqTm_refl h1L.1) (.eqTm_refl h2L.1)
        have hf1_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp1Rp)
        have hf2_eq := Judge.eqTm_fst_cong hAeq hBeq (.eqTm_refl hp2Rp)
        have hfe_eq := Judge.eqTmEq_fstEq_cong hAeq hBeq (.eqTm_refl hp1Rp) (.eqTm_refl hp2Rp)
          (.eqTmEq_refl hαRp)
        have hfe_mem := h.2.2.2.1; rw [hPf] at hfe_mem
        have hfeL : (P.fiber (.comp Γ σ θ)).hom (.fst A_L B_L p₁) (.fst A_L B_L p₂)
            (.fstEq A_L B_L p₁ p₂ α) :=
          (hP.fiber_pres hσθ).hom_resp (.wfTm_fst hA_L hB_L hp1Lp) (.wfTm_fst hA_L hB_L hp2Lp)
            (.wfTmEq_fstEq hA_L hB_L hαLp)
            (.eqTm_conv hf1_eq (.eqCtx_refl .wfCtx_empty) hAeq)
            (.eqTm_conv hf2_eq (.eqCtx_refl .wfCtx_empty) hAeq)
            (.eqTmEq_conv hfe_eq (.eqCtx_refl .wfCtx_empty) hAeq
              (.eqTm_refl (.wfTm_fst hA_R hB_R hp1Rp)) (.eqTm_refl (.wfTm_fst hA_R hB_R hp2Rp)))
            hfe_mem
        have hf2R_L : (P.fiber (.comp Γ σ θ)).obj (.fst A_R B_R p₂) := hPf ▸ h.2.1.2.1
        have hext2 : EqSub .empty (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p₂))
            (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p₂)) (.ext Δ A) :=
          .eqSub_ext_cong (.eqCtx_refl hD.wfCtx) (.eqTy_refl hP.wfTy) (.eqSub_refl hσθw)
            (.eqTm_conv hf2_eq (.eqCtx_refl .wfCtx_empty) hAeq)
        have hty2R := eqTy_pi_fiber_subst hG.wfCtx hAθ hBθ hσw (.wfTm_fst hA_R hB_R hp2Rp)
        have hty2L := eqTy_pi_fiber_subst hD.wfCtx hP.wfTy hQ.wfTy hσθw (.wfTm_fst hA_L hB_L hp2Lp)
        have htyRL : EqTy .empty (.substTy (.ext Γ Aθ) Bθ (.ext Γ Aθ σ (.fst A_R B_R p₂)))
            (.substTy (.ext Δ A) B (.ext Δ A (.comp Γ σ θ) (.fst A_R B_R p₂))) :=
          .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hAθ (.wfTm_fst hA_R hB_R hp2Rp)) hlift.wf
              hQ.wfTy)
            (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx)
              (eqSub_ext_comp_liftSub .wfCtx_empty hG.wfCtx hD.wfCtx hP.wfTy hσw hθ.wf
                (.wfTm_fst hA_R hB_R hp2Rp)) (.eqTy_refl hQ.wfTy))
        have hsubR := wfSubEq_subEqSingle .wfCtx_empty hA_R (.wfTm_fst hA_R hB_R hp1Rp)
          (.wfTm_fst hA_R hB_R hp2Rp) (.wfTmEq_fstEq hA_R hB_R hαRp)
        have hsubL := wfSubEq_subEqSingle .wfCtx_empty hA_L (.wfTm_fst hA_L hB_L hp1Lp)
          (.wfTm_fst hA_L hB_L hp2Lp) (.wfTmEq_fstEq hA_L hB_L hαLp)
        have hsub_eq := eqSubEq_subEqSingle_cong .wfCtx_empty hA_R (.wfTm_fst hA_R hB_R hp1Rp)
          (.wfTm_fst hA_R hB_R hp2Rp) (.eqCtx_refl .wfCtx_empty) hAeq hf1_eq hf2_eq hfe_eq
        have hse_mem := h.2.2.2.2; rw [hQf hf2R_L] at hse_mem
        have hseL : (Q.fiber (.ext Δ A (.comp Γ σ θ) (.fst A_L B_L p₂))).hom
            (.map (.ext .empty A_L) B_L (subEqSingle .empty A_L (.fst A_L B_L p₁)
              (.fst A_L B_L p₂) (.fstEq A_L B_L p₁ p₂ α)) (.snd A_L B_L p₁))
            (.snd A_L B_L p₂) (.sndEq A_L B_L p₁ p₂ α) := by
          rw [← hQ.fiber_resp (extPres_ext_obj hD hP hσθ hf2R_L)
            (extPres_ext_obj hD hP hσθ h2L.2.1) hext2]
          exact (hQ.fiber_pres (extPres_ext_obj hD hP hσθ hf2R_L)).hom_resp
            (.wfTm_conv (.wfTm_map hB_L hsubL (.wfTm_snd hA_L hB_L hp1Lp))
              (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2L
                (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx) (.eqSub_symm hext2)
                  (.eqTy_refl hQ.wfTy))))
            (.wfTm_conv (.wfTm_snd hA_L hB_L hp2Lp) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty2L
                (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx) (.eqSub_symm hext2)
                  (.eqTy_refl hQ.wfTy))))
            (.wfTmEq_conv (.wfTmEq_sndEq hA_L hB_L hαLp) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty2L
                (.eqTy_substTy_cong (.eqCtx_refl hDext.wfCtx) (.eqSub_symm hext2)
                  (.eqTy_refl hQ.wfTy)))
              (.eqTm_refl (.wfTm_map hB_L hsubL (.wfTm_snd hA_L hB_L hp1Lp)))
              (.eqTm_refl (.wfTm_snd hA_L hB_L hp2Lp)))
            (.eqTm_conv (.eqTm_map_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq) hBeq hsub_eq
                (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp1Rp))) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty2R htyRL))
            (.eqTm_conv (.eqTm_snd_cong hAeq hBeq (.eqTm_refl hp2Rp)) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_trans hty2R htyRL))
            (.eqTmEq_conv (.eqTmEq_sndEq_cong hAeq hBeq (.eqTm_refl hp1Rp) (.eqTm_refl hp2Rp)
                (.eqTmEq_refl hαRp)) (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty2R htyRL)
              (.eqTm_refl (.wfTm_map hB_R hsubR (.wfTm_snd hA_R hB_R hp1Rp)))
              (.eqTm_refl (.wfTm_snd hA_R hB_R hp2Rp)))
            hse_mem
        exact ⟨h1L, h2L, hαL, hfeL, hseL⟩
  ext σ M
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPsig hθ hσ] at h
      simp only [sigmaFam, TyFamPres.restrict_fiber_obj] at h ⊢
      exact ⟨hσ, hfiber hσ ▸ h.2⟩
    · intro h
      simp only [sigmaFam, TyFamPres.restrict_fiber_obj] at h
      rw [substTyFam_fiber_of_redSub hD hPsig hθ h.1]
      simp only [sigmaFam, TyFamPres.restrict_fiber_obj]
      exact ⟨hθ.obj h.1, (hfiber h.1).symm ▸ h.2⟩
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPsig hθ hσ] at h
      simp only [sigmaFam, TyFamPres.restrict_fiber_hom] at h ⊢
      exact ⟨hσ, hfiber hσ ▸ h.2⟩
    · intro h
      simp only [sigmaFam, TyFamPres.restrict_fiber_hom] at h
      rw [substTyFam_fiber_of_redSub hD hPsig hθ h.1]
      simp only [sigmaFam, TyFamPres.restrict_fiber_hom]
      exact ⟨hθ.obj h.1, (hfiber h.1).symm ▸ h.2⟩

end

end Papers.arxiv_2308_09621
