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

public import Papers.arxiv_2308_09621.TwoDimSyntacticLaws

/-!
# Derived Syntactic Eliminator and Transport Laws of 2DTT

Proves derived `coeU`/`coeUEq`, `fstEq_symm`, `sndEq_symm`, `appEq_symm`, `map_idTy_homIntro`,
and `wkApp_subSingle` equations inside `Judge` for `TwoDimPresGrpd.lean` and
`TwoDimCanonicity.lean`.
-/

namespace Papers.arxiv_2308_09621

public section

private lemma wfTm_q_empty_univ_e : WfTm (.ext .empty .univ) (.q .empty .univ) .univ :=
  .wfTm_conv (.wfTm_q .wfCtx_empty (.wfTy_univ .wfCtx_empty))
    (.eqCtx_refl (.wfCtx_ext .wfCtx_empty (.wfTy_univ .wfCtx_empty)))
    (.eqTy_univ_subst (.wfSub_wk .wfCtx_empty (.wfTy_univ .wfCtx_empty)))

private lemma wfTm_univ_emp_e {Γ a} (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) :
    WfTm Γ a (.substTy .empty .univ (.emp Γ)) :=
  .wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))

private lemma wfSubEq_extEq_univ_e {Γ a b α}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ) (hα : WfTmEq Γ α a b .univ) :
    WfSubEq Γ (.extEq .empty .univ a b (.empEq Γ) α)
      (.ext .empty .univ (.emp Γ) a) (.ext .empty .univ (.emp Γ) b) (.ext .empty .univ) :=
  .wfSubEq_extEq (.wfTy_univ .wfCtx_empty) (.wfSubEq_empEq hΓ)
    (wfTm_univ_emp_e hΓ ha) (wfTm_univ_emp_e hΓ hb)
    (.wfTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) ha)) (.eqTm_refl hb))

private lemma eqSubEq_extEq_univ_refl {Γ a} (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) :
    EqSubEq Γ (.extEq .empty .univ a a (.empEq Γ) (.refl a))
      (.refl (.ext .empty .univ (.emp Γ) a))
      (.ext .empty .univ (.emp Γ) a) (.ext .empty .univ (.emp Γ) a) (.ext .empty .univ) := by
  have hU : WfTy .empty .univ := .wfTy_univ .wfCtx_empty
  have ha' := wfTm_univ_emp_e hΓ ha
  have hemp : EqSubEq Γ (.empEq Γ) (.refl (.emp Γ)) (.emp Γ) (.emp Γ) .empty :=
    .eqSubEq_symm (.eqSubEq_empEq_uniq (.wfSubEq_refl (.wfSub_emp hΓ)))
  have hα' : EqTmEq Γ (.refl a) (.refl a) (.map .empty .univ (.empEq Γ) a) a
      (.substTy .empty .univ (.emp Γ)) :=
    .eqTmEq_conv (.eqTmEq_refl (.wfTmEq_refl ha)) (.eqCtx_refl hΓ)
      (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) ha)) (.eqTm_refl ha)
  exact .eqSubEq_trans (.eqSubEq_extEq_cong (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hU)
      (.eqTm_refl ha') (.eqTm_refl ha') hemp hα')
    (.eqSubEq_extEq_refl (.wfSub_emp hΓ) hU ha')

private lemma eqSubEq_extEq_univ_trans {Γ a b c α₁ α₂}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ) (hc : WfTm Γ c .univ)
    (h1 : WfTmEq Γ α₁ a b .univ) (h2 : WfTmEq Γ α₂ b c .univ) :
    EqSubEq Γ
      (.trans (.ext .empty .univ (.emp Γ) b)
        (.extEq .empty .univ a b (.empEq Γ) α₁) (.extEq .empty .univ b c (.empEq Γ) α₂))
      (.extEq .empty .univ a c (.empEq Γ) (.trans b α₁ α₂))
      (.ext .empty .univ (.emp Γ) a) (.ext .empty .univ (.emp Γ) c) (.ext .empty .univ) := by
  have hU : WfTy .empty .univ := .wfTy_univ .wfCtx_empty
  have ha' := wfTm_univ_emp_e hΓ ha
  have hb' := wfTm_univ_emp_e hΓ hb
  have hc' := wfTm_univ_emp_e hΓ hc
  have h1' : WfTmEq Γ α₁ (.map .empty .univ (.empEq Γ) a) b (.substTy .empty .univ (.emp Γ)) :=
    .wfTmEq_conv h1 (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) ha)) (.eqTm_refl hb)
  have h2' : WfTmEq Γ α₂ (.map .empty .univ (.empEq Γ) b) c (.substTy .empty .univ (.emp Γ)) :=
    .wfTmEq_conv h2 (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) hb)) (.eqTm_refl hc)
  have htr_sub := Judge.eqSubEq_extEq_trans hU (.wfSubEq_empEq hΓ) (.wfSubEq_empEq hΓ)
    ha' hb' hc' h1' h2'
  have hemp2 : EqSubEq Γ (.trans (.emp Γ) (.empEq Γ) (.empEq Γ)) (.empEq Γ)
      (.emp Γ) (.emp Γ) .empty :=
    .eqSubEq_empEq_uniq (.wfSubEq_trans (.wfSubEq_empEq hΓ) (.wfSubEq_empEq hΓ))
  have hmU : EqTmEq Γ (.mapEq .empty .univ (.empEq Γ) (.map .empty .univ (.empEq Γ) a) b α₁) α₁
      (.map .empty .univ (.empEq Γ) a) b (.substTy .empty .univ (.emp Γ)) := by
    have hu := Judge.eqTmEq_mapEq_univ (.wfSubEq_empEq hΓ)
      (.wfTmEq_conv h1 (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_univ hΓ))
        (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) ha)) (.eqTm_refl hb))
    exact .eqTmEq_conv hu (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_refl (.wfTm_conv (.wfTm_map hU (.wfSubEq_empEq hΓ) ha') (.eqCtx_refl hΓ)
        (.eqTy_univ_subst (.wfSub_emp hΓ)))) (.eqTm_refl hb)
  have htr_tm : EqTmEq Γ
      (.trans (.map .empty .univ (.empEq Γ) b)
        (.mapEq .empty .univ (.empEq Γ) (.map .empty .univ (.empEq Γ) a) b α₁) α₂)
      (.trans b α₁ α₂)
      (.map .empty .univ (.trans (.emp Γ) (.empEq Γ) (.empEq Γ)) a) c
      (.substTy .empty .univ (.emp Γ)) := by
    have hmb : EqTm Γ (.map .empty .univ (.empEq Γ) b) b (.substTy .empty .univ (.emp Γ)) :=
      .eqTm_conv (.eqTm_map_univ (.wfSubEq_empEq hΓ) hb) (.eqCtx_refl hΓ)
        (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
    have h0 : EqTmEq Γ
        (.trans (.map .empty .univ (.empEq Γ) b)
          (.mapEq .empty .univ (.empEq Γ) (.map .empty .univ (.empEq Γ) a) b α₁) α₂)
        (.trans b α₁ α₂)
        (.map .empty .univ (.empEq Γ) a) c (.substTy .empty .univ (.emp Γ)) :=
      .eqTmEq_trans_cong hmb
        (.eqTmEq_conv hmU (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_substTy (.wfSub_emp hΓ) hU))
          (.eqTm_refl (.wfTm_map hU (.wfSubEq_empEq hΓ) ha')) (.eqTm_symm hmb))
        (.eqTmEq_refl h2')
    exact .eqTmEq_conv h0 (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_substTy (.wfSub_emp hΓ) hU))
      (.eqTm_map_cong (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hU) (.eqSubEq_symm hemp2)
        (.eqTm_refl ha'))
      (.eqTm_refl hc')
  exact .eqSubEq_trans htr_sub (.eqSubEq_extEq_cong (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hU)
    (.eqTm_refl ha') (.eqTm_refl hc') hemp2 htr_tm)

/-- `coeU Γ a a (refl a) M ≡ M`. -/
theorem eqTm_coeU_refl {Γ a M} (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hM : WfTm Γ M (.el a)) :
    EqTm Γ (coeU Γ a a (.refl a) M) M (.el a) := by
  have hU : WfTy .empty .univ := .wfTy_univ .wfCtx_empty
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty hU
  have hM' : WfTm Γ M (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  have h1 : EqTm Γ (coeU Γ a a (.refl a) M) M (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEU) (.eqTy_refl (.wfTy_el wfTm_q_empty_univ_e))
        (eqSubEq_extEq_univ_refl hΓ ha) (.eqTm_refl hM'))
      (.eqTm_map_refl (.wfSub_ext (.wfSub_emp hΓ) hU (wfTm_univ_emp_e hΓ ha))
        (.wfTy_el wfTm_q_empty_univ_e) hM')
  exact .eqTm_conv h1 (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ ha)

/-- `coeUEq Γ a a (refl a) M₁ M₂ β ≡ β`. -/
theorem eqTmEq_coeUEq_refl_sub {Γ a M₁ M₂ β}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hM₁ : WfTm Γ M₁ (.el a)) (hM₂ : WfTm Γ M₂ (.el a))
    (hβ : WfTmEq Γ β M₁ M₂ (.el a)) :
    EqTmEq Γ (coeUEq Γ a a (.refl a) M₁ M₂ β) β M₁ M₂ (.el a) := by
  have hU : WfTy .empty .univ := .wfTy_univ .wfCtx_empty
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty hU
  have hM₁' : WfTm Γ M₁ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM₁ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  have hM₂' : WfTm Γ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM₂ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  have hβ' : WfTmEq Γ β M₁ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTmEq_conv hβ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
      (.eqTm_refl hM₁) (.eqTm_refl hM₂)
  have h1 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hEU) (.eqTy_refl (.wfTy_el wfTm_q_empty_univ_e))
    (eqSubEq_extEq_univ_refl hΓ ha) (.eqTm_refl hM₁') (.eqTm_refl hM₂') (.eqTmEq_refl hβ')
  have h2 := Judge.eqTmEq_mapEq_refl_sub
    (.wfSub_ext (.wfSub_emp hΓ) hU (wfTm_univ_emp_e hΓ ha)) (.wfTy_el wfTm_q_empty_univ_e) hβ'
  have hc1 := Judge.eqTm_conv (eqTm_coeU_refl hΓ ha hM₁) (.eqCtx_refl hΓ)
    (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  have hc2 := Judge.eqTm_conv (eqTm_coeU_refl hΓ ha hM₂) (.eqCtx_refl hΓ)
    (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  exact .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_conv h1 (.eqCtx_refl hΓ)
    (.eqTy_refl (.wfTy_substTy (.wfSub_ext (.wfSub_emp hΓ) hU (wfTm_univ_emp_e hΓ ha))
      (.wfTy_el wfTm_q_empty_univ_e))) hc1 hc2) h2)
    (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ ha) (.eqTm_refl hM₁') (.eqTm_refl hM₂')

/-- `coeU Γ a c (trans b α₁ α₂) M ≡ coeU Γ b c α₂ (coeU Γ a b α₁ M)`. -/
theorem eqTm_coeU_trans {Γ a b c α₁ α₂ M}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ) (hc : WfTm Γ c .univ)
    (h1 : WfTmEq Γ α₁ a b .univ) (h2 : WfTmEq Γ α₂ b c .univ) (hM : WfTm Γ M (.el a)) :
    EqTm Γ (coeU Γ a c (.trans b α₁ α₂) M) (coeU Γ b c α₂ (coeU Γ a b α₁ M)) (.el c) := by
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty (.wfTy_univ .wfCtx_empty)
  have hδ1 := wfSubEq_extEq_univ_e hΓ ha hb h1
  have hδ2 := wfSubEq_extEq_univ_e hΓ hb hc h2
  have hδ_eq := eqSubEq_extEq_univ_trans hΓ ha hb hc h1 h2
  have hM' : WfTm Γ M (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  exact .eqTm_conv (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hEU)
      (.eqTy_refl (.wfTy_el wfTm_q_empty_univ_e)) (.eqSubEq_symm hδ_eq) (.eqTm_refl hM'))
    (.eqTm_map_trans (.wfTy_el wfTm_q_empty_univ_e) hδ1 hδ2 hM'))
    (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ hc)

/-- `coeUEq Γ a c (trans b α₁ α₂) M₁ M₂ β ≡ coeUEq Γ b c α₂ _ _ (coeUEq Γ a b α₁ M₁ M₂ β)`. -/
theorem eqTmEq_coeUEq_trans_sub {Γ a b c α₁ α₂ M₁ M₂ β}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ) (hc : WfTm Γ c .univ)
    (h1 : WfTmEq Γ α₁ a b .univ) (h2 : WfTmEq Γ α₂ b c .univ)
    (hM₁ : WfTm Γ M₁ (.el a)) (hM₂ : WfTm Γ M₂ (.el a)) (hβ : WfTmEq Γ β M₁ M₂ (.el a)) :
    EqTmEq Γ (coeUEq Γ a c (.trans b α₁ α₂) M₁ M₂ β)
      (coeUEq Γ b c α₂ (coeU Γ a b α₁ M₁) (coeU Γ a b α₁ M₂) (coeUEq Γ a b α₁ M₁ M₂ β))
      (coeU Γ a c (.trans b α₁ α₂) M₁) (coeU Γ a c (.trans b α₁ α₂) M₂) (.el c) := by
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty (.wfTy_univ .wfCtx_empty)
  have hq := wfTm_q_empty_univ_e
  have hδ1 := wfSubEq_extEq_univ_e hΓ ha hb h1
  have hδ2 := wfSubEq_extEq_univ_e hΓ hb hc h2
  have hδ_eq := eqSubEq_extEq_univ_trans hΓ ha hb hc h1 h2
  have hM₁' : WfTm Γ M₁ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM₁ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  have hM₂' : WfTm Γ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM₂ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  have hβ' : WfTmEq Γ β M₁ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTmEq_conv hβ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
      (.eqTm_refl hM₁) (.eqTm_refl hM₂)
  have hstep1 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hEU) (.eqTy_refl (.wfTy_el hq))
    (.eqSubEq_symm hδ_eq) (.eqTm_refl hM₁') (.eqTm_refl hM₂') (.eqTmEq_refl hβ')
  have hstep2 := Judge.eqTmEq_mapEq_trans_sub (.wfTy_el hq) hδ1 hδ2 hβ'
  have hmc1 : EqTm Γ (.map (.ext .empty .univ) (.el (.q .empty .univ))
      (.trans (.ext .empty .univ (.emp Γ) b) (.extEq .empty .univ a b (.empEq Γ) α₁)
        (.extEq .empty .univ b c (.empEq Γ) α₂)) M₁)
      (coeU Γ a c (.trans b α₁ α₂) M₁)
      (.substTy (.ext .empty .univ) (.el (.q .empty .univ)) (.ext .empty .univ (.emp Γ) c)) :=
    .eqTm_map_cong (.eqCtx_refl hEU) (.eqTy_refl (.wfTy_el hq)) hδ_eq (.eqTm_refl hM₁')
  have hmc2 : EqTm Γ (.map (.ext .empty .univ) (.el (.q .empty .univ))
      (.trans (.ext .empty .univ (.emp Γ) b) (.extEq .empty .univ a b (.empEq Γ) α₁)
        (.extEq .empty .univ b c (.empEq Γ) α₂)) M₂)
      (coeU Γ a c (.trans b α₁ α₂) M₂)
      (.substTy (.ext .empty .univ) (.el (.q .empty .univ)) (.ext .empty .univ (.emp Γ) c)) :=
    .eqTm_map_cong (.eqCtx_refl hEU) (.eqTy_refl (.wfTy_el hq)) hδ_eq (.eqTm_refl hM₂')
  have htyc := Judge.wfTy_substTy
    (.wfSub_ext (.wfSub_emp hΓ) (.wfTy_univ .wfCtx_empty) (wfTm_univ_emp_e hΓ hc)) (.wfTy_el hq)
  exact .eqTmEq_conv (.eqTmEq_trans hstep1 (.eqTmEq_conv hstep2 (.eqCtx_refl hΓ) (.eqTy_refl htyc)
    hmc1 hmc2)) (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ hc)
    (.eqTm_refl (.wfTm_conv (wfTm_coeU hΓ ha hc (.wfTmEq_trans h1 h2) hM₁)
      (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ hc))))
    (.eqTm_refl (.wfTm_conv (wfTm_coeU hΓ ha hc (.wfTmEq_trans h1 h2) hM₂)
      (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ hc))))

/-- `fstEq A B p₂ p₁ (symm α) ≡ symm (fstEq A B p₁ p₂ α)`. -/
theorem eqTmEq_fstEq_symm {Γ A B p₁ p₂ α}
    (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hp₁ : WfTm Γ p₁ (.sigma A B)) (hp₂ : WfTm Γ p₂ (.sigma A B))
    (hα : WfTmEq Γ α p₁ p₂ (.sigma A B)) :
    EqTmEq Γ (.fstEq A B p₂ p₁ (.symm α)) (.symm (.fstEq A B p₁ p₂ α))
      (.fst A B p₂) (.fst A B p₁) A := by
  have ht : EqTmEq Γ (.trans (.fst A B p₁) (.fstEq A B p₂ p₁ (.symm α)) (.fstEq A B p₁ p₂ α))
      (.refl (.fst A B p₂)) (.fst A B p₂) (.fst A B p₂) A :=
    .eqTmEq_trans (.eqTmEq_symm (.eqTmEq_fstEq_trans hA hB (.wfTmEq_symm hα) hα))
      (.eqTmEq_trans (.eqTmEq_fstEq_cong (.eqTy_refl hA) (.eqTy_refl hB) (.eqTm_refl hp₂)
          (.eqTm_refl hp₂) (.eqTmEq_symm_trans hα))
        (.eqTmEq_fstEq_refl hA hB hp₂))
  exact eqTmEq_eq_symm_of_trans_refl (.wfTm_fst hA hB hp₁) (.wfTm_fst hA hB hp₂)
    (.wfTmEq_fstEq hA hB (.wfTmEq_symm hα)) (.wfTmEq_fstEq hA hB hα) ht

/-- `sndEq A B p₂ p₁ (symm α) ≡ mapEq (subEqSingle (symm (fstEq α))) (symm (sndEq α))`. -/
theorem eqTmEq_sndEq_symm {Γ A B p₁ p₂ α}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hp₁ : WfTm Γ p₁ (.sigma A B)) (hp₂ : WfTm Γ p₂ (.sigma A B))
    (hα : WfTmEq Γ α p₁ p₂ (.sigma A B)) :
    EqTmEq Γ (.sndEq A B p₂ p₁ (.symm α))
      (.mapEq (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁) (.symm (.fstEq A B p₁ p₂ α)))
        (.snd A B p₂)
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁))
        (.symm (.sndEq A B p₁ p₂ α)))
      (.map (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁) (.fstEq A B p₂ p₁ (.symm α)))
        (.snd A B p₂))
      (.snd A B p₁) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₁))) := by
  have hΓA : WfCtx (.ext Γ A) := .wfCtx_ext hΓ hA
  have hf1 : WfTm Γ (.fst A B p₁) A := .wfTm_fst hA hB hp₁
  have hf2 : WfTm Γ (.fst A B p₂) A := .wfTm_fst hA hB hp₂
  have hs1 : WfTm Γ (.snd A B p₁) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₁))) :=
    .wfTm_snd hA hB hp₁
  have hs2 : WfTm Γ (.snd A B p₂) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) :=
    .wfTm_snd hA hB hp₂
  have hfe := Judge.wfTmEq_fstEq hA hB hα
  have hfes := Judge.wfTmEq_fstEq hA hB (.wfTmEq_symm hα)
  have hse := Judge.wfTmEq_sndEq hA hB hα
  have hses := Judge.wfTmEq_sndEq hA hB (.wfTmEq_symm hα)
  have hδ := wfSubEq_subEqSingle hΓ hA hf1 hf2 hfe
  have hδs := wfSubEq_subEqSingle hΓ hA hf2 hf1 hfes
  have hδ_sym := wfSubEq_subEqSingle hΓ hA hf2 hf1 (.wfTmEq_symm hfe)
  have hty1 := Judge.wfTy_substTy (wfSub_subSingle hΓ hA hf1) hB
  have hty2 := Judge.wfTy_substTy (wfSub_subSingle hΓ hA hf2) hB
  have hδs_eq : EqSubEq Γ
      (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁) (.fstEq A B p₂ p₁ (.symm α)))
      (.symm (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α)))
      (subSingle Γ A (.fst A B p₂)) (subSingle Γ A (.fst A B p₁)) (.ext Γ A) :=
    .eqSubEq_trans (eqSubEq_subEqSingle_cong hΓ hA hf2 hf1 (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqTm_refl hf2) (.eqTm_refl hf1) (eqTmEq_fstEq_symm hA hB hp₁ hp₂ hα))
      (eqSubEq_subEqSingle_symm hΓ hA hf1 hf2 hfe)
  have htr := Judge.eqTmEq_sndEq_trans hA hB (.wfTmEq_symm hα) hα
  have hm_top : EqTm Γ
      (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₂)
        (.fstEq A B p₂ p₂ (.trans p₁ (.symm α) α))) (.snd A B p₂))
      (.snd A B p₂) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_trans (eqSubEq_subEqSingle_cong hΓ hA hf2 hf2 (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (.eqTm_refl hf2) (.eqTm_refl hf2)
          (.eqTmEq_trans (.eqTmEq_fstEq_cong (.eqTy_refl hA) (.eqTy_refl hB) (.eqTm_refl hp₂)
            (.eqTm_refl hp₂) (.eqTmEq_symm_trans hα)) (.eqTmEq_fstEq_refl hA hB hp₂)))
          (eqSubEq_subEqSingle_refl hΓ hA hf2))
        (.eqTm_refl hs2))
      (.eqTm_map_refl (wfSub_subSingle hΓ hA hf2) hB hs2)
  have htr_refl : EqTmEq Γ (.sndEq A B p₂ p₂ (.trans p₁ (.symm α) α)) (.refl (.snd A B p₂))
      (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₂)
        (.fstEq A B p₂ p₂ (.trans p₁ (.symm α) α))) (.snd A B p₂))
      (.snd A B p₂) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) := by
    have h1 := Judge.eqTmEq_sndEq_cong (.eqTy_refl hA) (.eqTy_refl hB) (.eqTm_refl hp₂)
      (.eqTm_refl hp₂) (.eqTmEq_symm_trans hα)
    exact .eqTmEq_trans h1 (.eqTmEq_conv (.eqTmEq_sndEq_refl hA hB hp₂) (.eqCtx_refl hΓ)
      (.eqTy_refl hty2) (.eqTm_symm hm_top) (.eqTm_refl hs2))
  have hm2 : EqTm Γ
      (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁)
          (.fstEq A B p₂ p₁ (.symm α))) (.snd A B p₂)))
      (.snd A B p₂) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_refl hδ)
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδs_eq (.eqTm_refl hs2)))
      (eqTm_map_map_symm hΓA hB (wfSub_subSingle hΓ hA hf2) hδ hs2)
  have hinv : EqTmEq Γ
      (.mapEq (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁)
          (.fstEq A B p₂ p₁ (.symm α))) (.snd A B p₂))
        (.snd A B p₁) (.sndEq A B p₂ p₁ (.symm α)))
      (.symm (.sndEq A B p₁ p₂ α))
      (.snd A B p₂)
      (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
        (.snd A B p₁))
      (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))) :=
    eqTmEq_eq_symm_of_trans_refl (.wfTm_map hB hδ hs1) hs2
      (.wfTmEq_conv (.wfTmEq_mapEq hB hδ hses) (.eqCtx_refl hΓ) (.eqTy_refl hty2) hm2
        (.eqTm_refl (.wfTm_map hB hδ hs1)))
      hse (.eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm htr) htr_refl) (.eqCtx_refl hΓ)
        (.eqTy_refl hty2) hm_top (.eqTm_refl hs2))
  have hcancel := eqTmEq_mapEq_symm_mapEq hΓ hΓA hB (wfSub_subSingle hΓ hA hf1) hδ
    (.wfTm_map hB hδs hs2) hs1 hses
  have hback : EqTmEq Γ
      (.mapEq (.ext Γ A) B (.symm (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂)
          (.fstEq A B p₁ p₂ α)))
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁)
            (.fstEq A B p₂ p₁ (.symm α))) (.snd A B p₂)))
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁))
        (.mapEq (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁)
            (.fstEq A B p₂ p₁ (.symm α))) (.snd A B p₂))
          (.snd A B p₁) (.sndEq A B p₂ p₁ (.symm α))))
      (.mapEq (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁) (.symm (.fstEq A B p₁ p₂ α)))
        (.snd A B p₂)
        (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁))
        (.symm (.sndEq A B p₁ p₂ α)))
      (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₂) (.fst A B p₁)
        (.fstEq A B p₂ p₁ (.symm α))) (.snd A B p₂))
      (.snd A B p₁) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₁))) :=
    .eqTmEq_conv (.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_symm (eqSubEq_subEqSingle_symm hΓ hA hf1 hf2 hfe))
        hm2 (.eqTm_refl (.wfTm_map hB hδ hs1))
        (.eqTmEq_conv hinv (.eqCtx_refl hΓ) (.eqTy_refl hty2) (.eqTm_symm hm2)
          (.eqTm_refl (.wfTm_map hB hδ hs1))))
      (.eqCtx_refl hΓ) (.eqTy_refl hty1)
      (eqTm_map_symm_map hΓA hB (wfSub_subSingle hΓ hA hf1) hδ (.wfTm_map hB hδs hs2))
      (eqTm_map_symm_map hΓA hB (wfSub_subSingle hΓ hA hf1) hδ hs1)
  exact .eqTmEq_trans (.eqTmEq_symm hcancel) hback

/-- `appEq A B f₂ f₁ a₁ a₂ (symm α) β ≡ mapEq (subEqSingle β) (symm (appEq α (symm β)))`. -/
theorem eqTmEq_appEq_symm {Γ A B f₁ f₂ a₁ a₂ α β}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hf₁ : WfTm Γ f₁ (.pi A B)) (hf₂ : WfTm Γ f₂ (.pi A B))
    (ha₁ : WfTm Γ a₁ A) (ha₂ : WfTm Γ a₂ A)
    (hα : WfTmEq Γ α f₁ f₂ (.pi A B)) (hβ : WfTmEq Γ β a₁ a₂ A) :
    EqTmEq Γ (.appEq A B f₂ f₁ a₁ a₂ (.symm α) β)
      (.mapEq (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β)
        (.app A B f₂ a₁)
        (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β)) (.app A B f₁ a₂))
        (.symm (.appEq A B f₁ f₂ a₂ a₁ α (.symm β))))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₂ a₁))
      (.app A B f₁ a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂)) := by
  have hΓA : WfCtx (.ext Γ A) := .wfCtx_ext hΓ hA
  have hδ := wfSubEq_subEqSingle hΓ hA ha₂ ha₁ (.wfTmEq_symm hβ)
  have hδ' := wfSubEq_subEqSingle hΓ hA ha₁ ha₂ hβ
  have hty1 := Judge.wfTy_substTy (wfSub_subSingle hΓ hA ha₁) hB
  have hty2 := Judge.wfTy_substTy (wfSub_subSingle hΓ hA ha₂) hB
  have hfa21 := Judge.wfTm_app hA hB hf₂ ha₁
  have hfa12 := Judge.wfTm_app hA hB hf₁ ha₂
  have hδ_sym : EqSubEq Γ (subEqSingle Γ A a₁ a₂ β)
      (.symm (subEqSingle Γ A a₂ a₁ (.symm β)))
      (subSingle Γ A a₁) (subSingle Γ A a₂) (.ext Γ A) :=
    .eqSubEq_trans (eqSubEq_subEqSingle_cong hΓ hA ha₁ ha₂ (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqTm_refl ha₁) (.eqTm_refl ha₂) (.eqTmEq_symm (eqTmEq_symm_symm ha₁ ha₂ hβ)))
      (eqSubEq_subEqSingle_symm hΓ hA ha₂ ha₁ (.wfTmEq_symm hβ))
  have htr := Judge.eqTmEq_appEq_trans hA hB (.wfTmEq_symm hα) hα hβ (.wfTmEq_symm hβ)
  have hm_top : EqTm Γ
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₁ (.trans a₂ β (.symm β))) (.app A B f₂ a₁))
      (.app A B f₂ a₁) (.substTy (.ext Γ A) B (subSingle Γ A a₁)) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_trans (eqSubEq_subEqSingle_cong hΓ hA ha₁ ha₁ (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (.eqTm_refl ha₁) (.eqTm_refl ha₁) (.eqTmEq_trans_symm hβ))
          (eqSubEq_subEqSingle_refl hΓ hA ha₁))
        (.eqTm_refl hfa21))
      (.eqTm_map_refl (wfSub_subSingle hΓ hA ha₁) hB hfa21)
  have htr_refl : EqTmEq Γ (.appEq A B f₂ f₂ a₁ a₁ (.trans f₁ (.symm α) α) (.trans a₂ β (.symm β)))
      (.refl (.app A B f₂ a₁))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₁ (.trans a₂ β (.symm β))) (.app A B f₂ a₁))
      (.app A B f₂ a₁) (.substTy (.ext Γ A) B (subSingle Γ A a₁)) := by
    have h1 := Judge.eqTmEq_appEq_cong (.eqTy_refl hA) (.eqTy_refl hB)
      (.eqTm_refl hf₂) (.eqTm_refl hf₂) (.eqTm_refl ha₁) (.eqTm_refl ha₁)
      (.eqTmEq_symm_trans hα) (.eqTmEq_trans_symm hβ)
    exact .eqTmEq_trans h1 (.eqTmEq_conv (.eqTmEq_appEq_refl hA hB hf₂ ha₁) (.eqCtx_refl hΓ)
      (.eqTy_refl hty1) (.eqTm_symm hm_top) (.eqTm_refl hfa21))
  have hm1 : EqTm Γ (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₂ a₁)))
      (.app A B f₂ a₁) (.substTy (.ext Γ A) B (subSingle Γ A a₁)) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) (.eqSubEq_refl hδ)
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hδ_sym (.eqTm_refl hfa21)))
      (eqTm_map_map_symm hΓA hB (wfSub_subSingle hΓ hA ha₁) hδ hfa21)
  have hinv : EqTmEq Γ
      (.mapEq (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₂ a₁))
        (.app A B f₁ a₂) (.appEq A B f₂ f₁ a₁ a₂ (.symm α) β))
      (.symm (.appEq A B f₁ f₂ a₂ a₁ α (.symm β)))
      (.app A B f₂ a₁)
      (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β)) (.app A B f₁ a₂))
      (.substTy (.ext Γ A) B (subSingle Γ A a₁)) :=
    eqTmEq_eq_symm_of_trans_refl (.wfTm_map hB hδ hfa12) hfa21
      (.wfTmEq_conv (.wfTmEq_mapEq hB hδ (.wfTmEq_appEq hA hB (.wfTmEq_symm hα) hβ))
        (.eqCtx_refl hΓ) (.eqTy_refl hty1) hm1 (.eqTm_refl (.wfTm_map hB hδ hfa12)))
      (.wfTmEq_appEq hA hB hα (.wfTmEq_symm hβ))
      (.eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm htr) htr_refl) (.eqCtx_refl hΓ)
        (.eqTy_refl hty1) hm_top (.eqTm_refl hfa21))
  have hcancel := eqTmEq_mapEq_symm_mapEq hΓ hΓA hB (wfSub_subSingle hΓ hA ha₂) hδ
    (.wfTm_map hB hδ' hfa21) hfa12 (.wfTmEq_appEq hA hB (.wfTmEq_symm hα) hβ)
  have hback : EqTmEq Γ
      (.mapEq (.ext Γ A) B (.symm (subEqSingle Γ A a₂ a₁ (.symm β)))
        (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β))
          (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₂ a₁)))
        (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β)) (.app A B f₁ a₂))
        (.mapEq (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β))
          (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₂ a₁))
          (.app A B f₁ a₂) (.appEq A B f₂ f₁ a₁ a₂ (.symm α) β)))
      (.mapEq (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β)
        (.app A B f₂ a₁)
        (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₁ (.symm β)) (.app A B f₁ a₂))
        (.symm (.appEq A B f₁ f₂ a₂ a₁ α (.symm β))))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₂ a₁))
      (.app A B f₁ a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂)) :=
    .eqTmEq_conv (.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_symm hδ_sym) hm1 (.eqTm_refl (.wfTm_map hB hδ hfa12))
        (.eqTmEq_conv hinv (.eqCtx_refl hΓ) (.eqTy_refl hty1) (.eqTm_symm hm1)
          (.eqTm_refl (.wfTm_map hB hδ hfa12))))
      (.eqCtx_refl hΓ) (.eqTy_refl hty2)
      (eqTm_map_symm_map hΓA hB (wfSub_subSingle hΓ hA ha₂) hδ (.wfTm_map hB hδ' hfa21))
      (eqTm_map_symm_map hΓA hB (wfSub_subSingle hΓ hA ha₂) hδ hfa12)
  exact .eqTmEq_trans (.eqTmEq_symm hcancel) hback

/-- `map Δ (Id A M N) δ ((homIntro A M N α)[θ₁]) ≡ (homIntro A M N α)[θ₂]`. -/
theorem eqTm_map_idTy_homIntro {Γ Δ A M N α θ₁ θ₂ δ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hM : WfTm Δ M A) (hN : WfTm Δ N A)
    (hα : WfTmEq Δ α M N A) (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ)
    (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) :
    EqTm Γ (.map Δ (.idTy A M N) δ (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁))
      (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂) (.substTy Δ (.idTy A M N) θ₂) := by
  have hA1 := Judge.wfTy_substTy hθ₁ hA
  have hA2 := Judge.wfTy_substTy hθ₂ hA
  have hM1 := Judge.wfTm_substTm hθ₁ hA hM
  have hN1 := Judge.wfTm_substTm hθ₁ hA hN
  have hM2 := Judge.wfTm_substTm hθ₂ hA hM
  have hN2 := Judge.wfTm_substTm hθ₂ hA hN
  have hα1 := Judge.wfTmEq_substTmEq hθ₁ hA hα
  have hα2 := Judge.wfTmEq_substTmEq hθ₂ hA hα
  have hrM := Judge.wfTmEq_resp hA hM hδ
  have hrN := Judge.wfTmEq_resp hA hN hδ
  have hstep1 := Judge.eqTm_map_idTy hA hM hN hδ
    (.wfTm_substTm hθ₁ (.wfTy_idTy hA hM hN) (.wfTm_homIntro hA hα))
  have helim : EqTmEq Γ
      (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
        (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁))
      (.substTmEq Δ A M N α θ₁)
      (.substTm Δ A M θ₁) (.substTm Δ A N θ₁) (.substTy Δ A θ₁) :=
    .eqTmEq_trans (.eqTmEq_homElim_cong (.eqTy_refl hA1) (.eqTm_refl hM1) (.eqTm_refl hN1)
        (.eqTm_conv (.eqTm_homIntro_subst hθ₁ hA hα) (.eqCtx_refl hΓ)
          (.eqTy_idTy_subst hθ₁ hA hM hN)))
      (.eqTmEq_homElim_homIntro hA1 hα1)
  have hnat : EqTmEq Γ
      (.trans (.map Δ A δ (.substTm Δ A N θ₁))
        (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
          (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
            (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁)))
        (.resp Δ A N δ))
      (.trans (.substTm Δ A M θ₂) (.resp Δ A M δ) (.substTmEq Δ A M N α θ₂))
      (.map Δ A δ (.substTm Δ A M θ₁)) (.substTm Δ A N θ₂) (.substTy Δ A θ₂) :=
    .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl (.wfTm_map hA hδ hN1))
        (.eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hδ)
          (.eqTm_refl hM1) (.eqTm_refl hN1) helim)
        (.eqTmEq_refl hrN))
      (.eqTmEq_resp_nat hA hα hδ)
  have hbody : EqTmEq Γ
      (.trans (.map Δ A δ (.substTm Δ A M θ₁)) (.symm (.resp Δ A M δ))
        (.trans (.map Δ A δ (.substTm Δ A N θ₁))
          (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
            (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
              (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁)))
          (.resp Δ A N δ)))
      (.substTmEq Δ A M N α θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂) (.substTy Δ A θ₂) :=
    .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl (.wfTm_map hA hδ hM1))
        (.eqTmEq_refl (.wfTmEq_symm hrM)) hnat)
      (.eqTmEq_trans (.eqTmEq_symm (.eqTmEq_trans_assoc (.wfTmEq_symm hrM) hrM hα2))
        (.eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl hM2) (.eqTmEq_symm_trans hrM)
            (.eqTmEq_refl hα2))
          (.eqTmEq_id_trans hα2)))
  have hhom : EqTm Γ
      (.homIntro (.substTy Δ A θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂)
        (.trans (.map Δ A δ (.substTm Δ A M θ₁)) (.symm (.resp Δ A M δ))
          (.trans (.map Δ A δ (.substTm Δ A N θ₁))
            (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
              (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
                (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₁)))
            (.resp Δ A N δ))))
      (.homIntro (.substTy Δ A θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂)
        (.substTmEq Δ A M N α θ₂))
      (.substTy Δ (.idTy A M N) θ₂) :=
    .eqTm_conv (.eqTm_homIntro_cong (.eqTy_refl hA2) (.eqTm_refl hM2) (.eqTm_refl hN2) hbody)
      (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_idTy_subst hθ₂ hA hM hN))
  exact .eqTm_trans hstep1 (.eqTm_trans hhom (.eqTm_symm (.eqTm_homIntro_subst hθ₂ hA hα)))

/-- `(wkApp Γ A B f)[subSingle Γ A a] ≡ app A B f a`. -/
theorem eqTm_wkApp_subSingle {Γ A B f a}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hf : WfTm Γ f (.pi A B)) (ha : WfTm Γ a A) :
    EqTm Γ (.substTm (.ext Γ A) B (wkApp Γ A B f) (subSingle Γ A a))
      (.app A B f a) (.substTy (.ext Γ A) B (subSingle Γ A a)) := by
  have hΓA : WfCtx (.ext Γ A) := .wfCtx_ext hΓ hA
  have hsub := wfSub_subSingle hΓ hA ha
  have hwk := Judge.wfSub_wk hΓ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hlift := wfSub_liftSub hΓA hA hwk
  have hBlift := Judge.wfTy_substTy hlift hB
  have hfwk : WfTm (.ext Γ A) (.substTm Γ (.pi A B) f (.wk Γ A))
      (.pi (.substTy Γ A (.wk Γ A)) (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) :=
    .wfTm_conv (.wfTm_substTm hwk (.wfTy_pi hA hB) hf) (.eqCtx_refl hΓA)
      (.eqTy_pi_subst hwk hA hB)
  have hq := Judge.wfTm_q hΓ hA
  have happ_sub := Judge.eqTm_app_subst hsub hAwk hBlift hfwk hq
  -- Simplify `(f[wk])[subSingle a] ≡ f`, `q[subSingle a] ≡ a`, and the type annotations
  have hAeq : EqTy Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)) A :=
    .eqTy_trans (.eqTy_substTy_comp hsub hwk hA)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_subSingle_wk hΓ hA ha)
        (.eqTy_refl hA)) (.eqTy_substTy_id hA))
  have hBeq : EqTy (.ext Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (liftSub Γ (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a))) B := by
    have hcomp := eqSub_comp_liftSub_liftSub hΓ hΓA hΓ hA hsub hwk
    have hlid : EqSub (.ext Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))
        (liftSub Γ Γ A (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A))) (.id (.ext Γ A))
        (.ext Γ A) := by
      have hAcomp : EqTy Γ (.substTy Γ A (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A))) A :=
        .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_subSingle_wk hΓ hA ha)
          (.eqTy_refl hA)) (.eqTy_substTy_id hA)
      have hC1 : WfCtx (.ext Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a))) :=
        .wfCtx_ext hΓ (.wfTy_substTy hsub hAwk)
      have hCeq : EqCtx (.ext Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))
          (.ext Γ A) := .eqCtx_ext (.eqCtx_refl hΓ) hAeq
      have hwk_eq : EqSub (.ext Γ A)
          (.comp Γ (.wk Γ (.substTy Γ A (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A))))
            (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A)))
          (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A)) Γ :=
        .eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓ)
            (.eqSub_conv (.eqSub_wk_cong (.eqCtx_refl hΓ) hAcomp)
              (.eqCtx_ext (.eqCtx_refl hΓ) hAcomp) (.eqCtx_refl hΓ))
            (eqSub_subSingle_wk hΓ hA ha))
          (.eqSub_trans (.eqSub_comp_id hwk) (.eqSub_symm (.eqSub_id_comp hwk)))
      have hq_eq : EqTm (.ext Γ A)
          (.q Γ (.substTy Γ A (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A))))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.id (.ext Γ A)))
          (.substTy Γ A (.comp Γ (.wk Γ (.substTy Γ A (.comp (.ext Γ A) (subSingle Γ A a)
            (.wk Γ A)))) (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A)))) :=
        .eqTm_conv (.eqTm_trans (.eqTm_conv (.eqTm_q_cong (.eqCtx_refl hΓ) hAcomp)
            (.eqCtx_ext (.eqCtx_refl hΓ) hAcomp)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_wk_cong (.eqCtx_refl hΓ) hAcomp) hAcomp))
            (.eqTm_symm (.eqTm_substTm_id hAwk hq)))
          (.eqCtx_refl hΓA)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_id_comp hwk))
            (.eqTy_refl hA))
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hwk_eq) (.eqTy_refl hA)))
      exact .eqSub_conv (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hwk_eq
        hq_eq) (.eqSub_ext_eta hA (.wfSub_id hΓA))) (.eqCtx_symm hCeq) (.eqCtx_refl hΓA)
    have hE0 := Judge.wfCtx_ext hΓ (.wfTy_substTy hsub hAwk)
    have hEeq : EqCtx (.ext Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))
        (.ext Γ A) := .eqCtx_ext (.eqCtx_refl hΓ) hAeq
    exact .eqTy_trans (.eqTy_substTy_comp (wfSub_liftSub hΓ hAwk hsub) hlift hB)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans hcomp hlid) (.eqTy_refl hB))
        (.eqTy_conv (.eqTy_substTy_id hB) (.eqCtx_symm hEeq)))
  have hfeq : EqTm Γ
      (.substTm (.ext Γ A)
        (.pi (.substTy Γ A (.wk Γ A)) (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A))))
        (.substTm Γ (.pi A B) f (.wk Γ A)) (subSingle Γ A a)) f
      (.pi (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a))
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (liftSub Γ (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))) := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_symm (.eqTy_pi_subst hwk hA hB))
      (.eqSub_refl hsub) (.eqTm_refl hfwk)
    have h2 := Judge.eqTm_substTm_comp hsub hwk (.wfTy_pi hA hB) hf
    have h3 : EqTm Γ (.substTm Γ (.pi A B) f (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A))) f
        (.pi A B) :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_pi hA hB))
          (eqSub_subSingle_wk hΓ hA ha) (.eqTm_refl hf)) (.eqCtx_refl hΓ)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_subSingle_wk hΓ hA ha)
            (.eqTy_refl (.wfTy_pi hA hB))) (.eqTy_substTy_id (.wfTy_pi hA hB))))
        (.eqTm_substTm_id (.wfTy_pi hA hB) hf)
    have hpi_eq : EqTy Γ (.substTy (.ext Γ A) (.pi (.substTy Γ A (.wk Γ A))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) (subSingle Γ A a))
        (.pi A B) :=
      .eqTy_trans (.eqTy_pi_subst hsub hAwk hBlift) (.eqTy_pi_cong hAeq hBeq)
    have hpi_eq' : EqTy Γ (.substTy Γ (.pi A B) (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A)))
        (.pi A B) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_subSingle_wk hΓ hA ha)
        (.eqTy_refl (.wfTy_pi hA hB))) (.eqTy_substTy_id (.wfTy_pi hA hB))
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hΓ) hpi_eq)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hΓ) hpi_eq') h3)) (.eqCtx_refl hΓ)
      (.eqTy_symm (.eqTy_pi_cong hAeq hBeq))
  have haeq : EqTm Γ
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (subSingle Γ A a)) a
      (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)) :=
    .eqTm_conv (.eqTm_q_ext (.wfSub_id hΓ) hA
      (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))
      (.eqCtx_refl hΓ) (.eqTy_trans (.eqTy_substTy_id hA) (.eqTy_symm hAeq))
  have hfinal := Judge.eqTm_app_cong hAeq hBeq hfeq haeq
  -- Convert `happ_sub` from its type to `B[subSingle a]`
  have hty_lhs : EqTy Γ (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
      (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
      (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (subSingle Γ A a))))
      (.substTy (.ext Γ A) B (subSingle Γ A a)) := by
    have hsub1 : EqSub Γ
        (.comp (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)
            (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (subSingle Γ A a)))
          (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (subSingle Γ A a) (.ext Γ A) := by
      have h1 := eqSub_ext_comp_liftSub hΓ hΓA hΓ hA hsub hwk
        (.wfTm_substTm hsub hAwk hq)
      have h2 : EqSub Γ (.ext Γ A (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (subSingle Γ A a)))
          (subSingle Γ A a) (.ext Γ A) :=
        .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (eqSub_subSingle_wk hΓ hA ha)
          (.eqTm_conv haeq (.eqCtx_refl hΓ) (.eqTy_trans hAeq
            (.eqTy_symm (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ)
              (eqSub_subSingle_wk hΓ hA ha) (.eqTy_refl hA)) (.eqTy_substTy_id hA)))))
      exact .eqSub_trans h1 h2
    exact .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hsub hAwk (.wfTm_substTm hsub hAwk hq))
      hlift hB) (.eqTy_substTy_cong (.eqCtx_refl hΓA) hsub1 (.eqTy_refl hB))
  have hty_app : EqTy Γ
      (.substTy (.ext Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (liftSub Γ (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a)))
        (subSingle Γ (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (subSingle Γ A a))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (subSingle Γ A a))))
      (.substTy (.ext Γ A) B (subSingle Γ A a)) :=
    .eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hΓ) hAeq)
      (eqSub_subSingle_cong hΓ (.wfTy_substTy hsub hAwk) (.eqCtx_refl hΓ) hAeq haeq) hBeq
  have hconv_top : EqTm Γ
      (.substTm (.ext Γ A) B (wkApp Γ A B f) (subSingle Γ A a))
      (.substTm (.ext Γ A)
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)))
        (wkApp Γ A B f) (subSingle Γ A a))
      (.substTy (.ext Γ A) B (subSingle Γ A a)) := by
    have hsubQ := wfSub_subSingle hΓA hAwk hq
    have hty_wk : EqTy (.ext Γ A)
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))) B := by
      have h1 := eqSub_subSingle_comp_liftSub hΓA hΓ hA hwk hq
      have h2 := Judge.eqSub_ext_eta hA (.wfSub_id hΓA)
      -- Both `subSingle q ≫ liftSub wk` and `id` equal `ext wk q`, use `wfTm_wkApp`'s type eq
      have hwk2 : EqSub (.ext Γ A) (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A)) (.wk Γ A) Γ :=
        .eqSub_id_comp hwk
      have hq_id : EqTm (.ext Γ A)
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.id (.ext Γ A))) (.q Γ A)
          (.substTy Γ A (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A))) :=
        .eqTm_conv (.eqTm_substTm_id hAwk hq) (.eqCtx_refl hΓA)
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hwk2) (.eqTy_refl hA))
      have he : EqSub (.ext Γ A) (.ext Γ A (.wk Γ A) (.q Γ A)) (.id (.ext Γ A)) (.ext Γ A) :=
        .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_symm hwk2)
            (.eqTm_conv (.eqTm_symm hq_id) (.eqCtx_refl hΓA)
              (.eqTy_substTy_cong (.eqCtx_refl hΓ) hwk2 (.eqTy_refl hA)))) h2
      exact .eqTy_trans (.eqTy_substTy_comp hsubQ hlift hB)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans h1 he) (.eqTy_refl hB))
          (.eqTy_substTy_id hB))
    exact .eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_symm hty_wk) (.eqSub_refl hsub)
      (.eqTm_refl (wfTm_wkApp hΓ hA hB hf))
  exact .eqTm_trans hconv_top
    (.eqTm_trans (.eqTm_conv happ_sub (.eqCtx_refl hΓ) hty_lhs)
      (.eqTm_conv hfinal (.eqCtx_refl hΓ) hty_app))

end

end Papers.arxiv_2308_09621
