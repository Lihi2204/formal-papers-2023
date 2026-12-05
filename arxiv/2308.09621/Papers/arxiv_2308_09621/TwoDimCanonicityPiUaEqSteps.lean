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

public import Papers.arxiv_2308_09621.TwoDimCanonicityPiTmSteps

/-!
# Reducibility Steps for `Π` and Univalence (`ua`) Term Equivalences

Proves reducibility preservation for function extensionality (`funext`), application equivalence
(`appEq`), and univalence (`ua`) in the Fundamental Theorem of Two-Dimensional Type Theory
(`arXiv:2308.09621`, Theorem 27, Clause 8).

## Main results

* `Papers.«arxiv-2308.09621».redTmEquiv_funext`: function extensionality preserves reducibility.
* `Papers.«arxiv-2308.09621».redTmEquiv_appEq`: application equivalence preserves reducibility.
* `Papers.«arxiv-2308.09621».eqTy_arrTy_subst`, `eqTy_uaRightInvTy_subst`: substitution laws for
  `arrTy` and `uaRightInvTy`.
* `Papers.«arxiv-2308.09621».redTmEquiv_ua`: univalence `ua` preserves reducibility in `univFam`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### `Π`-Type Term-Equivalence Reducibility: `funext` and `appEq` -/

/-- `(wkApp Γ A B f)[ext Γ A σ a] ≡ app A[σ] B[liftSub σ] f[σ] a`. -/
private theorem eqTm_wkApp_ext {Γ A B f σ a}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hf : WfTm Γ f (.pi A B)) (hσ : WfSub .empty σ Γ) (ha : WfTm .empty a (.substTy Γ A σ)) :
    EqTm .empty (.substTm (.ext Γ A) B (wkApp Γ A B f) (.ext Γ A σ a))
      (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f σ) a)
      (.substTy (.ext Γ A) B (.ext Γ A σ a)) := by
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hwk := Judge.wfSub_wk hΓ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hlift_wk := wfSub_liftSub hΓA hA hwk
  have hBlift := Judge.wfTy_substTy hlift_wk hB
  have hq := Judge.wfTm_q hΓ hA
  have hext := Judge.wfSub_ext hσ hA ha
  have hsubQ := wfSub_subSingle hΓA hAwk hq
  have hfwk : WfTm (.ext Γ A) (.substTm Γ (.pi A B) f (.wk Γ A))
      (.pi (.substTy Γ A (.wk Γ A)) (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) :=
    .wfTm_conv (.wfTm_substTm hwk (.wfTy_pi hA hB) hf) (.eqCtx_refl hΓA) (.eqTy_pi_subst hwk hA hB)
  have hty_wk : EqTy (.ext Γ A)
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))) B := by
    have h1 := eqSub_subSingle_comp_liftSub hΓA hΓ hA hwk hq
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
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) hwk2 (.eqTy_refl hA))))
        (.eqSub_ext_eta hA (.wfSub_id hΓA))
    exact .eqTy_trans (.eqTy_substTy_comp hsubQ hlift_wk hB)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans h1 he) (.eqTy_refl hB))
        (.eqTy_substTy_id hB))
  have hconv_top := Judge.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_symm hty_wk) (.eqSub_refl hext)
    (.eqTm_refl (wfTm_wkApp hΓ hA hB hf))
  have happ_sub := Judge.eqTm_app_subst hext hAwk hBlift hfwk hq
  have hAeq : EqTy .empty (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a))
      (.substTy Γ A σ) :=
    .eqTy_trans (.eqTy_substTy_comp hext hwk hA)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσ hA ha) (.eqTy_refl hA))
  have hBeq : EqTy (.ext .empty (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)))
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (liftSub .empty (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)))
      (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) := by
    have hcomp := eqSub_comp_liftSub_liftSub .wfCtx_empty hΓA hΓ hA hext hwk
    have hcong := eqSub_liftSub_cong .wfCtx_empty hA (.wfSub_comp hext hwk)
      (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_ext_wk hσ hA ha)
    exact .eqTy_trans (.eqTy_substTy_comp (wfSub_liftSub .wfCtx_empty hAwk hext) hlift_wk hB)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans hcomp
        (.eqSub_conv hcong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_substTy_comp hext hwk hA))) (.eqCtx_refl hΓA))) (.eqTy_refl hB))
  have hfeq : EqTm .empty
      (.substTm (.ext Γ A) (.pi (.substTy Γ A (.wk Γ A))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A))))
        (.substTm Γ (.pi A B) f (.wk Γ A)) (.ext Γ A σ a))
      (.substTm Γ (.pi A B) f σ)
      (.pi (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a))
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (liftSub .empty (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)))) := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_symm (.eqTy_pi_subst hwk hA hB))
      (.eqSub_refl hext) (.eqTm_refl hfwk)
    have h2 := Judge.eqTm_substTm_comp hext hwk (.wfTy_pi hA hB) hf
    have h3 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_pi hA hB))
      (.eqSub_ext_wk hσ hA ha) (.eqTm_refl hf)
    have hpi_l : EqTy .empty (.substTy (.ext Γ A) (.pi (.substTy Γ A (.wk Γ A))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) (.ext Γ A σ a))
        (.substTy Γ (.pi A B) σ) :=
      .eqTy_trans (.eqTy_pi_subst hext hAwk hBlift)
        (.eqTy_trans (.eqTy_pi_cong hAeq hBeq) (.eqTy_symm (.eqTy_pi_subst hσ hA hB)))
    have hpi_m : EqTy .empty (.substTy Γ (.pi A B) (.comp (.ext Γ A) (.ext Γ A σ a) (.wk Γ A)))
        (.substTy Γ (.pi A B) σ) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσ hA ha) (.eqTy_refl (.wfTy_pi hA hB))
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv h1 (.eqCtx_refl .wfCtx_empty) hpi_l)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl .wfCtx_empty) hpi_m)
        (.eqTm_conv h3 (.eqCtx_refl .wfCtx_empty) hpi_m)))
      (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (.eqTy_pi_subst hσ hA hB) (.eqTy_symm (.eqTy_pi_cong hAeq hBeq)))
  have haeq : EqTm .empty
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ a)) a
      (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)) :=
    .eqTm_conv (.eqTm_q_ext hσ hA ha) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq)
  have hfinal := Judge.eqTm_app_cong hAeq hBeq hfeq haeq
  have hty_lhs : EqTy .empty (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
      (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
      (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ a))))
      (.substTy (.ext Γ A) B (.ext Γ A σ a)) := by
    have hsub1 := eqSub_ext_comp_liftSub .wfCtx_empty hΓA hΓ hA hext hwk
      (.wfTm_substTm hext hAwk hq)
    have hsub2 : EqSub .empty
        (.ext Γ A (.comp (.ext Γ A) (.ext Γ A σ a) (.wk Γ A))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ a)))
        (.ext Γ A σ a) (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_ext_wk hσ hA ha)
        (.eqTm_conv (.eqTm_q_ext hσ hA ha) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm (.eqSub_ext_wk hσ hA ha))
            (.eqTy_refl hA)))
    exact .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hext hAwk (.wfTm_substTm hext hAwk hq))
      hlift_wk hB) (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans hsub1 hsub2) (.eqTy_refl hB))
  have hty_app : EqTy .empty
      (.substTy (.ext .empty (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)))
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (liftSub .empty (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a)))
        (subSingle .empty (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.ext Γ A σ a))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.ext Γ A σ a))))
      (.substTy (.ext Γ A) B (.ext Γ A σ a)) :=
    .eqTy_trans (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl .wfCtx_empty) hAeq)
        (eqSub_subSingle_cong .wfCtx_empty (.wfTy_substTy hext hAwk)
          (.eqCtx_refl .wfCtx_empty) hAeq haeq) hBeq)
      (eqTy_pi_fiber_subst hΓ hA hB hσ ha)
  exact .eqTm_trans hconv_top (.eqTm_trans (.eqTm_conv happ_sub (.eqCtx_refl .wfCtx_empty) hty_lhs)
    (.eqTm_conv hfinal (.eqCtx_refl .wfCtx_empty) hty_app))

/-- `(wkApp Γ A B f)[liftSub σ] ≡ wkApp Ξ A[σ] B[liftSub σ] f[σ]`. -/
theorem eqTm_wkApp_liftSub {Ξ Γ A B f σ}
    (hΞ : WfCtx Ξ) (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B)
    (hf : WfTm Γ f (.pi A B)) (hσw : WfSub Ξ σ Γ) :
    EqTm (.ext Ξ (.substTy Γ A σ))
      (.substTm (.ext Γ A) B (wkApp Γ A B f) (liftSub Ξ Γ A σ))
      (wkApp Ξ (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ))
        (.substTm Γ (.pi A B) f σ))
      (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ)) := by
  set EA' := RawCtx.ext Ξ (.substTy Γ A σ)
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hpi := Judge.wfTy_pi hA hB
  have hA' := Judge.wfTy_substTy hσw hA
  have hlift := wfSub_liftSub hΞ hA hσw
  have hB' := Judge.wfTy_substTy hlift hB
  have hEA' : WfCtx EA' := Judge.wfCtx_ext hΞ hA'
  have hwkG := Judge.wfSub_wk hΓ hA; have hAwkG := Judge.wfTy_substTy hwkG hA
  have hwkE := Judge.wfSub_wk hΞ hA'; have hAwkE := Judge.wfTy_substTy hwkE hA'
  have hlwG := wfSub_liftSub hΓA hA hwkG; have hBlwG := Judge.wfTy_substTy hlwG hB
  have hlwE := wfSub_liftSub hEA' hA' hwkE
  have hqG := Judge.wfTm_q hΓ hA; have hqE := Judge.wfTm_q hΞ hA'
  have hfwkG : WfTm (.ext Γ A) (.substTm Γ (.pi A B) f (.wk Γ A))
      (.pi (.substTy Γ A (.wk Γ A)) (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) :=
    .wfTm_conv (.wfTm_substTm hwkG hpi hf) (.eqCtx_refl hΓA) (.eqTy_pi_subst hwkG hA hB)
  have hty_wk : EqTy (.ext Γ A)
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))) B := by
    have h1 := eqSub_subSingle_comp_liftSub hΓA hΓ hA hwkG hqG
    have hwk2 : EqSub (.ext Γ A) (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A)) (.wk Γ A) Γ :=
      .eqSub_id_comp hwkG
    have hq_id : EqTm (.ext Γ A)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.id (.ext Γ A))) (.q Γ A)
        (.substTy Γ A (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A))) :=
      .eqTm_conv (.eqTm_substTm_id hAwkG hqG) (.eqCtx_refl hΓA)
        (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hwk2) (.eqTy_refl hA))
    have he : EqSub (.ext Γ A) (.ext Γ A (.wk Γ A) (.q Γ A)) (.id (.ext Γ A)) (.ext Γ A) :=
      .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_symm hwk2)
          (.eqTm_conv (.eqTm_symm hq_id) (.eqCtx_refl hΓA)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) hwk2 (.eqTy_refl hA))))
        (.eqSub_ext_eta hA (.wfSub_id hΓA))
    exact .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hΓA hAwkG hqG) hlwG hB)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans h1 he) (.eqTy_refl hB))
        (.eqTy_substTy_id hB))
  have hct := Judge.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_symm hty_wk) (.eqSub_refl hlift)
    (.eqTm_refl (wfTm_wkApp hΓ hA hB hf))
  have happ_s := Judge.eqTm_app_subst hlift hAwkG hBlwG hfwkG hqG
  have hlw_eq := eqSub_liftSub_wk hΞ hA hσw
  have hA_eq : EqTy EA'
      (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
      (.substTy Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ))) :=
    .eqTy_trans (.eqTy_substTy_comp hlift hwkG hA)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) hlw_eq (.eqTy_refl hA))
        (.eqTy_symm (.eqTy_substTy_comp hwkE hσw hA)))
  have hB_eq : EqTy (.ext EA'
        (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)))
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (liftSub EA' (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)))
      (.substTy EA' (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ))
        (liftSub EA' Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ)))) := by
    have hc1 := eqSub_comp_liftSub_liftSub hEA' hΓA hΓ hA hlift hwkG
    have hc2 := eqSub_comp_liftSub_liftSub hEA' hΞ hΓ hA hwkE hσw
    have hlc := eqSub_liftSub_cong hEA' hA (.wfSub_comp hlift hwkG) (.eqCtx_refl hEA')
      (.eqCtx_refl hΓ) (.eqTy_refl hA) hlw_eq
    exact .eqTy_trans (.eqTy_substTy_comp (wfSub_liftSub hEA' hAwkG hlift) hlwG hB)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA)
        (.eqSub_trans hc1 (.eqSub_trans (.eqSub_conv hlc
          (.eqCtx_ext (.eqCtx_refl hEA') (.eqTy_symm (.eqTy_substTy_comp hlift hwkG hA)))
          (.eqCtx_refl hΓA))
          (.eqSub_conv (.eqSub_symm hc2)
            (.eqCtx_ext (.eqCtx_refl hEA') (.eqTy_symm hA_eq))
            (.eqCtx_refl hΓA)))) (.eqTy_refl hB))
        (.eqTy_symm (.eqTy_substTy_comp
          (.wfSub_conv hlwE (.eqCtx_ext (.eqCtx_refl hEA') (.eqTy_symm hA_eq))
            (.eqCtx_refl hEA')) hlift hB)))
  have hf_eq : EqTm EA'
      (.substTm (.ext Γ A) (.pi (.substTy Γ A (.wk Γ A))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A))))
        (.substTm Γ (.pi A B) f (.wk Γ A)) (liftSub Ξ Γ A σ))
      (.substTm Ξ (.pi (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ)))
        (.substTm Γ (.pi A B) f σ) (.wk Ξ (.substTy Γ A σ)))
      (.pi (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (liftSub EA' (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)))) := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_symm (.eqTy_pi_subst hwkG hA hB))
      (.eqSub_refl hlift) (.eqTm_refl hfwkG)
    have h2 := Judge.eqTm_substTm_comp hlift hwkG hpi hf
    have h3 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hpi) hlw_eq (.eqTm_refl hf)
    have h4 := Judge.eqTm_substTm_comp hwkE hσw hpi hf
    have h5 := Judge.eqTm_substTm_cong (.eqCtx_refl hΞ) (.eqTy_pi_subst hσw hA hB)
      (.eqSub_refl hwkE) (.eqTm_refl (.wfTm_substTm hσw hpi hf))
    have ht1 : EqTy EA' (.substTy (.ext Γ A) (.pi (.substTy Γ A (.wk Γ A))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) (liftSub Ξ Γ A σ))
        (.substTy Γ (.pi A B) (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ)) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_refl hlift)
          (.eqTy_symm (.eqTy_pi_subst hwkG hA hB)))
        (.eqTy_trans (.eqTy_substTy_comp hlift hwkG hpi)
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) hlw_eq (.eqTy_refl hpi)))
    have ht2 : EqTy EA' (.substTy Γ (.pi A B) (.comp (.ext Γ A) (liftSub Ξ Γ A σ) (.wk Γ A)))
        (.substTy Γ (.pi A B) (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ)) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓ) hlw_eq (.eqTy_refl hpi)
    have ht3 : EqTy EA' (.substTy Ξ (.substTy Γ (.pi A B) σ)
        (.wk Ξ (.substTy Γ A σ)))
        (.substTy Γ (.pi A B) (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ)) :=
      .eqTy_substTy_comp hwkE hσw hpi
    have ht4 : EqTy EA' (.substTy Γ (.pi A B) (.comp Ξ (.wk Ξ (.substTy Γ A σ)) σ))
        (.pi (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
          (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
            (liftSub EA' (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)))) :=
      .eqTy_trans (.eqTy_symm ht1) (.eqTy_pi_subst hlift hAwkG hBlwG)
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hEA') ht1)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hEA') ht2)
        (.eqTm_trans (.eqTm_conv h3 (.eqCtx_refl hEA') ht2)
          (.eqTm_trans (.eqTm_symm h4) (.eqTm_conv h5 (.eqCtx_refl hEA') ht3)))))
      (.eqCtx_refl hEA') ht4
  have hq_eq : EqTm EA'
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ))
      (.q Ξ (.substTy Γ A σ))
      (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)) :=
    .eqTm_conv (.eqTm_q_ext (.wfSub_comp hwkE hσw) hA (.wfTm_conv hqE (.eqCtx_refl hEA')
      (.eqTy_substTy_comp hwkE hσw hA))) (.eqCtx_refl hEA')
      (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp hwkE hσw hA)) (.eqTy_symm hA_eq))
  have hfa := Judge.eqTm_app_cong hA_eq hB_eq hf_eq hq_eq
  have hty_a : EqTy EA'
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ))))
      (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ)) := by
    have hs1 := eqSub_ext_comp_liftSub hEA' hΓA hΓ hA hlift hwkG
      (.wfTm_substTm hlift hAwkG hqG)
    have hs2 : EqSub EA'
        (.ext Γ A (.comp (.ext Γ A) (liftSub Ξ Γ A σ) (.wk Γ A))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ)))
        (liftSub Ξ Γ A σ) (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hlw_eq
        (.eqTm_conv hq_eq (.eqCtx_refl hEA')
          (.eqTy_trans hA_eq (.eqTy_trans (.eqTy_substTy_comp hwkE hσw hA)
            (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hlw_eq) (.eqTy_refl hA)))))
    exact .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hlift hAwkG (.wfTm_substTm hlift hAwkG hqG))
      hlwG hB) (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_trans hs1 hs2) (.eqTy_refl hB))
  have hty_b : EqTy EA'
      (.substTy (.ext EA' (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)))
        (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
          (liftSub EA' (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ)))
        (subSingle EA' (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (liftSub Ξ Γ A σ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (liftSub Ξ Γ A σ))))
      (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ)) := by
    have hsubE := wfSub_subSingle hEA' hAwkE hqE
    have hwk_e : EqTy EA'
        (.substTy (.ext EA' (.substTy Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ))))
          (.substTy EA' (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ))
            (liftSub EA' Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ))))
          (subSingle EA' (.substTy Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ)))
            (.q Ξ (.substTy Γ A σ))))
        (.substTy (.ext Γ A) B (liftSub Ξ Γ A σ)) := by
      have h1 := eqSub_subSingle_comp_liftSub hEA' hΞ hA' hwkE hqE
      have hwk2 := Judge.eqSub_id_comp hwkE
      have hq_id : EqTm EA'
          (.substTm EA' (.substTy Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ)))
            (.q Ξ (.substTy Γ A σ)) (.id EA'))
          (.q Ξ (.substTy Γ A σ))
          (.substTy Ξ (.substTy Γ A σ) (.comp EA' (.id EA') (.wk Ξ (.substTy Γ A σ)))) :=
        .eqTm_conv (.eqTm_substTm_id hAwkE hqE) (.eqCtx_refl hEA')
          (.eqTy_substTy_cong (.eqCtx_refl hΞ) (.eqSub_symm hwk2) (.eqTy_refl hA'))
      have he : EqSub EA'
          (.ext Ξ (.substTy Γ A σ) (.wk Ξ (.substTy Γ A σ)) (.q Ξ (.substTy Γ A σ)))
          (.id EA') EA' :=
        .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΞ) (.eqTy_refl hA')
            (.eqSub_symm hwk2) (.eqTm_conv (.eqTm_symm hq_id) (.eqCtx_refl hEA')
              (.eqTy_substTy_cong (.eqCtx_refl hΞ) hwk2 (.eqTy_refl hA'))))
          (.eqSub_ext_eta hA' (.wfSub_id hEA'))
      exact .eqTy_trans (.eqTy_substTy_comp hsubE hlwE hB')
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hEA') (.eqSub_trans h1 he)
          (.eqTy_refl hB')) (.eqTy_substTy_id hB'))
    exact .eqTy_trans (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hEA') hA_eq)
      (eqSub_subSingle_cong hEA' (.wfTy_substTy hlift hAwkG) (.eqCtx_refl hEA') hA_eq hq_eq)
      hB_eq) hwk_e
  exact .eqTm_trans hct (.eqTm_trans (.eqTm_conv happ_s (.eqCtx_refl hEA') hty_a)
    (.eqTm_conv hfa (.eqCtx_refl hEA') hty_b))

/-- Function extensionality `.funext A B f₁ f₂ α` preserves reducibility. -/
theorem redTmEquiv_funext {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {f₁ f₂ : RawTm} {α : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hf₁ : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f₁)
    (hf₂ : RedTm Γ (.pi A B) G (piFam G Γ A B P Q) f₂)
    (hα : RedTmEquiv (.ext Γ A) B (extPres G Γ A P) Q α (wkApp Γ A B f₁) (wkApp Γ A B f₂)) :
    RedTmEquiv Γ (.pi A B) G (piFam G Γ A B P Q) (.funext A B f₁ f₂ α) f₁ f₂ := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hpi := Judge.wfTy_pi hA hB
  have hfe := Judge.wfTmEq_funext hA hB hf₁.wf hf₂.wf hα.wf
  refine ⟨hfe, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσw hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσw
  have hB' := Judge.wfTy_substTy hlift hB
  have hf1_wf := Judge.wfTm_conv (.wfTm_substTm hσw hpi hf₁.wf) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_pi_subst hσw hA hB)
  have hf2_wf := Judge.wfTm_conv (.wfTm_substTm hσw hpi hf₂.wf) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_pi_subst hσw hA hB)
  have hfe_wf := Judge.wfTmEq_conv (.wfTmEq_substTmEq hσw hpi hfe) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_pi_subst hσw hA hB)
    (.eqTm_refl (.wfTm_substTm hσw hpi hf₁.wf)) (.eqTm_refl (.wfTm_substTm hσw hpi hf₂.wf))
  refine ⟨hσ, (hf₁.obj hσ).2, (hf₂.obj hσ).2, .wfTmEq_substTmEq hσw hpi hfe, fun a₁ a₂ β hβ ↦ ?_⟩
  obtain ⟨ha₁, ha₂, hβw⟩ := (hP.fiber_pres hσ).hom_wf hβ
  have ha1w := (hP.fiber_pres hσ).obj_wf ha₁; have ha2w := (hP.fiber_pres hσ).obj_wf ha₂
  have hsub1 := wfSub_subSingle .wfCtx_empty hA' ha1w
  have hsβ := wfSubEq_subEqSingle .wfCtx_empty hA' ha1w ha2w hβw
  have hty1 := eqTy_pi_fiber_subst hΓ hA hB hσw ha1w
  have hty2 := eqTy_pi_fiber_subst hΓ hA hB hσw ha2w
  have hce1 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw ha1w
  have hce2 := eqSub_subSingle_comp_liftSub .wfCtx_empty hΓ hA hσw ha2w
  have hceβ := eqSubEq_subEqSingle_comp_liftSub hΓ hA hσw ha1w ha2w hβw
  have hwk_l1 := eqTm_wkApp_liftSub .wfCtx_empty hΓ hA hB hf₁.wf hσw
  have hwk_l2 := eqTm_wkApp_liftSub .wfCtx_empty hΓ hA hB hf₂.wf hσw
  have hα_lift_wf : WfTmEq (.ext .empty (.substTy Γ A σ))
      (.substTmEq (.ext Γ A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α (liftSub .empty Γ A σ))
      (wkApp .empty (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₁ σ))
      (wkApp .empty (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₂ σ))
      (.substTy (.ext Γ A) B (liftSub .empty Γ A σ)) :=
    .wfTmEq_conv (.wfTmEq_substTmEq hlift hB hα.wf)
      (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA')) (.eqTy_refl hB') hwk_l1 hwk_l2
  have hfe_sub := Judge.eqTmEq_funext_subst hσw hA hB hf₁.wf hf₂.wf hα.wf
  have happ_fe := Judge.eqTmEq_appEq_funext hA' hB' hf1_wf hf2_wf hα_lift_wf ha1w
  have hcomp_α := Judge.eqTmEq_substTmEq_comp hsub1 hlift hB hα.wf
  have hcong_α := Judge.eqTmEq_substTmEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
    (.eqTm_refl (wfTm_wkApp hΓ hA hB hf₁.wf)) (.eqTm_refl (wfTm_wkApp hΓ hA hB hf₂.wf))
    hce1 (.eqTmEq_refl hα.wf)
  have hmap_refl_f1 : EqTm .empty
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₁ (.refl a₁))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) a₁))
      (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₁ σ) a₁)
      (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subSingle .empty (.substTy Γ A σ) a₁)) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA')) (.eqTy_refl hB')
        (eqSubEq_subEqSingle_refl .wfCtx_empty hA' ha1w)
        (.eqTm_refl (.wfTm_app hA' hB' hf1_wf ha1w)))
      (.eqTm_map_refl hsub1 hB' (.wfTm_app hA' hB' hf1_wf ha1w))
  have hwk1 := eqTm_wkApp_ext hΓ hA hB hf₁.wf hσw ha1w
  have hwk2 := eqTm_wkApp_ext hΓ hA hB hf₂.wf hσw ha1w
  have hpart1_eq : EqTmEq .empty
      (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ (.pi A B) f₂ σ) a₁ a₁
        (.substTmEq Γ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) σ) (.refl a₁))
      (.substTmEq (.ext Γ A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α (.ext Γ A σ a₁))
      (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₁ σ) a₁)
      (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₂ σ) a₁)
      (.substTy (.ext Γ A) B (.ext Γ A σ a₁)) := by
    have hstep1 := Judge.eqTmEq_conv (.eqTmEq_appEq_cong (.eqTy_refl hA') (.eqTy_refl hB')
        (.eqTm_refl hf1_wf) (.eqTm_refl hf2_wf) (.eqTm_refl ha1w) (.eqTm_refl ha1w)
        (.eqTmEq_conv hfe_sub (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hA hB)
          (.eqTm_refl (.wfTm_substTm hσw hpi hf₁.wf)) (.eqTm_refl (.wfTm_substTm hσw hpi hf₂.wf)))
        (.eqTmEq_refl (.wfTmEq_refl ha1w)))
      (.eqCtx_refl .wfCtx_empty) hty1 hmap_refl_f1 (.eqTm_refl (.wfTm_app hA' hB' hf2_wf ha1w))
    have hstep2 := Judge.eqTmEq_conv happ_fe (.eqCtx_refl .wfCtx_empty) hty1
      (.eqTm_refl (.wfTm_app hA' hB' hf1_wf ha1w)) (.eqTm_refl (.wfTm_app hA' hB' hf2_wf ha1w))
    have hstep3 := Judge.eqTmEq_conv (.eqTmEq_substTmEq_cong
        (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA')) (.eqTy_refl hB')
        (.eqTm_symm hwk_l1) (.eqTm_symm hwk_l2) (.eqSub_refl hsub1) (.eqTmEq_refl hα_lift_wf))
      (.eqCtx_refl .wfCtx_empty) hty1
      (eqTm_wkApp_subSingle .wfCtx_empty hA' hB' hf1_wf ha1w)
      (eqTm_wkApp_subSingle .wfCtx_empty hA' hB' hf2_wf ha1w)
    have hsub_e1 : EqTm .empty
        (.substTm (.ext Γ A) B (wkApp Γ A B f₁)
          (.comp (.ext .empty (.substTy Γ A σ)) (subSingle .empty (.substTy Γ A σ) a₁)
            (liftSub .empty Γ A σ)))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) a₁)
        (.substTy (.ext Γ A) B (.ext Γ A σ a₁)) :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce1
          (.eqTm_refl (wfTm_wkApp hΓ hA hB hf₁.wf)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))) hwk1
    have hsub_e2 : EqTm .empty
        (.substTm (.ext Γ A) B (wkApp Γ A B f₂)
          (.comp (.ext .empty (.substTy Γ A σ)) (subSingle .empty (.substTy Γ A σ) a₁)
            (liftSub .empty Γ A σ)))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁)
        (.substTy (.ext Γ A) B (.ext Γ A σ a₁)) :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hce1
          (.eqTm_refl (wfTm_wkApp hΓ hA hB hf₂.wf)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))) hwk2
    exact .eqTmEq_trans hstep1 (.eqTmEq_trans hstep2 (.eqTmEq_trans hstep3
      (.eqTmEq_trans
        (.eqTmEq_conv hcomp_α (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))
          (.eqTm_conv hsub_e1 (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hce1) (.eqTy_refl hB)))
          (.eqTm_conv hsub_e2 (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hce1) (.eqTy_refl hB))))
        (.eqTmEq_conv hcong_α (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))
          (.eqTm_conv hsub_e1 (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hce1) (.eqTy_refl hB)))
          (.eqTm_conv hsub_e2 (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) (.eqSub_symm hce1) (.eqTy_refl hB)))))))
  have hpart1 : (Q.fiber (.ext Γ A σ a₁)).hom
      (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₁ σ) a₁)
      (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₂ σ) a₁)
      (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ (.pi A B) f₂ σ) a₁ a₁
        (.substTmEq Γ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) σ) (.refl a₁)) :=
    (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₁)).hom_resp
      (.wfTm_conv (.wfTm_app hA' hB' hf1_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1)
      (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1)
      (.wfTmEq_conv (.wfTmEq_appEq hA' hB' hfe_wf (.wfTmEq_refl ha1w))
        (.eqCtx_refl .wfCtx_empty) hty1 hmap_refl_f1 (.eqTm_refl (.wfTm_app hA' hB' hf2_wf ha1w)))
      hwk1 hwk2 (.eqTmEq_conv (.eqTmEq_symm hpart1_eq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσw hA ha1w) hB))
        (.eqTm_symm hwk1) (.eqTm_symm hwk2))
      (hα.hom (extPres_ext_obj hG hP hσ ha₁))
  -- Push Part 1 forward along `β` and compose with Part 2 (`appEq (refl f₂[σ]) β`)
  have hpart1_push_raw := hQ.map_hom (extPres_extEq_refl_hom hG hP hσ hβ) hpart1
  have hm_sub_f1 := Judge.eqTm_symm (eqTm_map_subSingle_liftSub hΓ hA hB hσw ha1w ha2w hβw
    (.wfTm_app hA' hB' hf1_wf ha1w))
  have hm_sub_f2 := Judge.eqTm_symm (eqTm_map_subSingle_liftSub hΓ hA hB hσw ha1w ha2w hβw
    (.wfTm_app hA' hB' hf2_wf ha1w))
  have hme_sub : EqTmEq .empty
      (.mapEq (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) a₁)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁)
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ (.pi A B) f₂ σ) a₁ a₁
          (.substTmEq Γ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) σ) (.refl a₁)))
      (.mapEq (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₁ (.refl a₁))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.pi A B) f₁ σ) a₁))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁)
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ (.pi A B) f₂ σ) a₁ a₁
          (.substTmEq Γ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) σ) (.refl a₁)))
      (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) a₁))
      (.map (.ext Γ A) B (.extEq Γ A a₁ a₂ (.refl σ) β)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁))
      (.substTy (.ext Γ A) B (.ext Γ A σ a₂)) := by
    have hα_comp : WfTmEq .empty
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ (.pi A B) f₂ σ) a₁ a₁
          (.substTmEq Γ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) σ) (.refl a₁))
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₁ (.refl a₁))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.pi A B) f₁ σ) a₁))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁)
        (.substTy (.ext Γ A) B (.comp (.ext .empty (.substTy Γ A σ))
          (subSingle .empty (.substTy Γ A σ) a₁) (liftSub .empty Γ A σ))) :=
      .wfTmEq_conv (.wfTmEq_appEq hA' hB' hfe_wf (.wfTmEq_refl ha1w))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift hB)
        (.eqTm_refl (.wfTm_map hB' (wfSubEq_subEqSingle .wfCtx_empty hA' ha1w ha1w
          (.wfTmEq_refl ha1w)) (.wfTm_app hA' hB' hf1_wf ha1w)))
        (.eqTm_refl (.wfTm_app hA' hB' hf2_wf ha1w))
    have h1 := Judge.eqTmEq_mapEq_substTy hlift hB hsβ hα_comp
    have h2 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
      (.eqTm_conv hmap_refl_f1 (.eqCtx_refl .wfCtx_empty) hty1)
      (.eqTm_refl (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1))
      (.eqTmEq_refl (.wfTmEq_conv hα_comp (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))
        (.eqTm_refl (.wfTm_conv (.wfTm_map hB' (wfSubEq_subEqSingle .wfCtx_empty hA' ha1w ha1w
          (.wfTmEq_refl ha1w)) (.wfTm_app hA' hB' hf1_wf ha1w))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift hB)))
        (.eqTm_refl (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha1w)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift hB)))))
    exact .eqTmEq_symm (.eqTmEq_conv (.eqTmEq_trans
      (.eqTmEq_conv h1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB))
        (.eqTm_refl (.wfTm_map hB (.wfSubEq_compEq hsβ (.wfSubEq_refl hlift))
          (.wfTm_conv (.wfTm_map hB' (wfSubEq_subEqSingle .wfCtx_empty hA' ha1w ha1w
            (.wfTmEq_refl ha1w)) (.wfTm_app hA' hB' hf1_wf ha1w))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift hB))))
        (.eqTm_refl (.wfTm_map hB (.wfSubEq_compEq hsβ (.wfSubEq_refl hlift))
          (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha1w)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp hsub1 hlift hB))))) h2)
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσw hA ha2w) hB))
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
        (.eqTm_conv hmap_refl_f1 (.eqCtx_refl .wfCtx_empty) hty1))
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hceβ
        (.eqTm_refl (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha1w) (.eqCtx_refl .wfCtx_empty) hty1))))
  have hpart1_push : (Q.fiber (.ext Γ A σ a₂)).hom
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) a₁))
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁))
      (.mapEq (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) a₁ a₂ β)
        (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subEqSingle .empty (.substTy Γ A σ) a₁ a₁ (.refl a₁))
          (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.substTm Γ (.pi A B) f₁ σ) a₁))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₂ σ) a₁)
        (.appEq (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ (.pi A B) f₂ σ) a₁ a₁
          (.substTmEq Γ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) σ) (.refl a₁))) :=
    (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
      (.wfTm_conv (.wfTm_map hB' hsβ (.wfTm_app hA' hB' hf1_wf ha1w))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv (.wfTm_map hB' hsβ (.wfTm_app hA' hB' hf2_wf ha1w))
        (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_mapEq hB' hsβ (.wfTmEq_appEq hA' hB' hfe_wf (.wfTmEq_refl ha1w)))
        (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA')) (.eqTy_refl hB')
          (.eqSubEq_refl hsβ) hmap_refl_f1)
        (.eqTm_refl (.wfTm_map hB' hsβ (.wfTm_app hA' hB' hf2_wf ha1w))))
      hm_sub_f1 hm_sub_f2 hme_sub hpart1_push_raw
  have htr := (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_trans
    hpart1_push ((hf₂.obj hσ).2.2.2 a₁ a₂ β hβ)
  have htrans_app := Judge.eqTmEq_appEq_trans hA' hB' hfe_wf (.wfTmEq_refl hf2_wf)
    (.wfTmEq_refl ha1w) hβw
  have hcong_app := Judge.eqTmEq_appEq_cong (.eqTy_refl hA') (.eqTy_refl hB')
    (.eqTm_refl hf1_wf) (.eqTm_refl hf2_wf) (.eqTm_refl ha1w) (.eqTm_refl ha2w)
    (.eqTmEq_trans_id hfe_wf) (.eqTmEq_id_trans hβw)
  exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ ha₂)).hom_resp
    (.wfTm_conv (.wfTm_map hB' hsβ (.wfTm_app hA' hB' hf1_wf ha1w))
      (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha2w) (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_appEq hA' hB' hfe_wf hβw) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl (.wfTm_map hB' hsβ (.wfTm_app hA' hB' hf1_wf ha1w)))
      (.eqTm_refl (.wfTm_app hA' hB' hf2_wf ha2w)))
    (.eqTm_refl (.wfTm_conv (.wfTm_map hB' hsβ (.wfTm_app hA' hB' hf1_wf ha1w))
      (.eqCtx_refl .wfCtx_empty) hty2))
    (.eqTm_refl (.wfTm_conv (.wfTm_app hA' hB' hf2_wf ha2w) (.eqCtx_refl .wfCtx_empty) hty2))
    (.eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm htrans_app) hcong_app)
      (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext .wfCtx_empty hA')) (.eqTy_refl hB')
        (eqSubEq_subEqSingle_cong .wfCtx_empty hA' ha1w ha2w (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl hA') (.eqTm_refl ha1w) (.eqTm_refl ha2w) (.eqTmEq_id_trans hβw))
        (.eqTm_refl (.wfTm_app hA' hB' hf1_wf ha1w)))
      (.eqTm_refl (.wfTm_app hA' hB' hf2_wf ha2w)))
    htr

/-- Application equivalence `.appEq A B f₁ f₂ a₁ a₂ α β` preserves reducibility. -/
theorem redTmEquiv_appEq {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres}
    {f₁ f₂ a₁ a₂ : RawTm} {α β : RawTmEq}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hf₁ : WfTm Γ f₁ (.pi A B)) (hf₂ : WfTm Γ f₂ (.pi A B))
    (ha₁ : RedTm Γ A G P a₁) (ha₂ : RedTm Γ A G P a₂)
    (hα : RedTmEquiv Γ (.pi A B) G (piFam G Γ A B P Q) α f₁ f₂)
    (hβ : RedTmEquiv Γ A G P β a₁ a₂) :
    RedTmEquiv Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a₂))
      (.appEq A B f₁ f₂ a₁ a₂ α β)
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₁ a₁))
      (.app A B f₂ a₂) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hGext := presentedByCtx_ext hG hP
  have hsub1 := redSub_subSingle hG hP ha₁
  have hsub2 := redSub_subSingle hG hP ha₂
  have hBa1 := Judge.wfTy_substTy hsub1.wf hB
  have hBa2 := Judge.wfTy_substTy hsub2.wf hB
  have hae := Judge.wfTmEq_appEq hA hB hα.wf hβ.wf
  refine ⟨hae, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσw hA
  have hlift := wfSub_liftSub .wfCtx_empty hA hσw
  have hB' := Judge.wfTy_substTy hlift hB
  have ha1σ := Judge.wfTm_substTm hσw hA ha₁.wf
  have ha2σ := Judge.wfTm_substTm hσw hA ha₂.wf
  have hβσ := Judge.wfTmEq_substTmEq hσw hA hβ.wf
  have hce1 := eqSub_comp_subSingle hΓ hA ha₁.wf hσw
  have hce2 := eqSub_comp_subSingle hΓ hA ha₂.wf hσw
  rw [substTyFam_fiber_of_redSub hGext hQ hsub2 hσ]
  rw [hQ.fiber_resp (hsub2.obj hσ) (extPres_ext_obj hG hP hσ (ha₂.obj hσ)) hce2]
  have hty2 : EqTy .empty (.substTy Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂)) σ)
      (.substTy (.ext Γ A) B (.ext Γ A σ (.substTm Γ A a₂ σ))) :=
    .eqTy_trans (.eqTy_substTy_comp hσw hsub2.wf hB)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB))
  have hf1_wf := Judge.wfTm_conv (.wfTm_substTm hσw (.wfTy_pi hA hB) hf₁)
    (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_subst hσw hA hB)
  have hmap_ext : EqTm .empty
      (.map (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (subEqSingle .empty (.substTy Γ A σ) (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ)
          (.substTmEq Γ A a₁ a₂ β σ))
        (.app (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.pi A B) f₁ σ) (.substTm Γ A a₁ σ)))
      (.map (.ext Γ A) B
        (.extEq Γ A (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ) (.refl σ) (.substTmEq Γ A a₁ a₂ β σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) (.app A B f₁ a₁) σ))
      (.substTy (.ext Γ A) B (.ext Γ A σ (.substTm Γ A a₂ σ))) :=
    .eqTm_trans
      (eqTm_map_subSingle_liftSub hΓ hA hB hσw ha1σ ha2σ hβσ (.wfTm_app hA' hB' hf1_wf ha1σ))
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_refl (.wfSubEq_extEq hA (.wfSubEq_refl hσw) ha1σ ha2σ
          (.wfTmEq_conv hβσ (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA')
            (.eqTm_symm (.eqTm_map_refl hσw hA ha1σ)) (.eqTm_refl ha2σ))))
        (.eqTm_symm (.eqTm_app_subst hσw hA hB hf₁ ha₁.wf)))
  have hmap_sub : EqTm .empty
      (.map (.ext Γ A) B
        (.extEq Γ A (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ) (.refl σ) (.substTmEq Γ A a₁ a₂ β σ))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₁)) (.app A B f₁ a₁) σ))
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a₂))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₁ a₁)) σ)
      (.substTy (.ext Γ A) B (.ext Γ A σ (.substTm Γ A a₂ σ))) := by
    have hms := Judge.eqTm_map_subst hσw hB (wfSubEq_subEqSingle hΓ hA ha₁.wf ha₂.wf hβ.wf)
      (.wfTm_app hA hB hf₁ ha₁.wf)
    have hsub_s := Judge.eqSubEq_extEq_comp_left hσw hA (.wfSubEq_refl (.wfSub_id hΓ))
      (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))
      (.wfTmEq_conv hβ.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
        (.eqTm_conv (.eqTm_symm (.eqTm_map_refl (.wfSub_id hΓ) hA
          (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
          (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))
        (.eqTm_refl ha₂.wf))
    have hβ_id : EqTmEq .empty
        (.substTmEq Γ (.substTy Γ A (.id Γ)) (.map Γ A (.refl (.id Γ)) a₁) a₂ β σ)
        (.substTmEq Γ A a₁ a₂ β σ)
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
        (.eqTmEq_refl (.wfTmEq_conv hβ.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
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
        (.compEq Γ (.refl σ) (subEqSingle Γ A a₁ a₂ β))
        (.extEq Γ A (.substTm Γ A a₁ σ) (.substTm Γ A a₂ σ) (.refl σ) (.substTmEq Γ A a₁ a₂ β σ))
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
            hβ_id)
          (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_symm (.eqSub_ext_comp hσw (.wfSub_id hΓ) hA
            (.wfTm_conv ha₁.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))))
          (.eqSub_symm (.eqSub_ext_comp hσw (.wfSub_id hΓ) hA
            (.wfTm_conv ha₂.wf (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))))))
    exact .eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
        (.eqSubEq_conv (.eqSubEq_symm hcomp_s) (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          hce1 hce2)
        (.eqTm_refl (.wfTm_conv (.wfTm_substTm hσw hBa1 (.wfTm_app hA hB hf₁ ha₁.wf))
          (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (.eqTy_substTy_comp hσw hsub1.wf hB)
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce1 (.eqTy_refl hB))))))
      (.eqTm_conv (.eqTm_symm hms) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) hce2 (.eqTy_refl hB)))
  have h1_wf := Judge.wfTm_substTm hσw hBa2 (.wfTm_map hB
    (wfSubEq_subEqSingle hΓ hA ha₁.wf ha₂.wf hβ.wf) (.wfTm_app hA hB hf₁ ha₁.wf))
  have h2_wf := Judge.wfTm_substTm hσw hBa2 (.wfTm_app hA hB hf₂ ha₂.wf)
  have has := Judge.eqTmEq_appEq_subst hσw hA hB hα.wf hβ.wf
  exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ (ha₂.obj hσ))).hom_resp
    (.wfTm_conv h1_wf (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTm_conv h2_wf (.eqCtx_refl .wfCtx_empty) hty2)
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hBa2 hae) (.eqCtx_refl .wfCtx_empty) hty2
      (.eqTm_refl h1_wf) (.eqTm_refl h2_wf))
    (.eqTm_trans hmap_ext hmap_sub) (.eqTm_symm (.eqTm_app_subst hσw hA hB hf₂ ha₂.wf))
    (.eqTmEq_symm (.eqTmEq_conv has (.eqCtx_refl .wfCtx_empty)
      (.eqTy_refl (.wfTy_substTy (.wfSub_ext hσw hA ha2σ) hB))
      (.eqTm_symm hmap_ext) (.eqTm_app_subst hσw hA hB hf₂ ha₂.wf)))
    ((hα.hom hσ).2.2.2.2 _ _ _ (hβ.hom hσ))

/-! ### Univalence (`ua`) Reducibility -/

/-- Substitution law for non-dependent arrow types `arrTy Δ A B`. -/
theorem eqTy_arrTy_subst {Γ Δ A B θ} (hΓ : WfCtx Γ) (hΔ : WfCtx Δ)
    (hA : WfTy Δ A) (hB : WfTy Δ B) (hθ : WfSub Γ θ Δ) :
    EqTy Γ (.substTy Δ (arrTy Δ A B) θ) (arrTy Γ (.substTy Δ A θ) (.substTy Δ B θ)) := by
  have hwkD := Judge.wfSub_wk hΔ hA
  have hAθ := Judge.wfTy_substTy hθ hA
  have hwkG := Judge.wfSub_wk hΓ hAθ
  have hlift := wfSub_liftSub hΓ hA hθ
  have hcod : EqTy (.ext Γ (.substTy Δ A θ))
      (.substTy (.ext Δ A) (.substTy Δ B (.wk Δ A)) (liftSub Γ Δ A θ))
      (.substTy Γ (.substTy Δ B θ) (.wk Γ (.substTy Δ A θ))) :=
    .eqTy_trans (.eqTy_substTy_comp hlift hwkD hB)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΔ) (eqSub_liftSub_wk hΓ hA hθ) (.eqTy_refl hB))
        (.eqTy_symm (.eqTy_substTy_comp hwkG hθ hB)))
  exact .eqTy_trans (.eqTy_pi_subst hθ hA (.wfTy_substTy hwkD hB))
    (.eqTy_pi_cong (.eqTy_refl hAθ) hcod)

/-- Congruence for non-dependent arrow types `arrTy Γ A B`. -/
theorem eqTy_arrTy_cong {Γ A₁ A₂ B₁ B₂} (hΓ : WfCtx Γ)
    (hA : EqTy Γ A₁ A₂) (hB : EqTy Γ B₁ B₂) :
    EqTy Γ (arrTy Γ A₁ B₁) (arrTy Γ A₂ B₂) :=
  .eqTy_pi_cong hA (.eqTy_substTy_cong (.eqCtx_refl hΓ)
    (.eqSub_wk_cong (.eqCtx_refl hΓ) hA) hB)

/-- Helper: well-formedness of applying a weakened non-dependent arrow in `(.ext Γ C)`. -/
private theorem wfTm_uaApp {Γ C D E h arg} (hΓ : WfCtx Γ)
    (hC : WfTy Γ C) (hD : WfTy Γ D) (hE : WfTy Γ E)
    (hh : WfTm Γ h (arrTy Γ D E))
    (harg : WfTm (.ext Γ C) arg (.substTy Γ D (.wk Γ C))) :
    WfTm (.ext Γ C)
      (.app (.substTy Γ D (.wk Γ C))
        (.substTy Γ E (.comp (.ext Γ C) (.wk (.ext Γ C) (.substTy Γ D (.wk Γ C))) (.wk Γ C)))
        (.substTm Γ (arrTy Γ D E) h (.wk Γ C)) arg)
      (.substTy Γ E (.wk Γ C)) := by
  set ΓC := RawCtx.ext Γ C
  set w := RawSub.wk Γ C
  set Dw := RawTy.substTy Γ D w
  set wk2 := RawSub.wk ΓC Dw
  set Ecod := RawTy.substTy Γ E (.comp ΓC wk2 w)
  have hΓC : WfCtx ΓC := Judge.wfCtx_ext hΓ hC
  have hw : WfSub ΓC w Γ := Judge.wfSub_wk hΓ hC
  have hDw : WfTy ΓC Dw := Judge.wfTy_substTy hw hD
  have hwk2 : WfSub (.ext ΓC Dw) wk2 ΓC := Judge.wfSub_wk hΓC hDw
  have hEcod : WfTy (.ext ΓC Dw) Ecod := Judge.wfTy_substTy (.wfSub_comp hwk2 hw) hE
  have hhw : WfTm ΓC (.substTm Γ (arrTy Γ D E) h w) (.pi Dw Ecod) :=
    .wfTm_conv (.wfTm_substTm hw (wfTy_arrTy hΓ hD hE) hh) (.eqCtx_refl hΓC)
      (.eqTy_trans (eqTy_arrTy_subst hΓC hΓ hD hE hw)
        (.eqTy_pi_cong (.eqTy_refl hDw) (.eqTy_substTy_comp hwk2 hw hE)))
  have hty : EqTy ΓC (.substTy (.ext ΓC Dw) Ecod (subSingle ΓC Dw arg)) (.substTy Γ E w) :=
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hΓC hDw harg) (.wfSub_comp hwk2 hw) hE)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ)
        (.eqSub_trans (.eqSub_symm (.eqSub_comp_assoc (wfSub_subSingle hΓC hDw harg) hwk2 hw))
          (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓC) (eqSub_subSingle_wk hΓC hDw harg)
              (.eqSub_refl hw)) (.eqSub_id_comp hw))) (.eqTy_refl hE))
  exact .wfTm_conv (.wfTm_app hDw hEcod hhw harg) (.eqCtx_refl hΓC) hty

/-- Helper: substituting `liftSub σ` into an application of a weakened non-dependent arrow
`app D[w] E[wk ≫ w] h[w] arg` computes to the substituted application in `(.ext Ξ C')`. -/
private theorem eqTm_uaApp_liftSub {Ξ Γ C D E h arg arg' C' D' E' σ}
    (hΞ : WfCtx Ξ) (hΓ : WfCtx Γ) (hC : WfTy Γ C) (hD : WfTy Γ D) (hE : WfTy Γ E)
    (hh : WfTm Γ h (arrTy Γ D E))
    (hσ : WfSub Ξ σ Γ)
    (hC' : WfTy Ξ C') (hD' : WfTy Ξ D') (hE' : WfTy Ξ E')
    (eC : EqTy Ξ (.substTy Γ C σ) C')
    (eD : EqTy Ξ (.substTy Γ D σ) D')
    (eE : EqTy Ξ (.substTy Γ E σ) E')
    (harg : WfTm (.ext Γ C) arg (.substTy Γ D (.wk Γ C)))
    (harg_eq : EqTm (.ext Ξ C')
      (.substTm (.ext Γ C) (.substTy Γ D (.wk Γ C)) arg (liftSub Ξ Γ C σ)) arg'
      (.substTy Ξ D' (.wk Ξ C'))) :
    let w := RawSub.wk Γ C
    let w' := RawSub.wk Ξ C'
    let h_s := RawTm.substTm Γ (arrTy Γ D E) h σ
    EqTm (.ext Ξ C')
      (.substTm (.ext Γ C) (.substTy Γ E w)
        (.app (.substTy Γ D w)
          (.substTy Γ E (.comp (.ext Γ C) (.wk (.ext Γ C) (.substTy Γ D w)) w))
          (.substTm Γ (arrTy Γ D E) h w) arg)
        (liftSub Ξ Γ C σ))
      (.app (.substTy Ξ D' w')
        (.substTy Ξ E'
          (.comp (.ext Ξ C') (.wk (.ext Ξ C') (.substTy Ξ D' w')) w'))
        (.substTm Ξ (arrTy Ξ D' E') h_s w') arg')
      (.substTy Ξ E' w') := by
  set ΓC := RawCtx.ext Γ C
  set ECσ := RawCtx.ext Ξ (.substTy Γ C σ)
  set EC' := RawCtx.ext Ξ C'
  set w := RawSub.wk Γ C
  set wσ := RawSub.wk Ξ (.substTy Γ C σ)
  set w' := RawSub.wk Ξ C'
  set lift := liftSub Ξ Γ C σ
  set Dw := RawTy.substTy Γ D w
  set Ew := RawTy.substTy Γ E w
  set wk2 := RawSub.wk ΓC Dw
  set Ecod := RawTy.substTy Γ E (.comp ΓC wk2 w)
  set wk2' := RawSub.wk EC' (.substTy Ξ D' w')
  have hΓC : WfCtx ΓC := Judge.wfCtx_ext hΓ hC
  have hCσ := Judge.wfTy_substTy hσ hC
  have hECσ : WfCtx ECσ := Judge.wfCtx_ext hΞ hCσ
  have hEC' : WfCtx EC' := Judge.wfCtx_ext hΞ hC'
  have heCtx : EqCtx ECσ EC' := .eqCtx_ext (.eqCtx_refl hΞ) eC
  have hw : WfSub ΓC w Γ := Judge.wfSub_wk hΓ hC
  have hwσ : WfSub ECσ wσ Ξ := Judge.wfSub_wk hΞ hCσ
  have hw' : WfSub EC' w' Ξ := Judge.wfSub_wk hΞ hC'
  have hlift : WfSub ECσ lift ΓC := wfSub_liftSub hΞ hC hσ
  have hDw : WfTy ΓC Dw := Judge.wfTy_substTy hw hD
  have hEw : WfTy ΓC Ew := Judge.wfTy_substTy hw hE
  have hwk2 : WfSub (.ext ΓC Dw) wk2 ΓC := Judge.wfSub_wk hΓC hDw
  have hEcod : WfTy (.ext ΓC Dw) Ecod := Judge.wfTy_substTy (.wfSub_comp hwk2 hw) hE
  have hEcod_eq : EqTy (.ext ΓC Dw) (.substTy ΓC Ew wk2) Ecod :=
    .eqTy_substTy_comp hwk2 hw hE
  have hhw : WfTm ΓC (.substTm Γ (arrTy Γ D E) h w) (.pi Dw Ecod) :=
    .wfTm_conv (.wfTm_substTm hw (wfTy_arrTy hΓ hD hE) hh) (.eqCtx_refl hΓC)
      (.eqTy_trans (eqTy_arrTy_subst hΓC hΓ hD hE hw)
        (.eqTy_pi_cong (.eqTy_refl hDw) hEcod_eq))
  have hty_res : EqTy ΓC (.substTy (.ext ΓC Dw) Ecod (subSingle ΓC Dw arg)) Ew :=
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hΓC hDw harg) (.wfSub_comp hwk2 hw) hE)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ)
        (.eqSub_trans (.eqSub_symm (.eqSub_comp_assoc (wfSub_subSingle hΓC hDw harg) hwk2 hw))
          (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓC) (eqSub_subSingle_wk hΓC hDw harg)
              (.eqSub_refl hw)) (.eqSub_id_comp hw))) (.eqTy_refl hE))
  have happ_wf := Judge.wfTm_app hDw hEcod hhw harg
  have hct := Judge.eqTm_substTm_cong (.eqCtx_refl hΓC) (.eqTy_symm hty_res) (.eqSub_refl hlift)
    (.eqTm_refl (.wfTm_conv happ_wf (.eqCtx_refl hΓC) hty_res))
  have happ_s := Judge.eqTm_app_subst hlift hDw hEcod hhw harg
  have hlw := eqSub_liftSub_wk hΞ hC hσ
  have hw_eq : EqSub ECσ wσ w' Ξ := .eqSub_wk_cong (.eqCtx_refl hΞ) eC
  have hD_eq : EqTy ECσ (.substTy ΓC Dw lift) (.substTy Ξ D' w') :=
    .eqTy_trans (.eqTy_substTy_comp hlift hw hD)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) hlw (.eqTy_refl hD))
        (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp hwσ hσ hD))
          (.eqTy_substTy_cong (.eqCtx_refl hΞ) hw_eq eD)))
  have hE_eq : EqTy ECσ (.substTy ΓC Ew lift) (.substTy Ξ E' w') :=
    .eqTy_trans (.eqTy_substTy_comp hlift hw hE)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) hlw (.eqTy_refl hE))
        (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp hwσ hσ hE))
          (.eqTy_substTy_cong (.eqCtx_refl hΞ) hw_eq eE)))
  have hD'w := Judge.wfTy_substTy hw' hD'
  have hwk2' : WfSub (.ext EC' (.substTy Ξ D' w')) wk2' EC' := Judge.wfSub_wk hEC' hD'w
  have hEcod_lift : EqTy (.ext ECσ (.substTy ΓC Dw lift))
      (.substTy (.ext ΓC Dw) Ecod (liftSub ECσ ΓC Dw lift))
      (.substTy Ξ E' (.comp EC' wk2' w')) := by
    have hcomp_l := Judge.eqTy_substTy_comp (wfSub_liftSub hECσ hDw hlift) (.wfSub_comp hwk2 hw) hE
    have hsub_l : EqSub (.ext ECσ (.substTy ΓC Dw lift))
        (.comp (.ext ΓC Dw) (liftSub ECσ ΓC Dw lift) (.comp ΓC wk2 w))
        (.comp Ξ (.comp EC' wk2' w') σ) Γ := by
      have h1 := Judge.eqSub_symm (.eqSub_comp_assoc (wfSub_liftSub hECσ hDw hlift) hwk2 hw)
      have h2 := Judge.eqSub_comp_cong (.eqCtx_refl hΓC) (eqSub_liftSub_wk hECσ hDw hlift)
        (.eqSub_refl hw)
      have h3 := Judge.eqSub_comp_assoc (.wfSub_wk hECσ (.wfTy_substTy hlift hDw)) hlift hw
      have h4 := Judge.eqSub_comp_cong (.eqCtx_refl hECσ)
        (.eqSub_refl (.wfSub_wk hECσ (.wfTy_substTy hlift hDw))) hlw
      have h5 := Judge.eqSub_symm (.eqSub_comp_assoc (.wfSub_wk hECσ (.wfTy_substTy hlift hDw))
        hwσ hσ)
      have hwk2_c : EqSub (.ext ECσ (.substTy ΓC Dw lift))
          (.comp ECσ (.wk ECσ (.substTy ΓC Dw lift)) wσ) (.comp EC' wk2' w') Ξ :=
        .eqSub_comp_cong heCtx (.eqSub_wk_cong heCtx hD_eq) hw_eq
      exact .eqSub_trans h1 (.eqSub_trans h2 (.eqSub_trans h3 (.eqSub_trans h4
        (.eqSub_trans h5 (.eqSub_comp_cong (.eqCtx_refl hΞ) hwk2_c (.eqSub_refl hσ))))))
    exact .eqTy_trans hcomp_l
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) hsub_l (.eqTy_refl hE))
      (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp
        (.wfSub_conv (.wfSub_comp hwk2' hw') (.eqCtx_symm (.eqCtx_ext heCtx hD_eq))
          (.eqCtx_refl hΞ)) hσ hE))
        (.eqTy_substTy_cong (.eqCtx_refl hΞ)
          (.eqSub_refl (.wfSub_conv (.wfSub_comp hwk2' hw') (.eqCtx_symm (.eqCtx_ext heCtx hD_eq))
            (.eqCtx_refl hΞ))) eE)))
  have harr_e : EqTy Ξ (.substTy Γ (arrTy Γ D E) σ) (arrTy Ξ D' E') :=
    .eqTy_trans (eqTy_arrTy_subst hΞ hΓ hD hE hσ) (eqTy_arrTy_cong hΞ eD eE)
  have hf_eq : EqTm ECσ
      (.substTm ΓC (.pi Dw Ecod) (.substTm Γ (arrTy Γ D E) h w) lift)
      (.substTm Ξ (arrTy Ξ D' E') (.substTm Γ (arrTy Γ D E) h σ) w')
      (.pi (.substTy ΓC Dw lift) (.substTy (.ext ΓC Dw) Ecod (liftSub ECσ ΓC Dw lift))) := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓC)
      (.eqTy_symm (.eqTy_trans (eqTy_arrTy_subst hΓC hΓ hD hE hw)
        (.eqTy_pi_cong (.eqTy_refl hDw) hEcod_eq))) (.eqSub_refl hlift) (.eqTm_refl hhw)
    have h2 := Judge.eqTm_substTm_comp hlift hw (wfTy_arrTy hΓ hD hE) hh
    have h3 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl (wfTy_arrTy hΓ hD hE)) hlw
      (.eqTm_refl hh)
    have h4 := Judge.eqTm_substTm_comp hwσ hσ (wfTy_arrTy hΓ hD hE) hh
    have h5 := Judge.eqTm_substTm_cong (.eqCtx_refl hΞ) harr_e hw_eq
      (.eqTm_refl (.wfTm_substTm hσ (wfTy_arrTy hΓ hD hE) hh))
    have ht1 : EqTy ECσ (.substTy ΓC (.pi Dw Ecod) lift)
        (.substTy Γ (arrTy Γ D E) (.comp Ξ wσ σ)) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓC) (.eqSub_refl hlift)
          (.eqTy_symm (.eqTy_trans (eqTy_arrTy_subst hΓC hΓ hD hE hw)
            (.eqTy_pi_cong (.eqTy_refl hDw) hEcod_eq))))
        (.eqTy_trans (.eqTy_substTy_comp hlift hw (wfTy_arrTy hΓ hD hE))
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) hlw (.eqTy_refl (wfTy_arrTy hΓ hD hE))))
    have ht2 : EqTy ECσ (.substTy Γ (arrTy Γ D E) (.comp ΓC lift w))
        (.substTy Γ (arrTy Γ D E) (.comp Ξ wσ σ)) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓ) hlw (.eqTy_refl (wfTy_arrTy hΓ hD hE))
    have ht3 : EqTy ECσ (.substTy Ξ (.substTy Γ (arrTy Γ D E) σ) wσ)
        (.substTy Γ (arrTy Γ D E) (.comp Ξ wσ σ)) :=
      .eqTy_substTy_comp hwσ hσ (wfTy_arrTy hΓ hD hE)
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hECσ) ht1)
      (.eqTm_trans (.eqTm_conv h2 (.eqCtx_refl hECσ) ht2)
        (.eqTm_trans (.eqTm_conv h3 (.eqCtx_refl hECσ) ht2)
          (.eqTm_trans (.eqTm_symm h4) (.eqTm_conv h5 (.eqCtx_refl hECσ) ht3)))))
      (.eqCtx_refl hECσ) (.eqTy_trans (.eqTy_symm ht1) (.eqTy_pi_subst hlift hDw hEcod))
  have harg_c : EqTm ECσ (.substTm ΓC Dw arg lift) arg' (.substTy ΓC Dw lift) :=
    .eqTm_conv harg_eq (.eqCtx_symm heCtx) (.eqTy_conv (.eqTy_symm hD_eq) heCtx)
  have hfa := Judge.eqTm_app_cong hD_eq hEcod_lift hf_eq harg_c
  have hty_lhs : EqTy ECσ
      (.substTy (.ext ΓC Dw) Ecod (.ext ΓC Dw lift (.substTm ΓC Dw arg lift)))
      (.substTy Ξ E' w') := by
    have hsub_ext : EqSub ECσ
        (.comp (.ext ΓC Dw) (.ext ΓC Dw lift (.substTm ΓC Dw arg lift)) (.comp ΓC wk2 w))
        (.comp Ξ wσ σ) Γ :=
      .eqSub_trans (.eqSub_symm (.eqSub_comp_assoc (.wfSub_ext hlift hDw
          (.wfTm_substTm hlift hDw harg)) hwk2 hw))
        (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓC)
          (.eqSub_ext_wk hlift hDw (.wfTm_substTm hlift hDw harg)) (.eqSub_refl hw)) hlw)
    exact .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hlift hDw (.wfTm_substTm hlift hDw harg))
        (.wfSub_comp hwk2 hw) hE)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) hsub_ext (.eqTy_refl hE))
        (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp hwσ hσ hE))
          (.eqTy_substTy_cong (.eqCtx_refl hΞ) hw_eq eE)))
  have hty_app : EqTy ECσ
      (.substTy (.ext ECσ (.substTy ΓC Dw lift))
        (.substTy (.ext ΓC Dw) Ecod (liftSub ECσ ΓC Dw lift))
        (subSingle ECσ (.substTy ΓC Dw lift) (.substTm ΓC Dw arg lift)))
      (.substTy Ξ E' w') := by
    have hsub_a := wfSub_subSingle hECσ (.wfTy_substTy hlift hDw) (.wfTm_substTm hlift hDw harg)
    have hce := eqSub_subSingle_comp_liftSub hECσ hΓC hDw hlift (.wfTm_substTm hlift hDw harg)
    exact .eqTy_trans (.eqTy_substTy_comp hsub_a (wfSub_liftSub hECσ hDw hlift) hEcod)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hΓC hDw)) hce (.eqTy_refl hEcod))
        hty_lhs)
  exact .eqTm_conv (.eqTm_trans (.eqTm_conv hct (.eqCtx_refl hECσ) hE_eq)
    (.eqTm_trans (.eqTm_conv happ_s (.eqCtx_refl hECσ) hty_lhs)
      (.eqTm_conv hfa (.eqCtx_refl hECσ) hty_app))) heCtx
    (.eqTy_refl (.wfTy_conv (.wfTy_substTy hw' hE') (.eqCtx_symm heCtx)))

/-- Well-formedness of `uaRightInvTy Γ a b f g`. -/
theorem wfTy_uaRightInvTy {Γ a b f g} (hΓ : WfCtx Γ)
    (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ)
    (hf : WfTm Γ f (arrTy Γ (.el a) (.el b))) (hg : WfTm Γ g (arrTy Γ (.el b) (.el a))) :
    WfTy Γ (uaRightInvTy Γ a b f g) := by
  have hea := Judge.wfTy_el ha; have heb := Judge.wfTy_el hb
  have hw := Judge.wfSub_wk hΓ heb
  have hgx_wf := wfTm_uaApp hΓ heb heb hea hg (.wfTm_q hΓ heb)
  have hfgx_wf := wfTm_uaApp hΓ heb hea heb hf hgx_wf
  exact .wfTy_pi heb (.wfTy_idTy (.wfTy_substTy hw heb) hfgx_wf (.wfTm_q hΓ heb))

/-- Substitution law for `uaRightInvTy Γ a b f g` under an arbitrary substitution `σ : Ξ → Γ`. -/
theorem eqTy_uaRightInvTy_subst {Ξ Γ a b f g σ}
    (hΞ : WfCtx Ξ) (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ)
    (hf : WfTm Γ f (arrTy Γ (.el a) (.el b))) (hg : WfTm Γ g (arrTy Γ (.el b) (.el a)))
    (hσ : WfSub Ξ σ Γ) :
    EqTy Ξ (.substTy Γ (uaRightInvTy Γ a b f g) σ)
      (uaRightInvTy Ξ (.substTm Γ .univ a σ) (.substTm Γ .univ b σ)
        (.substTm Γ (arrTy Γ (.el a) (.el b)) f σ)
        (.substTm Γ (arrTy Γ (.el b) (.el a)) g σ)) := by
  set Γb := RawCtx.ext Γ (.el b)
  set w := RawSub.wk Γ (.el b)
  set lift := liftSub Ξ Γ (.el b) σ
  set eb' := RawTy.el (.substTm Γ .univ b σ)
  set ECσ := RawCtx.ext Ξ (.substTy Γ (.el b) σ)
  set EC' := RawCtx.ext Ξ eb'
  set wσ := RawSub.wk Ξ (.substTy Γ (.el b) σ)
  set w' := RawSub.wk Ξ eb'
  have hea := Judge.wfTy_el ha; have heb := Judge.wfTy_el hb
  have hw : WfSub Γb w Γ := Judge.wfSub_wk hΓ heb
  have hlift : WfSub ECσ lift Γb := wfSub_liftSub hΞ heb hσ
  have haσ := Judge.wfTm_conv (.wfTm_substTm hσ (.wfTy_univ hΓ) ha) (.eqCtx_refl hΞ)
    (.eqTy_univ_subst hσ)
  have hbσ := Judge.wfTm_conv (.wfTm_substTm hσ (.wfTy_univ hΓ) hb) (.eqCtx_refl hΞ)
    (.eqTy_univ_subst hσ)
  have hea' := Judge.wfTy_el haσ; have heb' : WfTy Ξ eb' := Judge.wfTy_el hbσ
  have eA : EqTy Ξ (.substTy Γ (.el a) σ) (.el (.substTm Γ .univ a σ)) :=
    .eqTy_el_subst hσ ha
  have eB : EqTy Ξ (.substTy Γ (.el b) σ) eb' :=
    .eqTy_el_subst hσ hb
  have hECσ : WfCtx ECσ := Judge.wfCtx_ext hΞ (.wfTy_substTy hσ heb)
  have heCtx : EqCtx ECσ EC' := .eqCtx_ext (.eqCtx_refl hΞ) eB
  have hwσ : WfSub ECσ wσ Ξ := Judge.wfSub_wk hΞ (.wfTy_substTy hσ heb)
  have hw_eq : EqSub ECσ wσ w' Ξ := .eqSub_wk_cong (.eqCtx_refl hΞ) eB
  have hq_eq : EqTm EC'
      (.substTm Γb (.substTy Γ (.el b) w) (.q Γ (.el b)) lift) (.q Ξ eb')
      (.substTy Ξ eb' w') := by
    have hq1 := Judge.eqTm_q_ext (.wfSub_comp hwσ hσ) heb
      (.wfTm_conv (.wfTm_q hΞ (.wfTy_substTy hσ heb)) (.eqCtx_refl hECσ)
        (.eqTy_substTy_comp hwσ hσ heb))
    have hq2 := Judge.eqTm_q_cong (.eqCtx_refl hΞ) eB
    exact .eqTm_conv (.eqTm_trans
      (.eqTm_conv hq1 (.eqCtx_refl hECσ) (.eqTy_symm (.eqTy_substTy_comp hwσ hσ heb))) hq2)
      heCtx (.eqTy_substTy_cong (.eqCtx_refl hΞ) hw_eq eB)
  have hgx_eq := eqTm_uaApp_liftSub hΞ hΓ heb heb hea hg hσ heb' heb' hea' eB eB eA
    (.wfTm_q hΓ heb) hq_eq
  have hgx_wf := wfTm_uaApp hΓ heb heb hea hg (.wfTm_q hΓ heb)
  have hfgx_eq := eqTm_uaApp_liftSub hΞ hΓ heb hea heb hf hσ heb' hea' heb' eB eA eB hgx_wf hgx_eq
  have hfgx_wf := wfTm_uaApp hΓ heb hea heb hf hgx_wf
  have hB_eq : EqTy ECσ (.substTy Γb (.substTy Γ (.el b) w) lift) (.substTy Ξ eb' w') :=
    .eqTy_trans (.eqTy_substTy_comp hlift hw heb)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_liftSub_wk hΞ heb hσ)
          (.eqTy_refl heb))
        (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp hwσ hσ heb))
          (.eqTy_substTy_cong (.eqCtx_refl hΞ) hw_eq eB)))
  have hbody := Judge.eqTy_trans
    (.eqTy_idTy_subst hlift (.wfTy_substTy hw heb) hfgx_wf (.wfTm_q hΓ heb))
    (.eqTy_idTy_cong hB_eq
      (.eqTm_conv hfgx_eq (.eqCtx_symm heCtx) (.eqTy_conv (.eqTy_symm hB_eq) heCtx))
      (.eqTm_conv hq_eq (.eqCtx_symm heCtx) (.eqTy_conv (.eqTy_symm hB_eq) heCtx)))
  exact .eqTy_trans
    (.eqTy_pi_subst hσ heb (.wfTy_idTy (.wfTy_substTy hw heb) hfgx_wf (.wfTm_q hΓ heb)))
    (.eqTy_pi_cong eB hbody)

/-- Helper: transporting a term in `El b[wk][liftSub σ]` along `subEqSingle β` is the identity. -/
private theorem eqTm_map_el_wk_subSingle {Γ a b σ M₁ M₂ β X}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ) (hσ : WfSub .empty σ Γ)
    (hM₁ : WfTm .empty M₁ (.substTy Γ (.el a) σ)) (hM₂ : WfTm .empty M₂ (.substTy Γ (.el a) σ))
    (hβ : WfTmEq .empty β M₁ M₂ (.substTy Γ (.el a) σ))
    (hX : WfTm .empty X (.substTy (.ext .empty (.substTy Γ (.el a) σ))
      (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
        (liftSub .empty Γ (.el a) σ))
      (subSingle .empty (.substTy Γ (.el a) σ) M₁))) :
    EqTm .empty
      (.map (.ext .empty (.substTy Γ (.el a) σ))
        (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
          (liftSub .empty Γ (.el a) σ))
        (subEqSingle .empty (.substTy Γ (.el a) σ) M₁ M₂ β) X)
      X (.el (.substTm Γ .univ b σ)) := by
  have hea := Judge.wfTy_el ha; have heb := Judge.wfTy_el hb
  have hΓa := Judge.wfCtx_ext hΓ hea; have hwk := Judge.wfSub_wk hΓ hea
  have hA' := Judge.wfTy_substTy hσ hea
  have hBwk := Judge.wfTy_substTy hwk heb
  have hty_b : EqTy .empty (.substTy (.ext Γ (.el a)) (.substTy Γ (.el b) (.wk Γ (.el a)))
      (.ext Γ (.el a) σ M₂)) (.el (.substTm Γ .univ b σ)) :=
    .eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσ hea hM₂) hwk heb)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσ hea hM₂) (.eqTy_refl heb))
        (.eqTy_el_subst hσ hb))
  have hstep1 := eqTm_map_subSingle_liftSub hΓ hea hBwk hσ hM₁ hM₂ hβ hX
  have hextEq := Judge.wfSubEq_extEq hea (.wfSubEq_refl hσ) hM₁ hM₂
    (.wfTmEq_conv hβ (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA')
      (.eqTm_symm (.eqTm_map_refl hσ hea hM₁)) (.eqTm_refl hM₂))
  have hX_ext : WfTm .empty X (.substTy Γ (.el b) (.comp (.ext Γ (.el a)) (.ext Γ (.el a) σ M₁)
      (.wk Γ (.el a)))) :=
    .wfTm_conv hX (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (eqTy_pi_fiber_subst hΓ hea hBwk hσ hM₁)
        (.eqTy_substTy_comp (.wfSub_ext hσ hea hM₁) hwk heb))
  have hstep2 := Judge.eqTm_map_substTy hwk heb hextEq hX_ext
  have hwk_e := Judge.eqSubEq_extEq_wk hea (.wfSubEq_refl hσ) hM₁ hM₂
    (.wfTmEq_conv hβ (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA')
      (.eqTm_symm (.eqTm_map_refl hσ hea hM₁)) (.eqTm_refl hM₂))
  have hstep3 := Judge.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl heb)
    (.eqSubEq_conv hwk_e (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓ)
      (.eqSub_symm (.eqSub_ext_wk hσ hea hM₁)) (.eqSub_symm (.eqSub_ext_wk hσ hea hM₂)))
    (.eqTm_refl hX_ext)
  have hX_σ : WfTm .empty X (.substTy Γ (.el b) σ) :=
    .wfTm_conv hX_ext (.eqCtx_refl .wfCtx_empty)
      (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσ hea hM₁) (.eqTy_refl heb))
  have hty_w2 : EqTy .empty (.substTy Γ (.el b) (.comp (.ext Γ (.el a)) (.ext Γ (.el a) σ M₂)
      (.wk Γ (.el a)))) (.el (.substTm Γ .univ b σ)) :=
    .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσ hea hM₂) (.eqTy_refl heb))
      (.eqTy_el_subst hσ hb)
  exact .eqTm_trans (.eqTm_conv hstep1 (.eqCtx_refl .wfCtx_empty) hty_b)
    (.eqTm_trans (.eqTm_conv hstep2 (.eqCtx_refl .wfCtx_empty) hty_w2)
      (.eqTm_trans (.eqTm_conv hstep3 (.eqCtx_refl .wfCtx_empty) hty_w2)
        (.eqTm_conv (.eqTm_map_refl hσ heb hX_σ) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_el_subst hσ hb))))

/-- Helper: one direction of the `univPres.hom` action for a reducible arrow `h : El x → El y`. -/
private theorem univ_ua_dir {Γ : RawCtx} {G : CtxPres} {x y h : RawTm} {σ : RawSub}
    (hG : PresentedByCtx Γ G)
    (hx : RedTm Γ .univ G (univFam G) x) (hy : RedTm Γ .univ G (univFam G) y)
    (hh : RedTm Γ (arrTy Γ (.el x) (.el y)) G
      (piFam G Γ (.el x) (.substTy Γ (.el y) (.wk Γ (.el x))) (elFam G Γ x)
        (substTyFam (extPres G Γ (.el x) (elFam G Γ x)) (.ext Γ (.el x)) Γ (elFam G Γ y)
          (.wk Γ (.el x)))) h)
    (hσ : G.obj σ) :
    let x' := RawTm.substTm Γ .univ x σ
    let y' := RawTm.substTm Γ .univ y σ
    let h' := RawTm.substTm Γ (arrTy Γ (.el x) (.el y)) h σ
    (∀ M, (elPresObj x').obj M →
      (elPresObj y').obj (.app (.el x') (.substTy .empty (.el y') (.wk .empty (.el x'))) h' M)) ∧
    (∀ M₁ M₂ β, (elPresObj x').hom M₁ M₂ β →
      (elPresObj y').hom
        (.app (.el x') (.substTy .empty (.el y') (.wk .empty (.el x'))) h' M₁)
        (.app (.el x') (.substTy .empty (.el y') (.wk .empty (.el x'))) h' M₂)
        (.appEq (.el x') (.substTy .empty (.el y') (.wk .empty (.el x')))
          h' h' M₁ M₂ (.refl h') β)) := by
  set A' := RawTy.substTy Γ (.el x) σ
  set B' := RawTy.substTy (.ext Γ (.el x)) (.substTy Γ (.el y) (.wk Γ (.el x)))
    (liftSub .empty Γ (.el x) σ)
  have hΓ := hG.wfCtx; have hσw := hG.obj_wf hσ
  have hex := Judge.wfTy_el hx.wf; have hey := Judge.wfTy_el hy.wf
  have hPx := presentedByTyFamily_el hG hx; have hPy := presentedByTyFamily_el hG hy
  have hxσ := (hx.obj hσ).2; have hyσ := (hy.obj hσ).2
  have hp_x := presentedByTy_elPresObj hxσ.1 hxσ.2
  have hp_y := presentedByTy_elPresObj hyσ.1 hyσ.2
  have eX : EqTy .empty A' (.el (.substTm Γ .univ x σ)) :=
    .eqTy_el_subst hσw hx.wf
  have eY : EqTy .empty (.substTy Γ (.el y) σ) (.el (.substTm Γ .univ y σ)) :=
    .eqTy_el_subst hσw hy.wf
  have hA' : WfTy .empty A' := Judge.wfTy_substTy hσw hex
  have hwkG := Judge.wfSub_wk hΓ hex
  have hlift := wfSub_liftSub .wfCtx_empty hex hσw
  have hB' : WfTy (.ext .empty A') B' := Judge.wfTy_substTy hlift (.wfTy_substTy hwkG hey)
  have hwkE := Judge.wfSub_wk .wfCtx_empty hA'
  have hcod_eq : EqTy (.ext .empty A') B'
      (.substTy .empty (.el (.substTm Γ .univ y σ)) (.wk .empty (.el (.substTm Γ .univ x σ)))) :=
    .eqTy_trans (.eqTy_substTy_comp hlift hwkG hey)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (eqSub_liftSub_wk .wfCtx_empty hex hσw)
          (.eqTy_refl hey))
        (.eqTy_trans (.eqTy_symm (.eqTy_substTy_comp hwkE hσw hey))
          (.eqTy_substTy_cong (.eqCtx_refl .wfCtx_empty)
            (.eqSub_wk_cong (.eqCtx_refl .wfCtx_empty) eX) eY)))
  have hh_pi : WfTm .empty (.substTm Γ (arrTy Γ (.el x) (.el y)) h σ) (.pi A' B') :=
    .wfTm_conv (.wfTm_substTm hσw (wfTy_arrTy hΓ hex hey) hh.wf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_pi_subst hσw hex (.wfTy_substTy hwkG hey))
  have hh_arr : WfTm .empty (.substTm Γ (arrTy Γ (.el x) (.el y)) h σ)
      (arrTy .empty (.el (.substTm Γ .univ x σ)) (.el (.substTm Γ .univ y σ))) :=
    .wfTm_conv hh_pi (.eqCtx_refl .wfCtx_empty) (.eqTy_pi_cong eX hcod_eq)
  have hty_res : ∀ {M} (hM : WfTm .empty M (.el (.substTm Γ .univ x σ))),
      EqTy .empty (.substTy (.ext .empty (.el (.substTm Γ .univ x σ)))
          (.substTy .empty (.el (.substTm Γ .univ y σ)) (.wk .empty (.el (.substTm Γ .univ x σ))))
          (subSingle .empty (.el (.substTm Γ .univ x σ)) M))
        (.el (.substTm Γ .univ y σ)) := fun {M} hM ↦
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty (.wfTy_el hxσ.1) hM)
        (.wfSub_wk .wfCtx_empty (.wfTy_el hxσ.1)) (.wfTy_el hyσ.1))
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl .wfCtx_empty)
          (eqSub_subSingle_wk .wfCtx_empty (.wfTy_el hxσ.1) hM) (.eqTy_refl (.wfTy_el hyσ.1)))
        (.eqTy_substTy_id (.wfTy_el hyσ.1)))
  have happ_eq : ∀ {M} (hM : WfTm .empty M (.el (.substTm Γ .univ x σ))),
      EqTm .empty
        (.app A' B' (.substTm Γ (arrTy Γ (.el x) (.el y)) h σ) M)
        (.app (.el (.substTm Γ .univ x σ))
          (.substTy .empty (.el (.substTm Γ .univ y σ)) (.wk .empty (.el (.substTm Γ .univ x σ))))
          (.substTm Γ (arrTy Γ (.el x) (.el y)) h σ) M)
        (.el (.substTm Γ .univ y σ)) := fun {M} hM ↦ by
    have hM' : WfTm .empty M A' := .wfTm_conv hM (.eqCtx_refl .wfCtx_empty) (.eqTy_symm eX)
    have hty_l : EqTy .empty (.substTy (.ext .empty A') B' (subSingle .empty A' M))
        (.el (.substTm Γ .univ y σ)) :=
      .eqTy_trans (eqTy_pi_fiber_subst hΓ hex (.wfTy_substTy hwkG hey) hσw hM')
        (.eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hex hM') hwkG hey)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσw hex hM')
            (.eqTy_refl hey)) eY))
    exact .eqTm_conv (.eqTm_app_cong eX hcod_eq (.eqTm_refl hh_pi) (.eqTm_refl hM'))
      (.eqCtx_refl .wfCtx_empty) hty_l
  constructor
  · intro M hM
    have hMw := hp_x.obj_wf hM
    have hM' : WfTm .empty M A' := .wfTm_conv hMw (.eqCtx_refl .wfCtx_empty) (.eqTy_symm eX)
    have hobj_raw := (hh.obj hσ).2.2.1 M ⟨hσ, hM⟩
    have hext_obj := extPres_ext_obj hG hPx hσ ⟨hσ, hM⟩
    rw [substTyFam_fiber_of_redSub hG hPy (redSub_wk hG hPx) hext_obj] at hobj_raw
    rw [hPy.fiber_resp (hG.obj_resp (.wfSub_comp (.wfSub_ext hσw hex hM') hwkG)
      (.eqSub_symm (.eqSub_ext_wk hσw hex hM')) hσ) hσ (.eqSub_ext_wk hσw hex hM')] at hobj_raw
    exact hp_y.obj_resp
      (.wfTm_conv (.wfTm_app (.wfTy_el hxσ.1)
        (.wfTy_substTy (.wfSub_wk .wfCtx_empty (.wfTy_el hxσ.1)) (.wfTy_el hyσ.1))
        hh_arr hMw) (.eqCtx_refl .wfCtx_empty) (hty_res hMw))
      (happ_eq hMw) hobj_raw.2
  · intro M₁ M₂ β hβ
    obtain ⟨hm1, hm2, hβw⟩ := hp_x.hom_wf hβ
    have hM1w := hp_x.obj_wf hm1; have hM2w := hp_x.obj_wf hm2
    have hM1' : WfTm .empty M₁ A' := .wfTm_conv hM1w (.eqCtx_refl .wfCtx_empty) (.eqTy_symm eX)
    have hM2' : WfTm .empty M₂ A' := .wfTm_conv hM2w (.eqCtx_refl .wfCtx_empty) (.eqTy_symm eX)
    have hβ' : WfTmEq .empty β M₁ M₂ A' :=
      .wfTmEq_conv hβw (.eqCtx_refl .wfCtx_empty) (.eqTy_symm eX)
        (.eqTm_refl hM1w) (.eqTm_refl hM2w)
    have hhom_raw := (hh.obj hσ).2.2.2 M₁ M₂ β ⟨hσ, hβ⟩
    have hext_obj2 := extPres_ext_obj hG hPx hσ ⟨hσ, hm2⟩
    rw [substTyFam_fiber_of_redSub hG hPy (redSub_wk hG hPx) hext_obj2] at hhom_raw
    rw [hPy.fiber_resp (hG.obj_resp (.wfSub_comp (.wfSub_ext hσw hex hM2') hwkG)
      (.eqSub_symm (.eqSub_ext_wk hσw hex hM2')) hσ) hσ (.eqSub_ext_wk hσw hex hM2')] at hhom_raw
    have hty_l2 : EqTy .empty (.substTy (.ext .empty A') B' (subSingle .empty A' M₂))
        (.el (.substTm Γ .univ y σ)) :=
      .eqTy_trans (eqTy_pi_fiber_subst hΓ hex (.wfTy_substTy hwkG hey) hσw hM2')
        (.eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hσw hex hM2') hwkG hey)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_ext_wk hσw hex hM2')
            (.eqTy_refl hey)) eY))
    have hmap_id1 := eqTm_map_el_wk_subSingle hΓ hx.wf hy.wf hσw hM1' hM2' hβ'
      (.wfTm_app hA' hB' hh_pi hM1')
    have hmap_e1 : EqTm .empty
        (.map (.ext .empty (.el (.substTm Γ .univ x σ)))
          (.substTy .empty (.el (.substTm Γ .univ y σ)) (.wk .empty (.el (.substTm Γ .univ x σ))))
          (subEqSingle .empty (.el (.substTm Γ .univ x σ)) M₁ M₂ β)
          (.app (.el (.substTm Γ .univ x σ))
            (.substTy .empty (.el (.substTm Γ .univ y σ)) (.wk .empty (.el (.substTm Γ .univ x σ))))
            (.substTm Γ (arrTy Γ (.el x) (.el y)) h σ) M₁))
        (.app (.el (.substTm Γ .univ x σ))
          (.substTy .empty (.el (.substTm Γ .univ y σ)) (.wk .empty (.el (.substTm Γ .univ x σ))))
          (.substTm Γ (arrTy Γ (.el x) (.el y)) h σ) M₁)
        (.el (.substTm Γ .univ y σ)) := by
      have hsubβ := wfSubEq_subEqSingle .wfCtx_empty (.wfTy_el hxσ.1) hM1w hM2w hβw
      have hwkE' := Judge.wfSub_wk .wfCtx_empty (.wfTy_el hxσ.1)
      have happ1 :=
        Judge.wfTm_app (.wfTy_el hxσ.1) (.wfTy_substTy hwkE' (.wfTy_el hyσ.1)) hh_arr hM1w
      have hms := Judge.eqTm_map_substTy hwkE' (.wfTy_el hyσ.1) hsubβ
        (.wfTm_conv happ1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty (.wfTy_el hxσ.1) hM1w) hwkE'
            (.wfTy_el hyσ.1)))
      have hwk_r := Judge.eqSubEq_extEq_wk (.wfTy_el hxσ.1) (.wfSubEq_refl (.wfSub_id .wfCtx_empty))
        (.wfTm_conv hM1w (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hxσ.1))))
        (.wfTm_conv hM2w (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hxσ.1))))
        (.wfTmEq_conv hβw (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hxσ.1)))
          (.eqTm_symm (.eqTm_conv (.eqTm_map_refl (.wfSub_id .wfCtx_empty) (.wfTy_el hxσ.1)
            (.wfTm_conv hM1w (.eqCtx_refl .wfCtx_empty)
              (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hxσ.1)))))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_id (.wfTy_el hxσ.1)))) (.eqTm_refl hM2w))
      have hty_w2 : EqTy .empty (.substTy .empty (.el (.substTm Γ .univ y σ))
          (.comp (.ext .empty (.el (.substTm Γ .univ x σ)))
            (subSingle .empty (.el (.substTm Γ .univ x σ)) M₂)
            (.wk .empty (.el (.substTm Γ .univ x σ)))))
          (.el (.substTm Γ .univ y σ)) :=
        .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl .wfCtx_empty)
            (eqSub_subSingle_wk .wfCtx_empty (.wfTy_el hxσ.1) hM2w) (.eqTy_refl (.wfTy_el hyσ.1)))
          (.eqTy_substTy_id (.wfTy_el hyσ.1))
      exact .eqTm_trans (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty) hty_w2)
        (.eqTm_trans (.eqTm_conv (.eqTm_map_cong (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_el hyσ.1))
            (.eqSubEq_conv hwk_r (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl .wfCtx_empty)
              (.eqSub_symm (eqSub_subSingle_wk .wfCtx_empty (.wfTy_el hxσ.1) hM1w))
              (.eqSub_symm (eqSub_subSingle_wk .wfCtx_empty (.wfTy_el hxσ.1) hM2w)))
            (.eqTm_refl (.wfTm_conv happ1 (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp (wfSub_subSingle .wfCtx_empty (.wfTy_el hxσ.1) hM1w) hwkE'
                (.wfTy_el hyσ.1))))) (.eqCtx_refl .wfCtx_empty) hty_w2)
          (.eqTm_conv (.eqTm_map_refl (.wfSub_id .wfCtx_empty) (.wfTy_el hyσ.1)
              (.wfTm_conv happ1 (.eqCtx_refl .wfCtx_empty)
                (.eqTy_trans (hty_res hM1w) (.eqTy_symm (.eqTy_substTy_id (.wfTy_el hyσ.1))))))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_id (.wfTy_el hyσ.1))))
    have hae_cong := Judge.eqTmEq_appEq_cong eX hcod_eq (.eqTm_refl hh_pi) (.eqTm_refl hh_pi)
      (.eqTm_refl hM1') (.eqTm_refl hM2') (.eqTmEq_refl (.wfTmEq_refl hh_pi)) (.eqTmEq_refl hβ')
    have hwkE' := Judge.wfSub_wk .wfCtx_empty (.wfTy_el hxσ.1)
    exact hp_y.hom_resp
      (.wfTm_conv (.wfTm_app (.wfTy_el hxσ.1) (.wfTy_substTy hwkE' (.wfTy_el hyσ.1)) hh_arr hM1w)
        (.eqCtx_refl .wfCtx_empty) (hty_res hM1w))
      (.wfTm_conv (.wfTm_app (.wfTy_el hxσ.1) (.wfTy_substTy hwkE' (.wfTy_el hyσ.1)) hh_arr hM2w)
        (.eqCtx_refl .wfCtx_empty) (hty_res hM2w))
      (.wfTmEq_conv (.wfTmEq_appEq (.wfTy_el hxσ.1) (.wfTy_substTy hwkE' (.wfTy_el hyσ.1))
          (.wfTmEq_refl hh_arr) hβw) (.eqCtx_refl .wfCtx_empty) (hty_res hM2w)
        (.eqTm_conv hmap_e1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm (hty_res hM2w)))
        (.eqTm_refl (.wfTm_app (.wfTy_el hxσ.1) (.wfTy_substTy hwkE' (.wfTy_el hyσ.1))
          hh_arr hM2w)))
      (.eqTm_trans hmap_id1 (happ_eq hM1w)) (happ_eq hM2w)
      (.eqTmEq_conv hae_cong (.eqCtx_refl .wfCtx_empty) hty_l2
        (.eqTm_refl (.wfTm_map hB' (wfSubEq_subEqSingle .wfCtx_empty hA' hM1' hM2' hβ')
          (.wfTm_app hA' hB' hh_pi hM1')))
        (.eqTm_refl (.wfTm_app hA' hB' hh_pi hM2')))
      hhom_raw.2

/-- Univalence `.ua a b f g fg gf` preserves reducibility in `univFam G`. -/
theorem redTmEquiv_ua {Γ : RawCtx} {G : CtxPres} {a b f g fg gf : RawTm}
    (hG : PresentedByCtx Γ G)
    (ha : RedTm Γ .univ G (univFam G) a) (hb : RedTm Γ .univ G (univFam G) b)
    (hf : RedTm Γ (arrTy Γ (.el a) (.el b)) G
      (piFam G Γ (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) (elFam G Γ a)
        (substTyFam (extPres G Γ (.el a) (elFam G Γ a)) (.ext Γ (.el a)) Γ (elFam G Γ b)
          (.wk Γ (.el a)))) f)
    (hg : RedTm Γ (arrTy Γ (.el b) (.el a)) G
      (piFam G Γ (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) (elFam G Γ b)
        (substTyFam (extPres G Γ (.el b) (elFam G Γ b)) (.ext Γ (.el b)) Γ (elFam G Γ a)
          (.wk Γ (.el b)))) g)
    (hfg : WfTm Γ fg (uaRightInvTy Γ a b f g))
    (hgf : WfTm Γ gf (uaLeftInvTy Γ a b f g)) :
    RedTmEquiv Γ .univ G (univFam G) (.ua a b f g fg gf) a b := by
  have hΓ := hG.wfCtx; have hu := Judge.wfTy_univ hΓ
  have hea := Judge.wfTy_el ha.wf; have heb := Judge.wfTy_el hb.wf
  have hua := Judge.wfTmEq_ua ha.wf hb.wf hf.wf hg.wf hfg hgf
  refine ⟨hua, fun {σ} hσ ↦ ?_⟩
  have hσw := hG.obj_wf hσ
  have haσ := (ha.obj hσ).2; have hbσ := (hb.obj hσ).2
  have hp_a := presentedByTy_elPresObj haσ.1 haσ.2
  have hp_b := presentedByTy_elPresObj hbσ.1 hbσ.2
  have eA : EqTy .empty (.substTy Γ (.el a) σ) (.el (.substTm Γ .univ a σ)) :=
    .eqTy_el_subst hσw ha.wf
  have eB : EqTy .empty (.substTy Γ (.el b) σ) (.el (.substTm Γ .univ b σ)) :=
    .eqTy_el_subst hσw hb.wf
  have hf' : WfTm .empty (.substTm Γ (arrTy Γ (.el a) (.el b)) f σ)
      (arrTy .empty (.el (.substTm Γ .univ a σ)) (.el (.substTm Γ .univ b σ))) :=
    .wfTm_conv (.wfTm_substTm hσw (wfTy_arrTy hΓ hea heb) hf.wf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (eqTy_arrTy_subst .wfCtx_empty hΓ hea heb hσw)
        (eqTy_arrTy_cong .wfCtx_empty eA eB))
  have hg' : WfTm .empty (.substTm Γ (arrTy Γ (.el b) (.el a)) g σ)
      (arrTy .empty (.el (.substTm Γ .univ b σ)) (.el (.substTm Γ .univ a σ))) :=
    .wfTm_conv (.wfTm_substTm hσw (wfTy_arrTy hΓ heb hea) hg.wf) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_trans (eqTy_arrTy_subst .wfCtx_empty hΓ heb hea hσw)
        (eqTy_arrTy_cong .wfCtx_empty eB eA))
  have hfg' : WfTm .empty (.substTm Γ (uaRightInvTy Γ a b f g) fg σ)
      (uaRightInvTy .empty (.substTm Γ .univ a σ) (.substTm Γ .univ b σ)
        (.substTm Γ (arrTy Γ (.el a) (.el b)) f σ) (.substTm Γ (arrTy Γ (.el b) (.el a)) g σ)) :=
    .wfTm_conv (.wfTm_substTm hσw (wfTy_uaRightInvTy hΓ ha.wf hb.wf hf.wf hg.wf) hfg)
      (.eqCtx_refl .wfCtx_empty)
      (eqTy_uaRightInvTy_subst .wfCtx_empty hΓ ha.wf hb.wf hf.wf hg.wf hσw)
  have hgf' : WfTm .empty (.substTm Γ (uaLeftInvTy Γ a b f g) gf σ)
      (uaLeftInvTy .empty (.substTm Γ .univ a σ) (.substTm Γ .univ b σ)
        (.substTm Γ (arrTy Γ (.el a) (.el b)) f σ) (.substTm Γ (arrTy Γ (.el b) (.el a)) g σ)) :=
    .wfTm_conv (.wfTm_substTm hσw (wfTy_uaRightInvTy hΓ hb.wf ha.wf hg.wf hf.wf) hgf)
      (.eqCtx_refl .wfCtx_empty)
      (eqTy_uaRightInvTy_subst .wfCtx_empty hΓ hb.wf ha.wf hg.wf hf.wf hσw)
  have hua' := Judge.wfTmEq_ua haσ.1 hbσ.1 hf' hg' hfg' hgf'
  obtain ⟨hfO, hfH⟩ := univ_ua_dir hG ha hb hf hσ
  obtain ⟨hgO, hgH⟩ := univ_ua_dir hG hb ha hg hσ
  have huniv_h : univPres.hom (.substTm Γ .univ a σ) (.substTm Γ .univ b σ)
      (.ua (.substTm Γ .univ a σ) (.substTm Γ .univ b σ)
        (.substTm Γ (arrTy Γ (.el a) (.el b)) f σ)
        (.substTm Γ (arrTy Γ (.el b) (.el a)) g σ)
        (.substTm Γ (uaRightInvTy Γ a b f g) fg σ)
        (.substTm Γ (uaLeftInvTy Γ a b f g) gf σ)) := by
    refine ⟨haσ.1, haσ.2, hbσ.1, hbσ.2, hua', fun M hM ↦ ?_, fun M₁ M₂ β hβ ↦ ?_,
      fun N hN ↦ ?_, fun N₁ N₂ γ hγ ↦ ?_⟩
    · have hMw := hp_a.obj_wf hM
      exact hp_b.obj_resp (wfTm_coeU .wfCtx_empty haσ.1 hbσ.1 hua' hMw)
        (.eqTm_symm (.eqTm_coeU_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' hMw)) (hfO M hM)
    · obtain ⟨hm1, hm2, hβw⟩ := hp_a.hom_wf hβ
      have h1w := hp_a.obj_wf hm1; have h2w := hp_a.obj_wf hm2
      have he1 := Judge.eqTm_coeU_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' h1w
      have he2 := Judge.eqTm_coeU_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' h2w
      exact hp_b.hom_resp
        (wfTm_coeU .wfCtx_empty haσ.1 hbσ.1 hua' h1w)
        (wfTm_coeU .wfCtx_empty haσ.1 hbσ.1 hua' h2w)
        (wfTmEq_coeUEq .wfCtx_empty haσ.1 hbσ.1 hua' h1w h2w hβw)
        (.eqTm_symm he1) (.eqTm_symm he2)
        (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_coeUEq_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' hβw)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el hbσ.1)) he1 he2))
        (hfH M₁ M₂ β hβ)
    · have hNw := hp_b.obj_wf hN
      exact hp_a.obj_resp (wfTm_coeU .wfCtx_empty hbσ.1 haσ.1 (.wfTmEq_symm hua') hNw)
        (.eqTm_symm (.eqTm_coeU_symm_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' hNw)) (hgO N hN)
    · obtain ⟨hn1, hn2, hγw⟩ := hp_b.hom_wf hγ
      have h1w := hp_b.obj_wf hn1; have h2w := hp_b.obj_wf hn2
      have he1 := Judge.eqTm_coeU_symm_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' h1w
      have he2 := Judge.eqTm_coeU_symm_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' h2w
      exact hp_a.hom_resp
        (wfTm_coeU .wfCtx_empty hbσ.1 haσ.1 (.wfTmEq_symm hua') h1w)
        (wfTm_coeU .wfCtx_empty hbσ.1 haσ.1 (.wfTmEq_symm hua') h2w)
        (wfTmEq_coeUEq .wfCtx_empty hbσ.1 haσ.1 (.wfTmEq_symm hua') h1w h2w hγw)
        (.eqTm_symm he1) (.eqTm_symm he2)
        (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_coeUEq_symm_ua haσ.1 hbσ.1 hf' hg' hfg' hgf' hγw)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el haσ.1)) he1 he2))
        (hgH N₁ N₂ γ hγ)
  exact ⟨hσ, presentedByTy_univ.hom_resp haσ.1 hbσ.1
    (.wfTmEq_conv (.wfTmEq_substTmEq hσw hu hua) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_univ_subst hσw) (.eqTm_refl (.wfTm_substTm hσw hu ha.wf))
      (.eqTm_refl (.wfTm_substTm hσw hu hb.wf)))
    (.eqTm_refl haσ.1) (.eqTm_refl hbσ.1)
    (.eqTmEq_symm (.eqTmEq_ua_subst hσw ha.wf hb.wf hf.wf hg.wf hfg hgf))
    huniv_h⟩

end

end Papers.arxiv_2308_09621
