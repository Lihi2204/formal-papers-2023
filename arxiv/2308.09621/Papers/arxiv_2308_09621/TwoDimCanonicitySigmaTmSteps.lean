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
public import Papers.arxiv_2308_09621.TwoDimPresSigma

/-!
# Reducibility Steps for Dependent Pair (`Σ`) Terms

Proves reducibility preservation for dependent pairs (`pair`) and projections (`fst`, `snd`) in
the Fundamental Theorem of Two-Dimensional Type Theory (`arXiv:2308.09621`, Theorem 27).

## Main results

* `Papers.«arxiv-2308.09621».redTm_pair`: dependent pairing preserves reducibility.
* `Papers.«arxiv-2308.09621».redTm_fst`: first projection preserves reducibility.
* `Papers.«arxiv-2308.09621».redTm_snd`: second projection preserves reducibility.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Helper: transporting `snd (map δ p[σ₁])` along `fstEq (resp p δ)` equals
`map (B[subSingle (fst p)]) δ (snd p)[σ₁]`. -/
private theorem eqTm_map_snd_resp_sigma {Γ A B p σ₁ σ₂ δ}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B) (hp : WfTm Γ p (.sigma A B))
    (h1w : WfSub .empty σ₁ Γ) (h2w : WfSub .empty σ₂ Γ) (hδw : WfSubEq .empty δ σ₁ σ₂ Γ) :
    let A2 := RawTy.substTy Γ A σ₂
    let B2 := RawTy.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)
    let p1 := RawTm.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁)
    let p2 := RawTm.substTm Γ (.sigma A B) p σ₂
    let f1 := RawTm.fst A2 B2 p1
    let f2 := RawTm.fst A2 B2 p2
    EqTm .empty
      (.map (.ext .empty A2) B2 (subEqSingle .empty A2 f1 f2
          (.fstEq A2 B2 p1 p2 (.resp Γ (.sigma A B) p δ))) (.snd A2 B2 p1))
      (.map Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))) δ
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))) (.snd A B p) σ₁))
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ f2)) := by
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hsig := Judge.wfTy_sigma hA hB
  have hfst := Judge.wfTm_fst hA hB hp
  have hsnd := Judge.wfTm_snd hA hB hp
  have hsubF := wfSub_subSingle hΓ hA hfst
  have hBf := Judge.wfTy_substTy hsubF hB
  have hA1 := Judge.wfTy_substTy h1w hA; have hA2 := Judge.wfTy_substTy h2w hA
  have hlift1 := wfSub_liftSub .wfCtx_empty hA h1w
  have hlift2 := wfSub_liftSub .wfCtx_empty hA h2w
  have hB1 := Judge.wfTy_substTy hlift1 hB; have hB2 := Judge.wfTy_substTy hlift2 hB
  have hp1w := Judge.wfTm_conv (.wfTm_map hsig hδw (.wfTm_substTm h1w hsig hp))
    (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst h2w hA hB)
  have hp2w := Judge.wfTm_conv (.wfTm_substTm h2w hsig hp) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst h2w hA hB)
  have hrpw := Judge.wfTmEq_conv (.wfTmEq_resp hsig hp hδw) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst h2w hA hB)
    (.eqTm_refl (.wfTm_map hsig hδw (.wfTm_substTm h1w hsig hp)))
    (.eqTm_refl (.wfTm_substTm h2w hsig hp))
  have hf1_sig := Judge.wfTm_fst hA1 hB1 (.wfTm_conv (.wfTm_substTm h1w hsig hp)
    (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst h1w hA hB))
  have hm_fst_eq := Judge.eqTm_map_sigma_fst hA hB hδw (.wfTm_substTm h1w hsig hp)
  have hms := Judge.eqTm_map_sigma_snd hA hB hδw (.wfTm_substTm h1w hsig hp)
  have hstep_sub := eqTm_map_subSingle_liftSub hΓ hA hB h2w (.wfTm_fst hA2 hB2 hp1w)
    (.wfTm_fst hA2 hB2 hp2w) (.wfTmEq_fstEq hA2 hB2 hrpw) (.wfTm_snd hA2 hB2 hp1w)
  have hfst_wf_s := Judge.wfTmEq_fstEq hA2 hB2 hrpw
  have h1_ext := Judge.eqSubEq_extEq_trans hA hδw (.wfSubEq_refl h2w)
    hf1_sig (.wfTm_map hA hδw hf1_sig) (.wfTm_fst hA2 hB2 hp2w)
    (.wfTmEq_refl (.wfTm_map hA hδw hf1_sig))
    (.wfTmEq_conv hfst_wf_s (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
      (.eqTm_trans hm_fst_eq (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_map hA hδw hf1_sig))))
      (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w)))
  have hm_r := Judge.eqTmEq_mapEq_refl_sub h2w hA (.wfTmEq_refl (.wfTm_map hA hδw hf1_sig))
  have hstep_a : EqTmEq .empty
      (.trans (.map Γ A (.refl σ₂) (.map Γ A δ (.fst (.substTy Γ A σ₁)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁))))
        (.mapEq Γ A (.refl σ₂)
          (.map Γ A δ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁)))
          (.map Γ A δ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁)))
          (.refl (.map Γ A δ (.fst (.substTy Γ A σ₁)
            (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁)))))
        (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁))
          (.substTm Γ (.sigma A B) p σ₂) (.resp Γ (.sigma A B) p δ)))
      (.resp Γ A (.fst A B p) δ)
      (.map Γ A (.trans σ₂ δ (.refl σ₂))
        (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
          (.substTm Γ (.sigma A B) p σ₁)))
      (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) p σ₂)) (.substTy Γ A σ₂) :=
    .eqTmEq_conv (.eqTmEq_trans
      (.eqTmEq_conv (.eqTmEq_trans_cong (.eqTm_map_refl h2w hA (.wfTm_map hA hδw hf1_sig))
          (.eqTmEq_conv hm_r (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_map hA hδw hf1_sig)))
            (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_map hA hδw hf1_sig))))
          (.eqTmEq_conv (.eqTmEq_refl hfst_wf_s) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_trans hm_fst_eq (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_map hA hδw hf1_sig))))
            (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_map_refl h2w hA (.wfTm_map hA hδw hf1_sig))
        (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w)))
      (.eqTmEq_trans
        (.eqTmEq_id_trans (.wfTmEq_conv hfst_wf_s (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          hm_fst_eq (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w))))
        (.eqTmEq_conv (.eqTmEq_symm (.eqTmEq_resp_fst hA hB hp hδw))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw)
            (.eqTm_fst_subst h1w hA hB hp))
          (.eqTm_fst_subst h2w hA hB hp))))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
      (.eqTm_symm (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqSubEq_trans_id hδw) (.eqTm_refl hf1_sig)))
      (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w))
  have hbridge := eqSubEq_extEq_comp_subSingle hΓ hA hfst h1w h2w hδw
    (.eqTm_symm (.eqTm_fst_subst h1w hA hB hp)) (.eqTm_symm (.eqTm_fst_subst h2w hA hB hp))
    (.eqTmEq_conv (.eqTmEq_refl (.wfTmEq_resp hA hfst hδw)) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_refl hA2)
      (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw)
        (.eqTm_fst_subst h1w hA hB hp))
      (.eqTm_fst_subst h2w hA hB hp))
  have htr_cong : EqSubEq .empty
      (.trans (.ext Γ A σ₂ (.map Γ A δ (.fst (.substTy Γ A σ₁)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁))))
        (.extEq Γ A (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁))
          (.map Γ A δ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁)))
          δ (.refl (.map Γ A δ (.fst (.substTy Γ A σ₁)
            (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁)))))
        (.extEq Γ A
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁)))
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.sigma A B) p σ₂))
          (.refl σ₂)
          (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁))
            (.substTm Γ (.sigma A B) p σ₂) (.resp Γ (.sigma A B) p δ))))
      (.trans (.ext Γ A σ₂ (.map Γ A δ (.fst (.substTy Γ A σ₁)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁))))
        (.extEq Γ A (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁))
          (.map Γ A δ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁)))
          δ (.refl (.map Γ A δ (.fst (.substTy Γ A σ₁)
            (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁)))))
        (.extEq Γ A (.map Γ A δ (.fst (.substTy Γ A σ₁)
            (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁)))
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.sigma A B) p σ₂))
          (.refl σ₂)
          (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁))
            (.substTm Γ (.sigma A B) p σ₂) (.resp Γ (.sigma A B) p δ))))
      (.ext Γ A σ₁ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
        (.substTm Γ (.sigma A B) p σ₁)))
      (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) p σ₂))) (.ext Γ A) :=
    .eqSubEq_trans_cong
      (.eqSub_refl (.wfSub_ext h2w hA (.wfTm_map hA hδw hf1_sig)))
      (.eqSubEq_refl (.wfSubEq_extEq hA hδw hf1_sig (.wfTm_map hA hδw hf1_sig)
        (.wfTmEq_refl (.wfTm_map hA hδw hf1_sig))))
      (.eqSubEq_conv (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hm_fst_eq
          (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w)) (.eqSubEq_refl (.wfSubEq_refl h2w))
          (.eqTmEq_refl (.wfTmEq_conv hfst_wf_s (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
            (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_fst hA2 hB2 hp1w)))
            (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w)))))
        (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
        (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w) hm_fst_eq)
        (.eqSub_refl (.wfSub_ext h2w hA (.wfTm_fst hA2 hB2 hp2w))))
  have hcomp_δ : EqSubEq .empty
      (.trans (.ext Γ A σ₂ (.map Γ A δ (.fst (.substTy Γ A σ₁)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁))))
        (.extEq Γ A (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁))
          (.map Γ A δ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
            (.substTm Γ (.sigma A B) p σ₁)))
          δ (.refl (.map Γ A δ (.fst (.substTy Γ A σ₁)
            (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁)))))
        (.extEq Γ A
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁)))
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.sigma A B) p σ₂))
          (.refl σ₂)
          (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁))
            (.substTm Γ (.sigma A B) p σ₂) (.resp Γ (.sigma A B) p δ))))
      (.compEq Γ δ (.refl (subSingle Γ A (.fst A B p))))
      (.ext Γ A σ₁ (.fst (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
        (.substTm Γ (.sigma A B) p σ₁)))
      (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) p σ₂))) (.ext Γ A) :=
    .eqSubEq_trans htr_cong (.eqSubEq_trans h1_ext (.eqSubEq_trans
      (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqTm_refl hf1_sig)
        (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w)) (.eqSubEq_trans_id hδw) hstep_a)
      hbridge))
  have hm_sub_b := Judge.eqTm_map_substTy hsubF hB hδw
    (.wfTm_conv (.wfTm_substTm h1w hBf hsnd) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_substTy_comp h1w hsubF hB))
  have hsnd1_eq : EqTm .empty
      (.snd (.substTy Γ A σ₁) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁))
        (.substTm Γ (.sigma A B) p σ₁))
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))) (.snd A B p) σ₁)
      (.substTy (.ext Γ A) B (.ext Γ A σ₁ (.fst (.substTy Γ A σ₁)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₁)) (.substTm Γ (.sigma A B) p σ₁)))) :=
    .eqTm_conv (.eqTm_symm (.eqTm_snd_subst h1w hA hB hp)) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA)
        (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h1w)
          (.eqTm_fst_subst h1w hA hB hp)) (.eqTy_refl hB))
  have hcomp_ext2 : EqSub .empty (.comp Γ σ₂ (subSingle Γ A (.fst A B p)))
      (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) p σ₂))) (.ext Γ A) :=
    .eqSub_trans (eqSub_comp_subSingle hΓ hA hfst h2w)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
        (.eqTm_fst_subst h2w hA hB hp))
  exact .eqTm_trans hstep_sub (.eqTm_trans
    (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB)
      (.eqSubEq_refl (.wfSubEq_extEq hA (.wfSubEq_refl h2w) (.wfTm_fst hA2 hB2 hp1w)
        (.wfTm_fst hA2 hB2 hp2w)
        (.wfTmEq_conv hfst_wf_s (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
          (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_fst hA2 hB2 hp1w)))
          (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w)))))
      (.eqTm_conv hms (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA)
          (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
            (.eqTm_symm hm_fst_eq)) (.eqTy_refl hB))))
    (.eqTm_trans
      (.eqTm_symm (.eqTm_map_trans hB
        (.wfSubEq_extEq hA hδw hf1_sig (.wfTm_map hA hδw hf1_sig)
          (.wfTmEq_refl (.wfTm_map hA hδw hf1_sig)))
        (.wfSubEq_conv (.wfSubEq_extEq hA (.wfSubEq_refl h2w) (.wfTm_fst hA2 hB2 hp1w)
            (.wfTm_fst hA2 hB2 hp2w)
            (.wfTmEq_conv hfst_wf_s (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
              (.eqTm_symm (.eqTm_map_refl h2w hA (.wfTm_fst hA2 hB2 hp1w)))
              (.eqTm_refl (.wfTm_fst hA2 hB2 hp2w))))
          (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hΓA)
          (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w) hm_fst_eq)
          (.eqSub_refl (.wfSub_ext h2w hA (.wfTm_fst hA2 hB2 hp2w))))
        (.wfTm_conv (.wfTm_snd hA1 hB1 (.wfTm_conv (.wfTm_substTm h1w hsig hp)
            (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst h1w hA hB)))
          (.eqCtx_refl .wfCtx_empty) (eqTy_pi_fiber_subst hΓ hA hB h1w hf1_sig))))
      (.eqTm_trans
        (.eqTm_map_cong (.eqCtx_refl hΓA) (.eqTy_refl hB) hcomp_δ hsnd1_eq)
        (.eqTm_conv (.eqTm_symm hm_sub_b) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA) hcomp_ext2 (.eqTy_refl hB))))))

/-- Dependent pair `.pair A B a b` preserves reducibility. -/
theorem redTm_pair {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres} {a b : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (ha : RedTm Γ A G P a)
    (hb : RedTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A a)) b) :
    RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) (.pair A B a b) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hGext := presentedByCtx_ext hG hP
  have hsubA := redSub_subSingle hG hP ha
  have hBa := Judge.wfTy_substTy hsubA.wf hB
  have hsig := Judge.wfTy_sigma hA hB
  have hpair := Judge.wfTm_pair hA hB ha.wf hb.wf
  have hsigFam := presentedByTyFamily_sigma hG hP hQ
  have hobj : ∀ {σ}, G.obj σ →
      (sigmaFiber Γ A B P Q σ).obj (.substTm Γ (.sigma A B) (.pair A B a b) σ) := by
    intro σ hσ
    have hσw := hG.obj_wf hσ
    have hA' := Judge.wfTy_substTy hσw hA
    have hlift := wfSub_liftSub .wfCtx_empty hA hσw
    have hB' := Judge.wfTy_substTy hlift hB
    have haσ := Judge.wfTm_substTm hσw hA ha.wf
    have hty := eqTy_pi_fiber_subst hΓ hA hB hσw haσ
    have hbσ : WfTm .empty (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ)
        (.substTy (.ext .empty (.substTy Γ A σ)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (subSingle .empty (.substTy Γ A σ) (.substTm Γ A a σ))) :=
      .wfTm_conv (.wfTm_substTm hσw hBa hb.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp hσw hsubA.wf hB)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) (eqSub_comp_subSingle hΓ hA ha.wf hσw)
            (.eqTy_refl hB)) (.eqTy_symm hty)))
    have hpair' : WfTm .empty (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.substTm Γ A a σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ))
        (.substTy Γ (.sigma A B) σ) :=
      .wfTm_conv (.wfTm_pair hA' hB' haσ hbσ) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_sigma_subst hσw hA hB))
    have hfst_eq := Judge.eqTm_sigma_beta1 hA' hB' haσ hbσ
    have hsnd_eq := Judge.eqTm_sigma_beta2 hA' hB' haσ hbσ
    have hfst_obj : (P.fiber σ).obj (.fst (.substTy Γ A σ)
        (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ))) :=
      (hP.fiber_pres hσ).obj_resp (.wfTm_fst hA' hB' (.wfTm_pair hA' hB' haσ hbσ))
        (.eqTm_symm hfst_eq) (ha.obj hσ)
    have hfib_p : (sigmaFiber Γ A B P Q σ).obj
        (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ A a σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ)) := by
      refine ⟨hpair', hfst_obj, ?_⟩
      have hext_e : EqSub .empty
          (.ext Γ A σ (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
            (.pair (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
              (.substTm Γ A a σ) (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ))))
          (.comp Γ σ (subSingle Γ A a)) (.ext Γ A) :=
        .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw) hfst_eq)
          (.eqSub_symm (eqSub_comp_subSingle hΓ hA ha.wf hσw))
      rw [hQ.fiber_resp (extPres_ext_obj hG hP hσ hfst_obj) (hsubA.obj hσ) hext_e]
      have hbσ_obj := hb.obj hσ
      rw [substTyFam_fiber_of_redSub hGext hQ hsubA hσ] at hbσ_obj
      exact (hQ.fiber_pres (hsubA.obj hσ)).obj_resp
        (.wfTm_conv (.wfTm_snd hA' hB' (.wfTm_pair hA' hB' haσ hbσ)) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (eqTy_pi_fiber_subst hΓ hA hB hσw (.wfTm_fst hA' hB'
              (.wfTm_pair hA' hB' haσ hbσ)))
            (.eqTy_substTy_cong (.eqCtx_refl hΓA) hext_e (.eqTy_refl hB))))
        (.eqTm_symm (.eqTm_conv hsnd_eq (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans hty (.eqTy_substTy_cong (.eqCtx_refl hΓA)
            (.eqSub_symm (eqSub_comp_subSingle hΓ hA ha.wf hσw)) (.eqTy_refl hB)))))
        hbσ_obj
    exact (presentedByTy_sigmaFiber hG hP hQ hσ).obj_resp
      (.wfTm_substTm hσw hsig hpair) (.eqTm_symm (.eqTm_pair_subst hσw hA hB ha.wf hb.wf)) hfib_p
  refine ⟨hpair, fun hσ ↦ ⟨hσ, hobj hσ⟩, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
  have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
  have hA2 := Judge.wfTy_substTy h2w hA
  have hlift2 := wfSub_liftSub .wfCtx_empty hA h2w
  have hB2 := Judge.wfTy_substTy hlift2 hB
  have hobj1 := (hsigFam.map_obj hδ ⟨h1, hobj h1⟩).2
  have hobj2 := hobj h2
  have hp1_wf := Judge.wfTm_conv (.wfTm_map hsig hδw (.wfTm_substTm h1w hsig hpair))
    (.eqCtx_refl .wfCtx_empty) (.eqTy_sigma_subst h2w hA hB)
  have hp2_wf := Judge.wfTm_conv (.wfTm_substTm h2w hsig hpair) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst h2w hA hB)
  have hrp_wf := Judge.wfTmEq_conv (.wfTmEq_resp hsig hpair hδw) (.eqCtx_refl .wfCtx_empty)
    (.eqTy_sigma_subst h2w hA hB)
    (.eqTm_refl (.wfTm_map hsig hδw (.wfTm_substTm h1w hsig hpair)))
    (.eqTm_refl (.wfTm_substTm h2w hsig hpair))
  have hfst_beta := Judge.eqTm_sigma_beta1 hA hB ha.wf hb.wf
  have hfst_m1 : EqTm .empty (.map Γ A δ (.substTm Γ A a σ₁))
      (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁)))
      (.substTy Γ A σ₂) :=
    .eqTm_trans
      (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw)
        (.eqTm_trans (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h1w)
            (.eqTm_symm hfst_beta))
          (.eqTm_fst_subst h1w hA hB hpair)))
      (.eqTm_symm (.eqTm_map_sigma_fst hA hB hδw (.wfTm_substTm h1w hsig hpair)))
  have hfst_m2 : EqTm .empty (.substTm Γ A a σ₂)
      (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂)) (.substTy Γ A σ₂) :=
    .eqTm_trans (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
        (.eqTm_symm hfst_beta))
      (.eqTm_fst_subst h2w hA hB hpair)
  have hfst_eq : EqTmEq .empty (.resp Γ A a δ)
      (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂) (.resp Γ (.sigma A B) (.pair A B a b) δ))
      (.map Γ A δ (.substTm Γ A a σ₁)) (.substTm Γ A a σ₂) (.substTy Γ A σ₂) :=
    .eqTmEq_trans
      (.eqTmEq_resp_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqTm_symm hfst_beta)
        (.eqSubEq_refl hδw))
      (.eqTmEq_conv (.eqTmEq_resp_fst hA hB hpair hδw) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hA2)
        (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw)
          (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h1w) hfst_beta))
        (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w) hfst_beta))
  have hfst_hom : (P.fiber σ₂).hom
      (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁)))
      (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂))
      (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂) (.resp Γ (.sigma A B) (.pair A B a b) δ)) :=
    (hP.fiber_pres h2).hom_resp (.wfTm_fst hA2 hB2 hp1_wf) (.wfTm_fst hA2 hB2 hp2_wf)
      (.wfTmEq_fstEq hA2 hB2 hrp_wf) hfst_m1 hfst_m2 hfst_eq (ha.resp hδ)
  have hsnd_beta := Judge.eqTm_sigma_beta2 hA hB ha.wf hb.wf
  have hsub_fst_eq : EqSub Γ (subSingle Γ A (.fst A B (.pair A B a b))) (subSingle Γ A a)
      (.ext Γ A) :=
    eqSub_subSingle_cong hΓ hA (.eqCtx_refl hΓ) (.eqTy_refl hA) hfst_beta
  have hty_snd_b : EqTy Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B (.pair A B a b))))
      (.substTy (.ext Γ A) B (subSingle Γ A a)) :=
    .eqTy_substTy_cong (.eqCtx_refl hΓA) hsub_fst_eq (.eqTy_refl hB)
  have hext_p2 : EqSub .empty
      (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂)))
      (.comp Γ σ₂ (subSingle Γ A a)) (.ext Γ A) :=
    .eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
        (.eqTm_symm hfst_m2))
      (.eqSub_symm (eqSub_comp_subSingle hΓ hA ha.wf h2w))
  refine ⟨h2, hobj1, hobj2, .wfTmEq_resp hsig hpair hδw, hfst_hom, ?_⟩
  rw [hQ.fiber_resp (extPres_ext_obj hG hP h2 hobj2.2.1) (hsubA.obj h2) hext_p2]
  have hb_resp := hb.resp hδ
  rw [substTyFam_fiber_of_redSub hGext hQ hsubA h2] at hb_resp
  have hty_b2 := Judge.eqTy_substTy_comp h2w hsubA.wf hB
  have hty_s2 : EqTy .empty
      (.substTy (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subSingle .empty (.substTy Γ A σ₂)
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.sigma A B) (.pair A B a b) σ₂))))
      (.substTy (.ext Γ A) B (.comp Γ σ₂ (subSingle Γ A a))) :=
    .eqTy_trans (eqTy_pi_fiber_subst hΓ hA hB h2w (.wfTm_fst hA2 hB2 hp2_wf))
      (.eqTy_substTy_cong (.eqCtx_refl hΓA) hext_p2 (.eqTy_refl hB))
  have hsnd_2 : EqTm .empty
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ₂)
      (.snd (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂))
      (.substTy (.ext Γ A) B (.comp Γ σ₂ (subSingle Γ A a))) :=
    .eqTm_trans
      (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_symm hty_snd_b) (.eqSub_refl h2w)
          (.eqTm_symm hsnd_beta)) (.eqCtx_refl .wfCtx_empty) hty_b2)
      (.eqTm_conv (.eqTm_snd_subst h2w hA hB hpair) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA)
          (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
              (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w) hfst_beta))
            (.eqSub_symm (eqSub_comp_subSingle hΓ hA ha.wf h2w))) (.eqTy_refl hB)))
  have hty_f2 : EqTy .empty
      (.substTy Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B (.pair A B a b)))) σ₂)
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.substTm Γ A (.fst A B (.pair A B a b)) σ₂))) :=
    .eqTy_trans (.eqTy_substTy_comp h2w (wfSub_subSingle hΓ hA (.wfTm_fst hA hB hpair)) hB)
      (.eqTy_substTy_cong (.eqCtx_refl hΓA)
        (eqSub_comp_subSingle hΓ hA (.wfTm_fst hA hB hpair) h2w) (.eqTy_refl hB))
  have hty_f2_b : EqTy .empty
      (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.substTm Γ A (.fst A B (.pair A B a b)) σ₂)))
      (.substTy (.ext Γ A) B (.comp Γ σ₂ (subSingle Γ A a))) :=
    .eqTy_substTy_cong (.eqCtx_refl hΓA)
      (.eqSub_trans (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
          (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w) hfst_beta))
        (.eqSub_symm (eqSub_comp_subSingle hΓ hA ha.wf h2w))) (.eqTy_refl hB)
  have hmap_snd_b : EqTm .empty
      (.map Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B (.pair A B a b)))) δ
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B (.pair A B a b))))
          (.snd A B (.pair A B a b)) σ₁))
      (.map Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) δ
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ₁))
      (.substTy (.ext Γ A) B (.comp Γ σ₂ (subSingle Γ A a))) :=
    .eqTm_conv (.eqTm_map_cong (.eqCtx_refl hΓ) hty_snd_b (.eqSubEq_refl hδw)
        (.eqTm_substTm_cong (.eqCtx_refl hΓ) hty_snd_b (.eqSub_refl h1w)
          (.eqTm_conv hsnd_beta (.eqCtx_refl hΓ) (.eqTy_symm hty_snd_b))))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_trans hty_f2 hty_f2_b)
  have hsnd_eq : EqTmEq .empty (.resp Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b δ)
      (.sndEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁))
        (.substTm Γ (.sigma A B) (.pair A B a b) σ₂) (.resp Γ (.sigma A B) (.pair A B a b) δ))
      (.map Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) δ
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ₁))
      (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ₂)
      (.substTy (.ext Γ A) B (.comp Γ σ₂ (subSingle Γ A a))) :=
    .eqTmEq_trans
      (.eqTmEq_conv (.eqTmEq_resp_cong (.eqCtx_refl hΓ) (.eqTy_symm hty_snd_b)
          (.eqTm_symm hsnd_beta) (.eqSubEq_refl hδw)) (.eqCtx_refl .wfCtx_empty) hty_b2
        (.eqTm_refl (.wfTm_map hBa hδw (.wfTm_substTm h1w hBa hb.wf)))
        (.eqTm_refl (.wfTm_substTm h2w hBa hb.wf)))
      (.eqTmEq_conv (.eqTmEq_resp_snd hA hB hpair hδw) (.eqCtx_refl .wfCtx_empty) hty_f2_b
        (.eqTm_conv hmap_snd_b (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_f2_b))
        (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ) hty_snd_b (.eqSub_refl h2w)
            (.eqTm_conv hsnd_beta (.eqCtx_refl hΓ) (.eqTy_symm hty_snd_b)))
          (.eqCtx_refl .wfCtx_empty) hty_f2))
  have hsnd_1 : EqTm .empty
      (.map Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) δ
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A a)) b σ₁))
      (.map (.ext .empty (.substTy Γ A σ₂)) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
        (subEqSingle .empty (.substTy Γ A σ₂)
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁)))
          (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.substTm Γ (.sigma A B) (.pair A B a b) σ₂))
          (.fstEq (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
            (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁))
            (.substTm Γ (.sigma A B) (.pair A B a b) σ₂)
            (.resp Γ (.sigma A B) (.pair A B a b) δ)))
        (.snd (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) (.pair A B a b) σ₁))))
      (.substTy (.ext Γ A) B (.comp Γ σ₂ (subSingle Γ A a))) :=
    .eqTm_symm (.eqTm_trans
      (.eqTm_conv (eqTm_map_snd_resp_sigma hΓ hA hB hpair h1w h2w hδw)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_cong (.eqCtx_refl hΓA) hext_p2 (.eqTy_refl hB)))
      hmap_snd_b)
  exact (hQ.fiber_pres (hsubA.obj h2)).hom_resp
    (.wfTm_conv (.wfTm_map hB2 (wfSubEq_subEqSingle .wfCtx_empty hA2 (.wfTm_fst hA2 hB2 hp1_wf)
        (.wfTm_fst hA2 hB2 hp2_wf) (.wfTmEq_fstEq hA2 hB2 hrp_wf)) (.wfTm_snd hA2 hB2 hp1_wf))
      (.eqCtx_refl .wfCtx_empty) hty_s2)
    (.wfTm_conv (.wfTm_snd hA2 hB2 hp2_wf) (.eqCtx_refl .wfCtx_empty) hty_s2)
    (.wfTmEq_conv (.wfTmEq_sndEq hA2 hB2 hrp_wf) (.eqCtx_refl .wfCtx_empty) hty_s2
      (.eqTm_refl (.wfTm_map hB2 (wfSubEq_subEqSingle .wfCtx_empty hA2 (.wfTm_fst hA2 hB2 hp1_wf)
        (.wfTm_fst hA2 hB2 hp2_wf) (.wfTmEq_fstEq hA2 hB2 hrp_wf)) (.wfTm_snd hA2 hB2 hp1_wf)))
      (.eqTm_refl (.wfTm_snd hA2 hB2 hp2_wf)))
    hsnd_1 hsnd_2 hsnd_eq hb_resp

/-- First projection `.fst A B p` preserves reducibility. -/
theorem redTm_fst {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres} {p : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hp : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p) :
    RedTm Γ A G P (.fst A B p) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hfst := Judge.wfTm_fst hA hB hp.wf
  refine ⟨hfst, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    exact (hP.fiber_pres hσ).obj_resp (.wfTm_substTm hσw hA hfst)
      (.eqTm_symm (.eqTm_fst_subst hσw hA hB hp.wf)) (hp.obj hσ).2.2.1
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    have hm1 : EqTm .empty
        (.fst (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.map Γ (.sigma A B) δ (.substTm Γ (.sigma A B) p σ₁)))
        (.map Γ A δ (.substTm Γ A (.fst A B p) σ₁)) (.substTy Γ A σ₂) :=
      .eqTm_trans (.eqTm_map_sigma_fst hA hB hδw (.wfTm_substTm h1w (.wfTy_sigma hA hB) hp.wf))
        (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSubEq_refl hδw)
          (.eqTm_symm (.eqTm_fst_subst h1w hA hB hp.wf)))
    exact (hP.fiber_pres h2).hom_resp
      (.wfTm_map hA hδw (.wfTm_substTm h1w hA hfst)) (.wfTm_substTm h2w hA hfst)
      (.wfTmEq_resp hA hfst hδw)
      hm1 (.eqTm_symm (.eqTm_fst_subst h2w hA hB hp.wf))
      (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_resp_fst hA hB hp.wf hδw)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy h2w hA))
        (.eqTm_symm hm1) (.eqTm_fst_subst h2w hA hB hp.wf)))
      (hp.resp hδ).2.2.2.2.1

/-- Second projection `.snd A B p` preserves reducibility. -/
theorem redTm_snd {Γ : RawCtx} {G : CtxPres} {A B : RawTy} {P Q : TyFamPres} {p : RawTm}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hQ : PresentedByTyFamily (.ext Γ A) (extPres G Γ A P) B Q)
    (hp : RedTm Γ (.sigma A B) G (sigmaFam G Γ A B P Q) p) :
    RedTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))) G
      (substTyFam G Γ (.ext Γ A) Q (subSingle Γ A (.fst A B p))) (.snd A B p) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy; have hB := hQ.wfTy
  have hΓA := Judge.wfCtx_ext hΓ hA
  have hGext := presentedByCtx_ext hG hP
  have hrfst := redTm_fst hG hP hQ hp
  have hsubF := redSub_subSingle hG hP hrfst
  have hBf := Judge.wfTy_substTy hsubF.wf hB
  have hsnd := Judge.wfTm_snd hA hB hp.wf
  have hcomp_ext : ∀ {σ} (hσw : WfSub .empty σ Γ),
      EqSub .empty (.comp Γ σ (subSingle Γ A (.fst A B p)))
        (.ext Γ A σ (.fst (.substTy Γ A σ) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ))
          (.substTm Γ (.sigma A B) p σ))) (.ext Γ A) := fun {σ} hσw ↦
    .eqSub_trans (eqSub_comp_subSingle hΓ hA hrfst.wf hσw)
      (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw)
        (.eqTm_fst_subst hσw hA hB hp.wf))
  refine ⟨hsnd, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂ δ} hδ ↦ ?_⟩
  · have hσw := hG.obj_wf hσ
    rw [substTyFam_fiber_of_redSub hGext hQ hsubF hσ]
    rw [hQ.fiber_resp (hsubF.obj hσ) (extPres_ext_obj hG hP hσ (hp.obj hσ).2.2.1) (hcomp_ext hσw)]
    exact (hQ.fiber_pres (extPres_ext_obj hG hP hσ (hp.obj hσ).2.2.1)).obj_resp
      (.wfTm_conv (.wfTm_substTm hσw hBf hsnd) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp hσw hsubF.wf hB)
          (.eqTy_substTy_cong (.eqCtx_refl hΓA) (hcomp_ext hσw) (.eqTy_refl hB))))
      (.eqTm_conv (.eqTm_symm (.eqTm_snd_subst hσw hA hB hp.wf)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA)
          (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl hσw)
            (.eqTm_fst_subst hσw hA hB hp.wf)) (.eqTy_refl hB)))
      (hp.obj hσ).2.2.2
  · obtain ⟨h1, h2, hδw⟩ := hG.hom_wf hδ
    have h1w := hG.obj_wf h1; have h2w := hG.obj_wf h2
    rw [substTyFam_fiber_of_redSub hGext hQ hsubF h2]
    rw [hQ.fiber_resp (hsubF.obj h2) (extPres_ext_obj hG hP h2 (hp.obj h2).2.2.1) (hcomp_ext h2w)]
    have hty2 : EqTy .empty (.substTy Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))) σ₂)
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)) (.substTm Γ (.sigma A B) p σ₂)))) :=
      .eqTy_trans (.eqTy_substTy_comp h2w hsubF.wf hB)
        (.eqTy_substTy_cong (.eqCtx_refl hΓA) (hcomp_ext h2w) (.eqTy_refl hB))
    have hty_resp : EqTy .empty
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.substTm Γ A (.fst A B p) σ₂)))
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)) (.substTm Γ (.sigma A B) p σ₂)))) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓA)
        (.eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) (.eqSub_refl h2w)
          (.eqTm_fst_subst h2w hA hB hp.wf)) (.eqTy_refl hB)
    have hsnd_2 : EqTm .empty
        (.snd (.substTy Γ A σ₂) (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂))
          (.substTm Γ (.sigma A B) p σ₂))
        (.substTm Γ (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))) (.snd A B p) σ₂)
        (.substTy (.ext Γ A) B (.ext Γ A σ₂ (.fst (.substTy Γ A σ₂)
          (.substTy (.ext Γ A) B (liftSub .empty Γ A σ₂)) (.substTm Γ (.sigma A B) p σ₂)))) :=
      .eqTm_conv (.eqTm_symm (.eqTm_snd_subst h2w hA hB hp.wf)) (.eqCtx_refl .wfCtx_empty) hty_resp
    have hsnd_1 := eqTm_map_snd_resp_sigma hΓ hA hB hp.wf h1w h2w hδw
    exact (hQ.fiber_pres (extPres_ext_obj hG hP h2 (hp.obj h2).2.2.1)).hom_resp
      (.wfTm_conv (.wfTm_map hBf hδw (.wfTm_substTm h1w hBf hsnd)) (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv (.wfTm_substTm h2w hBf hsnd) (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_resp hBf hsnd hδw) (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map hBf hδw (.wfTm_substTm h1w hBf hsnd)))
        (.eqTm_refl (.wfTm_substTm h2w hBf hsnd)))
      hsnd_1 hsnd_2
      (.eqTmEq_symm (.eqTmEq_conv (.eqTmEq_resp_snd hA hB hp.wf hδw) (.eqCtx_refl .wfCtx_empty)
        hty_resp (.eqTm_conv (.eqTm_symm hsnd_1) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_resp))
        (.eqTm_conv (.eqTm_symm hsnd_2) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty_resp))))
      (hp.resp hδ).2.2.2.2.2

end

end Papers.arxiv_2308_09621
