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

public import Papers.arxiv_2308_09621.TwoDimCanonicityPRel
import Papers.arxiv_2308_09621.TwoDimCanonicitySubSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseTmSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiTmSteps
import Papers.arxiv_2308_09621.TwoDimCanonicitySigmaTmSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqSubCases
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqRespCases
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqMapCases
import Papers.arxiv_2308_09621.TwoDimCanonicityCongCases

/-!
# Canonicity Induction Dispatch Steps for Term Equivalences

Provides `CanProp`-level dispatch steps for the term-equivalence rules of Theorem 27
(`arXiv:2308.09621`, `main.tex:1137-1155`).

## Main results

* `step_*` dispatch theorems consumed by `TwoDimCanonicityInduction.canonicity_induction`.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Induction dispatch step for `Judge.wfTmEq_substTmEq`. -/
theorem step_wfTmEq_substTmEq {Γ Δ A M₁ M₂ α θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihα : CanProp (.wfTmEq Δ α M₁ M₂ A))
    : CanProp (.wfTmEq Γ (.substTmEq Δ A M₁ M₂ α θ) (.substTm Δ A M₁ θ) (.substTm Δ A M₂ θ)
      (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihα with ⟨D2, P1, hD2, hP1, hM1, hM2, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact ⟨G, _, hG, .substTy hG hD hP hθ, redTm_substTm hGp hDp hPp hθ hM1,
    redTm_substTm hGp hDp hPp hθ hM2, redTmEquiv_substTmEq hGp hDp hPp hθ hM1.wf hM2.wf hα⟩

/-- Induction dispatch step for `Judge.wfTmEq_resp`. -/
theorem step_wfTmEq_resp {Γ Δ A M θ₁ θ₂ δ}
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Δ M A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : CanProp (.wfTmEq Γ (.resp Δ A M δ) (.map Δ A δ (.substTm Δ A M θ₁)) (.substTm Δ A M θ₂)
      (.substTy Δ A θ₂)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihM with ⟨D1, P1, hD1, hP1, hM⟩
  rcases ihδ with ⟨G, D2, hG, hD2, hθ1, hθ2, hδ⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact ⟨G, _, hG, .substTy hG hD hP hθ2,
    redTm_map hGp hDp hPp hθ1 hθ2 hδ (redTm_substTm hGp hDp hPp hθ1 hM),
    redTm_substTm hGp hDp hPp hθ2 hM, redTmEquiv_resp hGp hDp hPp hθ1 hθ2 hδ hM⟩

/-- Induction dispatch step for `Judge.wfTmEq_mapEq`. -/
theorem step_wfTmEq_mapEq {Γ Δ A θ₁ θ₂ δ M₁ M₂ α}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁)))
    : CanProp (.wfTmEq Γ (.mapEq Δ A δ M₁ M₂ α) (.map Δ A δ M₁) (.map Δ A δ M₂) (.substTy Δ A θ₂))
      := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ihα with ⟨G1, Pm, hG1, hPm, hM1, hM2, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact ⟨G, _, hG, .substTy hG hD hP hθ2, redTm_map hGp hDp hPp hθ1 hθ2 hδ hM1,
    redTm_map hGp hDp hPp hθ1 hθ2 hδ hM2,
    redTmEquiv_mapEq hGp hDp hPp hθ1 hθ2 hδ hM1.wf hM2.wf hα⟩

/-- Induction dispatch step for `Judge.wfTmEq_qEq`. -/
theorem step_wfTmEq_qEq {Γ Δ A θ₁ θ₂ δ}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A)))
    : CanProp (.wfTmEq Γ (.qEq Δ A δ) (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A
      (.wk Δ A)) (.q Δ A) θ₁)) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.substTy
      Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, Dext, hG, hDext, hθ1, hθ2, hδ⟩
  obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hwk := redSub_wk hDp hPp
  have hc1 := redSub_comp hGp hDp hθ1 hwk; have hc2 := redSub_comp hGp hDp hθ2 hwk
  have hq := redTm_q hDp hPp
  have hPq := presentedByTyFamily_substTy (presentedByCtx_ext hDp hPp) hDp hPp hwk
  have hq1 : RedTm _ (.substTy _ _ (.comp _ _ _)) G (substTyFam G _ _ P (.comp _ _ _)) _ :=
    substTyFam_comp hGp (presentedByCtx_ext hDp hPp) hθ1 hwk.wf (P := P) ▸ redTm_of_eq hGp
      (presentedByTyFamily_substTy hGp (presentedByCtx_ext hDp hPp) hPq hθ1)
      hGp.wfCtx (.wfTy_substTy hc1.wf hPp.wfTy) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ1.wf hwk.wf hPp.wfTy)
      (redTm_substTm hGp (presentedByCtx_ext hDp hPp) hPq hθ1 hq)
      (.wfTm_conv (.wfTm_substTm hθ1.wf (.wfTy_substTy hwk.wf hPp.wfTy) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ1.wf hwk.wf hPp.wfTy))
      (.eqTm_refl (.wfTm_substTm hθ1.wf (.wfTy_substTy hwk.wf hPp.wfTy) hq.wf))
  have hq2 : RedTm _ (.substTy _ _ (.comp _ _ _)) G (substTyFam G _ _ P (.comp _ _ _)) _ :=
    substTyFam_comp hGp (presentedByCtx_ext hDp hPp) hθ2 hwk.wf (P := P) ▸ redTm_of_eq hGp
      (presentedByTyFamily_substTy hGp (presentedByCtx_ext hDp hPp) hPq hθ2)
      hGp.wfCtx (.wfTy_substTy hc2.wf hPp.wfTy) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_comp hθ2.wf hwk.wf hPp.wfTy)
      (redTm_substTm hGp (presentedByCtx_ext hDp hPp) hPq hθ2 hq)
      (.wfTm_conv (.wfTm_substTm hθ2.wf (.wfTy_substTy hwk.wf hPp.wfTy) hq.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ2.wf hwk.wf hPp.wfTy))
      (.eqTm_refl (.wfTm_substTm hθ2.wf (.wfTy_substTy hwk.wf hPp.wfTy) hq.wf))
  have hwkδ := redSubEquiv_compEq hGp hDp hθ1.wf hθ2.wf hwk.wf hwk.wf hδ (redSubEquiv_refl hwk)
  exact ⟨G, _, hG, .substTy hG hD hP hc2, redTm_map hGp hDp hPp hc1 hc2 hwkδ hq1, hq2,
    redTmEquiv_qEq hGp hDp hPp hθ1 hθ2 hδ⟩

/-- Induction dispatch step for `Judge.wfTmEq_funext`. -/
theorem step_wfTmEq_funext {Γ A B f₁ f₂ α}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihf1 : CanProp (.wfTm Γ f₁ (.pi A B)))
    (ihf2 : CanProp (.wfTm Γ f₂ (.pi A B)))
    (ihα : CanProp (.wfTmEq (.ext Γ A) α (wkApp Γ A B f₁) (wkApp Γ A B f₂) B))
    : CanProp (.wfTmEq Γ (.funext A B f₁ f₂ α) f₁ f₂ (.pi A B)) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihf1 with ⟨G1, Ppi1, hG1, hPpi1, hf1⟩; rcases ihf2 with ⟨G2, Ppi2, hG2, hPpi2, hf2⟩
  rcases ihα with ⟨Gext1, Q1, hGext1, hQ1, _, _, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelCtx_unique hGext1 (.ext hG hP)
  obtain rfl := pRelTy_unique hPpi1 (.pi hG hP hQ); obtain rfl := pRelTy_unique hPpi2 (.pi hG hP hQ)
  obtain rfl := pRelTy_unique hQ hQ1
  exact ⟨G, _, hG, .pi hG hP hQ, hf1, hf2,
    redTmEquiv_funext (pRelCtx_presented hG) (pRelTy_presented hP) (pRelTy_presented hQ)
      hf1 hf2 hα⟩

/-- Induction dispatch step for `Judge.wfTmEq_appEq`. -/
theorem step_wfTmEq_appEq {Γ A B f₁ f₂ a₁ a₂ α β}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα : CanProp (.wfTmEq Γ α f₁ f₂ (.pi A B)))
    (ihβ : CanProp (.wfTmEq Γ β a₁ a₂ A))
    : CanProp (.wfTmEq Γ (.appEq A B f₁ f₂ a₁ a₂ α β) (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β)
      (.app A B f₁ a₁)) (.app A B f₂ a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα with ⟨G1, Ppi, hG1, hPpi, hf1, hf2, hα⟩
  rcases ihβ with ⟨G2, P1, hG2, hP1, ha1, ha2, hβ⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hPpi (.pi hG hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ
  have hsub1 := redSub_subSingle hGp hPp ha1; have hsub2 := redSub_subSingle hGp hPp ha2
  exact ⟨G, _, hG, .substTy hG (.ext hG hP) hQ hsub2,
    redTm_map hGp (presentedByCtx_ext hGp hPp) hQp hsub1 hsub2
      (redSubEquiv_subEqSingle hGp hPp ha1 ha2 hβ) (redTm_app hGp hPp hQp hf1 ha1),
    redTm_app hGp hPp hQp hf2 ha2, redTmEquiv_appEq hGp hPp hQp hf1.wf hf2.wf ha1 ha2 hα hβ⟩

/-- Induction dispatch step for `Judge.wfTmEq_pairEq`. -/
theorem step_wfTmEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα : CanProp (.wfTmEq Γ α a₁ a₂ A))
    (ihb1 : CanProp (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁))))
    (ihb2 : CanProp (.wfTm Γ b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂))))
    (ihβ : CanProp (.wfTmEq Γ β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext
      Γ A) B (subSingle Γ A a₂))))
    : CanProp (.wfTmEq Γ (.pairEq A B a₁ a₂ b₁ b₂ α β) (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.sigma
      A B)) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα with ⟨G1, P1, hG1, hP1, ha1, ha2, hα⟩
  rcases ihb1 with ⟨G2, Qb1, hG2, hQb1, hb1⟩; rcases ihb2 with ⟨G3, Qb2, hG3, hQb2, hb2⟩
  rcases ihβ with ⟨G4, Qb3, hG4, hQb3, _, _, hβ⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ
  obtain rfl := pRelTy_unique hQb1 (.substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp ha1))
  obtain rfl := pRelTy_unique hQb2 (.substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp ha2))
  obtain rfl := pRelTy_unique hQb3 (.substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp ha2))
  exact ⟨G, _, hG, .sigma hG hP hQ, redTm_pair hGp hPp hQp ha1 hb1,
    redTm_pair hGp hPp hQp ha2 hb2, redTmEquiv_pairEq hGp hPp hQp ha1 ha2 hα hb1 hb2 hβ⟩

/-- Induction dispatch step for `Judge.wfTmEq_fstEq`. -/
theorem step_wfTmEq_fstEq {Γ A B p₁ p₂ α}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα : CanProp (.wfTmEq Γ α p₁ p₂ (.sigma A B)))
    : CanProp (.wfTmEq Γ (.fstEq A B p₁ p₂ α) (.fst A B p₁) (.fst A B p₂) A) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα with ⟨G1, Psig, hG1, hPsig, hp1, hp2, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ
  exact ⟨G, P, hG, hP, redTm_fst hGp hPp hQp hp1, redTm_fst hGp hPp hQp hp2,
    redTmEquiv_fstEq hGp hPp hQp hp1.wf hp2.wf hα⟩

/-- Induction dispatch step for `Judge.wfTmEq_sndEq`. -/
theorem step_wfTmEq_sndEq {Γ A B p₁ p₂ α}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα : CanProp (.wfTmEq Γ α p₁ p₂ (.sigma A B)))
    : CanProp (.wfTmEq Γ (.sndEq A B p₁ p₂ α) (.map (.ext Γ A) B (subEqSingle Γ A (.fst A B p₁)
      (.fst A B p₂) (.fstEq A B p₁ p₂ α)) (.snd A B p₁)) (.snd A B p₂) (.substTy (.ext Γ A) B
      (subSingle Γ A (.fst A B p₂)))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα with ⟨G1, Psig, hG1, hPsig, hp1, hp2, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ
  have hf1 := redTm_fst hGp hPp hQp hp1; have hf2 := redTm_fst hGp hPp hQp hp2
  exact ⟨G, _, hG, .substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp hf2),
    redTm_map hGp (presentedByCtx_ext hGp hPp) hQp (redSub_subSingle hGp hPp hf1)
      (redSub_subSingle hGp hPp hf2)
      (redSubEquiv_subEqSingle hGp hPp hf1 hf2 (redTmEquiv_fstEq hGp hPp hQp hp1.wf hp2.wf hα))
      (redTm_snd hGp hPp hQp hp1),
    redTm_snd hGp hPp hQp hp2, redTmEquiv_sndEq hGp hPp hQp hp1 hp2 hα⟩

/-- Induction dispatch step for `Judge.wfTmEq_ua`. -/
theorem step_wfTmEq_ua {Γ a b f g fg gf}
    (iha : CanProp (.wfTm Γ a .univ))
    (ihb : CanProp (.wfTm Γ b .univ))
    (ihf : CanProp (.wfTm Γ f (arrTy Γ (.el a) (.el b))))
    (ihg : CanProp (.wfTm Γ g (arrTy Γ (.el b) (.el a))))
    (ihfg : CanProp (.wfTm Γ fg (uaRightInvTy Γ a b f g)))
    (ihgf : CanProp (.wfTm Γ gf (uaLeftInvTy Γ a b f g)))
    : CanProp (.wfTmEq Γ (.ua a b f g fg gf) a b .univ) := by
  rcases iha with ⟨G, Pua, hG, hPua, ha⟩; rcases ihb with ⟨G1, Pub, hG1, hPub, hb⟩
  rcases ihf with ⟨G2, Pf, hG2, hPf, hf⟩; rcases ihg with ⟨G3, Pg, hG3, hPg, hg⟩
  rcases ihfg with ⟨_, _, _, _, hfg⟩; rcases ihgf with ⟨_, _, _, _, hgf⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hPua (.univ hG)
  obtain rfl := pRelTy_unique hPub (.univ hG)
  have hGp := pRelCtx_presented hG
  obtain rfl := pRelTy_unique hPf (.pi hG (.el hG ha)
    (.substTy (.ext hG (.el hG ha)) hG (.el hG hb) (redSub_wk hGp (presentedByTyFamily_el hGp ha))))
  obtain rfl := pRelTy_unique hPg (.pi hG (.el hG hb)
    (.substTy (.ext hG (.el hG hb)) hG (.el hG ha) (redSub_wk hGp (presentedByTyFamily_el hGp hb))))
  exact ⟨G, univFam G, hG, .univ hG, ha, hb, redTmEquiv_ua hGp ha hb hf hg hfg.wf hgf.wf⟩

/-- Induction dispatch step for `Judge.wfTmEq_conv`. -/
theorem step_wfTmEq_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₁' M₂ M₂' α}
    (hΓ : Judge (.eqCtx Γ₁ Γ₂))
    (hA : Judge (.eqTy Γ₁ A₁ A₂))
    (hM1 : Judge (.eqTm Γ₁ M₁ M₁' A₁))
    (hM2 : Judge (.eqTm Γ₁ M₂ M₂' A₁))
    (ihα : CanProp (.wfTmEq Γ₁ α M₁ M₂ A₁))
    (ihΓ : CanProp (.eqCtx Γ₁ Γ₂))
    (ihA : CanProp (.eqTy Γ₁ A₁ A₂))
    (ih1 : CanProp (.eqTm Γ₁ M₁ M₁' A₁))
    (ih2 : CanProp (.eqTm Γ₁ M₂ M₂' A₁))
    : CanProp (.wfTmEq Γ₂ α M₁' M₂' A₂) := by
  rcases ihα with ⟨G, P, hG1, hP1, _, _, hα⟩; rcases ihΓ with ⟨G', hG1', hG2⟩
  rcases ihA with ⟨G'', P', hG1'', hP1', hP2⟩
  rcases ih1 with ⟨G1, P1, hG1a, hP1a, _, hM1'⟩; rcases ih2 with ⟨G2, P2, hG1b, hP1b, _, hM2'⟩
  obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hG1 hG1''
  obtain rfl := pRelCtx_unique hG1 hG1a; obtain rfl := pRelCtx_unique hG1 hG1b
  obtain rfl := pRelTy_unique hP1 hP1'; obtain rfl := pRelTy_unique hP1 hP1a
  obtain rfl := pRelTy_unique hP1 hP1b
  have hP2' := pRelTy_of_eqCtx hP2 hG2 hΓ
  have hGp1 := pRelCtx_presented hG1; have hPp1 := pRelTy_presented hP1
  have hGp2 := pRelCtx_presented hG2; have hPp2 := pRelTy_presented hP2'
  have h1c := redTm_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA hM1'
    (.wfTm_conv hM1'.wf hΓ hA) (.eqTm_refl hM1'.wf)
  have h2c := redTm_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA hM2'
    (.wfTm_conv hM2'.wf hΓ hA) (.eqTm_refl hM2'.wf)
  exact ⟨G, P, hG2, hP2', h1c, h2c,
    redTmEquiv_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA h1c.wf h2c.wf hM1 hM2 hα
      (.wfTmEq_conv hα.wf hΓ hA hM1 hM2) (.eqTmEq_refl hα.wf)⟩

/-- Induction dispatch step for `Judge.eqTmEq_conv`. -/
theorem step_eqTmEq_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₁' M₂ M₂' α₁ α₂}
    (hΓ : Judge (.eqCtx Γ₁ Γ₂))
    (hA : Judge (.eqTy Γ₁ A₁ A₂))
    (hM1 : Judge (.eqTm Γ₁ M₁ M₁' A₁))
    (hM2 : Judge (.eqTm Γ₁ M₂ M₂' A₁))
    (ihα : CanProp (.eqTmEq Γ₁ α₁ α₂ M₁ M₂ A₁))
    (ihΓ : CanProp (.eqCtx Γ₁ Γ₂))
    (ihA : CanProp (.eqTy Γ₁ A₁ A₂))
    (ih1 : CanProp (.eqTm Γ₁ M₁ M₁' A₁))
    (ih2 : CanProp (.eqTm Γ₁ M₂ M₂' A₁))
    : CanProp (.eqTmEq Γ₂ α₁ α₂ M₁' M₂' A₂) := by
  rcases ihα with ⟨G, P, hG1, hP1, _, _, ha1, ha2⟩; rcases ihΓ with ⟨G', hG1', hG2⟩
  rcases ihA with ⟨G'', P', hG1'', hP1', hP2⟩
  rcases ih1 with ⟨G1, P1, hG1a, hP1a, _, hM1'⟩; rcases ih2 with ⟨G2, P2, hG1b, hP1b, _, hM2'⟩
  obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hG1 hG1''
  obtain rfl := pRelCtx_unique hG1 hG1a; obtain rfl := pRelCtx_unique hG1 hG1b
  obtain rfl := pRelTy_unique hP1 hP1'; obtain rfl := pRelTy_unique hP1 hP1a
  obtain rfl := pRelTy_unique hP1 hP1b
  have hP2' := pRelTy_of_eqCtx hP2 hG2 hΓ
  have hGp1 := pRelCtx_presented hG1; have hPp1 := pRelTy_presented hP1
  have hGp2 := pRelCtx_presented hG2; have hPp2 := pRelTy_presented hP2'
  have h1c := redTm_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA hM1'
    (.wfTm_conv hM1'.wf hΓ hA) (.eqTm_refl hM1'.wf)
  have h2c := redTm_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA hM2'
    (.wfTm_conv hM2'.wf hΓ hA) (.eqTm_refl hM2'.wf)
  exact ⟨G, P, hG2, hP2', h1c, h2c,
    redTmEquiv_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA h1c.wf h2c.wf hM1 hM2 ha1
      (.wfTmEq_conv ha1.wf hΓ hA hM1 hM2) (.eqTmEq_refl ha1.wf),
    redTmEquiv_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA h1c.wf h2c.wf hM1 hM2 ha2
      (.wfTmEq_conv ha2.wf hΓ hA hM1 hM2) (.eqTmEq_refl ha2.wf)⟩

/-- Induction dispatch step for `Judge.eqTmEq_refl_cong`. -/
theorem step_eqTmEq_refl_cong {Γ A M₁ M₂}
    (hM : Judge (.eqTm Γ M₁ M₂ A))
    (ih : CanProp (.eqTm Γ M₁ M₂ A))
    : CanProp (.eqTmEq Γ (.refl M₁) (.refl M₂) M₁ M₂ A) := by
  rcases ih with ⟨G, P, hG, hP, h1, h2⟩
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hlhs := redTmEquiv_of_eq hGp hPp hGp.wfCtx hPp.wfTy (.eqCtx_refl hGp.wfCtx)
    (.eqTy_refl hPp.wfTy) h1.wf h2.wf (.eqTm_refl h1.wf) hM (redTmEquiv_refl hGp hPp h1)
    (.wfTmEq_conv (.wfTmEq_refl h1.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy)
      (.eqTm_refl h1.wf) hM) (.eqTmEq_refl (.wfTmEq_refl h1.wf))
  exact canEqTmEq_of_left hG hP h1 h2 hlhs
    (.wfTmEq_conv (.wfTmEq_refl h2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy)
      (.eqTm_symm hM) (.eqTm_refl h2.wf)) (.eqTmEq_refl_cong hM)

/-- Induction dispatch step for `Judge.eqTmEq_trans_cong`. -/
theorem step_eqTmEq_trans_cong {Γ A M₁ M₂ M₂' M₃ α₁ α₁' α₂ α₂'}
    (hM : Judge (.eqTm Γ M₂ M₂' A))
    (hα1 : Judge (.eqTmEq Γ α₁ α₁' M₁ M₂ A))
    (hα2 : Judge (.eqTmEq Γ α₂ α₂' M₂ M₃ A))
    (ihM : CanProp (.eqTm Γ M₂ M₂' A))
    (ih1 : CanProp (.eqTmEq Γ α₁ α₁' M₁ M₂ A))
    (ih2 : CanProp (.eqTmEq Γ α₂ α₂' M₂ M₃ A))
    : CanProp (.eqTmEq Γ (.trans M₂ α₁ α₂) (.trans M₂' α₁' α₂') M₁ M₃ A) := by
  rcases ihM with ⟨G, P, hG, hP, _, _⟩
  rcases ih1 with ⟨G1, P1, hG1, hP1, h1, _, ha1, ha1'⟩
  rcases ih2 with ⟨G2, P2, hG2, hP2, _, h3, ha2, ha2'⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hP hP2
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  exact canEqTmEq_of_left hG hP h1 h3 (redTmEquiv_trans hGp hPp h1.wf h3.wf ha1 ha2)
    (.wfTmEq_trans (.wfTmEq_conv ha1'.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy)
        (.eqTm_refl h1.wf) hM)
      (.wfTmEq_conv ha2'.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy) hM (.eqTm_refl h3.wf)))
    (.eqTmEq_trans_cong hM hα1 hα2)

/-- Induction dispatch step for `Judge.eqTmEq_substTmEq_cong`. -/
theorem step_eqTmEq_substTmEq_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₁' M₂ M₂' α₁ α₂ θ₁ θ₂}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hA : Judge (.eqTy Δ₁ A₁ A₂))
    (hM1 : Judge (.eqTm Δ₁ M₁ M₁' A₁))
    (hM2 : Judge (.eqTm Δ₁ M₂ M₂' A₁))
    (hθ : Judge (.eqSub Γ θ₁ θ₂ Δ₁))
    (hα : Judge (.eqTmEq Δ₁ α₁ α₂ M₁ M₂ A₁))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ihA : CanProp (.eqTy Δ₁ A₁ A₂))
    (ihM1 : CanProp (.eqTm Δ₁ M₁ M₁' A₁))
    (ihM2 : CanProp (.eqTm Δ₁ M₂ M₂' A₁))
    (ihθ : CanProp (.eqSub Γ θ₁ θ₂ Δ₁))
    (ihα : CanProp (.eqTmEq Δ₁ α₁ α₂ M₁ M₂ A₁))
    : CanProp (.eqTmEq Γ (.substTmEq Δ₁ A₁ M₁ M₂ α₁ θ₁) (.substTmEq Δ₂ A₂ M₁' M₂' α₂ θ₂) (.substTm
      Δ₁ A₁ M₁ θ₁) (.substTm Δ₁ A₁ M₂ θ₁) (.substTy Δ₁ A₁ θ₁)) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D1, P, hD1', hP1, hP2⟩
  rcases ihM1 with ⟨D2, P1, hD1'', hP1', hM1r, _⟩
  rcases ihM2 with ⟨D3, P2, hD1''', hP2', hM2r, _⟩
  rcases ihθ with ⟨G, D4, hG, hD1'''', hθ1, hθ2⟩
  rcases ihα with ⟨D5, P3, hD1''''', hP3', _, _, ha1, ha2⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  obtain rfl := pRelCtx_unique hD1 hD1'''; obtain rfl := pRelCtx_unique hD1 hD1''''
  obtain rfl := pRelCtx_unique hD1 hD1'''''; obtain rfl := pRelTy_unique hP1 hP1'
  obtain rfl := pRelTy_unique hP1 hP2'; obtain rfl := pRelTy_unique hP1 hP3'
  exact canCase_eqTmEq_substTmEq_cong hG hD1 hP1 (pRelTy_presented hP2).wfTy hΔ hA
    hM1r hM1 hM2r hM2 hθ1 hθ2.wf hθ ha1 ha2.wf hα

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_cong`. -/
theorem step_eqTmEq_mapEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂ M₁ M₁' M₂ M₂' α₁ α₂}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hA : Judge (.eqTy Δ₁ A₁ A₂))
    (hδ : Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (hM1 : Judge (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)))
    (hM2 : Judge (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₁)))
    (hα : Judge (.eqTmEq Γ α₁ α₂ M₁ M₂ (.substTy Δ₁ A₁ θ₁)))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ihA : CanProp (.eqTy Δ₁ A₁ A₂))
    (ihδ : CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (ihM1 : CanProp (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)))
    (ihM2 : CanProp (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₁)))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ M₁ M₂ (.substTy Δ₁ A₁ θ₁)))
    : CanProp (.eqTmEq Γ (.mapEq Δ₁ A₁ δ₁ M₁ M₂ α₁) (.mapEq Δ₂ A₂ δ₂ M₁' M₂' α₂) (.map Δ₁ A₁ δ₁ M₁)
      (.map Δ₁ A₁ δ₁ M₂) (.substTy Δ₁ A₁ θ₂)) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D1, P, hD1', hP1, hP2⟩
  rcases ihδ with ⟨G, D2, hG, hD1'', hθ1, hθ2, hd1, hd2⟩
  rcases ihM1 with ⟨G1, P1, hG1, hP1', hM1r, _⟩; rcases ihM2 with ⟨G2, P2, hG2, hP2', hM2r, _⟩
  rcases ihα with ⟨G3, P3, hG3, hP3', _, _, ha1, ha2⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3
  obtain rfl := pRelTy_unique hP1' (.substTy hG hD1 hP1 hθ1)
  obtain rfl := pRelTy_unique hP2' (.substTy hG hD1 hP1 hθ1)
  obtain rfl := pRelTy_unique hP3' (.substTy hG hD1 hP1 hθ1)
  exact canCase_eqTmEq_mapEq_cong hG hD1 hP1 (pRelTy_presented hP2).wfTy hΔ hA hθ1 hθ2
    hd1 hd2.wf hδ hM1r hM1 hM2r hM2 ha1 ha2.wf hα

/-- Induction dispatch step for `Judge.eqTmEq_funext_cong`. -/
theorem step_eqTmEq_funext_cong {Γ A₁ A₂ B₁ B₂ f₁ f₁' f₂ f₂' α₁ α₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hf1 : Judge (.eqTm Γ f₁ f₁' (.pi A₁ B₁)))
    (hf2 : Judge (.eqTm Γ f₂ f₂' (.pi A₁ B₁)))
    (hα : Judge (.eqTmEq (.ext Γ A₁) α₁ α₂ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂) B₁))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihf1 : CanProp (.eqTm Γ f₁ f₁' (.pi A₁ B₁)))
    (ihf2 : CanProp (.eqTm Γ f₂ f₂' (.pi A₁ B₁)))
    (ihα : CanProp (.eqTmEq (.ext Γ A₁) α₁ α₂ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂) B₁))
    : CanProp (.eqTmEq Γ (.funext A₁ B₁ f₁ f₂ α₁) (.funext A₂ B₂ f₁' f₂' α₂) f₁ f₂ (.pi A₁ B₁)) :=
      by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihf1 with ⟨G1, Ppi1, hG1, hPpi1, hf1r, hf1'r⟩
  rcases ihf2 with ⟨G2, Ppi2, hG2, hPpi2, hf2r, hf2'r⟩
  rcases ihα with ⟨Gext1, Q1, hGext1, hQ1', _, _, ha1, ha2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1); obtain rfl := pRelCtx_unique hGext1 (.ext hG
      hP1)
  obtain rfl := pRelTy_unique hPpi1 (.pi hG hP1 hQ1); obtain rfl := pRelTy_unique hPpi2 (.pi hG hP1
      hQ1)
  obtain rfl := pRelTy_unique hQ1 hQ1'
  exact canCase_eqTmEq_funext_cong hG hP1 (pRelTy_presented hP2).wfTy hQ1
    (pRelTy_presented hQ2).wfTy hA hB hf1r hf1'r.wf hf1 hf2r hf2'r.wf hf2 ha1 ha2.wf hα

/-- Induction dispatch step for `Judge.eqTmEq_appEq_cong`. -/
theorem step_eqTmEq_appEq_cong {Γ A₁ A₂ B₁ B₂ f₁ f₁' f₂ f₂' a₁ a₁' a₂ a₂' α₁ α₂ β₁ β₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hf1 : Judge (.eqTm Γ f₁ f₁' (.pi A₁ B₁)))
    (hf2 : Judge (.eqTm Γ f₂ f₂' (.pi A₁ B₁)))
    (ha1 : Judge (.eqTm Γ a₁ a₁' A₁))
    (ha2 : Judge (.eqTm Γ a₂ a₂' A₁))
    (hα : Judge (.eqTmEq Γ α₁ α₂ f₁ f₂ (.pi A₁ B₁)))
    (hβ : Judge (.eqTmEq Γ β₁ β₂ a₁ a₂ A₁))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihf1 : CanProp (.eqTm Γ f₁ f₁' (.pi A₁ B₁)))
    (ihf2 : CanProp (.eqTm Γ f₂ f₂' (.pi A₁ B₁)))
    (iha1 : CanProp (.eqTm Γ a₁ a₁' A₁))
    (iha2 : CanProp (.eqTm Γ a₂ a₂' A₁))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ f₁ f₂ (.pi A₁ B₁)))
    (ihβ : CanProp (.eqTmEq Γ β₁ β₂ a₁ a₂ A₁))
    : CanProp (.eqTmEq Γ (.appEq A₁ B₁ f₁ f₂ a₁ a₂ α₁ β₁) (.appEq A₂ B₂ f₁' f₂' a₁' a₂' α₂ β₂)
      (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ β₁) (.app A₁ B₁ f₁ a₁)) (.app A₁ B₁ f₂ a₂)
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihf1 with ⟨G1, Ppi1, hG1, hPpi1, hf1r, _⟩; rcases ihf2 with ⟨G2, Ppi2, hG2, hPpi2, hf2r, _⟩
  rcases iha1 with ⟨G3, P1, hG3, hP1', ha1r, _⟩; rcases iha2 with ⟨G4, P2, hG4, hP2', ha2r, _⟩
  rcases ihα with ⟨G5, Ppi3, hG5, hPpi3, _, _, hα1, hα2⟩
  rcases ihβ with ⟨G6, P3, hG6, hP3', _, _, hβ1, hβ2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelCtx_unique hG hG5; obtain rfl := pRelCtx_unique hG hG6
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1); obtain rfl := pRelTy_unique hP1 hP1'
  obtain rfl := pRelTy_unique hP1 hP2'; obtain rfl := pRelTy_unique hP1 hP3'
  obtain rfl := pRelTy_unique hPpi1 (.pi hG hP1 hQ1); obtain rfl := pRelTy_unique hPpi2 (.pi hG hP1
      hQ1)
  obtain rfl := pRelTy_unique hPpi3 (.pi hG hP1 hQ1)
  exact canCase_eqTmEq_appEq_cong hG hP1 (pRelTy_presented hP2).wfTy hQ1
    (pRelTy_presented hQ2).wfTy hA hB hf1r hf1 hf2r hf2 ha1r ha1 ha2r ha2 hα1 hα2.wf hα
    hβ1 hβ2.wf hβ

/-- Induction dispatch step for `Judge.eqTmEq_pairEq_cong`. -/
theorem step_eqTmEq_pairEq_cong {Γ A₁ A₂ B₁ B₂ a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' α₁ α₂ β₁ β₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (ha1 : Judge (.eqTm Γ a₁ a₁' A₁))
    (ha2 : Judge (.eqTm Γ a₂ a₂' A₁))
    (hα : Judge (.eqTmEq Γ α₁ α₂ a₁ a₂ A₁))
    (hb1 : Judge (.eqTm Γ b₁ b₁' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))))
    (hb2 : Judge (.eqTm Γ b₂ b₂' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))))
    (hβ : Judge (.eqTmEq Γ β₁ β₂ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂ (.substTy
      (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (iha1 : CanProp (.eqTm Γ a₁ a₁' A₁))
    (iha2 : CanProp (.eqTm Γ a₂ a₂' A₁))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ a₁ a₂ A₁))
    (ihb1 : CanProp (.eqTm Γ b₁ b₁' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))))
    (ihb2 : CanProp (.eqTm Γ b₂ b₂' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))))
    (ihβ : CanProp (.eqTmEq Γ β₁ β₂ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂
      (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))))
    : CanProp (.eqTmEq Γ (.pairEq A₁ B₁ a₁ a₂ b₁ b₂ α₁ β₁) (.pairEq A₂ B₂ a₁' a₂' b₁' b₂' α₂ β₂)
      (.pair A₁ B₁ a₁ b₁) (.pair A₁ B₁ a₂ b₂) (.sigma A₁ B₁)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases iha1 with ⟨G1, P1, hG1, hP1', ha1r, _⟩; rcases iha2 with ⟨G2, P2, hG2, hP2', ha2r, _⟩
  rcases ihα with ⟨G3, P3, hG3, hP3', _, _, hα1, hα2⟩
  rcases ihb1 with ⟨G4, Qb1, hG4, hQb1, hb1r, hb1'r⟩
  rcases ihb2 with ⟨G5, Qb2, hG5, hQb2, hb2r, hb2'r⟩
  rcases ihβ with ⟨G6, Qb3, hG6, hQb3, _, _, hβ1, hβ2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelCtx_unique hG hG5; obtain rfl := pRelCtx_unique hG hG6
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1); obtain rfl := pRelTy_unique hP1 hP1'
  obtain rfl := pRelTy_unique hP1 hP2'; obtain rfl := pRelTy_unique hP1 hP3'
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  obtain rfl := pRelTy_unique hQb1 (.substTy hG (.ext hG hP1) hQ1 (redSub_subSingle hGp hPp1 ha1r))
  obtain rfl := pRelTy_unique hQb2 (.substTy hG (.ext hG hP1) hQ1 (redSub_subSingle hGp hPp1 ha2r))
  obtain rfl := pRelTy_unique hQb3 (.substTy hG (.ext hG hP1) hQ1 (redSub_subSingle hGp hPp1 ha2r))
  exact canCase_eqTmEq_pairEq_cong hG hP1 (pRelTy_presented hP2).wfTy hQ1
    (pRelTy_presented hQ2).wfTy hA hB ha1r ha1 ha2r ha2 hα1 hα2.wf hα
    hb1r hb1'r.wf hb1 hb2r hb2'r.wf hb2 hβ1 hβ2.wf hβ

/-- Induction dispatch step for `Judge.eqTmEq_fstEq_cong`. -/
theorem step_eqTmEq_fstEq_cong {Γ A₁ A₂ B₁ B₂ p₁ p₁' p₂ p₂' α₁ α₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hp1 : Judge (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)))
    (hp2 : Judge (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)))
    (hα : Judge (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihp1 : CanProp (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)))
    (ihp2 : CanProp (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)))
    : CanProp (.eqTmEq Γ (.fstEq A₁ B₁ p₁ p₂ α₁) (.fstEq A₂ B₂ p₁' p₂' α₂) (.fst A₁ B₁ p₁) (.fst A₁
      B₁ p₂) A₁) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihp1 with ⟨G1, Psig1, hG1, hPsig1, hp1r, _⟩
  rcases ihp2 with ⟨G2, Psig2, hG2, hPsig2, hp2r, _⟩
  rcases ihα with ⟨G3, Psig3, hG3, hPsig3, _, _, hα1, hα2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hGext (.ext hG hP1)
  obtain rfl := pRelTy_unique hPsig1 (.sigma hG hP1 hQ1)
  obtain rfl := pRelTy_unique hPsig2 (.sigma hG hP1 hQ1)
  obtain rfl := pRelTy_unique hPsig3 (.sigma hG hP1 hQ1)
  exact canCase_eqTmEq_fstEq_cong hG hP1 (pRelTy_presented hP2).wfTy hQ1
    (pRelTy_presented hQ2).wfTy hA hB hp1r hp1 hp2r hp2 hα1 hα2.wf hα

/-- Induction dispatch step for `Judge.eqTmEq_sndEq_cong`. -/
theorem step_eqTmEq_sndEq_cong {Γ A₁ A₂ B₁ B₂ p₁ p₁' p₂ p₂' α₁ α₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hp1 : Judge (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)))
    (hp2 : Judge (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)))
    (hα : Judge (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihp1 : CanProp (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)))
    (ihp2 : CanProp (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)))
    : CanProp (.eqTmEq Γ (.sndEq A₁ B₁ p₁ p₂ α₁) (.sndEq A₂ B₂ p₁' p₂' α₂) (.map (.ext Γ A₁) B₁
      (subEqSingle Γ A₁ (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) (.fstEq A₁ B₁ p₁ p₂ α₁)) (.snd A₁ B₁ p₁))
      (.snd A₁ B₁ p₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ (.fst A₁ B₁ p₂)))) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihp1 with ⟨G1, Psig1, hG1, hPsig1, hp1r, _⟩
  rcases ihp2 with ⟨G2, Psig2, hG2, hPsig2, hp2r, _⟩
  rcases ihα with ⟨G3, Psig3, hG3, hPsig3, _, _, hα1, hα2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hGext (.ext hG hP1)
  obtain rfl := pRelTy_unique hPsig1 (.sigma hG hP1 hQ1)
  obtain rfl := pRelTy_unique hPsig2 (.sigma hG hP1 hQ1)
  obtain rfl := pRelTy_unique hPsig3 (.sigma hG hP1 hQ1)
  exact canCase_eqTmEq_sndEq_cong hG hP1 (pRelTy_presented hP2).wfTy hQ1
    (pRelTy_presented hQ2).wfTy hA hB hp1r hp1 hp2r hp2 hα1 hα2.wf hα

/-- Induction dispatch step for `Judge.eqTmEq_homElim_cong`. -/
theorem step_eqTmEq_homElim_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂ p₁ p₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hM : Judge (.eqTm Γ M₁ M₂ A₁))
    (hN : Judge (.eqTm Γ N₁ N₂ A₁))
    (hp : Judge (.eqTm Γ p₁ p₂ (.idTy A₁ M₁ N₁)))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihM : CanProp (.eqTm Γ M₁ M₂ A₁))
    (ihN : CanProp (.eqTm Γ N₁ N₂ A₁))
    (ihp : CanProp (.eqTm Γ p₁ p₂ (.idTy A₁ M₁ N₁)))
    : CanProp (.eqTmEq Γ (.homElim A₁ M₁ N₁ p₁) (.homElim A₂ M₂ N₂ p₂) M₁ N₁ A₁) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩
  rcases ihM with ⟨G1, P1, hG1, hP1', hM1, hM2⟩; rcases ihN with ⟨G2, P2, hG2, hP2', hN1, hN2⟩
  rcases ihp with ⟨G3, Pid, hG3, hPid, hp1, hp2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hP1 hP1'
  obtain rfl := pRelTy_unique hP1 hP2'; obtain rfl := pRelTy_unique hPid (.idTy hG hP1 hM1 hN1)
  exact canCase_eqTmEq_homElim_cong hG hP1 (pRelTy_presented hP2).wfTy hA
    hM1 hM2.wf hM hN1 hN2.wf hN hp1 hp2.wf hp

/-- Induction dispatch step for `Judge.eqTmEq_trans_assoc`. -/
theorem step_eqTmEq_trans_assoc {Γ A M₁ M₂ M₃ M₄ α₁ α₂ α₃}
    (ih1 : CanProp (.wfTmEq Γ α₁ M₁ M₂ A))
    (ih2 : CanProp (.wfTmEq Γ α₂ M₂ M₃ A))
    (ih3 : CanProp (.wfTmEq Γ α₃ M₃ M₄ A))
    : CanProp (.eqTmEq Γ (.trans M₃ (.trans M₂ α₁ α₂) α₃) (.trans M₂ α₁ (.trans M₃ α₂ α₃)) M₁ M₄ A)
      := by
  rcases ih1 with ⟨G, P, hG, hP, h1, _, ha1⟩; rcases ih2 with ⟨G1, P1, hG1, hP1, _, h3, ha2⟩
  rcases ih3 with ⟨G2, P2, hG2, hP2, _, h4, ha3⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hP hP2
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  exact canEqTmEq_of_left hG hP h1 h4
    (redTmEquiv_trans hGp hPp h1.wf h4.wf (redTmEquiv_trans hGp hPp h1.wf h3.wf ha1 ha2) ha3)
    (.wfTmEq_trans ha1.wf (.wfTmEq_trans ha2.wf ha3.wf))
    (.eqTmEq_trans_assoc ha1.wf ha2.wf ha3.wf)

/-- Induction dispatch step for `Judge.eqTmEq_substTmEq_id`. -/
theorem step_eqTmEq_substTmEq_id {Γ A M₁ M₂ α}
    (ihA : CanProp (.wfTy Γ A))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ A))
    : CanProp (.eqTmEq Γ (.substTmEq Γ A M₁ M₂ α (.id Γ)) α M₁ M₂ A) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihα with ⟨G1, P1, hG1, hP1, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hA := (pRelTy_presented hP).wfTy
  exact canEqTmEq_of_right hG hP h1 h2
    (.wfTmEq_conv (.wfTmEq_substTmEq (.wfSub_id hGp.wfCtx) hA hα.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_id hA)
      (.eqTm_conv (.eqTm_substTm_id hA h1.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id
      hA)))
      (.eqTm_conv (.eqTm_substTm_id hA h2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_id
      hA))))
    hα (.eqTmEq_substTmEq_id hA hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_substTmEq_refl`. -/
theorem step_eqTmEq_substTmEq_refl {Γ Δ A M θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Δ M A))
    : CanProp (.eqTmEq Γ (.substTmEq Δ A M M (.refl M) θ) (.refl (.substTm Δ A M θ)) (.substTm Δ A
      M θ) (.substTm Δ A M θ) (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihM with ⟨D2, P1, hD2, hP1, hM⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hMs := redTm_substTm hGp hDp hPp hθ hM
  exact canEqTmEq_of_right hG (.substTy hG hD hP hθ) hMs hMs
    (.wfTmEq_substTmEq hθ.wf hPp.wfTy (.wfTmEq_refl hM.wf))
    (redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp hDp hPp hθ) hMs)
    (.eqTmEq_substTmEq_refl hθ.wf hPp.wfTy hM.wf)

/-- Induction dispatch step for `Judge.eqTmEq_substTmEq_trans`. -/
theorem step_eqTmEq_substTmEq_trans {Γ Δ A M₁ M₂ M₃ α₁ α₂ θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ih1 : CanProp (.wfTmEq Δ α₁ M₁ M₂ A))
    (ih2 : CanProp (.wfTmEq Δ α₂ M₂ M₃ A))
    : CanProp (.eqTmEq Γ (.substTmEq Δ A M₁ M₃ (.trans M₂ α₁ α₂) θ) (.trans (.substTm Δ A M₂ θ)
      (.substTmEq Δ A M₁ M₂ α₁ θ) (.substTmEq Δ A M₂ M₃ α₂ θ)) (.substTm Δ A M₁ θ) (.substTm Δ A M₃
      θ) (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ih1 with ⟨D2, P1, hD2, hP1, hM1, _, ha1⟩
  rcases ih2 with ⟨D3, P2, hD3, hP2, _, hM3, ha2⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hP hP2
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ)
    (redTm_substTm hGp hDp hPp hθ hM1) (redTm_substTm hGp hDp hPp hθ hM3)
    (redTmEquiv_substTmEq hGp hDp hPp hθ hM1.wf hM3.wf
      (redTmEquiv_trans hDp hPp hM1.wf hM3.wf ha1 ha2))
    (.wfTmEq_trans (.wfTmEq_substTmEq hθ.wf hPp.wfTy ha1.wf)
      (.wfTmEq_substTmEq hθ.wf hPp.wfTy ha2.wf))
    (.eqTmEq_substTmEq_trans hθ.wf hPp.wfTy ha1.wf ha2.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_refl_sub`. -/
theorem step_eqTmEq_mapEq_refl_sub {Γ Δ A θ M₁ M₂ α}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ)))
    : CanProp (.eqTmEq Γ (.mapEq Δ A (.refl θ) M₁ M₂ α) α M₁ M₂ (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihα with ⟨G1, Pm, hG1, hPm, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
  have hGp := pRelCtx_presented hG; have hA := (pRelTy_presented hP).wfTy
  exact canEqTmEq_of_right hG (.substTy hG hD hP hθ) h1 h2
    (.wfTmEq_conv (.wfTmEq_mapEq hA (.wfSubEq_refl hθ.wf) hα.wf) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_substTy hθ.wf hA))
      (.eqTm_map_refl hθ.wf hA h1.wf) (.eqTm_map_refl hθ.wf hA h2.wf))
    hα (.eqTmEq_mapEq_refl_sub hθ.wf hA hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_refl_tm`. -/
theorem step_eqTmEq_mapEq_refl_tm {Γ Δ A θ₁ θ₂ δ M}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM : CanProp (.wfTm Γ M (.substTy Δ A θ₁)))
    : CanProp (.eqTmEq Γ (.mapEq Δ A δ M M (.refl M)) (.refl (.map Δ A δ M)) (.map Δ A δ M) (.map Δ
      A δ M) (.substTy Δ A θ₂)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ihM with ⟨G1, Pm, hG1, hPm, hM⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hm := redTm_map hGp hDp hPp hθ1 hθ2 hδ hM
  exact canEqTmEq_of_right hG (.substTy hG hD hP hθ2) hm hm
    (.wfTmEq_mapEq hPp.wfTy hδ.wf (.wfTmEq_refl hM.wf))
    (redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp hDp hPp hθ2) hm)
    (.eqTmEq_mapEq_refl_tm hPp.wfTy hδ.wf hM.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_trans_tm`. -/
theorem step_eqTmEq_mapEq_trans_tm {Γ Δ A θ₁ θ₂ δ M₁ M₂ M₃ α₁ α₂}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ih1 : CanProp (.wfTmEq Γ α₁ M₁ M₂ (.substTy Δ A θ₁)))
    (ih2 : CanProp (.wfTmEq Γ α₂ M₂ M₃ (.substTy Δ A θ₁)))
    : CanProp (.eqTmEq Γ (.mapEq Δ A δ M₁ M₃ (.trans M₂ α₁ α₂)) (.trans (.map Δ A δ M₂) (.mapEq Δ A
      δ M₁ M₂ α₁) (.mapEq Δ A δ M₂ M₃ α₂)) (.map Δ A δ M₁) (.map Δ A δ M₃) (.substTy Δ A θ₂)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ih1 with ⟨G1, P1, hG1, hP1, h1, _, ha1⟩; rcases ih2 with ⟨G2, P2, hG2, hP2, _, h3, ha2⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelTy_unique hP1 (.substTy hG hD hP hθ1)
  obtain rfl := pRelTy_unique hP2 (.substTy hG hD hP hθ1)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ2)
    (redTm_map hGp hDp hPp hθ1 hθ2 hδ h1) (redTm_map hGp hDp hPp hθ1 hθ2 hδ h3)
    (redTmEquiv_mapEq hGp hDp hPp hθ1 hθ2 hδ h1.wf h3.wf
      (redTmEquiv_trans hGp (presentedByTyFamily_substTy hGp hDp hPp hθ1) h1.wf h3.wf ha1 ha2))
    (.wfTmEq_trans (.wfTmEq_mapEq hPp.wfTy hδ.wf ha1.wf) (.wfTmEq_mapEq hPp.wfTy hδ.wf ha2.wf))
    (.eqTmEq_mapEq_trans_tm hPp.wfTy hδ.wf ha1.wf ha2.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_bool`. -/
theorem step_eqTmEq_mapEq_bool {Γ Δ θ₁ θ₂ δ M₁ M₂ α}
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ .bool))
    : CanProp (.eqTmEq Γ (.mapEq Δ .bool δ M₁ M₂ α) α M₁ M₂ .bool) := by
  rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihα with ⟨G1, Pb, hG1, hPb, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPb (.bool hG)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  exact canEqTmEq_of_right hG (.bool hG) h1 h2
    (.wfTmEq_conv (.wfTmEq_mapEq (.wfTy_bool hDp.wfCtx) hδ.wf
        (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ1.wf))
          (.eqTm_refl h1.wf) (.eqTm_refl h2.wf)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ2.wf)
      (.eqTm_conv (.eqTm_map_bool hδ.wf h1.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_bool_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_map_bool hδ.wf h2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_bool_subst hθ2.wf))))
    hα (.eqTmEq_mapEq_bool hδ.wf hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_unit`. -/
theorem step_eqTmEq_mapEq_unit {Γ Δ θ₁ θ₂ δ M₁ M₂ α}
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ .unit))
    : CanProp (.eqTmEq Γ (.mapEq Δ .unit δ M₁ M₂ α) α M₁ M₂ .unit) := by
  rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihα with ⟨G1, Pu, hG1, hPu, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPu (.unit hG)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  exact canEqTmEq_of_right hG (.unit hG) h1 h2
    (.wfTmEq_conv (.wfTmEq_mapEq (.wfTy_unit hDp.wfCtx) hδ.wf
        (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_unit_subst hθ1.wf))
          (.eqTm_refl h1.wf) (.eqTm_refl h2.wf)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_unit_subst hθ2.wf)
      (.eqTm_conv (.eqTm_map_unit hδ.wf h1.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_unit_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_map_unit hδ.wf h2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_unit_subst hθ2.wf))))
    hα (.eqTmEq_mapEq_unit hδ.wf hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_univ`. -/
theorem step_eqTmEq_mapEq_univ {Γ Δ θ₁ θ₂ δ M₁ M₂ α}
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ .univ))
    : CanProp (.eqTmEq Γ (.mapEq Δ .univ δ M₁ M₂ α) α M₁ M₂ .univ) := by
  rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihα with ⟨G1, Pu, hG1, hPu, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPu (.univ hG)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  exact canEqTmEq_of_right hG (.univ hG) h1 h2
    (.wfTmEq_conv (.wfTmEq_mapEq (.wfTy_univ hDp.wfCtx) hδ.wf
        (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_univ_subst hθ1.wf))
          (.eqTm_refl h1.wf) (.eqTm_refl h2.wf)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ2.wf)
      (.eqTm_conv (.eqTm_map_univ hδ.wf h1.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_univ_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_map_univ hδ.wf h2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_univ_subst hθ2.wf))))
    hα (.eqTmEq_mapEq_univ hδ.wf hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_mapEq_el`. -/
theorem step_eqTmEq_mapEq_el {Γ Δ c θ₁ θ₂ δ M₁ M₂ α}
    (ihc : CanProp (.wfTm Δ c .univ))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : CanProp (.wfTmEq Γ α M₁ M₂ (.el (.substTm Δ .univ c θ₁))))
    : CanProp (.eqTmEq Γ (.mapEq Δ (.el c) δ M₁ M₂ α) (coeUEq Γ (.substTm Δ .univ c θ₁) (.substTm Δ
      .univ c θ₂) (.resp Δ .univ c δ) M₁ M₂ α) (.map Δ (.el c) δ M₁) (.map Δ (.el c) δ M₂) (.el
      (.substTm Δ .univ c θ₂))) := by
  rcases ihc with ⟨D, Pu, hD, hPu, hc⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ihα with ⟨G1, Pel, hG1, hPel, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelTy_unique hPu (.univ hD)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hc1 : RedTm _ .univ G (univFam G) (.substTm _ .univ _ _) :=
    substTyFam_univ hDp hθ1 ▸ redTm_of_eq hGp
      (presentedByTyFamily_substTy hGp hDp (presentedByTyFamily_univ hDp) hθ1)
      hGp.wfCtx (.wfTy_univ hGp.wfCtx) (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ1.wf)
      (redTm_substTm hGp hDp (presentedByTyFamily_univ hDp) hθ1 hc)
      (.wfTm_conv (.wfTm_substTm hθ1.wf (.wfTy_univ hDp.wfCtx) hc.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ1.wf))
      (.eqTm_refl (.wfTm_substTm hθ1.wf (.wfTy_univ hDp.wfCtx) hc.wf))
  obtain rfl := pRelTy_unique hPel (.el hG hc1)
  exact canCase_eqTmEq_mapEq_el hG hD hc hθ1 hθ2 hδ h1 h2 hα

/-- Induction dispatch step for `Judge.eqTmEq_coeUEq_ua`. -/
theorem step_eqTmEq_coeUEq_ua {Γ a b f g fg gf M₁ M₂ β}
    (iha : CanProp (.wfTm Γ a .univ))
    (ihb : CanProp (.wfTm Γ b .univ))
    (ihf : CanProp (.wfTm Γ f (arrTy Γ (.el a) (.el b))))
    (ihg : CanProp (.wfTm Γ g (arrTy Γ (.el b) (.el a))))
    (ihfg : CanProp (.wfTm Γ fg (uaRightInvTy Γ a b f g)))
    (ihgf : CanProp (.wfTm Γ gf (uaLeftInvTy Γ a b f g)))
    (ihβ : CanProp (.wfTmEq Γ β M₁ M₂ (.el a)))
    : CanProp (.eqTmEq Γ (coeUEq Γ a b (.ua a b f g fg gf) M₁ M₂ β) (.appEq (.el a) (.substTy Γ
      (.el b) (.wk Γ (.el a))) f f M₁ M₂ (.refl f) β) (coeU Γ a b (.ua a b f g fg gf) M₁) (coeU Γ a
      b (.ua a b f g fg gf) M₂) (.el b)) := by
  rcases iha with ⟨G, Pua, hG, hPua, ha⟩; rcases ihb with ⟨G1, Pub, hG1, hPub, hb⟩
  rcases ihf with ⟨G2, Pf, hG2, hPf, hf⟩; rcases ihg with ⟨_, _, _, _, hg⟩
  rcases ihfg with ⟨_, _, _, _, hfg⟩; rcases ihgf with ⟨_, _, _, _, hgf⟩
  rcases ihβ with ⟨G3, PM, hG3, hPM, hM1, hM2, hβ⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hPua (.univ hG)
  obtain rfl := pRelTy_unique hPub (.univ hG); obtain rfl := pRelTy_unique hPM (.el hG ha)
  exact canCase_eqTmEq_coeUEq_ua hG ha hb hPf hf hg.wf hfg.wf hgf.wf hM1 hM2 hβ

/-- Induction dispatch step for `Judge.eqTmEq_coeUEq_symm_ua`. -/
theorem step_eqTmEq_coeUEq_symm_ua {Γ a b f g fg gf N₁ N₂ β}
    (iha : CanProp (.wfTm Γ a .univ))
    (ihb : CanProp (.wfTm Γ b .univ))
    (ihf : CanProp (.wfTm Γ f (arrTy Γ (.el a) (.el b))))
    (ihg : CanProp (.wfTm Γ g (arrTy Γ (.el b) (.el a))))
    (ihfg : CanProp (.wfTm Γ fg (uaRightInvTy Γ a b f g)))
    (ihgf : CanProp (.wfTm Γ gf (uaLeftInvTy Γ a b f g)))
    (ihβ : CanProp (.wfTmEq Γ β N₁ N₂ (.el b)))
    : CanProp (.eqTmEq Γ (coeUEq Γ b a (.symm (.ua a b f g fg gf)) N₁ N₂ β) (.appEq (.el b)
      (.substTy Γ (.el a) (.wk Γ (.el b))) g g N₁ N₂ (.refl g) β) (coeU Γ b a (.symm (.ua a b f g
      fg gf)) N₁) (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) (.el a)) := by
  rcases iha with ⟨G, Pua, hG, hPua, ha⟩; rcases ihb with ⟨G1, Pub, hG1, hPub, hb⟩
  rcases ihf with ⟨_, _, _, _, hf⟩; rcases ihg with ⟨G2, Pg, hG2, hPg, hg⟩
  rcases ihfg with ⟨_, _, _, _, hfg⟩; rcases ihgf with ⟨_, _, _, _, hgf⟩
  rcases ihβ with ⟨G3, PN, hG3, hPN, hN1, hN2, hβ⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hPua (.univ hG)
  obtain rfl := pRelTy_unique hPub (.univ hG); obtain rfl := pRelTy_unique hPN (.el hG hb)
  exact canCase_eqTmEq_coeUEq_symm_ua hG ha hb hf.wf hPg hg hfg.wf hgf.wf hN1 hN2 hβ

/-- Induction dispatch step for `Judge.eqTmEq_resp_refl`. -/
theorem step_eqTmEq_resp_refl {Γ Δ A M θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Δ M A))
    : CanProp (.eqTmEq Γ (.resp Δ A M (.refl θ)) (.refl (.substTm Δ A M θ)) (.substTm Δ A M θ)
      (.substTm Δ A M θ) (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihM with ⟨D2, P1, hD2, hP1, hM⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hMs := redTm_substTm hGp hDp hPp hθ hM
  exact canEqTmEq_of_right hG (.substTy hG hD hP hθ) hMs hMs
    (.wfTmEq_conv (.wfTmEq_resp hPp.wfTy hM.wf (.wfSubEq_refl hθ.wf)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_refl (.wfTy_substTy hθ.wf hPp.wfTy))
      (.eqTm_map_refl hθ.wf hPp.wfTy hMs.wf) (.eqTm_refl hMs.wf))
    (redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp hDp hPp hθ) hMs)
    (.eqTmEq_resp_refl hθ.wf hPp.wfTy hM.wf)

/-- Induction dispatch step for `Judge.eqTmEq_resp_nat`. -/
theorem step_eqTmEq_resp_nat {Γ Δ A M₁ M₂ α θ₁ θ₂ δ}
    (ihA : CanProp (.wfTy Δ A))
    (ihα : CanProp (.wfTmEq Δ α M₁ M₂ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : CanProp (.eqTmEq Γ (.trans (.map Δ A δ (.substTm Δ A M₂ θ₁)) (.mapEq Δ A δ (.substTm Δ A M₁
      θ₁) (.substTm Δ A M₂ θ₁) (.substTmEq Δ A M₁ M₂ α θ₁)) (.resp Δ A M₂ δ)) (.trans (.substTm Δ A
      M₁ θ₂) (.resp Δ A M₁ δ) (.substTmEq Δ A M₁ M₂ α θ₂)) (.map Δ A δ (.substTm Δ A M₁ θ₁))
      (.substTm Δ A M₂ θ₂) (.substTy Δ A θ₂)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihα with ⟨D1, P1, hD1, hP1, hM1, hM2, hα⟩
  rcases ihδ with ⟨G, D2, hG, hD2, hθ1, hθ2, hδ⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hm1 := redTm_map hGp hDp hPp hθ1 hθ2 hδ (redTm_substTm hGp hDp hPp hθ1 hM1)
  have hM2s := redTm_substTm hGp hDp hPp hθ2 hM2
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ2) hm1 hM2s
    (redTmEquiv_trans hGp (presentedByTyFamily_substTy hGp hDp hPp hθ2) hm1.wf hM2s.wf
      (redTmEquiv_mapEq hGp hDp hPp hθ1 hθ2 hδ (.wfTm_substTm hθ1.wf hA hM1.wf)
        (.wfTm_substTm hθ1.wf hA hM2.wf) (redTmEquiv_substTmEq hGp hDp hPp hθ1 hM1.wf hM2.wf hα))
      (redTmEquiv_resp hGp hDp hPp hθ1 hθ2 hδ hM2))
    (.wfTmEq_trans (.wfTmEq_resp hA hM1.wf hδ.wf) (.wfTmEq_substTmEq hθ2.wf hA hα.wf))
    (.eqTmEq_resp_nat hA hα.wf hδ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_qEq_extEq`. -/
theorem step_eqTmEq_qEq_extEq {Γ Δ A θ₁ θ₂ M₁ M₂ δ α}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM1 : CanProp (.wfTm Γ M₁ (.substTy Δ A θ₁)))
    (ihM2 : CanProp (.wfTm Γ M₂ (.substTy Δ A θ₂)))
    (ihα : CanProp (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)))
    : CanProp (.eqTmEq Γ (.qEq Δ A (.extEq Δ A M₁ M₂ δ α)) α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂))
      := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ihM1 with ⟨G1, P1, hG1, hP1, hM1⟩; rcases ihM2 with ⟨G2, P2, hG2, hP2, hM2⟩
  rcases ihα with ⟨G3, P3, hG3, hP3, _, _, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelCtx_unique hG hG2; obtain rfl := pRelCtx_unique hG hG3
  obtain rfl := pRelTy_unique hP1 (.substTy hG hD hP hθ1)
  obtain rfl := pRelTy_unique hP2 (.substTy hG hD hP hθ2)
  obtain rfl := pRelTy_unique hP3 (.substTy hG hD hP hθ2)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hext := Judge.wfSubEq_extEq hA hδ.wf hM1.wf hM2.wf hα.wf
  have hty2 : EqTy _ (.substTy _ _ (.comp (.ext _ _) (.ext _ _ _ _) (.wk _ _))) (.substTy _ _ _) :=
    .eqTy_substTy_cong (.eqCtx_refl hDp.wfCtx) (.eqSub_ext_wk hθ2.wf hA hM2.wf) (.eqTy_refl hA)
  have he1 : EqTm _ (.map _ _ (wkEqSub _ _ (.extEq _ _ _ _ _ _))
        (.substTm (.ext _ _) (.substTy _ _ (.wk _ _)) (.q _ _) (.ext _ _ _ _)))
      (.map _ _ _ _) (.substTy _ _ (.comp (.ext _ _) (.ext _ _ _ _) (.wk _ _))) :=
    .eqTm_conv (.eqTm_map_cong (.eqCtx_refl hDp.wfCtx) (.eqTy_refl hA)
        (.eqSubEq_conv (.eqSubEq_extEq_wk hA hδ.wf hM1.wf hM2.wf hα.wf)
          (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
          (.eqSub_symm (.eqSub_ext_wk hθ1.wf hA hM1.wf))
          (.eqSub_symm (.eqSub_ext_wk hθ2.wf hA hM2.wf)))
        (.eqTm_conv (.eqTm_q_ext hθ1.wf hA hM1.wf) (.eqCtx_refl hGp.wfCtx)
          (.eqTy_symm (.eqTy_substTy_cong (.eqCtx_refl hDp.wfCtx)
            (.eqSub_ext_wk hθ1.wf hA hM1.wf) (.eqTy_refl hA)))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy (.wfSub_comp (.wfSub_ext hθ2.wf hA hM2.wf)
        (.wfSub_wk hDp.wfCtx hA)) hA))
  exact canEqTmEq_of_right hG (.substTy hG hD hP hθ2) (redTm_map hGp hDp hPp hθ1 hθ2 hδ hM1) hM2
    (.wfTmEq_conv (.wfTmEq_qEq hA hext) (.eqCtx_refl hGp.wfCtx) hty2 he1
      (.eqTm_conv (.eqTm_q_ext hθ2.wf hA hM2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hty2)))
    hα (.eqTmEq_qEq_extEq hA hδ.wf hM1.wf hM2.wf hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_appEq_funext`. -/
theorem step_eqTmEq_appEq_funext {Γ A B f₁ f₂ a α}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihf1 : CanProp (.wfTm Γ f₁ (.pi A B)))
    (ihf2 : CanProp (.wfTm Γ f₂ (.pi A B)))
    (ihα : CanProp (.wfTmEq (.ext Γ A) α (wkApp Γ A B f₁) (wkApp Γ A B f₂) B))
    (iha : CanProp (.wfTm Γ a A))
    : CanProp (.eqTmEq Γ (.appEq A B f₁ f₂ a a (.funext A B f₁ f₂ α) (.refl a)) (.substTmEq (.ext Γ
      A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α (subSingle Γ A a)) (.app A B f₁ a) (.app A B f₂ a)
      (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihf1 with ⟨G1, Ppi1, hG1, hPpi1, hf1⟩; rcases ihf2 with ⟨G2, Ppi2, hG2, hPpi2, hf2⟩
  rcases ihα with ⟨Gext1, Q1, hGext1, hQ1, _, _, hα⟩; rcases iha with ⟨G3, P1, hG3, hP1, ha⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelCtx_unique hGext1 (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hPpi1 (.pi hG hP hQ); obtain rfl := pRelTy_unique hPpi2 (.pi hG hP hQ)
  obtain rfl := pRelTy_unique hQ hQ1
  exact canCase_eqTmEq_appEq_funext hG hP hQ hf1 hf2 hα ha

/-- Induction dispatch step for `Judge.eqTmEq_fstEq_pairEq`. -/
theorem step_eqTmEq_fstEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα : CanProp (.wfTmEq Γ α a₁ a₂ A))
    (ihb1 : CanProp (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁))))
    (ihb2 : CanProp (.wfTm Γ b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂))))
    (ihβ : CanProp (.wfTmEq Γ β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext
      Γ A) B (subSingle Γ A a₂))))
    : CanProp (.eqTmEq Γ (.fstEq A B (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.pairEq A B a₁ a₂ b₁ b₂ α
      β)) α a₁ a₂ A) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα with ⟨G1, P1, hG1, hP1, ha1, ha2, hα⟩
  rcases ihb1 with ⟨_, _, _, _, hb1⟩; rcases ihb2 with ⟨_, _, _, _, hb2⟩
  rcases ihβ with ⟨_, _, _, _, _, _, hβ⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hA := (pRelTy_presented hP).wfTy
  have hB := (pRelTy_presented hQ).wfTy
  exact canEqTmEq_of_right hG hP ha1 ha2
    (.wfTmEq_conv (.wfTmEq_fstEq hA hB (.wfTmEq_pairEq hA hB hα.wf hb1.wf hb2.wf hβ.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA)
      (.eqTm_sigma_beta1 hA hB ha1.wf hb1.wf) (.eqTm_sigma_beta1 hA hB ha2.wf hb2.wf))
    hα (.eqTmEq_fstEq_pairEq hA hB hα.wf hb1.wf hb2.wf hβ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_sndEq_pairEq`. -/
theorem step_eqTmEq_sndEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα : CanProp (.wfTmEq Γ α a₁ a₂ A))
    (ihb1 : CanProp (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁))))
    (ihb2 : CanProp (.wfTm Γ b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂))))
    (ihβ : CanProp (.wfTmEq Γ β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext
      Γ A) B (subSingle Γ A a₂))))
    : CanProp (.eqTmEq Γ (.sndEq A B (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.pairEq A B a₁ a₂ b₁ b₂ α
      β)) β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂ (.substTy (.ext Γ A) B (subSingle Γ
      A a₂))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα with ⟨G1, P1, hG1, hP1, ha1, ha2, hα⟩
  rcases ihb1 with ⟨G2, Qb1, hG2, hQb1, hb1⟩; rcases ihb2 with ⟨G3, Qb2, hG3, hQb2, hb2⟩
  rcases ihβ with ⟨G4, Qb3, hG4, hQb3, _, _, hβ⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hA := hPp.wfTy; have hB := hQp.wfTy
  have hsub1 := redSub_subSingle hGp hPp ha1; have hsub2 := redSub_subSingle hGp hPp ha2
  obtain rfl := pRelTy_unique hQb1 (.substTy hG (.ext hG hP) hQ hsub1)
  obtain rfl := pRelTy_unique hQb2 (.substTy hG (.ext hG hP) hQ hsub2)
  obtain rfl := pRelTy_unique hQb3 (.substTy hG (.ext hG hP) hQ hsub2)
  have hpe := Judge.wfTmEq_pairEq hA hB hα.wf hb1.wf hb2.wf hβ.wf
  have hty2 : EqTy _ (.substTy (.ext _ _) _ (subSingle _ _ (.fst _ _ (.pair _ _ _ _))))
      (.substTy (.ext _ _) _ (subSingle _ _ _)) :=
    .eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA))
      (eqSub_subSingle_cong hGp.wfCtx hA (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA)
        (.eqTm_sigma_beta1 hA hB ha2.wf hb2.wf)) (.eqTy_refl hB)
  have he1 : EqTm _ (.map (.ext _ _) _
        (subEqSingle _ _ (.fst _ _ (.pair _ _ _ _)) (.fst _ _ (.pair _ _ _ _))
          (.fstEq _ _ (.pair _ _ _ _) (.pair _ _ _ _) (.pairEq _ _ _ _ _ _ _ _)))
        (.snd _ _ (.pair _ _ _ _)))
      (.map (.ext _ _) _ (subEqSingle _ _ _ _ _) _)
      (.substTy (.ext _ _) _ (subSingle _ _ (.fst _ _ (.pair _ _ _ _)))) :=
    .eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
      (eqSubEq_subEqSingle_cong hGp.wfCtx hA (.wfTm_fst hA hB (.wfTm_pair hA hB ha1.wf hb1.wf))
        (.wfTm_fst hA hB (.wfTm_pair hA hB ha2.wf hb2.wf)) (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA)
        (.eqTm_sigma_beta1 hA hB ha1.wf hb1.wf) (.eqTm_sigma_beta1 hA hB ha2.wf hb2.wf)
        (.eqTmEq_conv (.eqTmEq_fstEq_pairEq hA hB hα.wf hb1.wf hb2.wf hβ.wf)
          (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA)
          (.eqTm_symm (.eqTm_sigma_beta1 hA hB ha1.wf hb1.wf))
          (.eqTm_symm (.eqTm_sigma_beta1 hA hB ha2.wf hb2.wf))))
      (.eqTm_conv (.eqTm_sigma_beta2 hA hB ha1.wf hb1.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_symm (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA))
          (eqSub_subSingle_cong hGp.wfCtx hA (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA)
            (.eqTm_sigma_beta1 hA hB ha1.wf hb1.wf)) (.eqTy_refl hB))))
  exact canEqTmEq_of_right hG (.substTy hG (.ext hG hP) hQ hsub2)
    (redTm_map hGp (presentedByCtx_ext hGp hPp) hQp hsub1 hsub2
      (redSubEquiv_subEqSingle hGp hPp ha1 ha2 hα) hb1) hb2
    (.wfTmEq_conv (.wfTmEq_sndEq hA hB hpe) (.eqCtx_refl hGp.wfCtx) hty2 he1
      (.eqTm_conv (.eqTm_sigma_beta2 hA hB ha2.wf hb2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      hty2)))
    hβ (.eqTmEq_sndEq_pairEq hA hB hα.wf hb1.wf hb2.wf hβ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_substTmEq_symm`. -/
theorem step_eqTmEq_substTmEq_symm {Γ Δ A M₁ M₂ α θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihα : CanProp (.wfTmEq Δ α M₁ M₂ A))
    : CanProp (.eqTmEq Γ (.substTmEq Δ A M₂ M₁ (.symm α) θ) (.symm (.substTmEq Δ A M₁ M₂ α θ))
      (.substTm Δ A M₂ θ) (.substTm Δ A M₁ θ) (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihα with ⟨D2, P1, hD2, hP1, h1, h2, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact canEqTmEq_of_left hG (.substTy hG hD hP hθ)
    (redTm_substTm hGp hDp hPp hθ h2) (redTm_substTm hGp hDp hPp hθ h1)
    (redTmEquiv_substTmEq hGp hDp hPp hθ h2.wf h1.wf (redTmEquiv_symm hDp hPp h1.wf h2.wf hα))
    (.wfTmEq_symm (.wfTmEq_substTmEq hθ.wf hPp.wfTy hα.wf))
    (.eqTmEq_substTmEq_symm hθ.wf hPp.wfTy hα.wf)

/-- Induction dispatch step for `Judge.eqTmEq_funext_subst`. -/
theorem step_eqTmEq_funext_subst {Γ Δ A B f₁ f₂ α θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihB : CanProp (.wfTy (.ext Δ A) B))
    (ihf1 : CanProp (.wfTm Δ f₁ (.pi A B)))
    (ihf2 : CanProp (.wfTm Δ f₂ (.pi A B)))
    (ihα : CanProp (.wfTmEq (.ext Δ A) α (wkApp Δ A B f₁) (wkApp Δ A B f₂) B))
    : CanProp (.eqTmEq Γ (.substTmEq Δ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) θ) (.funext (.substTy
      Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ)) (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi
      A B) f₂ θ) (.substTmEq (.ext Δ A) B (wkApp Δ A B f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ)))
      (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTy Δ (.pi A B) θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihB with ⟨Dext, Q, hDext, hQ⟩
  rcases ihf1 with ⟨D2, Ppi1, hD2, hPpi1, hf1⟩; rcases ihf2 with ⟨D3, Ppi2, hD3, hPpi2, hf2⟩
  rcases ihα with ⟨Dext1, Q1, hDext1, hQ1, _, _, hα⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  obtain rfl := pRelCtx_unique hDext1 (.ext hD hP); obtain rfl := pRelTy_unique hQ hQ1
  obtain rfl := pRelTy_unique hPpi1 (.pi hD hP hQ); obtain rfl := pRelTy_unique hPpi2 (.pi hD hP hQ)
  exact canCase_eqTmEq_funext_subst hG hD hP hQ hθ hf1 hf2 hα

/-- Induction dispatch step for `Judge.eqTmEq_appEq_subst`. -/
theorem step_eqTmEq_appEq_subst {Γ Δ A B f₁ f₂ a₁ a₂ α β θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihB : CanProp (.wfTy (.ext Δ A) B))
    (ihα : CanProp (.wfTmEq Δ α f₁ f₂ (.pi A B)))
    (ihβ : CanProp (.wfTmEq Δ β a₁ a₂ A))
    : CanProp (.eqTmEq Γ (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.map (.ext Δ A)
      B (subEqSingle Δ A a₁ a₂ β) (.app A B f₁ a₁)) (.app A B f₂ a₂) (.appEq A B f₁ f₂ a₁ a₂ α β)
      θ) (.appEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ)) (.substTm Δ (.pi A B)
      f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.substTmEq Δ (.pi
      A B) f₁ f₂ α θ) (.substTmEq Δ A a₁ a₂ β θ)) (.map (.ext Δ A) B (.extEq Δ A (.substTm Δ A a₁
      θ) (.substTm Δ A a₂ θ) (.refl θ) (.substTmEq Δ A a₁ a₂ β θ)) (.substTm Δ (.substTy (.ext Δ A)
      B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ)) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A
      a₂)) (.app A B f₂ a₂) θ) (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ)))) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihB with ⟨Dext, Q, hDext, hQ⟩
  rcases ihα with ⟨D2, Ppi, hD2, hPpi, hf1, hf2, hα⟩
  rcases ihβ with ⟨D3, P1, hD3, hP1, ha1, ha2, hβ⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hPpi (.pi hD hP hQ)
  exact canCase_eqTmEq_appEq_subst hG hD hP hQ hθ hf1 hf2 ha1 ha2 hα hβ

/-- Induction dispatch step for `Judge.eqTmEq_pairEq_subst`. -/
theorem step_eqTmEq_pairEq_subst {Γ Δ A B a₁ a₂ b₁ b₂ α β θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihB : CanProp (.wfTy (.ext Δ A) B))
    (ihα : CanProp (.wfTmEq Δ α a₁ a₂ A))
    (ihb1 : CanProp (.wfTm Δ b₁ (.substTy (.ext Δ A) B (subSingle Δ A a₁))))
    (ihb2 : CanProp (.wfTm Δ b₂ (.substTy (.ext Δ A) B (subSingle Δ A a₂))))
    (ihβ : CanProp (.wfTmEq Δ β (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ (.substTy (.ext
      Δ A) B (subSingle Δ A a₂))))
    : CanProp (.eqTmEq Γ (.substTmEq Δ (.sigma A B) (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.pairEq A
      B a₁ a₂ b₁ b₂ α β) θ) (.pairEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
      (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A
      a₁)) b₁ θ) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ) (.substTmEq Δ A a₁ a₂
      α θ) (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.map (.ext Δ A) B (subEqSingle
      Δ A a₁ a₂ α) b₁) b₂ β θ)) (.substTm Δ (.sigma A B) (.pair A B a₁ b₁) θ) (.substTm Δ (.sigma A
      B) (.pair A B a₂ b₂) θ) (.substTy Δ (.sigma A B) θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihα with ⟨D2, P1, hD2, hP1, ha1, ha2, hα⟩
  rcases ihb1 with ⟨D3, Qb1, hD3, hQb1, hb1⟩; rcases ihb2 with ⟨D4, Qb2, hD4, hQb2, hb2⟩
  rcases ihβ with ⟨D5, Qb3, hD5, hQb3, _, _, hβ⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hD hD4
  obtain rfl := pRelCtx_unique hD hD5; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  obtain rfl := pRelTy_unique hP hP1
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP
  obtain rfl := pRelTy_unique hQb1 (.substTy hD (.ext hD hP) hQ (redSub_subSingle hDp hPp ha1))
  obtain rfl := pRelTy_unique hQb2 (.substTy hD (.ext hD hP) hQ (redSub_subSingle hDp hPp ha2))
  obtain rfl := pRelTy_unique hQb3 (.substTy hD (.ext hD hP) hQ (redSub_subSingle hDp hPp ha2))
  exact canCase_eqTmEq_pairEq_subst hG hD hP hQ hθ ha1 ha2 hα hb1 hb2 hβ

/-- Induction dispatch step for `Judge.eqTmEq_homElim_subst`. -/
theorem step_eqTmEq_homElim_subst {Γ Δ A M N p θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Δ M A))
    (ihN : CanProp (.wfTm Δ N A))
    (ihp : CanProp (.wfTm Δ p (.idTy A M N)))
    : CanProp (.eqTmEq Γ (.substTmEq Δ A M N (.homElim A M N p) θ) (.homElim (.substTy Δ A θ)
      (.substTm Δ A M θ) (.substTm Δ A N θ) (.substTm Δ (.idTy A M N) p θ)) (.substTm Δ A M θ)
      (.substTm Δ A N θ) (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihM with ⟨D2, P1, hD2, hP1, hM⟩; rcases ihN with ⟨D3, P2, hD3, hP2, hN⟩
  rcases ihp with ⟨D4, Pid, hD4, hPid, hp⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hD hD4
  obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hP hP2
  obtain rfl := pRelTy_unique hPid (.idTy hD hP hM hN)
  exact canCase_eqTmEq_homElim_subst hG hD hP hθ hM hN hp

/-- Induction dispatch step for `Judge.eqTmEq_ua_subst`. -/
theorem step_eqTmEq_ua_subst {Γ Δ a b f g fg gf θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (iha : CanProp (.wfTm Δ a .univ))
    (ihb : CanProp (.wfTm Δ b .univ))
    (ihf : CanProp (.wfTm Δ f (arrTy Δ (.el a) (.el b))))
    (ihg : CanProp (.wfTm Δ g (arrTy Δ (.el b) (.el a))))
    (ihfg : CanProp (.wfTm Δ fg (uaRightInvTy Δ a b f g)))
    (ihgf : CanProp (.wfTm Δ gf (uaLeftInvTy Δ a b f g)))
    : CanProp (.eqTmEq Γ (.substTmEq Δ .univ a b (.ua a b f g fg gf) θ) (.ua (.substTm Δ .univ a θ)
      (.substTm Δ .univ b θ) (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ) (.substTm Δ (arrTy Δ (.el
      b) (.el a)) g θ) (.substTm Δ (uaRightInvTy Δ a b f g) fg θ) (.substTm Δ (uaLeftInvTy Δ a b f
      g) gf θ)) (.substTm Δ .univ a θ) (.substTm Δ .univ b θ) .univ) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩
  rcases iha with ⟨D1, Pua, hD1, hPua, ha⟩; rcases ihb with ⟨D2, Pub, hD2, hPub, hb⟩
  rcases ihf with ⟨D3, Pf, hD3, hPf, hf⟩; rcases ihg with ⟨D4, Pg, hD4, hPg, hg⟩
  rcases ihfg with ⟨_, _, _, _, hfg⟩; rcases ihgf with ⟨_, _, _, _, hgf⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hD hD4
  obtain rfl := pRelTy_unique hPua (.univ hD); obtain rfl := pRelTy_unique hPub (.univ hD)
  exact canCase_eqTmEq_ua_subst hG hD hθ ha hb hPf hf hPg hg hfg.wf hgf.wf

/-- Induction dispatch step for `Judge.eqTmEq_resp_true`. -/
theorem step_eqTmEq_resp_true {Γ Δ θ₁ θ₂ δ}
    (ih : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : CanProp (.eqTmEq Γ (.resp Δ .bool .true δ) (.refl .true) .true .true .bool) := by
  rcases ih with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD; have ht := redTm_true hGp
  exact canEqTmEq_of_right hG (.bool hG) ht ht
    (.wfTmEq_conv (.wfTmEq_resp (.wfTy_bool hDp.wfCtx) (.wfTm_true hDp.wfCtx) hδ.wf)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ2.wf)
      (.eqTm_conv (.eqTm_trans (.eqTm_map_bool hδ.wf (.wfTm_conv
          (.wfTm_substTm hθ1.wf (.wfTy_bool hDp.wfCtx) (.wfTm_true hDp.wfCtx))
          (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ1.wf))) (.eqTm_true_subst hθ1.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_true_subst hθ2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst
      hθ2.wf))))
    (redTmEquiv_refl hGp (presentedByTyFamily_bool hGp) ht) (.eqTmEq_resp_true hδ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_resp_false`. -/
theorem step_eqTmEq_resp_false {Γ Δ θ₁ θ₂ δ}
    (ih : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : CanProp (.eqTmEq Γ (.resp Δ .bool .false δ) (.refl .false) .false .false .bool) := by
  rcases ih with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD; have hf := redTm_false hGp
  exact canEqTmEq_of_right hG (.bool hG) hf hf
    (.wfTmEq_conv (.wfTmEq_resp (.wfTy_bool hDp.wfCtx) (.wfTm_false hDp.wfCtx) hδ.wf)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ2.wf)
      (.eqTm_conv (.eqTm_trans (.eqTm_map_bool hδ.wf (.wfTm_conv
          (.wfTm_substTm hθ1.wf (.wfTy_bool hDp.wfCtx) (.wfTm_false hDp.wfCtx))
          (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ1.wf))) (.eqTm_false_subst hθ1.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_false_subst hθ2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst
      hθ2.wf))))
    (redTmEquiv_refl hGp (presentedByTyFamily_bool hGp) hf) (.eqTmEq_resp_false hδ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_resp_boolCode`. -/
theorem step_eqTmEq_resp_boolCode {Γ Δ θ₁ θ₂ δ}
    (ih : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : CanProp (.eqTmEq Γ (.resp Δ .univ .boolCode δ) (.refl .boolCode) .boolCode .boolCode .univ)
      := by
  rcases ih with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD; have hbc := redTm_boolCode hGp
  exact canEqTmEq_of_right hG (.univ hG) hbc hbc
    (.wfTmEq_conv (.wfTmEq_resp (.wfTy_univ hDp.wfCtx) (.wfTm_boolCode hDp.wfCtx) hδ.wf)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ2.wf)
      (.eqTm_conv (.eqTm_trans (.eqTm_map_univ hδ.wf (.wfTm_conv
          (.wfTm_substTm hθ1.wf (.wfTy_univ hDp.wfCtx) (.wfTm_boolCode hDp.wfCtx))
          (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ1.wf))) (.eqTm_boolCode_subst hθ1.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_univ_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_boolCode_subst hθ2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_univ_subst hθ2.wf))))
    (redTmEquiv_refl hGp (presentedByTyFamily_univ hGp) hbc) (.eqTmEq_resp_boolCode hδ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_resp_unitCode`. -/
theorem step_eqTmEq_resp_unitCode {Γ Δ θ₁ θ₂ δ}
    (ih : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    : CanProp (.eqTmEq Γ (.resp Δ .univ .unitCode δ) (.refl .unitCode) .unitCode .unitCode .univ)
      := by
  rcases ih with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD; have huc := redTm_unitCode hGp
  exact canEqTmEq_of_right hG (.univ hG) huc huc
    (.wfTmEq_conv (.wfTmEq_resp (.wfTy_univ hDp.wfCtx) (.wfTm_unitCode hDp.wfCtx) hδ.wf)
      (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ2.wf)
      (.eqTm_conv (.eqTm_trans (.eqTm_map_univ hδ.wf (.wfTm_conv
          (.wfTm_substTm hθ1.wf (.wfTy_univ hDp.wfCtx) (.wfTm_unitCode hDp.wfCtx))
          (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ1.wf))) (.eqTm_unitCode_subst hθ1.wf))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_univ_subst hθ2.wf)))
      (.eqTm_conv (.eqTm_unitCode_subst hθ2.wf) (.eqCtx_refl hGp.wfCtx) (.eqTy_symm
      (.eqTy_univ_subst hθ2.wf))))
    (redTmEquiv_refl hGp (presentedByTyFamily_univ hGp) huc) (.eqTmEq_resp_unitCode hδ.wf)

/-- Induction dispatch step for `Judge.eqTmEq_resp_boolInd_true`. -/
theorem step_eqTmEq_resp_boolInd_true {Γ Δ C t f b θ₁ θ₂ δ}
    (hb1 : Judge (.eqTm Γ (.substTm Δ .bool b θ₁) .true .bool))
    (hb2 : Judge (.eqTm Γ (.substTm Δ .bool b θ₂) .true .bool))
    (hresp : Judge (.eqTmEq Γ (.resp Δ .bool b δ) (.refl .true) .true .true .bool))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihC : CanProp (.wfTy (.ext Δ .bool) C))
    (iht : CanProp (.wfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true))))
    (ihf : CanProp (.wfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false))))
    (ihb : CanProp (.wfTm Δ b .bool))
    : CanProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f
      b) δ) (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t δ) (.map Δ (.substTy
      (.ext Δ .bool) C (subSingle Δ .bool .true)) δ (.substTm Δ (.substTy (.ext Δ .bool) C
      (subSingle Δ .bool .true)) t θ₁)) (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool
      .true)) t θ₂) (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .true))) := by
  rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihC with ⟨Dext, Q, hDext, hQ⟩
  rcases iht with ⟨D1, Pt, hD1, hPt, ht⟩; rcases ihf with ⟨_, _, _, _, hf⟩
  rcases ihb with ⟨_, _, _, _, hb⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD (.bool hD))
  have hDp := pRelCtx_presented hD; have hPb := presentedByTyFamily_bool hDp
  obtain rfl := pRelTy_unique hPt
    (.substTy hD (.ext hD (.bool hD)) hQ (redSub_subSingle hDp hPb (redTm_true hDp)))
  exact canCase_eqTmEq_resp_boolInd_true hG hD hQ hθ1 hθ2 hδ ht hf.wf hb.wf hb1 hb2 hresp

/-- Induction dispatch step for `Judge.eqTmEq_resp_boolInd_false`. -/
theorem step_eqTmEq_resp_boolInd_false {Γ Δ C t f b θ₁ θ₂ δ}
    (hb1 : Judge (.eqTm Γ (.substTm Δ .bool b θ₁) .false .bool))
    (hb2 : Judge (.eqTm Γ (.substTm Δ .bool b θ₂) .false .bool))
    (hresp : Judge (.eqTmEq Γ (.resp Δ .bool b δ) (.refl .false) .false .false .bool))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihC : CanProp (.wfTy (.ext Δ .bool) C))
    (iht : CanProp (.wfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true))))
    (ihf : CanProp (.wfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false))))
    (ihb : CanProp (.wfTm Δ b .bool))
    : CanProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f
      b) δ) (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f δ) (.map Δ (.substTy
      (.ext Δ .bool) C (subSingle Δ .bool .false)) δ (.substTm Δ (.substTy (.ext Δ .bool) C
      (subSingle Δ .bool .false)) f θ₁)) (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool
      .false)) f θ₂) (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .false))) := by
  rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihC with ⟨Dext, Q, hDext, hQ⟩
  rcases iht with ⟨_, _, _, _, ht⟩; rcases ihf with ⟨D1, Pf, hD1, hPf, hf⟩
  rcases ihb with ⟨_, _, _, _, hb⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD (.bool hD))
  have hDp := pRelCtx_presented hD; have hPb := presentedByTyFamily_bool hDp
  obtain rfl := pRelTy_unique hPf
    (.substTy hD (.ext hD (.bool hD)) hQ (redSub_subSingle hDp hPb (redTm_false hDp)))
  exact canCase_eqTmEq_resp_boolInd_false hG hD hQ hθ1 hθ2 hδ ht.wf hf hb.wf hb1 hb2 hresp

/-- Induction dispatch step for `Judge.eqTmEq_appEq_refl`. -/
theorem step_eqTmEq_appEq_refl {Γ A B f a}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihf : CanProp (.wfTm Γ f (.pi A B)))
    (iha : CanProp (.wfTm Γ a A))
    : CanProp (.eqTmEq Γ (.appEq A B f f a a (.refl f) (.refl a)) (.refl (.app A B f a)) (.app A B
      f a) (.app A B f a) (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihf with ⟨G1, Ppi, hG1, hPpi, hf⟩; rcases iha with ⟨G2, P1, hG2, hP1, ha⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hPpi (.pi hG hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hA := hPp.wfTy; have hB := hQp.wfTy
  have hsub := redSub_subSingle hGp hPp ha; have happ := redTm_app hGp hPp hQp hf ha
  exact canEqTmEq_of_right hG (.substTy hG (.ext hG hP) hQ hsub) happ happ
    (.wfTmEq_conv (.wfTmEq_appEq hA hB (.wfTmEq_refl hf.wf) (.wfTmEq_refl ha.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hsub.wf hB))
      (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
          (eqSubEq_subEqSingle_refl hGp.wfCtx hA ha.wf) (.eqTm_refl happ.wf))
        (.eqTm_map_refl hsub.wf hB happ.wf))
      (.eqTm_refl happ.wf))
    (redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPp) hQp hsub)
      happ)
    (.eqTmEq_appEq_refl hA hB hf.wf ha.wf)

/-- Induction dispatch step for `Judge.eqTmEq_appEq_trans`. -/
theorem step_eqTmEq_appEq_trans {Γ A B f₁ f₂ f₃ a₁ a₂ a₃ α₁ α₂ β₁ β₂}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihα1 : CanProp (.wfTmEq Γ α₁ f₁ f₂ (.pi A B)))
    (ihα2 : CanProp (.wfTmEq Γ α₂ f₂ f₃ (.pi A B)))
    (ihβ1 : CanProp (.wfTmEq Γ β₁ a₁ a₂ A))
    (ihβ2 : CanProp (.wfTmEq Γ β₂ a₂ a₃ A))
    : CanProp (.eqTmEq Γ (.appEq A B f₁ f₃ a₁ a₃ (.trans f₂ α₁ α₂) (.trans a₂ β₁ β₂)) (.trans (.map
      (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂) (.app A B f₂ a₂)) (.mapEq (.ext Γ A) B (subEqSingle Γ
      A a₂ a₃ β₂) (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β₁) (.app A B f₁ a₁)) (.app A B f₂ a₂)
      (.appEq A B f₁ f₂ a₁ a₂ α₁ β₁)) (.appEq A B f₂ f₃ a₂ a₃ α₂ β₂)) (.map (.ext Γ A) B
      (subEqSingle Γ A a₁ a₃ (.trans a₂ β₁ β₂)) (.app A B f₁ a₁)) (.app A B f₃ a₃) (.substTy (.ext
      Γ A) B (subSingle Γ A a₃))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihα1 with ⟨G1, Ppi1, hG1, hPpi1, hf1, _, hα1⟩
  rcases ihα2 with ⟨G2, Ppi2, hG2, hPpi2, _, hf3, hα2⟩
  rcases ihβ1 with ⟨G3, P1, hG3, hP1, ha1, ha2, hβ1⟩
  rcases ihβ2 with ⟨G4, P2, hG4, hP2, _, ha3, hβ2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hP hP2; obtain rfl := pRelTy_unique hPpi1 (.pi hG hP hQ)
  obtain rfl := pRelTy_unique hPpi2 (.pi hG hP hQ)
  exact canCase_eqTmEq_appEq_trans hG hP hQ hf1 hf3 hα1 hα2 ha1 ha2 ha3 hβ1 hβ2

/-- Induction dispatch step for `Judge.eqTmEq_appEq_mapEq_pi`. -/
theorem step_eqTmEq_appEq_mapEq_pi {Γ Δ A B θ₁ θ₂ δ f₁ f₂ a₁ a₂ α β}
    (ihA : CanProp (.wfTy Δ A))
    (ihB : CanProp (.wfTy (.ext Δ A) B))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihα : CanProp (.wfTmEq Γ α f₁ f₂ (.substTy Δ (.pi A B) θ₁)))
    (ihβ : CanProp (.wfTmEq Γ β a₁ a₂ (.substTy Δ A θ₂)))
    : CanProp (.eqTmEq Γ (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂)) (.map
      Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) a₁ a₂ (.mapEq Δ (.pi A B) δ f₁ f₂ α) β) (.mapEq
      (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₂) a₂ δ (.refl a₂)) (.map (.ext Γ (.substTy Δ A
      θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) (subEqSingle Γ (.substTy Δ A θ₁) (.map Δ A
      (.symm δ) a₁) (.map Δ A (.symm δ) a₂) (.mapEq Δ A (.symm δ) a₁ a₂ β)) (.app (.substTy Δ A θ₁)
      (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ (.map Δ A (.symm δ) a₁))) (.app (.substTy Δ A
      θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₂ (.map Δ A (.symm δ) a₂)) (.appEq (.substTy
      Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁ f₂ (.map Δ A (.symm δ) a₁) (.map Δ A
      (.symm δ) a₂) α (.mapEq Δ A (.symm δ) a₁ a₂ β))) (.map (.ext Δ A) B (.extEq Δ A (.map Δ A
      (.symm δ) a₁) a₂ δ β) (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) f₁
      (.map Δ A (.symm δ) a₁))) (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
      (.map Δ (.pi A B) δ f₂) a₂) (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂))) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
  rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ihα with ⟨G1, Ppi, hG1, hPpi, hf1, hf2, hα⟩
  rcases ihβ with ⟨G2, Pa, hG2, hPa, ha1, ha2, hβ⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelTy_unique hPpi (.substTy hG hD (.pi hD hP hQ) hθ1)
  obtain rfl := pRelTy_unique hPa (.substTy hG hD hP hθ2)
  exact canCase_eqTmEq_appEq_mapEq_pi hG hD hP hQ hθ1 hθ2 hδ hf1 hf2 hα ha1 ha2 hβ

/-- Induction dispatch step for `Judge.eqTmEq_fstEq_refl`. -/
theorem step_eqTmEq_fstEq_refl {Γ A B p}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihp : CanProp (.wfTm Γ p (.sigma A B)))
    : CanProp (.eqTmEq Γ (.fstEq A B p p (.refl p)) (.refl (.fst A B p)) (.fst A B p) (.fst A B p)
      A) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hfst := redTm_fst hGp hPp hQp hp
  exact canEqTmEq_of_right hG hP hfst hfst
    (.wfTmEq_fstEq hPp.wfTy hQp.wfTy (.wfTmEq_refl hp.wf))
    (redTmEquiv_refl hGp hPp hfst) (.eqTmEq_fstEq_refl hPp.wfTy hQp.wfTy hp.wf)

/-- Induction dispatch step for `Judge.eqTmEq_fstEq_trans`. -/
theorem step_eqTmEq_fstEq_trans {Γ A B p₁ p₂ p₃ α₁ α₂}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ih1 : CanProp (.wfTmEq Γ α₁ p₁ p₂ (.sigma A B)))
    (ih2 : CanProp (.wfTmEq Γ α₂ p₂ p₃ (.sigma A B)))
    : CanProp (.eqTmEq Γ (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂)) (.trans (.fst A B p₂) (.fstEq A B p₁
      p₂ α₁) (.fstEq A B p₂ p₃ α₂)) (.fst A B p₁) (.fst A B p₃) A) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ih1 with ⟨G1, Ps1, hG1, hPs1, hp1, _, ha1⟩
  rcases ih2 with ⟨G2, Ps2, hG2, hPs2, _, hp3, ha2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelTy_unique hPs1 (.sigma hG hP hQ); obtain rfl := pRelTy_unique hPs2 (.sigma hG
      hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ
  have hPsig := presentedByTyFamily_sigma hGp hPp hQp
  exact canEqTmEq_of_left hG hP (redTm_fst hGp hPp hQp hp1) (redTm_fst hGp hPp hQp hp3)
    (redTmEquiv_fstEq hGp hPp hQp hp1.wf hp3.wf (redTmEquiv_trans hGp hPsig hp1.wf hp3.wf ha1 ha2))
    (.wfTmEq_trans (.wfTmEq_fstEq hPp.wfTy hQp.wfTy ha1.wf) (.wfTmEq_fstEq hPp.wfTy hQp.wfTy
      ha2.wf))
    (.eqTmEq_fstEq_trans hPp.wfTy hQp.wfTy ha1.wf ha2.wf)

/-- Induction dispatch step for `Judge.eqTmEq_sndEq_refl`. -/
theorem step_eqTmEq_sndEq_refl {Γ A B p}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihp : CanProp (.wfTm Γ p (.sigma A B)))
    : CanProp (.eqTmEq Γ (.sndEq A B p p (.refl p)) (.refl (.snd A B p)) (.snd A B p) (.snd A B p)
      (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p)))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hA := hPp.wfTy; have hB := hQp.wfTy
  have hf := redTm_fst hGp hPp hQp hp; have hs := redTm_snd hGp hPp hQp hp
  have hsub := redSub_subSingle hGp hPp hf
  exact canEqTmEq_of_right hG (.substTy hG (.ext hG hP) hQ hsub) hs hs
    (.wfTmEq_conv (.wfTmEq_sndEq hA hB (.wfTmEq_refl hp.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_substTy hsub.wf hB))
      (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA)) (.eqTy_refl hB)
          (.eqSubEq_trans (eqSubEq_subEqSingle_cong hGp.wfCtx hA hf.wf hf.wf
              (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA) (.eqTm_refl hf.wf) (.eqTm_refl hf.wf)
              (.eqTmEq_fstEq_refl hA hB hp.wf))
            (eqSubEq_subEqSingle_refl hGp.wfCtx hA hf.wf)) (.eqTm_refl hs.wf))
        (.eqTm_map_refl hsub.wf hB hs.wf))
      (.eqTm_refl hs.wf))
    (redTmEquiv_refl hGp (presentedByTyFamily_substTy hGp (presentedByCtx_ext hGp hPp) hQp hsub) hs)
    (.eqTmEq_sndEq_refl hA hB hp.wf)

end

end Papers.arxiv_2308_09621
