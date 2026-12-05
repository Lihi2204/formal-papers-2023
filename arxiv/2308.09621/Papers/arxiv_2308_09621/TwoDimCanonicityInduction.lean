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
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmCases
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqSubCases
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqRespCases
import Papers.arxiv_2308_09621.TwoDimCanonicityEqTmEqMapCases
import Papers.arxiv_2308_09621.TwoDimCanonicityCongCases
import Papers.arxiv_2308_09621.TwoDimCanonicityTmDispatch
import Papers.arxiv_2308_09621.TwoDimCanonicityTmEqDispatch

/-!
# Mutual Induction for the Fundamental Theorem of 2DTT Canonicity

Proves the complete mutual induction `canonicity_induction : ∀ {J}, Judge J → CanProp J`
over all 12 judgement forms and every inference rule of Two-Dimensional Type Theory
(`arXiv:2308.09621`, Theorem 27, `main.tex:1137-1155`).

## Main results

* `Papers.«arxiv-2308.09621».canonicity_induction`: every derivable 2DTT judgement satisfies the
  presentation and reducibility invariants of `CanProp`.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Mutual induction over all 12 judgement forms of 2DTT (`arXiv:2308.09621`, Theorem 27,
`main.tex:1137-1155`). -/
theorem canonicity_induction {J : Judgement} (hJ : Judge J) : CanProp J := by
  induction hJ with
  -- Contexts
  | wfCtx_empty => exact ⟨emptyPres, .empty⟩
  | wfCtx_ext _ _ ihΓ ihA =>
    rcases ihΓ with ⟨G, hG⟩; rcases ihA with ⟨G', P, hG', hP⟩
    obtain rfl := pRelCtx_unique hG hG'
    exact ⟨extPres G _ _ P, .ext hG hP⟩
  | eqCtx_refl _ ihΓ => rcases ihΓ with ⟨G, hG⟩; exact ⟨G, hG, hG⟩
  | eqCtx_symm _ ih => rcases ih with ⟨G, h1, h2⟩; exact ⟨G, h2, h1⟩
  | eqCtx_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G1, h1, h2⟩; rcases ih2 with ⟨G2, h2', h3⟩
    obtain rfl := pRelCtx_unique h2 h2'
    exact ⟨G1, h1, h3⟩
  | eqCtx_ext hΓ hA ihΓ ihA =>
    rcases ihΓ with ⟨G, hG1, hG2⟩; rcases ihA with ⟨G', P, hG1', hP1, hP2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'
    have hP2' := pRelTy_of_eqCtx hP2 hG2 hΓ
    have hExt := extPres_eq_of_eq (pRelCtx_presented hG1) (pRelTy_presented hP1)
      (pRelCtx_presented hG2).wfCtx (pRelTy_presented hP2').wfTy hΓ hA
    exact ⟨extPres G _ _ P, .ext hG1 hP1, hExt ▸ .ext hG2 hP2'⟩
  -- Substitutions
  | wfSub_id _ ihΓ =>
    rcases ihΓ with ⟨G, hG⟩
    exact ⟨G, G, hG, hG, redSub_id (pRelCtx_presented hG)⟩
  | wfSub_comp _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, D, hG, hD, h1⟩; rcases ih2 with ⟨D', X, hD', hX, h2⟩
    obtain rfl := pRelCtx_unique hD hD'
    exact ⟨G, X, hG, hX, redSub_comp (pRelCtx_presented hG) (pRelCtx_presented hX) h1 h2⟩
  | wfSub_emp _ ihΓ =>
    rcases ihΓ with ⟨G, hG⟩
    exact ⟨G, emptyPres, hG, .empty, redSub_emp (pRelCtx_presented hG)⟩
  | wfSub_ext _ _ _ ihθ ihA ihM =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D', P, hD', hP⟩
    rcases ihM with ⟨G', Pm, hG', hPm, hM⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelCtx_unique hD hD'
    obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
    exact ⟨G, extPres D _ _ P, hG, .ext hD hP,
      redSub_ext (pRelCtx_presented hG) (pRelCtx_presented hD) (pRelTy_presented hP) hθ hM⟩
  | wfSub_wk _ _ ihΓ ihA =>
    rcases ihΓ with ⟨G, hG⟩; rcases ihA with ⟨G', P, hG', hP⟩
    obtain rfl := pRelCtx_unique hG hG'
    exact ⟨extPres G _ _ P, G, .ext hG hP, hG,
      redSub_wk (pRelCtx_presented hG) (pRelTy_presented hP)⟩
  | wfSub_conv _ hΓ hΔ ihθ ihΓ ihΔ =>
    rcases ihθ with ⟨G, D, hG1, hD1, hθ⟩
    rcases ihΓ with ⟨G', hG1', hG2⟩; rcases ihΔ with ⟨D', hD1', hD2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hD1 hD1'
    exact ⟨G, D, hG2, hD2, redSub_of_eqCtx (pRelCtx_presented hG1) (pRelCtx_presented hD1)
      (pRelCtx_presented hG2).wfCtx hΓ hΔ hθ⟩
  | eqSub_refl _ ih => rcases ih with ⟨G, D, hG, hD, hθ⟩; exact ⟨G, D, hG, hD, hθ, hθ⟩
  | eqSub_symm _ ih => rcases ih with ⟨G, D, hG, hD, h1, h2⟩; exact ⟨G, D, hG, hD, h2, h1⟩
  | eqSub_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, D, hG, hD, h1, _⟩; rcases ih2 with ⟨G', D', hG', hD', _, h3⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelCtx_unique hD hD'
    exact ⟨G, D, hG, hD, h1, h3⟩
  | eqSub_conv _ hΓ hΔ ihθ ihΓ ihΔ =>
    rcases ihθ with ⟨G, D, hG1, hD1, h1, h2⟩
    rcases ihΓ with ⟨G', hG1', hG2⟩; rcases ihΔ with ⟨D', hD1', hD2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hD1 hD1'
    have hGp1 := pRelCtx_presented hG1; have hDp1 := pRelCtx_presented hD1
    have hGp2 := pRelCtx_presented hG2
    exact ⟨G, D, hG2, hD2, redSub_of_eqCtx hGp1 hDp1 hGp2.wfCtx hΓ hΔ h1,
      redSub_of_eqCtx hGp1 hDp1 hGp2.wfCtx hΓ hΔ h2⟩
  | eqSub_id_cong hΓ ihΓ =>
    rcases ihΓ with ⟨G, hG1, hG2⟩
    exact canEqSub_of_left hG1 hG1 (redSub_id (pRelCtx_presented hG1))
      (.wfSub_conv (.wfSub_id (pRelCtx_presented hG2).wfCtx) (.eqCtx_symm hΓ) (.eqCtx_symm hΓ))
      (.eqSub_id_cong hΓ)
  | eqSub_wk_cong hΓ hA ihΓ ihA =>
    rcases ihΓ with ⟨G, hG1, hG2⟩; rcases ihA with ⟨G', P, hG1', hP1, hP2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'
    have hGp2 := pRelCtx_presented hG2; have hPp2 := pRelTy_presented hP2
    exact canEqSub_of_left (.ext hG1 hP1) hG1
      (redSub_wk (pRelCtx_presented hG1) (pRelTy_presented hP1))
      (.wfSub_conv (.wfSub_wk hGp2.wfCtx (.wfTy_conv hPp2.wfTy hΓ))
        (.eqCtx_symm (.eqCtx_ext hΓ hA)) (.eqCtx_symm hΓ))
      (.eqSub_wk_cong hΓ hA)
  | eqSub_comp_cong hΔ hθ1 hθ2 ihΔ ih1 ih2 =>
    rcases ihΔ with ⟨D, hD1, _⟩; rcases ih1 with ⟨G, D', hG, hD1', h1, h1'⟩
    rcases ih2 with ⟨D'', X, hD1'', hX, h2, h2'⟩
    obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
    have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
    exact canEqSub_of_left hG hX (redSub_comp hGp hXp h1 h2)
      (.wfSub_comp (.wfSub_conv h1'.wf (.eqCtx_refl hGp.wfCtx) hΔ)
        (.wfSub_conv h2'.wf hΔ (.eqCtx_refl hXp.wfCtx)))
      (.eqSub_comp_cong hΔ hθ1 hθ2)
  | eqSub_ext_cong hΔ hA hθ hM ihΔ ihA ihθ ihM =>
    exact step_eqSub_ext_cong hΔ hA hθ hM ihΔ ihA ihθ ihM
  | eqSub_id_comp _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩
    exact canEqSub_of_right hG hD (.wfSub_comp (.wfSub_id (pRelCtx_presented hG).wfCtx) hθ.wf)
      hθ (.eqSub_id_comp hθ.wf)
  | eqSub_comp_id _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩
    exact canEqSub_of_right hG hD (.wfSub_comp hθ.wf (.wfSub_id (pRelCtx_presented hD).wfCtx))
      hθ (.eqSub_comp_id hθ.wf)
  | eqSub_comp_assoc _ _ _ ih1 ih2 ih3 =>
    rcases ih1 with ⟨G, D, hG, hD, h1⟩; rcases ih2 with ⟨D', X, hD', hX, h2⟩
    rcases ih3 with ⟨X', T, hX', hT, h3⟩
    obtain rfl := pRelCtx_unique hD hD'; obtain rfl := pRelCtx_unique hX hX'
    have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
    have hTp := pRelCtx_presented hT
    exact canEqSub_of_left hG hT (redSub_comp hGp hTp (redSub_comp hGp hXp h1 h2) h3)
      (.wfSub_comp h1.wf (.wfSub_comp h2.wf h3.wf)) (.eqSub_comp_assoc h1.wf h2.wf h3.wf)
  | eqSub_emp_uniq _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩; obtain rfl := pRelCtx_unique hD .empty
    exact canEqSub_of_left hG .empty hθ (.wfSub_emp (pRelCtx_presented hG).wfCtx)
      (.eqSub_emp_uniq hθ.wf)
  | eqSub_ext_wk _ _ _ ihθ ihA ihM =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D', P, hD', hP⟩
    rcases ihM with ⟨G', Pm, hG', hPm, hM⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelCtx_unique hD hD'
    obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
    have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP
    exact canEqSub_of_right hG hD
      (.wfSub_comp (.wfSub_ext hθ.wf hPp.wfTy hM.wf) (.wfSub_wk hDp.wfCtx hPp.wfTy))
      hθ (.eqSub_ext_wk hθ.wf hPp.wfTy hM.wf)
  | eqSub_ext_eta _ _ ihA ihθ => exact step_eqSub_ext_eta ihA ihθ
  | eqSub_ext_comp _ _ _ _ ihσ ihθ ihA ihM => exact step_eqSub_ext_comp ihσ ihθ ihA ihM
  -- Substitution Equivalences
  | wfSubEq_refl _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩
    exact ⟨G, D, hG, hD, hθ, hθ, redSubEquiv_refl hθ⟩
  | wfSubEq_symm _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩
    exact ⟨G, D, hG, hD, hθ2, hθ1,
      redSubEquiv_symm (pRelCtx_presented hG) (pRelCtx_presented hD) hθ1.wf hθ2.wf hδ⟩
  | wfSubEq_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, D, hG, hD, hθ1, _, h1⟩; rcases ih2 with ⟨G', D', hG', hD', _, hθ3, h2⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelCtx_unique hD hD'
    exact ⟨G, D, hG, hD, hθ1, hθ3,
      redSubEquiv_trans (pRelCtx_presented hG) (pRelCtx_presented hD) hθ1.wf hθ3.wf h1 h2⟩
  | wfSubEq_compEq _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, D, hG, hD, hθ1, hθ2, h1⟩
    rcases ih2 with ⟨D', X, hD', hX, hσ1, hσ2, h2⟩
    obtain rfl := pRelCtx_unique hD hD'
    have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
    exact ⟨G, X, hG, hX, redSub_comp hGp hXp hθ1 hσ1, redSub_comp hGp hXp hθ2 hσ2,
      redSubEquiv_compEq hGp hXp hθ1.wf hθ2.wf hσ1.wf hσ2.wf h1 h2⟩
  | wfSubEq_empEq _ ih =>
    rcases ih with ⟨G, hG⟩; have hGp := pRelCtx_presented hG
    exact ⟨G, emptyPres, hG, .empty, redSub_emp hGp, redSub_emp hGp, redSubEquiv_empEq hGp⟩
  | wfSubEq_extEq _ _ _ _ _ ihA ihδ ihM1 ihM2 ihα =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D', hG, hD', hθ1, hθ2, hδ⟩
    rcases ihM1 with ⟨G1, P1, hG1, hP1, hM1⟩; rcases ihM2 with ⟨G2, P2, hG2, hP2, hM2⟩
    rcases ihα with ⟨G3, P3, hG3, hP3, _, _, hα⟩
    obtain rfl := pRelCtx_unique hD hD'; obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelCtx_unique hG hG2; obtain rfl := pRelCtx_unique hG hG3
    obtain rfl := pRelTy_unique hP1 (.substTy hG hD hP hθ1)
    obtain rfl := pRelTy_unique hP2 (.substTy hG hD hP hθ2)
    obtain rfl := pRelTy_unique hP3 (.substTy hG hD hP hθ2)
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    have hPp := pRelTy_presented hP
    exact ⟨G, extPres D _ _ P, hG, .ext hD hP, redSub_ext hGp hDp hPp hθ1 hM1,
      redSub_ext hGp hDp hPp hθ2 hM2, redSubEquiv_extEq hGp hDp hPp hθ1 hθ2 hδ hM1 hM2 hα⟩
  | wfSubEq_conv _ hΓ hΔ hθ1 hθ2 ihδ ihΓ ihΔ ih1 ih2 =>
    rcases ihδ with ⟨G, D, hG1, hD1, _, _, hδ⟩
    rcases ihΓ with ⟨G', hG1', hG2⟩; rcases ihΔ with ⟨D', hD1', hD2⟩
    rcases ih1 with ⟨G1, D1, hG1a, hD1a, _, hθ1'⟩; rcases ih2 with ⟨G2, D2, hG1b, hD1b, _, hθ2'⟩
    obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hD1 hD1'
    obtain rfl := pRelCtx_unique hG1 hG1a; obtain rfl := pRelCtx_unique hD1 hD1a
    obtain rfl := pRelCtx_unique hG1 hG1b; obtain rfl := pRelCtx_unique hD1 hD1b
    have hGp1 := pRelCtx_presented hG1; have hDp1 := pRelCtx_presented hD1
    have hGp2 := pRelCtx_presented hG2
    have h1c := redSub_of_eqCtx hGp1 hDp1 hGp2.wfCtx hΓ hΔ hθ1'
    have h2c := redSub_of_eqCtx hGp1 hDp1 hGp2.wfCtx hΓ hΔ hθ2'
    exact ⟨G, D, hG2, hD2, h1c, h2c,
      redSubEquiv_of_eq hGp1 hDp1 hGp2.wfCtx hΓ hΔ h1c.wf h2c.wf hθ1 hθ2 hδ
        (.wfSubEq_conv hδ.wf hΓ hΔ hθ1 hθ2) (.eqSubEq_refl hδ.wf)⟩
  | eqSubEq_refl _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hδ⟩; exact ⟨G, D, hG, hD, h1, h2, hδ, hδ⟩
  | eqSubEq_symm _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hd1, hd2⟩; exact ⟨G, D, hG, hD, h1, h2, hd2, hd1⟩
  | eqSubEq_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, D, hG, hD, h1, h2, hd1, _⟩
    rcases ih2 with ⟨G', D', hG', hD', _, _, _, hd3⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelCtx_unique hD hD'
    exact ⟨G, D, hG, hD, h1, h2, hd1, hd3⟩
  | eqSubEq_conv _ hΓ hΔ hθ1 hθ2 ihδ ihΓ ihΔ ih1 ih2 =>
    exact step_eqSubEq_conv hΓ hΔ hθ1 hθ2 ihδ ihΓ ihΔ ih1 ih2
  | eqSubEq_refl_cong hθ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2⟩
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    have hlhs := redSubEquiv_of_eq hGp hDp hGp.wfCtx (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
      h1.wf h2.wf (.eqSub_refl h1.wf) hθ (redSubEquiv_refl h1)
      (.wfSubEq_conv (.wfSubEq_refl h1.wf) (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
        (.eqSub_refl h1.wf) hθ) (.eqSubEq_refl (.wfSubEq_refl h1.wf))
    exact canEqSubEq_of_left hG hD h1 h2 hlhs
      (.wfSubEq_conv (.wfSubEq_refl h2.wf) (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
        (.eqSub_symm hθ) (.eqSub_refl h2.wf)) (.eqSubEq_refl_cong hθ)
  | eqSubEq_symm_cong hδ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hd1, hd2⟩
    exact canEqSubEq_of_left hG hD h2 h1
      (redSubEquiv_symm (pRelCtx_presented hG) (pRelCtx_presented hD) h1.wf h2.wf hd1)
      (.wfSubEq_symm hd2.wf) (.eqSubEq_symm_cong hδ)
  | eqSubEq_trans_cong hθ hδ1 hδ2 ihθ ih1 ih2 =>
    exact step_eqSubEq_trans_cong hθ hδ1 hδ2 ihθ ih1 ih2
  | eqSubEq_compEq_cong hΔ hδ1 hδ2 ihΔ ih1 ih2 =>
    exact step_eqSubEq_compEq_cong hΔ hδ1 hδ2 ihΔ ih1 ih2
  | eqSubEq_extEq_cong hΔ hA hM1 hM2 hδ hα ihΔ ihA ihM1 ihM2 ihδ ihα =>
    exact step_eqSubEq_extEq_cong hΔ hA hM1 hM2 hδ hα ihΔ ihA ihM1 ihM2 ihδ ihα
  | eqSubEq_id_trans _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hδ⟩
    exact canEqSubEq_of_right hG hD h1 h2 (.wfSubEq_trans (.wfSubEq_refl h1.wf) hδ.wf) hδ
      (.eqSubEq_id_trans hδ.wf)
  | eqSubEq_trans_id _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hδ⟩
    exact canEqSubEq_of_right hG hD h1 h2 (.wfSubEq_trans hδ.wf (.wfSubEq_refl h2.wf)) hδ
      (.eqSubEq_trans_id hδ.wf)
  | eqSubEq_trans_assoc _ _ _ ih1 ih2 ih3 => exact step_eqSubEq_trans_assoc ih1 ih2 ih3
  | eqSubEq_symm_trans _ ih =>
    rcases ih with ⟨G, D, hG, hD, _, h2, hδ⟩
    exact canEqSubEq_of_right hG hD h2 h2 (.wfSubEq_trans (.wfSubEq_symm hδ.wf) hδ.wf)
      (redSubEquiv_refl h2) (.eqSubEq_symm_trans hδ.wf)
  | eqSubEq_trans_symm _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, _, hδ⟩
    exact canEqSubEq_of_right hG hD h1 h1 (.wfSubEq_trans hδ.wf (.wfSubEq_symm hδ.wf))
      (redSubEquiv_refl h1) (.eqSubEq_trans_symm hδ.wf)
  | eqSubEq_compEq_refl _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, D, hG, hD, h1⟩; rcases ih2 with ⟨D', X, hD', hX, h2⟩
    obtain rfl := pRelCtx_unique hD hD'
    have hc := redSub_comp (pRelCtx_presented hG) (pRelCtx_presented hX) h1 h2
    exact canEqSubEq_of_right hG hX hc hc
      (.wfSubEq_compEq (.wfSubEq_refl h1.wf) (.wfSubEq_refl h2.wf)) (redSubEquiv_refl hc)
      (.eqSubEq_compEq_refl h1.wf h2.wf)
  | eqSubEq_compEq_interchange _ _ _ _ ih1 ih1' ih2 ih2' =>
    exact step_eqSubEq_compEq_interchange ih1 ih1' ih2 ih2'
  | eqSubEq_compEq_id_left _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hδ⟩
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    exact canEqSubEq_of_right hG hD h1 h2
      (.wfSubEq_conv (.wfSubEq_compEq (.wfSubEq_refl (.wfSub_id hGp.wfCtx)) hδ.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx) (.eqSub_id_comp h1.wf) (.eqSub_id_comp
      h2.wf))
      hδ (.eqSubEq_compEq_id_left hδ.wf)
  | eqSubEq_compEq_id_right _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hδ⟩
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    exact canEqSubEq_of_right hG hD h1 h2
      (.wfSubEq_conv (.wfSubEq_compEq hδ.wf (.wfSubEq_refl (.wfSub_id hDp.wfCtx)))
        (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx) (.eqSub_comp_id h1.wf) (.eqSub_comp_id
      h2.wf))
      hδ (.eqSubEq_compEq_id_right hδ.wf)
  | eqSubEq_compEq_assoc _ _ _ ih1 ih2 ih3 => exact step_eqSubEq_compEq_assoc ih1 ih2 ih3
  | eqSubEq_empEq_uniq _ ih =>
    rcases ih with ⟨G, D, hG, hD, h1, h2, hδ⟩; obtain rfl := pRelCtx_unique hD .empty
    have hGp := pRelCtx_presented hG
    exact canEqSubEq_of_right hG .empty (redSub_emp hGp) (redSub_emp hGp)
      (.wfSubEq_conv hδ.wf (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl .wfCtx_empty)
        (.eqSub_emp_uniq h1.wf) (.eqSub_emp_uniq h2.wf))
      (redSubEquiv_empEq hGp) (.eqSubEq_empEq_uniq hδ.wf)
  | eqSubEq_extEq_wk _ _ _ _ _ ihA ihδ ihM1 ihM2 ihα =>
    exact step_eqSubEq_extEq_wk ihA ihδ ihM1 ihM2 ihα
  | eqSubEq_extEq_eta _ _ ihA ihδ =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, Dext, hG, hDext, h1, h2, hδ⟩
    obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    exact canCase_eqSubEq_extEq_eta hG hD hP h1 h2 hδ
  | eqSubEq_extEq_refl _ _ _ ihθ ihA ihM => exact step_eqSubEq_extEq_refl ihθ ihA ihM
  | eqSubEq_extEq_trans _ _ _ _ _ _ _ _ ihA ihδ1 ihδ2 ihM1 ihM2 ihM3 ihα1 ihα2 =>
    exact step_eqSubEq_extEq_trans ihA ihδ1 ihδ2 ihM1 ihM2 ihM3 ihα1 ihα2
  | eqSubEq_extEq_comp_left _ _ _ _ _ _ ihσ ihA ihδ ihM1 ihM2 ihα =>
    exact step_eqSubEq_extEq_comp_left ihσ ihA ihδ ihM1 ihM2 ihα
  | eqSubEq_ext_compEq _ _ _ _ ihδ ihθ ihA ihM =>
    rcases ihδ with ⟨G', G, hG', hG, hσ1, hσ2, hδ⟩; rcases ihθ with ⟨G1, D, hG1, hD, hθ⟩
    rcases ihA with ⟨D1, P, hD1, hP⟩; rcases ihM with ⟨G2, Pm, hG2, hPm, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
    exact canCase_eqSubEq_ext_compEq hG' hG hD hP hσ1 hσ2 hδ hθ hM
  -- Types
  | wfTy_substTy _ _ ihθ ihA =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D', P, hD', hP⟩
    obtain rfl := pRelCtx_unique hD hD'
    exact ⟨G, substTyFam G _ _ P _, hG, .substTy hG hD hP hθ⟩
  | wfTy_bool _ ih => rcases ih with ⟨G, hG⟩; exact ⟨G, boolFam G, hG, .bool hG⟩
  | wfTy_unit _ ih => rcases ih with ⟨G, hG⟩; exact ⟨G, unitFam G, hG, .unit hG⟩
  | wfTy_pi _ _ ihA ihB =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    exact ⟨G, piFam G _ _ _ P Q, hG, .pi hG hP hQ⟩
  | wfTy_sigma _ _ ihA ihB =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    exact ⟨G, sigmaFam G _ _ _ P Q, hG, .sigma hG hP hQ⟩
  | wfTy_idTy _ _ _ ihA ihM ihN =>
    rcases ihA with ⟨G, P, hG, hP⟩
    rcases ihM with ⟨G1, P1, hG1, hP1, hM⟩; rcases ihN with ⟨G2, P2, hG2, hP2, hN⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hP hP2
    exact ⟨G, idTyFam G _ _ _ _ P, hG, .idTy hG hP hM hN⟩
  | wfTy_univ _ ih => rcases ih with ⟨G, hG⟩; exact ⟨G, univFam G, hG, .univ hG⟩
  | wfTy_el _ ihc =>
    rcases ihc with ⟨G, Pu, hG, hPu, hc⟩; obtain rfl := pRelTy_unique hPu (.univ hG)
    exact ⟨G, elFam G _ _, hG, .el hG hc⟩
  | wfTy_conv _ hΓ ihA ihΓ =>
    rcases ihA with ⟨G, P, hG1, hP⟩; rcases ihΓ with ⟨G', hG1', hG2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'
    exact ⟨G, P, hG2, pRelTy_of_eqCtx hP hG2 hΓ⟩
  | eqTy_refl _ ih => rcases ih with ⟨G, P, hG, hP⟩; exact ⟨G, P, hG, hP, hP⟩
  | eqTy_symm _ ih => rcases ih with ⟨G, P, hG, h1, h2⟩; exact ⟨G, P, hG, h2, h1⟩
  | eqTy_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, P1, hG, h1, h2⟩; rcases ih2 with ⟨G', P2, hG', h2', h3⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelTy_unique h2 h2'
    exact ⟨G, P1, hG, h1, h3⟩
  | eqTy_conv _ hΓ ihA ihΓ =>
    rcases ihA with ⟨G, P, hG1, h1, h2⟩; rcases ihΓ with ⟨G', hG1', hG2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'
    exact ⟨G, P, hG2, pRelTy_of_eqCtx h1 hG2 hΓ, pRelTy_of_eqCtx h2 hG2 hΓ⟩
  | eqTy_substTy_cong hΔ hθ _ ihΔ ihθ ihA =>
    rcases ihΔ with ⟨D, hD1, hD2⟩; rcases ihθ with ⟨G, D', hG, hD1', hθ1, hθ2⟩
    rcases ihA with ⟨D'', P, hD1'', hP1, hP2⟩
    obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
    have hP2' := pRelTy_of_eqCtx hP2 hD2 hΔ
    have hθ2' := redSub_of_eqCtx (pRelCtx_presented hG) (pRelCtx_presented hD1)
      (pRelCtx_presented hG).wfCtx (.eqCtx_refl (pRelCtx_presented hG).wfCtx) hΔ hθ2
    have hEq := substTyFam_eq_of_eq (pRelCtx_presented hG) hΔ hθ (P := P)
    exact ⟨G, substTyFam G _ _ P _, hG, .substTy hG hD1 hP1 hθ1, hEq ▸ .substTy hG hD2 hP2' hθ2'⟩
  | eqTy_pi_cong hA hB ihA ihB => exact step_eqTy_pi_cong hA hB ihA ihB
  | eqTy_sigma_cong hA hB ihA ihB => exact step_eqTy_sigma_cong hA hB ihA ihB
  | eqTy_idTy_cong hA hM hN ihA ihM ihN => exact step_eqTy_idTy_cong hA hM hN ihA ihM ihN
  | eqTy_el_cong hc ihc =>
    rcases ihc with ⟨G, Pu, hG, hPu, hc1, hc2⟩; obtain rfl := pRelTy_unique hPu (.univ hG)
    exact ⟨G, elFam G _ _, hG, .el hG hc1, elFam_eq_of_eqTm (pRelCtx_presented hG) hc ▸ .el hG hc2⟩
  | eqTy_substTy_id _ ihA =>
    rcases ihA with ⟨G, P, hG, hP⟩
    have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
    exact ⟨G, P, hG, substTyFam_id hGp hPp ▸ .substTy hG hG hP (redSub_id hGp), hP⟩
  | eqTy_substTy_comp _ _ _ ih1 ih2 ihA =>
    rcases ih1 with ⟨G, D, hG, hD, h1⟩; rcases ih2 with ⟨D', X, hD', hX, h2⟩
    rcases ihA with ⟨X', P, hX', hP⟩
    obtain rfl := pRelCtx_unique hD hD'; obtain rfl := pRelCtx_unique hX hX'
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    have hXp := pRelCtx_presented hX
    exact ⟨G, substTyFam G _ _ P (.comp _ _ _), hG,
      substTyFam_comp hGp hDp h1 h2.wf (P := P) ▸ .substTy hG hD (.substTy hD hX hP h2) h1,
      .substTy hG hX hP (redSub_comp hGp hXp h1 h2)⟩
  | eqTy_bool_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩
    exact ⟨G, boolFam G, hG, substTyFam_bool (pRelCtx_presented hD) hθ ▸ .substTy hG hD (.bool hD)
      hθ,
      .bool hG⟩
  | eqTy_unit_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩
    exact ⟨G, unitFam G, hG, substTyFam_unit (pRelCtx_presented hD) hθ ▸ .substTy hG hD (.unit hD)
      hθ,
      .unit hG⟩
  | eqTy_pi_subst _ _ _ ihθ ihA ihB =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
    have hlift := redSub_liftSub hGp hDp hPp hθ
    exact ⟨G, _, hG, .substTy hG hD (.pi hD hP hQ) hθ,
      (substTyFam_pi hGp hDp hPp hQp hθ).symm ▸
        .pi hG (.substTy hG hD hP hθ) (.substTy (.ext hG (.substTy hG hD hP hθ)) (.ext hD hP) hQ
      hlift)⟩
  | eqTy_sigma_subst _ _ _ ihθ ihA ihB => exact step_eqTy_sigma_subst ihθ ihA ihB
  | eqTy_idTy_subst _ _ _ _ ihθ ihA ihM ihN => exact step_eqTy_idTy_subst ihθ ihA ihM ihN
  | eqTy_univ_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩
    exact ⟨G, univFam G, hG, substTyFam_univ (pRelCtx_presented hD) hθ ▸ .substTy hG hD (.univ hD)
      hθ,
      .univ hG⟩
  | eqTy_el_subst _ _ ihθ ihc => exact step_eqTy_el_subst ihθ ihc
  | eqTy_el_boolCode _ ih =>
    rcases ih with ⟨G, hG⟩; have hGp := pRelCtx_presented hG
    exact ⟨G, boolFam G, hG, elFam_boolCode hGp ▸ .el hG (redTm_boolCode hGp), .bool hG⟩
  | eqTy_el_unitCode _ ih =>
    rcases ih with ⟨G, hG⟩; have hGp := pRelCtx_presented hG
    exact ⟨G, unitFam G, hG, elFam_unitCode hGp ▸ .el hG (redTm_unitCode hGp), .unit hG⟩
  -- Terms
  | wfTm_substTm _ _ _ ihθ ihA ihM =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihM with ⟨D2, P1, hD2, hP1, hM⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelTy_unique hP hP1
    exact ⟨G, _, hG, .substTy hG hD hP hθ,
      redTm_substTm (pRelCtx_presented hG) (pRelCtx_presented hD) (pRelTy_presented hP) hθ hM⟩
  | wfTm_q _ _ ihΓ ihA =>
    rcases ihΓ with ⟨G, hG⟩; rcases ihA with ⟨G1, P, hG1, hP⟩
    obtain rfl := pRelCtx_unique hG hG1
    have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
    exact ⟨extPres G _ _ P, _, .ext hG hP,
      .substTy (.ext hG hP) hG hP (redSub_wk hGp hPp), redTm_q hGp hPp⟩
  | wfTm_map _ _ _ ihA ihδ ihM =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
    rcases ihM with ⟨G1, Pm, hG1, hPm, hM⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
    exact ⟨G, _, hG, .substTy hG hD hP hθ2,
      redTm_map (pRelCtx_presented hG) (pRelCtx_presented hD) (pRelTy_presented hP) hθ1 hθ2 hδ hM⟩
  | wfTm_true _ ih =>
    rcases ih with ⟨G, hG⟩; exact ⟨G, boolFam G, hG, .bool hG, redTm_true (pRelCtx_presented hG)⟩
  | wfTm_false _ ih =>
    rcases ih with ⟨G, hG⟩; exact ⟨G, boolFam G, hG, .bool hG, redTm_false (pRelCtx_presented hG)⟩
  | wfTm_boolInd _ _ _ _ ihC iht ihf ihb => exact step_wfTm_boolInd ihC iht ihf ihb
  | wfTm_tt _ ih =>
    rcases ih with ⟨G, hG⟩; exact ⟨G, unitFam G, hG, .unit hG, redTm_tt (pRelCtx_presented hG)⟩
  | wfTm_lam _ _ _ ihA ihB ihb =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihb with ⟨Gext1, Q1, hGext1, hQ1, hb⟩
    obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelCtx_unique hGext1 (.ext hG
      hP)
    obtain rfl := pRelTy_unique hQ hQ1
    exact ⟨G, _, hG, .pi hG hP hQ,
      redTm_lam (pRelCtx_presented hG) (pRelTy_presented hP) (pRelTy_presented hQ) hb⟩
  | wfTm_app _ _ _ _ ihA ihB ihf iha =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihf with ⟨G1, Ppi, hG1, hPpi, hf⟩; rcases iha with ⟨G2, P1, hG2, hP1, ha⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
    obtain rfl := pRelTy_unique hPpi (.pi hG hP hQ)
    have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
    exact ⟨G, _, hG, .substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp ha),
      redTm_app hGp hPp (pRelTy_presented hQ) hf ha⟩
  | wfTm_pair _ _ _ _ ihA ihB iha ihb =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases iha with ⟨G1, P1, hG1, hP1, ha⟩; rcases ihb with ⟨G2, Qb, hG2, hQb, hb⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
    have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
    obtain rfl := pRelTy_unique hQb (.substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp ha))
    exact ⟨G, _, hG, .sigma hG hP hQ, redTm_pair hGp hPp (pRelTy_presented hQ) ha hb⟩
  | wfTm_fst _ _ _ ihA ihB ihp =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
    exact ⟨G, P, hG, hP,
      redTm_fst (pRelCtx_presented hG) (pRelTy_presented hP) (pRelTy_presented hQ) hp⟩
  | wfTm_snd _ _ _ ihA ihB ihp =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
    have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
    have hQp := pRelTy_presented hQ
    exact ⟨G, _, hG, .substTy hG (.ext hG hP) hQ (redSub_subSingle hGp hPp (redTm_fst hGp hPp hQp
      hp)),
      redTm_snd hGp hPp hQp hp⟩
  | wfTm_homIntro _ _ ihA ihα =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihα with ⟨G1, P1, hG1, hP1, hM, hN, hα⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hP hP1
    exact ⟨G, _, hG, .idTy hG hP hM hN,
      redTm_homIntro (pRelCtx_presented hG) (pRelTy_presented hP) hM hN hα⟩
  | wfTm_boolCode _ ih =>
    rcases ih with ⟨G, hG⟩; exact ⟨G, univFam G, hG, .univ hG, redTm_boolCode (pRelCtx_presented
      hG)⟩
  | wfTm_unitCode _ ih =>
    rcases ih with ⟨G, hG⟩; exact ⟨G, univFam G, hG, .univ hG, redTm_unitCode (pRelCtx_presented
      hG)⟩
  | wfTm_conv _ hΓ hA ihM ihΓ ihA =>
    rcases ihM with ⟨G, P, hG1, hP1, hM⟩; rcases ihΓ with ⟨G', hG1', hG2⟩
    rcases ihA with ⟨G'', P', hG1'', hP1', hP2⟩
    obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hG1 hG1''
    obtain rfl := pRelTy_unique hP1 hP1'
    have hP2' := pRelTy_of_eqCtx hP2 hG2 hΓ
    exact ⟨G, P, hG2, hP2', redTm_of_eq (pRelCtx_presented hG1) (pRelTy_presented hP1)
      (pRelCtx_presented hG2).wfCtx (pRelTy_presented hP2').wfTy hΓ hA hM
      (.wfTm_conv hM.wf hΓ hA) (.eqTm_refl hM.wf)⟩
  | eqTm_refl _ ih => rcases ih with ⟨G, P, hG, hP, hM⟩; exact ⟨G, P, hG, hP, hM, hM⟩
  | eqTm_symm _ ih => rcases ih with ⟨G, P, hG, hP, h1, h2⟩; exact ⟨G, P, hG, hP, h2, h1⟩
  | eqTm_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, P, hG, hP, h1, _⟩; rcases ih2 with ⟨G', P', hG', hP', _, h3⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelTy_unique hP hP'
    exact ⟨G, P, hG, hP, h1, h3⟩
  | eqTm_conv _ hΓ hA ihM ihΓ ihA => exact step_eqTm_conv hΓ hA ihM ihΓ ihA
  | eqTm_substTm_cong hΔ hA hθ hM ihΔ ihA ihθ ihM =>
    exact step_eqTm_substTm_cong hΔ hA hθ hM ihΔ ihA ihθ ihM
  | eqTm_q_cong hΓ hA ihΓ ihA => exact step_eqTm_q_cong hΓ hA ihΓ ihA
  | eqTm_map_cong hΔ hA hδ hM ihΔ ihA ihδ ihM =>
    exact step_eqTm_map_cong hΔ hA hδ hM ihΔ ihA ihδ ihM
  | eqTm_boolInd_cong hC ht hf hb ihC iht ihf ihb =>
    exact step_eqTm_boolInd_cong hC ht hf hb ihC iht ihf ihb
  | eqTm_lam_cong hA hB hb ihA ihB ihb => exact step_eqTm_lam_cong hA hB hb ihA ihB ihb
  | eqTm_app_cong hA hB hf ha ihA ihB ihf iha =>
    exact step_eqTm_app_cong hA hB hf ha ihA ihB ihf iha
  | eqTm_pair_cong hA hB ha hb ihA ihB iha ihb =>
    exact step_eqTm_pair_cong hA hB ha hb ihA ihB iha ihb
  | eqTm_fst_cong hA hB hp ihA ihB ihp => exact step_eqTm_fst_cong hA hB hp ihA ihB ihp
  | eqTm_snd_cong hA hB hp ihA ihB ihp => exact step_eqTm_snd_cong hA hB hp ihA ihB ihp
  | eqTm_homIntro_cong hA hM hN hα ihA ihM ihN ihα =>
    exact step_eqTm_homIntro_cong hA hM hN hα ihA ihM ihN ihα
  | eqTm_substTm_id _ _ ihA ihM =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihM with ⟨G1, P1, hG1, hP1, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hP hP1
    have hGp := pRelCtx_presented hG; have hA := (pRelTy_presented hP).wfTy
    exact canEqTm_of_right hG hP
      (.wfTm_conv (.wfTm_substTm (.wfSub_id hGp.wfCtx) hA hM.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_id hA))
      hM (.eqTm_substTm_id hA hM.wf)
  | eqTm_substTm_comp _ _ _ _ ih1 ih2 ihA ihM => exact step_eqTm_substTm_comp ih1 ih2 ihA ihM
  | eqTm_q_ext _ _ _ ihθ ihA ihM => exact step_eqTm_q_ext ihθ ihA ihM
  | eqTm_map_subst _ _ _ _ ihσ ihA ihδ ihM => exact step_eqTm_map_subst ihσ ihA ihδ ihM
  | eqTm_true_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩; have hGp := pRelCtx_presented hG; have hDp :=
      pRelCtx_presented hD
    exact canEqTm_of_right hG (.bool hG)
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_bool hDp.wfCtx) (.wfTm_true hDp.wfCtx))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ.wf))
      (redTm_true hGp) (.eqTm_true_subst hθ.wf)
  | eqTm_false_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩; have hGp := pRelCtx_presented hG; have hDp :=
      pRelCtx_presented hD
    exact canEqTm_of_right hG (.bool hG)
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_bool hDp.wfCtx) (.wfTm_false hDp.wfCtx))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ.wf))
      (redTm_false hGp) (.eqTm_false_subst hθ.wf)
  | eqTm_boolInd_subst _ _ _ _ _ ihθ ihC iht ihf ihb =>
    exact step_eqTm_boolInd_subst ihθ ihC iht ihf ihb
  | eqTm_tt_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩; have hGp := pRelCtx_presented hG; have hDp :=
      pRelCtx_presented hD
    exact canEqTm_of_right hG (.unit hG)
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_unit hDp.wfCtx) (.wfTm_tt hDp.wfCtx))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_unit_subst hθ.wf))
      (redTm_tt hGp) (.eqTm_tt_subst hθ.wf)
  | eqTm_lam_subst _ _ _ _ ihθ ihA ihB ihb =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihb with ⟨Dext1, Q1, hDext1, hQ1, hb⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hDext1 (.ext hD hP); obtain rfl := pRelTy_unique hQ hQ1
    exact canCase_eqTm_lam_subst hG hD hP hQ hθ hb
  | eqTm_app_subst _ _ _ _ _ ihθ ihA ihB ihf iha =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihf with ⟨D2, Ppi, hD2, hPpi, hf⟩
    rcases iha with ⟨D3, P1, hD3, hP1, ha⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hPpi (.pi hD hP hQ)
    exact canCase_eqTm_app_subst hG hD hP hQ hθ hf ha
  | eqTm_pair_subst _ _ _ _ _ ihθ ihA ihB iha ihb =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases iha with ⟨D2, P1, hD2, hP1, ha⟩
    rcases ihb with ⟨D3, Qb, hD3, hQb, hb⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelTy_unique hP hP1
    obtain rfl := pRelTy_unique hQb
      (.substTy hD (.ext hD hP) hQ (redSub_subSingle (pRelCtx_presented hD) (pRelTy_presented hP)
      ha))
    exact canCase_eqTm_pair_subst hG hD hP hQ hθ ha hb
  | eqTm_fst_subst _ _ _ _ ihθ ihA ihB ihp =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihp with ⟨D2, Psig, hD2, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hDext (.ext hD hP); obtain rfl := pRelTy_unique hPsig (.sigma hD
      hP hQ)
    exact canCase_eqTm_fst_subst hG hD hP hQ hθ hp
  | eqTm_snd_subst _ _ _ _ ihθ ihA ihB ihp =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihp with ⟨D2, Psig, hD2, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hDext (.ext hD hP); obtain rfl := pRelTy_unique hPsig (.sigma hD
      hP hQ)
    exact canCase_eqTm_snd_subst hG hD hP hQ hθ hp
  | eqTm_homIntro_subst _ _ _ ihθ ihA ihα =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihα with ⟨D2, P1, hD2, hP1, hM, hN, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelTy_unique hP hP1
    exact canCase_eqTm_homIntro_subst hG hD hP hθ hM hN hα
  | eqTm_boolCode_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩; have hGp := pRelCtx_presented hG; have hDp :=
      pRelCtx_presented hD
    exact canEqTm_of_right hG (.univ hG)
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_univ hDp.wfCtx) (.wfTm_boolCode hDp.wfCtx))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf))
      (redTm_boolCode hGp) (.eqTm_boolCode_subst hθ.wf)
  | eqTm_unitCode_subst _ ih =>
    rcases ih with ⟨G, D, hG, hD, hθ⟩; have hGp := pRelCtx_presented hG; have hDp :=
      pRelCtx_presented hD
    exact canEqTm_of_right hG (.univ hG)
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_univ hDp.wfCtx) (.wfTm_unitCode hDp.wfCtx))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf))
      (redTm_unitCode hGp) (.eqTm_unitCode_subst hθ.wf)
  | eqTm_map_refl _ _ _ ihθ ihA ihM =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihM with ⟨G1, Pm, hG1, hPm, hM⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
    have hA := (pRelTy_presented hP).wfTy
    exact canEqTm_of_right hG (.substTy hG hD hP hθ)
      (.wfTm_map hA (.wfSubEq_refl hθ.wf) hM.wf) hM (.eqTm_map_refl hθ.wf hA hM.wf)
  | eqTm_map_trans _ _ _ _ ihA ih1 ih2 ihM => exact step_eqTm_map_trans ihA ih1 ih2 ihM
  | eqTm_map_substTy _ _ _ _ ihσ ihA ihδ ihM => exact step_eqTm_map_substTy ihσ ihA ihδ ihM
  | eqTm_map_bool _ _ ihδ ihM =>
    rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihM with ⟨G1, Pb, hG1, hPb, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPb (.bool hG)
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    exact canEqTm_of_right hG (.bool hG)
      (.wfTm_conv (.wfTm_map (.wfTy_bool hDp.wfCtx) hδ.wf
          (.wfTm_conv hM.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_bool_subst hθ1.wf))))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_bool_subst hθ2.wf))
      hM (.eqTm_map_bool hδ.wf hM.wf)
  | eqTm_map_unit _ _ ihδ ihM =>
    rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihM with ⟨G1, Pu, hG1, hPu, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPu (.unit hG)
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    exact canEqTm_of_right hG (.unit hG)
      (.wfTm_conv (.wfTm_map (.wfTy_unit hDp.wfCtx) hδ.wf
          (.wfTm_conv hM.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_unit_subst hθ1.wf))))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_unit_subst hθ2.wf))
      hM (.eqTm_map_unit hδ.wf hM.wf)
  | eqTm_map_univ _ _ ihδ ihM =>
    rcases ihδ with ⟨G, D, hG, hD, hθ1, hθ2, hδ⟩; rcases ihM with ⟨G1, Pu, hG1, hPu, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPu (.univ hG)
    have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
    exact canEqTm_of_right hG (.univ hG)
      (.wfTm_conv (.wfTm_map (.wfTy_univ hDp.wfCtx) hδ.wf
          (.wfTm_conv hM.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_univ_subst hθ1.wf))))
        (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ2.wf))
      hM (.eqTm_map_univ hδ.wf hM.wf)
  | eqTm_map_pi_app _ _ _ _ _ ihA ihB ihδ ihf iha =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
    rcases ihf with ⟨G1, Ppi, hG1, hPpi, hf⟩; rcases iha with ⟨G2, Pa, hG2, hPa, ha⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelTy_unique hPpi (.substTy hG hD (.pi hD hP hQ) hθ1)
    obtain rfl := pRelTy_unique hPa (.substTy hG hD hP hθ2)
    exact canCase_eqTm_map_pi_app hG hD hP hQ hθ1 hθ2 hδ hf ha
  | eqTm_map_sigma_fst _ _ _ _ ihA ihB ihδ ihp =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩; rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPsig (.substTy hG hD (.sigma hD hP hQ) hθ1)
    exact canCase_eqTm_map_sigma_fst hG hD hP hQ hθ1 hθ2 hδ hp
  | eqTm_map_sigma_snd _ _ _ _ ihA ihB ihδ ihp =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩; rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPsig (.substTy hG hD (.sigma hD hP hQ) hθ1)
    exact canCase_eqTm_map_sigma_snd hG hD hP hQ hθ1 hθ2 hδ hp
  | eqTm_map_idTy _ _ _ _ _ ihA ihM ihN ihδ ihp =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihM with ⟨D1, P1, hD1, hP1, hM⟩
    rcases ihN with ⟨D2, P2, hD2, hP2, hN⟩; rcases ihδ with ⟨G, D3, hG, hD3, hθ1, hθ2, hδ⟩
    rcases ihp with ⟨G1, Pid, hG1, hPid, hp⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hP hP2
    obtain rfl := pRelTy_unique hPid (.substTy hG hD (.idTy hD hP hM hN) hθ1)
    exact canCase_eqTm_map_idTy hG hD hP hM hN hθ1 hθ2 hδ hp
  | eqTm_map_el _ _ _ ihc ihδ ihM => exact step_eqTm_map_el ihc ihδ ihM
  | eqTm_coeU_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihM =>
    rcases iha with ⟨G, Pua, hG, hPua, ha⟩; rcases ihb with ⟨G1, Pub, hG1, hPub, hb⟩
    rcases ihf with ⟨G2, Pf, hG2, hPf, hf⟩; rcases ihg with ⟨_, _, _, _, hg⟩
    rcases ihfg with ⟨_, _, _, _, hfg⟩; rcases ihgf with ⟨_, _, _, _, hgf⟩
    rcases ihM with ⟨G3, PM, hG3, hPM, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hPua (.univ hG)
    obtain rfl := pRelTy_unique hPub (.univ hG); obtain rfl := pRelTy_unique hPM (.el hG ha)
    exact canCase_eqTm_coeU_ua hG ha hb hPf hf hg.wf hfg.wf hgf.wf hM
  | eqTm_coeU_symm_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihN =>
    rcases iha with ⟨G, Pua, hG, hPua, ha⟩; rcases ihb with ⟨G1, Pub, hG1, hPub, hb⟩
    rcases ihf with ⟨_, _, _, _, hf⟩; rcases ihg with ⟨G2, Pg, hG2, hPg, hg⟩
    rcases ihfg with ⟨_, _, _, _, hfg⟩; rcases ihgf with ⟨_, _, _, _, hgf⟩
    rcases ihN with ⟨G3, PN, hG3, hPN, hN⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hPua (.univ hG)
    obtain rfl := pRelTy_unique hPub (.univ hG); obtain rfl := pRelTy_unique hPN (.el hG hb)
    exact canCase_eqTm_coeU_symm_ua hG ha hb hf.wf hPg hg hfg.wf hgf.wf hN
  | eqTm_boolInd_true _ _ _ ihC iht ihf => exact step_eqTm_boolInd_true ihC iht ihf
  | eqTm_boolInd_false _ _ _ ihC iht ihf => exact step_eqTm_boolInd_false ihC iht ihf
  | eqTm_unit_eta _ ih =>
    rcases ih with ⟨G, Pu, hG, hPu, hM⟩; obtain rfl := pRelTy_unique hPu (.unit hG)
    exact canEqTm_of_left hG (.unit hG) hM (.wfTm_tt (pRelCtx_presented hG).wfCtx)
      (.eqTm_unit_eta hM.wf)
  | eqTm_pi_beta _ _ _ _ ihA ihB ihb iha => exact step_eqTm_pi_beta ihA ihB ihb iha
  | eqTm_pi_eta _ _ _ ihA ihB ihf =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihf with ⟨G1, Ppi, hG1, hPpi, hf⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelTy_unique hPpi (.pi hG hP hQ)
    exact canCase_eqTm_pi_eta hG hP hQ hf
  | eqTm_sigma_beta1 _ _ _ _ ihA ihB iha ihb =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases iha with ⟨G1, P1, hG1, hP1, ha⟩; rcases ihb with ⟨_, _, _, _, hb⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelTy_unique hP hP1
    have hA := (pRelTy_presented hP).wfTy; have hB := (pRelTy_presented hQ).wfTy
    exact canEqTm_of_right hG hP (.wfTm_fst hA hB (.wfTm_pair hA hB ha.wf hb.wf)) ha
      (.eqTm_sigma_beta1 hA hB ha.wf hb.wf)
  | eqTm_sigma_beta2 _ _ _ _ ihA ihB iha ihb => exact step_eqTm_sigma_beta2 ihA ihB iha ihb
  | eqTm_sigma_eta _ _ _ ihA ihB ihp =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihp with ⟨G1, Psig, hG1, hPsig, hp⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelTy_unique hPsig (.sigma hG hP hQ)
    have hA := (pRelTy_presented hP).wfTy; have hB := (pRelTy_presented hQ).wfTy
    exact canEqTm_of_right hG (.sigma hG hP hQ)
      (.wfTm_pair hA hB (.wfTm_fst hA hB hp.wf) (.wfTm_snd hA hB hp.wf)) hp
      (.eqTm_sigma_eta hA hB hp.wf)
  | eqTm_id_eta _ _ _ _ ihA ihM ihN ihp =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihM with ⟨G1, P1, hG1, hP1, hM⟩
    rcases ihN with ⟨G2, P2, hG2, hP2, hN⟩; rcases ihp with ⟨G3, Pid, hG3, hPid, hp⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hP hP1
    obtain rfl := pRelTy_unique hP hP2; obtain rfl := pRelTy_unique hPid (.idTy hG hP hM hN)
    have hA := (pRelTy_presented hP).wfTy
    exact canEqTm_of_right hG (.idTy hG hP hM hN)
      (.wfTm_homIntro hA (.wfTmEq_homElim hA hM.wf hN.wf hp.wf)) hp
      (.eqTm_id_eta hA hM.wf hN.wf hp.wf)
  -- Term Equivalences
  | wfTmEq_refl _ ih =>
    rcases ih with ⟨G, P, hG, hP, hM⟩
    exact ⟨G, P, hG, hP, hM, hM,
      redTmEquiv_refl (pRelCtx_presented hG) (pRelTy_presented hP) hM⟩
  | wfTmEq_symm _ ih =>
    rcases ih with ⟨G, P, hG, hP, h1, h2, hα⟩
    exact ⟨G, P, hG, hP, h2, h1,
      redTmEquiv_symm (pRelCtx_presented hG) (pRelTy_presented hP) h1.wf h2.wf hα⟩
  | wfTmEq_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, P, hG, hP, h1, _, hα1⟩; rcases ih2 with ⟨G1, P1, hG1, hP1, _, h3, hα2⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hP hP1
    exact ⟨G, P, hG, hP, h1, h3,
      redTmEquiv_trans (pRelCtx_presented hG) (pRelTy_presented hP) h1.wf h3.wf hα1 hα2⟩
  | wfTmEq_substTmEq _ _ _ ihθ ihA ihα => exact step_wfTmEq_substTmEq ihθ ihA ihα
  | wfTmEq_resp _ _ _ ihA ihM ihδ => exact step_wfTmEq_resp ihA ihM ihδ
  | wfTmEq_mapEq _ _ _ ihA ihδ ihα => exact step_wfTmEq_mapEq ihA ihδ ihα
  | wfTmEq_qEq _ _ ihA ihδ => exact step_wfTmEq_qEq ihA ihδ
  | wfTmEq_funext _ _ _ _ _ ihA ihB ihf1 ihf2 ihα => exact step_wfTmEq_funext ihA ihB ihf1 ihf2 ihα
  | wfTmEq_appEq _ _ _ _ ihA ihB ihα ihβ => exact step_wfTmEq_appEq ihA ihB ihα ihβ
  | wfTmEq_pairEq _ _ _ _ _ _ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact step_wfTmEq_pairEq ihA ihB ihα ihb1 ihb2 ihβ
  | wfTmEq_fstEq _ _ _ ihA ihB ihα => exact step_wfTmEq_fstEq ihA ihB ihα
  | wfTmEq_sndEq _ _ _ ihA ihB ihα => exact step_wfTmEq_sndEq ihA ihB ihα
  | wfTmEq_homElim _ _ _ _ ihA ihM ihN ihp =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihM with ⟨G1, P1, hG1, hP1, hM⟩
    rcases ihN with ⟨G2, P2, hG2, hP2, hN⟩; rcases ihp with ⟨G3, Pid, hG3, hPid, hp⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hP hP1
    obtain rfl := pRelTy_unique hP hP2; obtain rfl := pRelTy_unique hPid (.idTy hG hP hM hN)
    exact ⟨G, P, hG, hP, hM, hN,
      redTmEquiv_homElim (pRelCtx_presented hG) (pRelTy_presented hP) hM.wf hN.wf hp⟩
  | wfTmEq_ua _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf =>
    exact step_wfTmEq_ua iha ihb ihf ihg ihfg ihgf
  | wfTmEq_conv _ hΓ hA hM1 hM2 ihα ihΓ ihA ih1 ih2 =>
    exact step_wfTmEq_conv hΓ hA hM1 hM2 ihα ihΓ ihA ih1 ih2
  | eqTmEq_refl _ ih =>
    rcases ih with ⟨G, P, hG, hP, h1, h2, hα⟩; exact ⟨G, P, hG, hP, h1, h2, hα, hα⟩
  | eqTmEq_symm _ ih =>
    rcases ih with ⟨G, P, hG, hP, h1, h2, ha1, ha2⟩; exact ⟨G, P, hG, hP, h1, h2, ha2, ha1⟩
  | eqTmEq_trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨G, P, hG, hP, h1, h2, ha1, _⟩
    rcases ih2 with ⟨G', P', hG', hP', _, _, _, ha3⟩
    obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelTy_unique hP hP'
    exact ⟨G, P, hG, hP, h1, h2, ha1, ha3⟩
  | eqTmEq_conv _ hΓ hA hM1 hM2 ihα ihΓ ihA ih1 ih2 =>
    exact step_eqTmEq_conv hΓ hA hM1 hM2 ihα ihΓ ihA ih1 ih2
  | eqTmEq_refl_cong hM ih => exact step_eqTmEq_refl_cong hM ih
  | eqTmEq_symm_cong hα ih =>
    rcases ih with ⟨G, P, hG, hP, h1, h2, ha1, ha2⟩
    exact canEqTmEq_of_left hG hP h2 h1
      (redTmEquiv_symm (pRelCtx_presented hG) (pRelTy_presented hP) h1.wf h2.wf ha1)
      (.wfTmEq_symm ha2.wf) (.eqTmEq_symm_cong hα)
  | eqTmEq_trans_cong hM hα1 hα2 ihM ih1 ih2 => exact step_eqTmEq_trans_cong hM hα1 hα2 ihM ih1 ih2
  | eqTmEq_substTmEq_cong hΔ hA hM1 hM2 hθ hα ihΔ ihA ihM1 ihM2 ihθ ihα =>
    exact step_eqTmEq_substTmEq_cong hΔ hA hM1 hM2 hθ hα ihΔ ihA ihM1 ihM2 ihθ ihα
  | eqTmEq_resp_cong hΔ hA hM hδ ihΔ ihA ihM ihδ =>
    rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D1, P, hD1', hP1, hP2⟩
    rcases ihM with ⟨D2, P1, hD1'', hP1', hM1, hM2⟩
    rcases ihδ with ⟨G, D3, hG, hD1''', hθ1, hθ2, hd1, hd2⟩
    obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
    obtain rfl := pRelCtx_unique hD1 hD1'''; obtain rfl := pRelTy_unique hP1 hP1'
    exact canCase_eqTmEq_resp_cong hG hD1 hP1 (pRelTy_presented hP2).wfTy hΔ hA
      hM1 hM2.wf hM hθ1 hθ2 hd1 hd2.wf hδ
  | eqTmEq_mapEq_cong hΔ hA hδ hM1 hM2 hα ihΔ ihA ihδ ihM1 ihM2 ihα =>
    exact step_eqTmEq_mapEq_cong hΔ hA hδ hM1 hM2 hα ihΔ ihA ihδ ihM1 ihM2 ihα
  | eqTmEq_qEq_cong hΔ hA hδ ihΔ ihA ihδ =>
    rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D1, P, hD1', hP1, hP2⟩
    rcases ihδ with ⟨G, Dext, hG, hDext, hθ1, hθ2, hd1, hd2⟩
    obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hDext (.ext hD1 hP1)
    exact canCase_eqTmEq_qEq_cong hG hD1 hP1 (pRelTy_presented hP2).wfTy hΔ hA hθ1 hθ2 hd1 hd2.wf hδ
  | eqTmEq_funext_cong hA hB hf1 hf2 hα ihA ihB ihf1 ihf2 ihα =>
    exact step_eqTmEq_funext_cong hA hB hf1 hf2 hα ihA ihB ihf1 ihf2 ihα
  | eqTmEq_appEq_cong hA hB hf1 hf2 ha1 ha2 hα hβ ihA ihB ihf1 ihf2 iha1 iha2 ihα ihβ =>
    exact step_eqTmEq_appEq_cong hA hB hf1 hf2 ha1 ha2 hα hβ ihA ihB ihf1 ihf2 iha1 iha2 ihα ihβ
  | eqTmEq_pairEq_cong hA hB ha1 ha2 hα hb1 hb2 hβ ihA ihB iha1 iha2 ihα ihb1 ihb2 ihβ =>
    exact step_eqTmEq_pairEq_cong hA hB ha1 ha2 hα hb1 hb2 hβ ihA ihB iha1 iha2 ihα ihb1 ihb2 ihβ
  | eqTmEq_fstEq_cong hA hB hp1 hp2 hα ihA ihB ihp1 ihp2 ihα =>
    exact step_eqTmEq_fstEq_cong hA hB hp1 hp2 hα ihA ihB ihp1 ihp2 ihα
  | eqTmEq_sndEq_cong hA hB hp1 hp2 hα ihA ihB ihp1 ihp2 ihα =>
    exact step_eqTmEq_sndEq_cong hA hB hp1 hp2 hα ihA ihB ihp1 ihp2 ihα
  | eqTmEq_homElim_cong hA hM hN hp ihA ihM ihN ihp =>
    exact step_eqTmEq_homElim_cong hA hM hN hp ihA ihM ihN ihp
  | eqTmEq_id_trans _ ih =>
    rcases ih with ⟨G, P, hG, hP, h1, h2, hα⟩
    exact canEqTmEq_of_right hG hP h1 h2 (.wfTmEq_trans (.wfTmEq_refl h1.wf) hα.wf) hα
      (.eqTmEq_id_trans hα.wf)
  | eqTmEq_trans_id _ ih =>
    rcases ih with ⟨G, P, hG, hP, h1, h2, hα⟩
    exact canEqTmEq_of_right hG hP h1 h2 (.wfTmEq_trans hα.wf (.wfTmEq_refl h2.wf)) hα
      (.eqTmEq_trans_id hα.wf)
  | eqTmEq_trans_assoc _ _ _ ih1 ih2 ih3 => exact step_eqTmEq_trans_assoc ih1 ih2 ih3
  | eqTmEq_symm_trans _ ih =>
    rcases ih with ⟨G, P, hG, hP, _, h2, hα⟩
    exact canEqTmEq_of_right hG hP h2 h2 (.wfTmEq_trans (.wfTmEq_symm hα.wf) hα.wf)
      (redTmEquiv_refl (pRelCtx_presented hG) (pRelTy_presented hP) h2) (.eqTmEq_symm_trans hα.wf)
  | eqTmEq_trans_symm _ ih =>
    rcases ih with ⟨G, P, hG, hP, h1, _, hα⟩
    exact canEqTmEq_of_right hG hP h1 h1 (.wfTmEq_trans hα.wf (.wfTmEq_symm hα.wf))
      (redTmEquiv_refl (pRelCtx_presented hG) (pRelTy_presented hP) h1) (.eqTmEq_trans_symm hα.wf)
  | eqTmEq_substTmEq_id _ _ ihA ihα => exact step_eqTmEq_substTmEq_id ihA ihα
  | eqTmEq_substTmEq_comp _ _ _ _ ih1 ih2 ihA ihα =>
    rcases ih1 with ⟨G, D, hG, hD, h1⟩; rcases ih2 with ⟨D1, X, hD1, hX, h2⟩
    rcases ihA with ⟨X1, P, hX1, hP⟩; rcases ihα with ⟨X2, P1, hX2, hP1, hM1, hM2, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hX hX1
    obtain rfl := pRelCtx_unique hX hX2; obtain rfl := pRelTy_unique hP hP1
    exact canCase_eqTmEq_substTmEq_comp hG hD hX hP h1 h2 hM1 hM2 hα
  | eqTmEq_substTmEq_refl _ _ _ ihθ ihA ihM => exact step_eqTmEq_substTmEq_refl ihθ ihA ihM
  | eqTmEq_substTmEq_trans _ _ _ _ ihθ ihA ih1 ih2 =>
    exact step_eqTmEq_substTmEq_trans ihθ ihA ih1 ih2
  | eqTmEq_mapEq_refl_sub _ _ _ ihθ ihA ihα => exact step_eqTmEq_mapEq_refl_sub ihθ ihA ihα
  | eqTmEq_mapEq_refl_tm _ _ _ ihA ihδ ihM => exact step_eqTmEq_mapEq_refl_tm ihA ihδ ihM
  | eqTmEq_mapEq_trans_tm _ _ _ _ ihA ihδ ih1 ih2 =>
    exact step_eqTmEq_mapEq_trans_tm ihA ihδ ih1 ih2
  | eqTmEq_mapEq_trans_sub _ _ _ _ ihA ih1 ih2 ihα =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ih1 with ⟨G, D1, hG, hD1, hθ1, _, hd1⟩
    rcases ih2 with ⟨G1, D2, hG1, hD2, _, hθ3, hd2⟩
    rcases ihα with ⟨G2, Pm, hG2, hPm, h1, h2, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
    exact canCase_eqTmEq_mapEq_trans_sub hG hD hP hθ1 hθ3 hd1 hd2 h1 h2 hα
  | eqTmEq_mapEq_bool _ _ ihδ ihα => exact step_eqTmEq_mapEq_bool ihδ ihα
  | eqTmEq_mapEq_unit _ _ ihδ ihα => exact step_eqTmEq_mapEq_unit ihδ ihα
  | eqTmEq_mapEq_univ _ _ ihδ ihα => exact step_eqTmEq_mapEq_univ ihδ ihα
  | eqTmEq_mapEq_el _ _ _ ihc ihδ ihα => exact step_eqTmEq_mapEq_el ihc ihδ ihα
  | eqTmEq_coeUEq_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihβ =>
    exact step_eqTmEq_coeUEq_ua iha ihb ihf ihg ihfg ihgf ihβ
  | eqTmEq_coeUEq_symm_ua _ _ _ _ _ _ _ iha ihb ihf ihg ihfg ihgf ihβ =>
    exact step_eqTmEq_coeUEq_symm_ua iha ihb ihf ihg ihfg ihgf ihβ
  | eqTmEq_resp_refl _ _ _ ihθ ihA ihM => exact step_eqTmEq_resp_refl ihθ ihA ihM
  | eqTmEq_resp_trans _ _ _ _ ihA ihM ih1 ih2 =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihM with ⟨D1, P1, hD1, hP1, hM⟩
    rcases ih1 with ⟨G, D2, hG, hD2, hθ1, _, hd1⟩; rcases ih2 with ⟨G1, D3, hG1, hD3, _, hθ3, hd2⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hP hP1
    exact canCase_eqTmEq_resp_trans hG hD hP hM hθ1 hθ3 hd1 hd2
  | eqTmEq_resp_subst _ _ _ _ ihσ ihA ihM ihδ =>
    rcases ihσ with ⟨D, X, hD, hX, hσ⟩; rcases ihA with ⟨X1, P, hX1, hP⟩
    rcases ihM with ⟨X2, P1, hX2, hP1, hM⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hX hX1; obtain rfl := pRelCtx_unique hX hX2
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hP hP1
    exact canCase_eqTmEq_resp_subst hG hD hX hP hσ hM hθ1 hθ2 hδ
  | eqTmEq_resp_q _ _ ihA ihδ =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, Dext, hG, hDext, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    exact canCase_eqTmEq_resp_q hG hD hP hθ1 hθ2 hδ
  | eqTmEq_resp_nat _ _ _ ihA ihα ihδ => exact step_eqTmEq_resp_nat ihA ihα ihδ
  | eqTmEq_qEq_extEq _ _ _ _ _ ihA ihδ ihM1 ihM2 ihα =>
    exact step_eqTmEq_qEq_extEq ihA ihδ ihM1 ihM2 ihα
  | eqTmEq_appEq_funext _ _ _ _ _ _ ihA ihB ihf1 ihf2 ihα iha =>
    exact step_eqTmEq_appEq_funext ihA ihB ihf1 ihf2 ihα iha
  | eqTmEq_appEq_refl_lam _ _ _ _ ihA ihB ihb ihβ =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ihb with ⟨Gext1, Q1, hGext1, hQ1, hb⟩; rcases ihβ with ⟨G1, P1, hG1, hP1, ha1, ha2, hβ⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelCtx_unique hGext1 (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
    obtain rfl := pRelTy_unique hQ hQ1
    exact canCase_eqTmEq_appEq_refl_lam hG hP hQ hb ha1 ha2 hβ
  | eqTmEq_fstEq_pairEq _ _ _ _ _ _ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact step_eqTmEq_fstEq_pairEq ihA ihB ihα ihb1 ihb2 ihβ
  | eqTmEq_sndEq_pairEq _ _ _ _ _ _ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact step_eqTmEq_sndEq_pairEq ihA ihB ihα ihb1 ihb2 ihβ
  | eqTmEq_homElim_homIntro _ _ ihA ihα =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihα with ⟨G1, P1, hG1, hP1, hM, hN, hα⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hP hP1
    have hA := (pRelTy_presented hP).wfTy
    exact canEqTmEq_of_right hG hP hM hN
      (.wfTmEq_homElim hA hM.wf hN.wf (.wfTm_homIntro hA hα.wf)) hα
      (.eqTmEq_homElim_homIntro hA hα.wf)
  | eqTmEq_unit_uniq _ ih =>
    rcases ih with ⟨G, Pu, hG, hPu, h1, h2, hα⟩; obtain rfl := pRelTy_unique hPu (.unit hG)
    have hGp := pRelCtx_presented hG; have htt := redTm_tt hGp
    exact canEqTmEq_of_right hG (.unit hG) htt htt
      (.wfTmEq_conv hα.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_refl (.wfTy_unit hGp.wfCtx))
        (.eqTm_unit_eta h1.wf) (.eqTm_unit_eta h2.wf))
      (redTmEquiv_refl hGp (presentedByTyFamily_unit hGp) htt) (.eqTmEq_unit_uniq hα.wf)
  | eqTmEq_substTmEq_symm _ _ _ ihθ ihA ihα => exact step_eqTmEq_substTmEq_symm ihθ ihA ihα
  | eqTmEq_mapEq_substTy _ _ _ _ ihσ ihA ihδ ihα =>
    rcases ihσ with ⟨D, X, hD, hX, hσ⟩; rcases ihA with ⟨X1, P, hX1, hP⟩
    rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩; rcases ihα with ⟨G1, Pm, hG1, hPm, h1, h2, hα⟩
    obtain rfl := pRelCtx_unique hX hX1; obtain rfl := pRelCtx_unique hD hD1
    obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPm
      (.substTy hG hX hP (redSub_comp (pRelCtx_presented hG) (pRelCtx_presented hX) hθ1 hσ))
    exact canCase_eqTmEq_mapEq_substTy hG hD hX hP hσ hθ1 hθ2 hδ h1 h2 hα
  | eqTmEq_resp_subst_left _ _ _ _ ihσ ihA ihM ihδ =>
    rcases ihσ with ⟨G', G, hG', hG, hσ⟩; rcases ihA with ⟨D, P, hD, hP⟩
    rcases ihM with ⟨D1, P1, hD1, hP1, hM⟩; rcases ihδ with ⟨G1, D2, hG1, hD2, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hD hD1
    obtain rfl := pRelCtx_unique hD hD2; obtain rfl := pRelTy_unique hP hP1
    exact canCase_eqTmEq_resp_subst_left hG' hG hD hP hσ hM hθ1 hθ2 hδ
  | eqTmEq_mapEq_subst _ _ _ _ ihσ ihA ihδ ihα =>
    rcases ihσ with ⟨G', G, hG', hG, hσ⟩; rcases ihA with ⟨D, P, hD, hP⟩
    rcases ihδ with ⟨G1, D1, hG1, hD1, hθ1, hθ2, hδ⟩
    rcases ihα with ⟨G2, Pm, hG2, hPm, h1, h2, hα⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
    exact canCase_eqTmEq_mapEq_subst hG' hG hD hP hσ hθ1 hθ2 hδ h1 h2 hα
  | eqTmEq_qEq_subst _ _ _ ihσ ihA ihδ =>
    rcases ihσ with ⟨G', G, hG', hG, hσ⟩; rcases ihA with ⟨D, P, hD, hP⟩
    rcases ihδ with ⟨G1, Dext, hG1, hDext, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    exact canCase_eqTmEq_qEq_subst hG' hG hD hP hσ hθ1 hθ2 hδ
  | eqTmEq_funext_subst _ _ _ _ _ _ ihθ ihA ihB ihf1 ihf2 ihα =>
    exact step_eqTmEq_funext_subst ihθ ihA ihB ihf1 ihf2 ihα
  | eqTmEq_appEq_subst _ _ _ _ _ ihθ ihA ihB ihα ihβ =>
    exact step_eqTmEq_appEq_subst ihθ ihA ihB ihα ihβ
  | eqTmEq_pairEq_subst _ _ _ _ _ _ _ ihθ ihA ihB ihα ihb1 ihb2 ihβ =>
    exact step_eqTmEq_pairEq_subst ihθ ihA ihB ihα ihb1 ihb2 ihβ
  | eqTmEq_fstEq_subst _ _ _ _ ihθ ihA ihB ihα =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihα with ⟨D2, Psig, hD2, hPsig, hp1, hp2, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hDext (.ext hD hP); obtain rfl := pRelTy_unique hPsig (.sigma hD
      hP hQ)
    exact canCase_eqTmEq_fstEq_subst hG hD hP hQ hθ hp1 hp2 hα
  | eqTmEq_sndEq_subst _ _ _ _ ihθ ihA ihB ihα =>
    rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
    rcases ihB with ⟨Dext, Q, hDext, hQ⟩; rcases ihα with ⟨D2, Psig, hD2, hPsig, hp1, hp2, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hDext (.ext hD hP); obtain rfl := pRelTy_unique hPsig (.sigma hD
      hP hQ)
    exact canCase_eqTmEq_sndEq_subst hG hD hP hQ hθ hp1 hp2 hα
  | eqTmEq_homElim_subst _ _ _ _ _ ihθ ihA ihM ihN ihp =>
    exact step_eqTmEq_homElim_subst ihθ ihA ihM ihN ihp
  | eqTmEq_ua_subst _ _ _ _ _ _ _ ihθ iha ihb ihf ihg ihfg ihgf =>
    exact step_eqTmEq_ua_subst ihθ iha ihb ihf ihg ihfg ihgf
  | eqTmEq_resp_map _ _ _ _ ihγ ihA ihδ ihM =>
    rcases ihγ with ⟨G', G, hG', hG, hσ1, hσ2, hγ⟩; rcases ihA with ⟨D, P, hD, hP⟩
    rcases ihδ with ⟨G1, D1, hG1, hD1, hθ1, hθ2, hδ⟩; rcases ihM with ⟨G2, Pm, hG2, hPm, hM⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
    exact canCase_eqTmEq_resp_map hG' hG hD hP hσ1 hσ2 hγ hθ1 hθ2 hδ hM
  | eqTmEq_resp_true _ ih => exact step_eqTmEq_resp_true ih
  | eqTmEq_resp_false _ ih => exact step_eqTmEq_resp_false ih
  | eqTmEq_resp_boolCode _ ih => exact step_eqTmEq_resp_boolCode ih
  | eqTmEq_resp_unitCode _ ih => exact step_eqTmEq_resp_unitCode ih
  | eqTmEq_resp_boolInd_true _ _ _ _ _ hb1 hb2 hresp ihδ ihC iht ihf ihb _ _ _ =>
    exact step_eqTmEq_resp_boolInd_true hb1 hb2 hresp ihδ ihC iht ihf ihb
  | eqTmEq_resp_boolInd_false _ _ _ _ _ hb1 hb2 hresp ihδ ihC iht ihf ihb _ _ _ =>
    exact step_eqTmEq_resp_boolInd_false hb1 hb2 hresp ihδ ihC iht ihf ihb
  | eqTmEq_resp_homIntro _ _ _ ihA ihα ihδ =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihα with ⟨D1, P1, hD1, hP1, hM, hN, hα⟩
    rcases ihδ with ⟨G, D2, hG, hD2, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelTy_unique hP hP1
    exact canCase_eqTmEq_resp_homIntro hG hD hP hM hN hα hθ1 hθ2 hδ
  | eqTmEq_appEq_refl _ _ _ _ ihA ihB ihf iha => exact step_eqTmEq_appEq_refl ihA ihB ihf iha
  | eqTmEq_appEq_trans _ _ _ _ _ _ ihA ihB ihα1 ihα2 ihβ1 ihβ2 =>
    exact step_eqTmEq_appEq_trans ihA ihB ihα1 ihα2 ihβ1 ihβ2
  | eqTmEq_appEq_mapEq_pi _ _ _ _ _ ihA ihB ihδ ihα ihβ =>
    exact step_eqTmEq_appEq_mapEq_pi ihA ihB ihδ ihα ihβ
  | eqTmEq_appEq_resp_lam _ _ _ _ _ ihA ihB ihb ihδ iha =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihb with ⟨Dext1, Q1, hDext1, hQ1, hb⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
    rcases iha with ⟨G1, Pa, hG1, hPa, ha⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hDext1 (.ext hD hP); obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hQ hQ1; obtain rfl := pRelTy_unique hPa (.substTy hG hD hP hθ2)
    exact canCase_eqTmEq_appEq_resp_lam hG hD hP hQ hb hθ1 hθ2 hδ ha
  | eqTmEq_fstEq_refl _ _ _ ihA ihB ihp => exact step_eqTmEq_fstEq_refl ihA ihB ihp
  | eqTmEq_fstEq_trans _ _ _ _ ihA ihB ih1 ih2 => exact step_eqTmEq_fstEq_trans ihA ihB ih1 ih2
  | eqTmEq_sndEq_refl _ _ _ ihA ihB ihp => exact step_eqTmEq_sndEq_refl ihA ihB ihp
  | eqTmEq_sndEq_trans _ _ _ _ ihA ihB ih1 ih2 =>
    rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
    rcases ih1 with ⟨G1, Ps1, hG1, hPs1, hp1, hp2, ha1⟩
    rcases ih2 with ⟨G2, Ps2, hG2, hPs2, _, hp3, ha2⟩
    obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
    obtain rfl := pRelCtx_unique hGext (.ext hG hP)
    obtain rfl := pRelTy_unique hPs1 (.sigma hG hP hQ); obtain rfl := pRelTy_unique hPs2 (.sigma hG
      hP hQ)
    exact canCase_eqTmEq_sndEq_trans hG hP hQ hp1 hp2 hp3 ha1 ha2
  | eqTmEq_fstEq_mapEq_sigma _ _ _ _ ihA ihB ihδ ihα =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
    rcases ihα with ⟨G1, Psig, hG1, hPsig, hp1, hp2, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPsig (.substTy hG hD (.sigma hD hP hQ) hθ1)
    exact canCase_eqTmEq_fstEq_mapEq_sigma hG hD hP hQ hθ1 hθ2 hδ hp1 hp2 hα
  | eqTmEq_sndEq_mapEq_sigma _ _ _ _ ihA ihB ihδ ihα =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
    rcases ihα with ⟨G1, Psig, hG1, hPsig, hp1, hp2, hα⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelCtx_unique hG hG1
    obtain rfl := pRelTy_unique hPsig (.substTy hG hD (.sigma hD hP hQ) hθ1)
    exact canCase_eqTmEq_sndEq_mapEq_sigma hG hD hP hQ hθ1 hθ2 hδ hp1 hp2 hα
  | eqTmEq_resp_app _ _ _ _ _ ihA ihB ihf iha ihδ =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihf with ⟨D1, Ppi, hD1, hPpi, hf⟩; rcases iha with ⟨D2, P1, hD2, hP1, ha⟩
    rcases ihδ with ⟨G, D3, hG, hD3, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
    obtain rfl := pRelTy_unique hP hP1; obtain rfl := pRelTy_unique hPpi (.pi hD hP hQ)
    exact canCase_eqTmEq_resp_app hG hD hP hQ hf ha hθ1 hθ2 hδ
  | eqTmEq_resp_fst _ _ _ _ ihA ihB ihp ihδ =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihp with ⟨D1, Psig, hD1, hPsig, hp⟩; rcases ihδ with ⟨G, D2, hG, hD2, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hDext (.ext hD hP); obtain rfl := pRelTy_unique hPsig (.sigma hD
      hP hQ)
    exact canCase_eqTmEq_resp_fst hG hD hP hQ hp hθ1 hθ2 hδ
  | eqTmEq_resp_snd _ _ _ _ ihA ihB ihp ihδ =>
    rcases ihA with ⟨D, P, hD, hP⟩; rcases ihB with ⟨Dext, Q, hDext, hQ⟩
    rcases ihp with ⟨D1, Psig, hD1, hPsig, hp⟩; rcases ihδ with ⟨G, D2, hG, hD2, hθ1, hθ2, hδ⟩
    obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
    obtain rfl := pRelCtx_unique hDext (.ext hD hP); obtain rfl := pRelTy_unique hPsig (.sigma hD
      hP hQ)
    exact canCase_eqTmEq_resp_snd hG hD hP hQ hp hθ1 hθ2 hδ

end

end Papers.arxiv_2308_09621
