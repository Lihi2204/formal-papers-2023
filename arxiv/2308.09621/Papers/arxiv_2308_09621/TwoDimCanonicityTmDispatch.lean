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
import Papers.arxiv_2308_09621.TwoDimCanonicityCongCases

/-!
# Canonicity Induction Dispatch Steps for Substitutions, Types, and Terms

Provides `CanProp`-level dispatch steps for the substitution, substitution-equivalence,
type, and term rules of Theorem 27 (`arXiv:2308.09621`, `main.tex:1137-1155`).

## Main results

* `step_*` dispatch theorems consumed by `TwoDimCanonicityInduction.canonicity_induction`.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Induction dispatch step for `Judge.eqSub_ext_cong`. -/
theorem step_eqSub_ext_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ M₁ M₂}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hA : Judge (.eqTy Δ₁ A₁ A₂))
    (hθ : Judge (.eqSub Γ θ₁ θ₂ Δ₁))
    (hM : Judge (.eqTm Γ M₁ M₂ (.substTy Δ₁ A₁ θ₁)))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ihA : CanProp (.eqTy Δ₁ A₁ A₂))
    (ihθ : CanProp (.eqSub Γ θ₁ θ₂ Δ₁))
    (ihM : CanProp (.eqTm Γ M₁ M₂ (.substTy Δ₁ A₁ θ₁)))
    : CanProp (.eqSub Γ (.ext Δ₁ A₁ θ₁ M₁) (.ext Δ₂ A₂ θ₂ M₂) (.ext Δ₁ A₁)) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D', P, hD1', hP1, hP2⟩
  rcases ihθ with ⟨G, D'', hG, hD1'', hθ1, hθ2⟩
  rcases ihM with ⟨G', Pm, hG', hPm, hM1, hM2⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  obtain rfl := pRelCtx_unique hG hG'; obtain rfl := pRelTy_unique hPm (.substTy hG hD1 hP1 hθ1)
  have hGp := pRelCtx_presented hG; have hDp1 := pRelCtx_presented hD1
  have hPp1 := pRelTy_presented hP1; have hPp2 := pRelTy_presented hP2
  exact canEqSub_of_left hG (.ext hD1 hP1) (redSub_ext hGp hDp1 hPp1 hθ1 hM1)
    (.wfSub_conv (.wfSub_ext (.wfSub_conv hθ2.wf (.eqCtx_refl hGp.wfCtx) hΔ)
        (.wfTy_conv hPp2.wfTy hΔ)
        (.wfTm_conv hM2.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_cong hΔ hθ hA)))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_symm (.eqCtx_ext hΔ hA)))
    (.eqSub_ext_cong hΔ hA hθ hM)

/-- Induction dispatch step for `Judge.eqSub_ext_eta`. -/
theorem step_eqSub_ext_eta {Γ Δ A θ}
    (ihA : CanProp (.wfTy Δ A))
    (ihθ : CanProp (.wfSub Γ θ (.ext Δ A)))
    : CanProp (.eqSub Γ (.ext Δ A (.comp (.ext Δ A) θ (.wk Δ A)) (.substTm (.ext Δ A) (.substTy Δ A
      (.wk Δ A)) (.q Δ A) θ)) θ (.ext Δ A)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihθ with ⟨G, Dext, hG, hDext, hθ⟩
  obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hA := (pRelTy_presented hP).wfTy
  exact canEqSub_of_right hG (.ext hD hP)
    (.wfSub_ext (.wfSub_comp hθ.wf (.wfSub_wk hDp.wfCtx hA)) hA
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_substTy (.wfSub_wk hDp.wfCtx hA) hA)
        (.wfTm_q hDp.wfCtx hA)) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_substTy_comp hθ.wf (.wfSub_wk hDp.wfCtx hA) hA)))
    hθ (.eqSub_ext_eta hA hθ.wf)

/-- Induction dispatch step for `Judge.eqSub_ext_comp`. -/
theorem step_eqSub_ext_comp {Γ' Γ Δ A σ θ M}
    (ihσ : CanProp (.wfSub Γ' σ Γ))
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Γ M (.substTy Δ A θ)))
    : CanProp (.eqSub Γ' (.comp Γ σ (.ext Δ A θ M)) (.ext Δ A (.comp Γ σ θ) (.substTm Γ (.substTy Δ
      A θ) M σ)) (.ext Δ A)) := by
  rcases ihσ with ⟨G', G, hG', hG, hσ⟩; rcases ihθ with ⟨G1, D, hG1, hD, hθ⟩
  rcases ihA with ⟨D1, P, hD1, hP⟩; rcases ihM with ⟨G2, Pm, hG2, hPm, hM⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP
  exact canEqSub_of_left hG' (.ext hD hP)
    (redSub_comp hGp' (presentedByCtx_ext hDp hPp) hσ (redSub_ext hGp hDp hPp hθ hM))
    (.wfSub_ext (.wfSub_comp hσ.wf hθ.wf) hPp.wfTy
      (.wfTm_conv (.wfTm_substTm hσ.wf (.wfTy_substTy hθ.wf hPp.wfTy) hM.wf)
        (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ.wf hPp.wfTy)))
    (.eqSub_ext_comp hσ.wf hθ.wf hPp.wfTy hM.wf)

/-- Induction dispatch step for `Judge.eqSubEq_conv`. -/
theorem step_eqSubEq_conv {Γ₁ Γ₂ Δ₁ Δ₂ θ₁ θ₁' θ₂ θ₂' δ₁ δ₂}
    (hΓ : Judge (.eqCtx Γ₁ Γ₂))
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hθ1 : Judge (.eqSub Γ₁ θ₁ θ₁' Δ₁))
    (hθ2 : Judge (.eqSub Γ₁ θ₂ θ₂' Δ₁))
    (ihδ : CanProp (.eqSubEq Γ₁ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (ihΓ : CanProp (.eqCtx Γ₁ Γ₂))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ih1 : CanProp (.eqSub Γ₁ θ₁ θ₁' Δ₁))
    (ih2 : CanProp (.eqSub Γ₁ θ₂ θ₂' Δ₁))
    : CanProp (.eqSubEq Γ₂ δ₁ δ₂ θ₁' θ₂' Δ₂) := by
  rcases ihδ with ⟨G, D, hG1, hD1, _, _, hd1, hd2⟩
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
    redSubEquiv_of_eq hGp1 hDp1 hGp2.wfCtx hΓ hΔ h1c.wf h2c.wf hθ1 hθ2 hd1
      (.wfSubEq_conv hd1.wf hΓ hΔ hθ1 hθ2) (.eqSubEq_refl hd1.wf),
    redSubEquiv_of_eq hGp1 hDp1 hGp2.wfCtx hΓ hΔ h1c.wf h2c.wf hθ1 hθ2 hd2
      (.wfSubEq_conv hd2.wf hΓ hΔ hθ1 hθ2) (.eqSubEq_refl hd2.wf)⟩

/-- Induction dispatch step for `Judge.eqSubEq_trans_cong`. -/
theorem step_eqSubEq_trans_cong {Γ Δ θ₁ θ₂ θ₂' θ₃ δ₁ δ₁' δ₂ δ₂'}
    (hθ : Judge (.eqSub Γ θ₂ θ₂' Δ))
    (hδ1 : Judge (.eqSubEq Γ δ₁ δ₁' θ₁ θ₂ Δ))
    (hδ2 : Judge (.eqSubEq Γ δ₂ δ₂' θ₂ θ₃ Δ))
    (ihθ : CanProp (.eqSub Γ θ₂ θ₂' Δ))
    (ih1 : CanProp (.eqSubEq Γ δ₁ δ₁' θ₁ θ₂ Δ))
    (ih2 : CanProp (.eqSubEq Γ δ₂ δ₂' θ₂ θ₃ Δ))
    : CanProp (.eqSubEq Γ (.trans θ₂ δ₁ δ₂) (.trans θ₂' δ₁' δ₂') θ₁ θ₃ Δ) := by
  rcases ihθ with ⟨G, D, hG, hD, _, _⟩
  rcases ih1 with ⟨G1, D1, hG1, hD1, hθ1, _, hd1, hd1'⟩
  rcases ih2 with ⟨G2, D2, hG2, hD2, _, hθ3, hd2, hd2'⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hD hD1
  obtain rfl := pRelCtx_unique hG hG2; obtain rfl := pRelCtx_unique hD hD2
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  exact canEqSubEq_of_left hG hD hθ1 hθ3 (redSubEquiv_trans hGp hDp hθ1.wf hθ3.wf hd1 hd2)
    (.wfSubEq_trans (.wfSubEq_conv hd1'.wf (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
        (.eqSub_refl hθ1.wf) hθ)
      (.wfSubEq_conv hd2'.wf (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx) hθ
        (.eqSub_refl hθ3.wf))) (.eqSubEq_trans_cong hθ hδ1 hδ2)

/-- Induction dispatch step for `Judge.eqSubEq_compEq_cong`. -/
theorem step_eqSubEq_compEq_cong {Γ Δ₁ Δ₂ Ξ θ₁ θ₂ σ₁ σ₂ δ₁ δ₁' δ₂ δ₂'}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hδ1 : Judge (.eqSubEq Γ δ₁ δ₁' θ₁ θ₂ Δ₁))
    (hδ2 : Judge (.eqSubEq Δ₁ δ₂ δ₂' σ₁ σ₂ Ξ))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ih1 : CanProp (.eqSubEq Γ δ₁ δ₁' θ₁ θ₂ Δ₁))
    (ih2 : CanProp (.eqSubEq Δ₁ δ₂ δ₂' σ₁ σ₂ Ξ))
    : CanProp (.eqSubEq Γ (.compEq Δ₁ δ₁ δ₂) (.compEq Δ₂ δ₁' δ₂') (.comp Δ₁ θ₁ σ₁) (.comp Δ₁ θ₂ σ₂)
      Ξ) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ih1 with ⟨G, D', hG, hD1', hθ1, hθ2, hd1, hd1'⟩
  rcases ih2 with ⟨D'', X, hD1'', hX, hσ1, hσ2, hd2, hd2'⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
  exact canEqSubEq_of_left hG hX (redSub_comp hGp hXp hθ1 hσ1) (redSub_comp hGp hXp hθ2 hσ2)
    (redSubEquiv_compEq hGp hXp hθ1.wf hθ2.wf hσ1.wf hσ2.wf hd1 hd2)
    (.wfSubEq_conv (.wfSubEq_compEq
        (.wfSubEq_conv hd1'.wf (.eqCtx_refl hGp.wfCtx) hΔ (.eqSub_refl hθ1.wf) (.eqSub_refl hθ2.wf))
        (.wfSubEq_conv hd2'.wf hΔ (.eqCtx_refl hXp.wfCtx) (.eqSub_refl hσ1.wf) (.eqSub_refl
      hσ2.wf)))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hXp.wfCtx)
      (.eqSub_symm (.eqSub_comp_cong hΔ (.eqSub_refl hθ1.wf) (.eqSub_refl hσ1.wf)))
      (.eqSub_symm (.eqSub_comp_cong hΔ (.eqSub_refl hθ2.wf) (.eqSub_refl hσ2.wf))))
    (.eqSubEq_compEq_cong hΔ hδ1 hδ2)

/-- Induction dispatch step for `Judge.eqSubEq_extEq_cong`. -/
theorem step_eqSubEq_extEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ M₁ M₁' M₂ M₂' δ₁ δ₂ α₁ α₂}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hA : Judge (.eqTy Δ₁ A₁ A₂))
    (hM1 : Judge (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)))
    (hM2 : Judge (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₂)))
    (hδ : Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (hα : Judge (.eqTmEq Γ α₁ α₂ (.map Δ₁ A₁ δ₁ M₁) M₂ (.substTy Δ₁ A₁ θ₂)))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ihA : CanProp (.eqTy Δ₁ A₁ A₂))
    (ihM1 : CanProp (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)))
    (ihM2 : CanProp (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₂)))
    (ihδ : CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ (.map Δ₁ A₁ δ₁ M₁) M₂ (.substTy Δ₁ A₁ θ₂)))
    : CanProp (.eqSubEq Γ (.extEq Δ₁ A₁ M₁ M₂ δ₁ α₁) (.extEq Δ₂ A₂ M₁' M₂' δ₂ α₂) (.ext Δ₁ A₁ θ₁
      M₁) (.ext Δ₁ A₁ θ₂ M₂) (.ext Δ₁ A₁)) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D', P, hD1', hP1, hP2⟩
  rcases ihδ with ⟨G, D'', hG, hD1'', hθ1, hθ2, hd1, hd2⟩
  rcases ihM1 with ⟨G1, P1, hG1, hP1', hM1r, hM1'r⟩
  rcases ihM2 with ⟨G2, P2, hG2, hP2', hM2r, hM2'r⟩
  rcases ihα with ⟨G3, P3, hG3, hP3', _, _, hα1, hα2⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3
  obtain rfl := pRelTy_unique hP1' (.substTy hG hD1 hP1 hθ1)
  obtain rfl := pRelTy_unique hP2' (.substTy hG hD1 hP1 hθ2)
  obtain rfl := pRelTy_unique hP3' (.substTy hG hD1 hP1 hθ2)
  exact canCase_eqSubEq_extEq_cong hG hD1 hP1 (pRelTy_presented hP2).wfTy hΔ hA hθ1 hθ2
    hd1 hd2.wf hδ hM1r hM1'r.wf hM1 hM2r hM2'r.wf hM2 hα1 hα2.wf hα

/-- Induction dispatch step for `Judge.eqSubEq_trans_assoc`. -/
theorem step_eqSubEq_trans_assoc {Γ Δ θ₁ θ₂ θ₃ θ₄ δ₁ δ₂ δ₃}
    (ih1 : CanProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ))
    (ih2 : CanProp (.wfSubEq Γ δ₂ θ₂ θ₃ Δ))
    (ih3 : CanProp (.wfSubEq Γ δ₃ θ₃ θ₄ Δ))
    : CanProp (.eqSubEq Γ (.trans θ₃ (.trans θ₂ δ₁ δ₂) δ₃) (.trans θ₂ δ₁ (.trans θ₃ δ₂ δ₃)) θ₁ θ₄
      Δ) := by
  rcases ih1 with ⟨G, D, hG, hD, hθ1, _, hd1⟩; rcases ih2 with ⟨G1, D1, hG1, hD1, _, hθ3, hd2⟩
  rcases ih3 with ⟨G2, D2, hG2, hD2, _, hθ4, hd3⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hD hD1
  obtain rfl := pRelCtx_unique hG hG2; obtain rfl := pRelCtx_unique hD hD2
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  exact canEqSubEq_of_left hG hD hθ1 hθ4
    (redSubEquiv_trans hGp hDp hθ1.wf hθ4.wf
      (redSubEquiv_trans hGp hDp hθ1.wf hθ3.wf hd1 hd2) hd3)
    (.wfSubEq_trans hd1.wf (.wfSubEq_trans hd2.wf hd3.wf))
    (.eqSubEq_trans_assoc hd1.wf hd2.wf hd3.wf)

/-- Induction dispatch step for `Judge.eqSubEq_compEq_interchange`. -/
theorem step_eqSubEq_compEq_interchange {Γ Δ Ξ θ₁ θ₂ θ₃ σ₁ σ₂ σ₃ δ₁ δ₁' δ₂ δ₂'}
    (ih1 : CanProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ))
    (ih1' : CanProp (.wfSubEq Γ δ₁' θ₂ θ₃ Δ))
    (ih2 : CanProp (.wfSubEq Δ δ₂ σ₁ σ₂ Ξ))
    (ih2' : CanProp (.wfSubEq Δ δ₂' σ₂ σ₃ Ξ))
    : CanProp (.eqSubEq Γ (.compEq Δ (.trans θ₂ δ₁ δ₁') (.trans σ₂ δ₂ δ₂')) (.trans (.comp Δ θ₂ σ₂)
      (.compEq Δ δ₁ δ₂) (.compEq Δ δ₁' δ₂')) (.comp Δ θ₁ σ₁) (.comp Δ θ₃ σ₃) Ξ) := by
  rcases ih1 with ⟨G, D, hG, hD, hθ1, hθ2, hd1⟩
  rcases ih1' with ⟨G1, D1, hG1, hD1, _, hθ3, hd1'⟩
  rcases ih2 with ⟨D2, X, hD2, hX, hσ1, hσ2, hd2⟩
  rcases ih2' with ⟨D3, X1, hD3, hX1, _, hσ3, hd2'⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hD hD1
  obtain rfl := pRelCtx_unique hD hD2; obtain rfl := pRelCtx_unique hD hD3
  obtain rfl := pRelCtx_unique hX hX1
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hXp := pRelCtx_presented hX
  exact canEqSubEq_of_left hG hX (redSub_comp hGp hXp hθ1 hσ1) (redSub_comp hGp hXp hθ3 hσ3)
    (redSubEquiv_compEq hGp hXp hθ1.wf hθ3.wf hσ1.wf hσ3.wf
      (redSubEquiv_trans hGp hDp hθ1.wf hθ3.wf hd1 hd1')
      (redSubEquiv_trans hDp hXp hσ1.wf hσ3.wf hd2 hd2'))
    (.wfSubEq_trans (.wfSubEq_compEq hd1.wf hd2.wf) (.wfSubEq_compEq hd1'.wf hd2'.wf))
    (.eqSubEq_compEq_interchange hd1.wf hd1'.wf hd2.wf hd2'.wf)

/-- Induction dispatch step for `Judge.eqSubEq_compEq_assoc`. -/
theorem step_eqSubEq_compEq_assoc {Γ Δ Ξ Θ θ₁ θ₂ σ₁ σ₂ τ₁ τ₂ δ₁ δ₂ δ₃}
    (ih1 : CanProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ))
    (ih2 : CanProp (.wfSubEq Δ δ₂ σ₁ σ₂ Ξ))
    (ih3 : CanProp (.wfSubEq Ξ δ₃ τ₁ τ₂ Θ))
    : CanProp (.eqSubEq Γ (.compEq Ξ (.compEq Δ δ₁ δ₂) δ₃) (.compEq Δ δ₁ (.compEq Ξ δ₂ δ₃)) (.comp
      Ξ (.comp Δ θ₁ σ₁) τ₁) (.comp Ξ (.comp Δ θ₂ σ₂) τ₂) Θ) := by
  rcases ih1 with ⟨G, D, hG, hD, hθ1, hθ2, hd1⟩
  rcases ih2 with ⟨D1, X, hD1, hX, hσ1, hσ2, hd2⟩
  rcases ih3 with ⟨X1, T, hX1, hT, hτ1, hτ2, hd3⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hX hX1
  have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
  have hTp := pRelCtx_presented hT
  exact canEqSubEq_of_left hG hT
    (redSub_comp hGp hTp (redSub_comp hGp hXp hθ1 hσ1) hτ1)
    (redSub_comp hGp hTp (redSub_comp hGp hXp hθ2 hσ2) hτ2)
    (redSubEquiv_compEq hGp hTp (.wfSub_comp hθ1.wf hσ1.wf) (.wfSub_comp hθ2.wf hσ2.wf)
      hτ1.wf hτ2.wf (redSubEquiv_compEq hGp hXp hθ1.wf hθ2.wf hσ1.wf hσ2.wf hd1 hd2) hd3)
    (.wfSubEq_conv (.wfSubEq_compEq hd1.wf (.wfSubEq_compEq hd2.wf hd3.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hTp.wfCtx)
      (.eqSub_symm (.eqSub_comp_assoc hθ1.wf hσ1.wf hτ1.wf))
      (.eqSub_symm (.eqSub_comp_assoc hθ2.wf hσ2.wf hτ2.wf)))
    (.eqSubEq_compEq_assoc hd1.wf hd2.wf hd3.wf)

/-- Induction dispatch step for `Judge.eqSubEq_extEq_wk`. -/
theorem step_eqSubEq_extEq_wk {Γ Δ A θ₁ θ₂ M₁ M₂ δ α}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM1 : CanProp (.wfTm Γ M₁ (.substTy Δ A θ₁)))
    (ihM2 : CanProp (.wfTm Γ M₂ (.substTy Δ A θ₂)))
    (ihα : CanProp (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)))
    : CanProp (.eqSubEq Γ (wkEqSub Δ A (.extEq Δ A M₁ M₂ δ α)) δ θ₁ θ₂ Δ) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ with ⟨G, D', hG, hD', h1, h2, hδ⟩
  rcases ihM1 with ⟨G1, P1, hG1, hP1, hM1⟩; rcases ihM2 with ⟨G2, P2, hG2, hP2, hM2⟩
  rcases ihα with ⟨G3, P3, hG3, hP3, _, _, hα⟩
  obtain rfl := pRelCtx_unique hD hD'; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelCtx_unique hG hG2; obtain rfl := pRelCtx_unique hG hG3
  obtain rfl := pRelTy_unique hP1 (.substTy hG hD hP h1)
  obtain rfl := pRelTy_unique hP2 (.substTy hG hD hP h2)
  obtain rfl := pRelTy_unique hP3 (.substTy hG hD hP h2)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hA := (pRelTy_presented hP).wfTy
  exact canEqSubEq_of_right hG hD h1 h2
    (.wfSubEq_conv (.wfSubEq_compEq (.wfSubEq_extEq hA hδ.wf hM1.wf hM2.wf hα.wf)
        (.wfSubEq_refl (.wfSub_wk hDp.wfCtx hA)))
      (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
      (.eqSub_ext_wk h1.wf hA hM1.wf) (.eqSub_ext_wk h2.wf hA hM2.wf))
    hδ (.eqSubEq_extEq_wk hA hδ.wf hM1.wf hM2.wf hα.wf)

/-- Induction dispatch step for `Judge.eqSubEq_extEq_refl`. -/
theorem step_eqSubEq_extEq_refl {Γ Δ A θ M}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Γ M (.substTy Δ A θ)))
    : CanProp (.eqSubEq Γ (.extEq Δ A M M (.refl θ) (.refl M)) (.refl (.ext Δ A θ M)) (.ext Δ A θ
      M) (.ext Δ A θ M) (.ext Δ A)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D', P, hD', hP⟩
  rcases ihM with ⟨G', Pm, hG', hPm, hM⟩
  obtain rfl := pRelCtx_unique hD hD'; obtain rfl := pRelCtx_unique hG hG'
  obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hA := hPp.wfTy
  have hext := redSub_ext hGp hDp hPp hθ hM
  exact canEqSubEq_of_right hG (.ext hD hP) hext hext
    (.wfSubEq_extEq hA (.wfSubEq_refl hθ.wf) hM.wf hM.wf
      (.wfTmEq_conv (.wfTmEq_refl hM.wf) (.eqCtx_refl hGp.wfCtx)
        (.eqTy_refl (.wfTy_substTy hθ.wf hA))
        (.eqTm_symm (.eqTm_map_refl hθ.wf hA hM.wf)) (.eqTm_refl hM.wf)))
    (redSubEquiv_refl hext) (.eqSubEq_extEq_refl hθ.wf hA hM.wf)

/-- Induction dispatch step for `Judge.eqSubEq_extEq_trans`. -/
theorem step_eqSubEq_extEq_trans {Γ Δ A θ₁ θ₂ θ₃ M₁ M₂ M₃ δ₁ δ₂ α₁ α₂}
    (ihA : CanProp (.wfTy Δ A))
    (ihδ1 : CanProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ))
    (ihδ2 : CanProp (.wfSubEq Γ δ₂ θ₂ θ₃ Δ))
    (ihM1 : CanProp (.wfTm Γ M₁ (.substTy Δ A θ₁)))
    (ihM2 : CanProp (.wfTm Γ M₂ (.substTy Δ A θ₂)))
    (ihM3 : CanProp (.wfTm Γ M₃ (.substTy Δ A θ₃)))
    (ihα1 : CanProp (.wfTmEq Γ α₁ (.map Δ A δ₁ M₁) M₂ (.substTy Δ A θ₂)))
    (ihα2 : CanProp (.wfTmEq Γ α₂ (.map Δ A δ₂ M₂) M₃ (.substTy Δ A θ₃)))
    : CanProp (.eqSubEq Γ (.trans (.ext Δ A θ₂ M₂) (.extEq Δ A M₁ M₂ δ₁ α₁) (.extEq Δ A M₂ M₃ δ₂
      α₂)) (.extEq Δ A M₁ M₃ (.trans θ₂ δ₁ δ₂) (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁
      M₁) M₂ α₁) α₂)) (.ext Δ A θ₁ M₁) (.ext Δ A θ₃ M₃) (.ext Δ A)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ihδ1 with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ1⟩
  rcases ihδ2 with ⟨G1, D2, hG1, hD2, _, hθ3, hδ2⟩
  rcases ihM1 with ⟨G2, P1, hG2, hP1, hM1⟩; rcases ihM2 with ⟨G3, P2, hG3, hP2, hM2⟩
  rcases ihM3 with ⟨G4, P3, hG4, hP3, hM3⟩
  rcases ihα1 with ⟨G5, P4, hG5, hP4, _, _, hα1⟩; rcases ihα2 with ⟨G6, P5, hG6, hP5, _, _, hα2⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelCtx_unique hG hG5; obtain rfl := pRelCtx_unique hG hG6
  obtain rfl := pRelTy_unique hP1 (.substTy hG hD hP hθ1)
  obtain rfl := pRelTy_unique hP2 (.substTy hG hD hP hθ2)
  obtain rfl := pRelTy_unique hP3 (.substTy hG hD hP hθ3)
  obtain rfl := pRelTy_unique hP4 (.substTy hG hD hP hθ2)
  obtain rfl := pRelTy_unique hP5 (.substTy hG hD hP hθ3)
  exact canCase_eqSubEq_extEq_trans hG hD hP hθ1 hθ2 hθ3 hδ1 hδ2 hM1 hM2 hM3 hα1 hα2

/-- Induction dispatch step for `Judge.eqSubEq_extEq_comp_left`. -/
theorem step_eqSubEq_extEq_comp_left {Γ' Γ Δ A σ θ₁ θ₂ M₁ M₂ δ α}
    (ihσ : CanProp (.wfSub Γ' σ Γ))
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM1 : CanProp (.wfTm Γ M₁ (.substTy Δ A θ₁)))
    (ihM2 : CanProp (.wfTm Γ M₂ (.substTy Δ A θ₂)))
    (ihα : CanProp (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)))
    : CanProp (.eqSubEq Γ' (.compEq Γ (.refl σ) (.extEq Δ A M₁ M₂ δ α)) (.extEq Δ A (.substTm Γ
      (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₂) M₂ σ) (.compEq Γ (.refl σ) δ)
      (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ)) (.comp Γ σ (.ext Δ A θ₁ M₁)) (.comp
      Γ σ (.ext Δ A θ₂ M₂)) (.ext Δ A)) := by
  rcases ihσ with ⟨G', G, hG', hG, hσ⟩; rcases ihA with ⟨D, P, hD, hP⟩
  rcases ihδ with ⟨G1, D1, hG1, hD1, hθ1, hθ2, hδ⟩
  rcases ihM1 with ⟨G2, P1, hG2, hP1, hM1⟩; rcases ihM2 with ⟨G3, P2, hG3, hP2, hM2⟩
  rcases ihα with ⟨G4, P3, hG4, hP3, _, _, hα⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hD hD1
  obtain rfl := pRelCtx_unique hG hG2; obtain rfl := pRelCtx_unique hG hG3
  obtain rfl := pRelCtx_unique hG hG4
  obtain rfl := pRelTy_unique hP1 (.substTy hG hD hP hθ1)
  obtain rfl := pRelTy_unique hP2 (.substTy hG hD hP hθ2)
  obtain rfl := pRelTy_unique hP3 (.substTy hG hD hP hθ2)
  exact canCase_eqSubEq_extEq_comp_left hG' hG hD hP hσ hθ1 hθ2 hδ hM1 hM2 hα

/-- Induction dispatch step for `Judge.eqTy_pi_cong`. -/
theorem step_eqTy_pi_cong {Γ A₁ A₂ B₁ B₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    : CanProp (.eqTy Γ (.pi A₁ B₁) (.pi A₂ B₂)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1)
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hPp2 := pRelTy_presented hP2; have hQp1 := pRelTy_presented hQ1
  have hExt := extPres_eq_of_eq hGp hPp1 hGp.wfCtx hPp2.wfTy (.eqCtx_refl hGp.wfCtx) hA
  have hQ2' := pRelTy_of_eqCtx hQ2 (hExt ▸ .ext hG hP2) (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hQ2'' : PRelTy (.ext _ _) (extPres G _ _ P) _ Q := hExt ▸ hQ2'
  have hPiEq := piFam_eq_of_eq hGp hGp.wfCtx (.eqCtx_refl hGp.wfCtx) hPp1 hPp2.wfTy hA
    hQp1 (pRelTy_presented hQ2'').wfTy hB
  exact ⟨G, piFam G _ _ _ P Q, hG, .pi hG hP1 hQ1, hPiEq ▸ .pi hG hP2 hQ2''⟩

/-- Induction dispatch step for `Judge.eqTy_sigma_cong`. -/
theorem step_eqTy_sigma_cong {Γ A₁ A₂ B₁ B₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    : CanProp (.eqTy Γ (.sigma A₁ B₁) (.sigma A₂ B₂)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1)
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hPp2 := pRelTy_presented hP2; have hQp1 := pRelTy_presented hQ1
  have hExt := extPres_eq_of_eq hGp hPp1 hGp.wfCtx hPp2.wfTy (.eqCtx_refl hGp.wfCtx) hA
  have hQ2' := pRelTy_of_eqCtx hQ2 (hExt ▸ .ext hG hP2) (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
  have hQ2'' : PRelTy (.ext _ _) (extPres G _ _ P) _ Q := hExt ▸ hQ2'
  have hSigEq := sigmaFam_eq_of_eq hGp hGp.wfCtx (.eqCtx_refl hGp.wfCtx) hPp1 hPp2.wfTy hA
    hQp1 (pRelTy_presented hQ2'').wfTy hB
  exact ⟨G, sigmaFam G _ _ _ P Q, hG, .sigma hG hP1 hQ1, hSigEq ▸ .sigma hG hP2 hQ2''⟩

/-- Induction dispatch step for `Judge.eqTy_idTy_cong`. -/
theorem step_eqTy_idTy_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hM : Judge (.eqTm Γ M₁ M₂ A₁))
    (hN : Judge (.eqTm Γ N₁ N₂ A₁))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihM : CanProp (.eqTm Γ M₁ M₂ A₁))
    (ihN : CanProp (.eqTm Γ N₁ N₂ A₁))
    : CanProp (.eqTy Γ (.idTy A₁ M₁ N₁) (.idTy A₂ M₂ N₂)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩
  rcases ihM with ⟨G1, P1, hG1, hP1', hM1, hM2⟩; rcases ihN with ⟨G2, P2, hG2, hP2', hN1, hN2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelTy_unique hP1 hP1'; obtain rfl := pRelTy_unique hP1 hP2'
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hPp2 := pRelTy_presented hP2
  have hM2' := redTm_of_eq hGp hPp1 hGp.wfCtx hPp2.wfTy (.eqCtx_refl hGp.wfCtx) hA hM2
    (.wfTm_conv hM2.wf (.eqCtx_refl hGp.wfCtx) hA) (.eqTm_refl hM2.wf)
  have hN2' := redTm_of_eq hGp hPp1 hGp.wfCtx hPp2.wfTy (.eqCtx_refl hGp.wfCtx) hA hN2
    (.wfTm_conv hN2.wf (.eqCtx_refl hGp.wfCtx) hA) (.eqTm_refl hN2.wf)
  have hIdEq := idTyFam_eq_of_eq hGp hGp.wfCtx (.eqCtx_refl hGp.wfCtx) hPp1 hPp2.wfTy hA
    hM1.wf hM2'.wf hM hN1.wf hN2'.wf hN
  exact ⟨G, idTyFam G _ _ _ _ P, hG, .idTy hG hP1 hM1 hN1, hIdEq ▸ .idTy hG hP2 hM2' hN2'⟩

/-- Induction dispatch step for `Judge.eqTy_sigma_subst`. -/
theorem step_eqTy_sigma_subst {Γ Δ A B θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihB : CanProp (.wfTy (.ext Δ A) B))
    : CanProp (.eqTy Γ (.substTy Δ (.sigma A B) θ) (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B
      (liftSub Γ Δ A θ)))) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihB with ⟨Dext, Q, hDext, hQ⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hDext (.ext hD hP)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP; have hQp := pRelTy_presented hQ
  have hlift := redSub_liftSub hGp hDp hPp hθ
  exact ⟨G, _, hG, .substTy hG hD (.sigma hD hP hQ) hθ,
    (substTyFam_sigma hGp hDp hPp hQp hθ).symm ▸
      .sigma hG (.substTy hG hD hP hθ)
        (.substTy (.ext hG (.substTy hG hD hP hθ)) (.ext hD hP) hQ hlift)⟩

/-- Induction dispatch step for `Judge.eqTy_idTy_subst`. -/
theorem step_eqTy_idTy_subst {Γ Δ A M N θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Δ M A))
    (ihN : CanProp (.wfTm Δ N A))
    : CanProp (.eqTy Γ (.substTy Δ (.idTy A M N) θ) (.idTy (.substTy Δ A θ) (.substTm Δ A M θ)
      (.substTm Δ A N θ))) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihM with ⟨D2, P1, hD2, hP1, hM⟩; rcases ihN with ⟨D3, P2, hD3, hP2, hN⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hP hP2
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact ⟨G, _, hG, .substTy hG hD (.idTy hD hP hM hN) hθ,
    (substTyFam_idTy hGp hDp hPp hM hN hθ).symm ▸
      .idTy hG (.substTy hG hD hP hθ) (redTm_substTm hGp hDp hPp hθ hM)
        (redTm_substTm hGp hDp hPp hθ hN)⟩

/-- Induction dispatch step for `Judge.eqTy_el_subst`. -/
theorem step_eqTy_el_subst {Γ Δ c θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihc : CanProp (.wfTm Δ c .univ))
    : CanProp (.eqTy Γ (.substTy Δ (.el c) θ) (.el (.substTm Δ .univ c θ))) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihc with ⟨D1, Pu, hD1, hPu, hc⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hPu (.univ hD)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hcθ : RedTm _ .univ G (univFam G) (.substTm _ .univ _ _) :=
    substTyFam_univ hDp hθ ▸ redTm_of_eq hGp
      (presentedByTyFamily_substTy hGp hDp (presentedByTyFamily_univ hDp) hθ)
      hGp.wfCtx (.wfTy_univ hGp.wfCtx) (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf)
      (redTm_substTm hGp hDp (presentedByTyFamily_univ hDp) hθ hc)
      (.wfTm_conv (.wfTm_substTm hθ.wf (.wfTy_univ hDp.wfCtx) hc.wf)
        (.eqCtx_refl hGp.wfCtx) (.eqTy_univ_subst hθ.wf))
      (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_univ hDp.wfCtx) hc.wf))
  exact ⟨G, _, hG, .substTy hG hD (.el hD hc) hθ,
    (substTyFam_el hGp hDp hc hθ).symm ▸ .el hG hcθ⟩

/-- Induction dispatch step for `Judge.wfTm_boolInd`. -/
theorem step_wfTm_boolInd {Γ C t f b}
    (ihC : CanProp (.wfTy (.ext Γ .bool) C))
    (iht : CanProp (.wfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true))))
    (ihf : CanProp (.wfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false))))
    (ihb : CanProp (.wfTm Γ b .bool))
    : CanProp (.wfTm Γ (.boolInd C t f b) (.substTy (.ext Γ .bool) C (subSingle Γ .bool b))) := by
  rcases ihC with ⟨Gext, Q, hGext, hQ⟩
  rcases iht with ⟨G, Pt, hG, hPt, ht⟩; rcases ihf with ⟨G1, Pf, hG1, hPf, hf⟩
  rcases ihb with ⟨G2, Pb, hG2, hPb, hb⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG (.bool hG))
  obtain rfl := pRelTy_unique hPb (.bool hG)
  have hGp := pRelCtx_presented hG; have hPbool := presentedByTyFamily_bool hGp
  obtain rfl := pRelTy_unique hPt
    (.substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPbool (redTm_true hGp)))
  obtain rfl := pRelTy_unique hPf
    (.substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPbool (redTm_false hGp)))
  exact ⟨G, _, hG, .substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPbool hb),
    redTm_boolInd hGp (pRelTy_presented hQ) ht hf hb⟩

/-- Induction dispatch step for `Judge.eqTm_conv`. -/
theorem step_eqTm_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₂}
    (hΓ : Judge (.eqCtx Γ₁ Γ₂))
    (hA : Judge (.eqTy Γ₁ A₁ A₂))
    (ihM : CanProp (.eqTm Γ₁ M₁ M₂ A₁))
    (ihΓ : CanProp (.eqCtx Γ₁ Γ₂))
    (ihA : CanProp (.eqTy Γ₁ A₁ A₂))
    : CanProp (.eqTm Γ₂ M₁ M₂ A₂) := by
  rcases ihM with ⟨G, P, hG1, hP1, h1, h2⟩; rcases ihΓ with ⟨G', hG1', hG2⟩
  rcases ihA with ⟨G'', P', hG1'', hP1', hP2⟩
  obtain rfl := pRelCtx_unique hG1 hG1'; obtain rfl := pRelCtx_unique hG1 hG1''
  obtain rfl := pRelTy_unique hP1 hP1'
  have hP2' := pRelTy_of_eqCtx hP2 hG2 hΓ
  have hGp1 := pRelCtx_presented hG1; have hPp1 := pRelTy_presented hP1
  have hGp2 := pRelCtx_presented hG2; have hPp2 := pRelTy_presented hP2'
  exact ⟨G, P, hG2, hP2',
    redTm_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA h1 (.wfTm_conv h1.wf hΓ hA) (.eqTm_refl h1.wf),
    redTm_of_eq hGp1 hPp1 hGp2.wfCtx hPp2.wfTy hΓ hA h2 (.wfTm_conv h2.wf hΓ hA) (.eqTm_refl h2.wf)⟩

/-- Induction dispatch step for `Judge.eqTm_substTm_cong`. -/
theorem step_eqTm_substTm_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₂ θ₁ θ₂}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hA : Judge (.eqTy Δ₁ A₁ A₂))
    (hθ : Judge (.eqSub Γ θ₁ θ₂ Δ₁))
    (hM : Judge (.eqTm Δ₁ M₁ M₂ A₁))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ihA : CanProp (.eqTy Δ₁ A₁ A₂))
    (ihθ : CanProp (.eqSub Γ θ₁ θ₂ Δ₁))
    (ihM : CanProp (.eqTm Δ₁ M₁ M₂ A₁))
    : CanProp (.eqTm Γ (.substTm Δ₁ A₁ M₁ θ₁) (.substTm Δ₂ A₂ M₂ θ₂) (.substTy Δ₁ A₁ θ₁)) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D1, P, hD1', hP1, hP2⟩
  rcases ihθ with ⟨G, D2, hG, hD1'', hθ1, hθ2⟩; rcases ihM with ⟨D3, P1, hD1''', hP1', hM1, hM2⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  obtain rfl := pRelCtx_unique hD1 hD1'''; obtain rfl := pRelTy_unique hP1 hP1'
  have hGp := pRelCtx_presented hG; have hDp1 := pRelCtx_presented hD1
  have hPp1 := pRelTy_presented hP1; have hPp2 := pRelTy_presented hP2
  exact canEqTm_of_left hG (.substTy hG hD1 hP1 hθ1) (redTm_substTm hGp hDp1 hPp1 hθ1 hM1)
    (.wfTm_conv (.wfTm_substTm (.wfSub_conv hθ2.wf (.eqCtx_refl hGp.wfCtx) hΔ)
        (.wfTy_conv hPp2.wfTy hΔ) (.wfTm_conv hM2.wf hΔ hA))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_cong hΔ hθ hA)))
    (.eqTm_substTm_cong hΔ hA hθ hM)

/-- Induction dispatch step for `Judge.eqTm_q_cong`. -/
theorem step_eqTm_q_cong {Γ₁ Γ₂ A₁ A₂}
    (hΓ : Judge (.eqCtx Γ₁ Γ₂))
    (hA : Judge (.eqTy Γ₁ A₁ A₂))
    (ihΓ : CanProp (.eqCtx Γ₁ Γ₂))
    (ihA : CanProp (.eqTy Γ₁ A₁ A₂))
    : CanProp (.eqTm (.ext Γ₁ A₁) (.q Γ₁ A₁) (.q Γ₂ A₂) (.substTy Γ₁ A₁ (.wk Γ₁ A₁))) := by
  rcases ihΓ with ⟨G, hG1, hG2⟩; rcases ihA with ⟨G1, P, hG1', hP1, hP2⟩
  obtain rfl := pRelCtx_unique hG1 hG1'
  have hGp1 := pRelCtx_presented hG1; have hGp2 := pRelCtx_presented hG2
  have hPp1 := pRelTy_presented hP1; have hPp2 := pRelTy_presented hP2
  exact canEqTm_of_left (.ext hG1 hP1)
    (.substTy (.ext hG1 hP1) hG1 hP1 (redSub_wk hGp1 hPp1)) (redTm_q hGp1 hPp1)
    (.wfTm_conv (.wfTm_q hGp2.wfCtx (.wfTy_conv hPp2.wfTy hΓ))
      (.eqCtx_symm (.eqCtx_ext hΓ hA))
      (.eqTy_conv (.eqTy_symm (.eqTy_substTy_cong hΓ (.eqSub_wk_cong hΓ hA) hA))
        (.eqCtx_ext hΓ hA)))
    (.eqTm_q_cong hΓ hA)

/-- Induction dispatch step for `Judge.eqTm_map_cong`. -/
theorem step_eqTm_map_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂ M₁ M₂}
    (hΔ : Judge (.eqCtx Δ₁ Δ₂))
    (hA : Judge (.eqTy Δ₁ A₁ A₂))
    (hδ : Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (hM : Judge (.eqTm Γ M₁ M₂ (.substTy Δ₁ A₁ θ₁)))
    (ihΔ : CanProp (.eqCtx Δ₁ Δ₂))
    (ihA : CanProp (.eqTy Δ₁ A₁ A₂))
    (ihδ : CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁))
    (ihM : CanProp (.eqTm Γ M₁ M₂ (.substTy Δ₁ A₁ θ₁)))
    : CanProp (.eqTm Γ (.map Δ₁ A₁ δ₁ M₁) (.map Δ₂ A₂ δ₂ M₂) (.substTy Δ₁ A₁ θ₂)) := by
  rcases ihΔ with ⟨D, hD1, _⟩; rcases ihA with ⟨D1, P, hD1', hP1, hP2⟩
  rcases ihδ with ⟨G, D2, hG, hD1'', hθ1, hθ2, hd1, hd2⟩
  rcases ihM with ⟨G1, Pm, hG1, hPm, hM1, hM2⟩
  obtain rfl := pRelCtx_unique hD1 hD1'; obtain rfl := pRelCtx_unique hD1 hD1''
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelTy_unique hPm (.substTy hG hD1 hP1 hθ1)
  have hGp := pRelCtx_presented hG; have hDp1 := pRelCtx_presented hD1
  have hPp1 := pRelTy_presented hP1; have hPp2 := pRelTy_presented hP2
  exact canEqTm_of_left hG (.substTy hG hD1 hP1 hθ2) (redTm_map hGp hDp1 hPp1 hθ1 hθ2 hd1 hM1)
    (.wfTm_conv (.wfTm_map (.wfTy_conv hPp2.wfTy hΔ)
        (.wfSubEq_conv hd2.wf (.eqCtx_refl hGp.wfCtx) hΔ (.eqSub_refl hθ1.wf) (.eqSub_refl hθ2.wf))
        (.wfTm_conv hM2.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_cong hΔ (.eqSub_refl hθ1.wf) hA)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_cong hΔ (.eqSub_refl hθ2.wf) hA)))
    (.eqTm_map_cong hΔ hA hδ hM)

/-- Induction dispatch step for `Judge.eqTm_boolInd_cong`. -/
theorem step_eqTm_boolInd_cong {Γ C₁ C₂ t₁ t₂ f₁ f₂ b₁ b₂}
    (hC : Judge (.eqTy (.ext Γ .bool) C₁ C₂))
    (ht : Judge (.eqTm Γ t₁ t₂ (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool .true))))
    (hf : Judge (.eqTm Γ f₁ f₂ (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool .false))))
    (hb : Judge (.eqTm Γ b₁ b₂ .bool))
    (ihC : CanProp (.eqTy (.ext Γ .bool) C₁ C₂))
    (iht : CanProp (.eqTm Γ t₁ t₂ (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool .true))))
    (ihf : CanProp (.eqTm Γ f₁ f₂ (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool .false))))
    (ihb : CanProp (.eqTm Γ b₁ b₂ .bool))
    : CanProp (.eqTm Γ (.boolInd C₁ t₁ f₁ b₁) (.boolInd C₂ t₂ f₂ b₂) (.substTy (.ext Γ .bool) C₁
      (subSingle Γ .bool b₁))) := by
  rcases ihC with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases iht with ⟨G, Pt, hG, hPt, ht1, ht2⟩; rcases ihf with ⟨G1, Pf, hG1, hPf, hf1, hf2⟩
  rcases ihb with ⟨G2, Pb, hG2, hPb, hb1, hb2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG (.bool hG))
  obtain rfl := pRelTy_unique hPb (.bool hG)
  have hGp := pRelCtx_presented hG; have hPbool := presentedByTyFamily_bool hGp
  have hB := Judge.wfTy_bool hGp.wfCtx
  obtain rfl := pRelTy_unique hPt
    (.substTy hG (.ext hG (.bool hG)) hQ1 (redSub_subSingle hGp hPbool (redTm_true hGp)))
  obtain rfl := pRelTy_unique hPf
    (.substTy hG (.ext hG (.bool hG)) hQ1 (redSub_subSingle hGp hPbool (redTm_false hGp)))
  exact canEqTm_of_left hG (.substTy hG (.ext hG (.bool hG)) hQ1 (redSub_subSingle hGp hPbool hb1))
    (redTm_boolInd hGp (pRelTy_presented hQ1) ht1 hf1 hb1)
    (.wfTm_conv (.wfTm_boolInd (pRelTy_presented hQ2).wfTy
        (.wfTm_conv ht2.wf (.eqCtx_refl hGp.wfCtx)
          (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hB))
            (.eqSub_refl (wfSub_subSingle hGp.wfCtx hB (.wfTm_true hGp.wfCtx))) hC))
        (.wfTm_conv hf2.wf (.eqCtx_refl hGp.wfCtx)
          (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hB))
            (.eqSub_refl (wfSub_subSingle hGp.wfCtx hB (.wfTm_false hGp.wfCtx))) hC))
        hb2.wf)
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hB))
        (eqSub_subSingle_cong hGp.wfCtx hB (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hB) hb) hC)))
    (.eqTm_boolInd_cong hC ht hf hb)

/-- Induction dispatch step for `Judge.eqTm_lam_cong`. -/
theorem step_eqTm_lam_cong {Γ A₁ A₂ B₁ B₂ b₁ b₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hb : Judge (.eqTm (.ext Γ A₁) b₁ b₂ B₁))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihb : CanProp (.eqTm (.ext Γ A₁) b₁ b₂ B₁))
    : CanProp (.eqTm Γ (.lam A₁ B₁ b₁) (.lam A₂ B₂ b₂) (.pi A₁ B₁)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihb with ⟨Gext1, Q1, hGext1, hQ1', hb1, hb2⟩
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1); obtain rfl := pRelCtx_unique hGext1 (.ext hG
      hP1)
  obtain rfl := pRelTy_unique hQ1 hQ1'
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hQp1 := pRelTy_presented hQ1; have hA2 := (pRelTy_presented hP2).wfTy
  exact canEqTm_of_left hG (.pi hG hP1 hQ1) (redTm_lam hGp hPp1 hQp1 hb1)
    (.wfTm_conv (.wfTm_lam hA2 (.wfTy_conv (pRelTy_presented hQ2).wfTy
        (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA))
        (.wfTm_conv hb2.wf (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA) hB))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_pi_cong hA hB)))
    (.eqTm_lam_cong hA hB hb)

/-- Induction dispatch step for `Judge.eqTm_app_cong`. -/
theorem step_eqTm_app_cong {Γ A₁ A₂ B₁ B₂ f₁ f₂ a₁ a₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hf : Judge (.eqTm Γ f₁ f₂ (.pi A₁ B₁)))
    (ha : Judge (.eqTm Γ a₁ a₂ A₁))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihf : CanProp (.eqTm Γ f₁ f₂ (.pi A₁ B₁)))
    (iha : CanProp (.eqTm Γ a₁ a₂ A₁))
    : CanProp (.eqTm Γ (.app A₁ B₁ f₁ a₁) (.app A₂ B₂ f₂ a₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ
      A₁ a₁))) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihf with ⟨G1, Ppi, hG1, hPpi, hf1, hf2⟩; rcases iha with ⟨G2, P1, hG2, hP1', ha1, ha2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1); obtain rfl := pRelTy_unique hP1 hP1'
  obtain rfl := pRelTy_unique hPpi (.pi hG hP1 hQ1)
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hQp1 := pRelTy_presented hQ1
  exact canEqTm_of_left hG (.substTy hG (.ext hG hP1) hQ1 (redSub_subSingle hGp hPp1 ha1))
    (redTm_app hGp hPp1 hQp1 hf1 ha1)
    (.wfTm_conv (.wfTm_app (pRelTy_presented hP2).wfTy
        (.wfTy_conv (pRelTy_presented hQ2).wfTy (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA))
        (.wfTm_conv hf2.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_pi_cong hA hB))
        (.wfTm_conv ha2.wf (.eqCtx_refl hGp.wfCtx) hA))
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
        (eqSub_subSingle_cong hGp.wfCtx hPp1.wfTy (.eqCtx_refl hGp.wfCtx) hA ha) hB)))
    (.eqTm_app_cong hA hB hf ha)

/-- Induction dispatch step for `Judge.eqTm_pair_cong`. -/
theorem step_eqTm_pair_cong {Γ A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (ha : Judge (.eqTm Γ a₁ a₂ A₁))
    (hb : Judge (.eqTm Γ b₁ b₂ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (iha : CanProp (.eqTm Γ a₁ a₂ A₁))
    (ihb : CanProp (.eqTm Γ b₁ b₂ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))))
    : CanProp (.eqTm Γ (.pair A₁ B₁ a₁ b₁) (.pair A₂ B₂ a₂ b₂) (.sigma A₁ B₁)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases iha with ⟨G1, P1, hG1, hP1', ha1, ha2⟩; rcases ihb with ⟨G2, Qb, hG2, hQb, hb1, hb2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP1); obtain rfl := pRelTy_unique hP1 hP1'
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hQp1 := pRelTy_presented hQ1
  obtain rfl := pRelTy_unique hQb (.substTy hG (.ext hG hP1) hQ1 (redSub_subSingle hGp hPp1 ha1))
  exact canEqTm_of_left hG (.sigma hG hP1 hQ1) (redTm_pair hGp hPp1 hQp1 ha1 hb1)
    (.wfTm_conv (.wfTm_pair (pRelTy_presented hP2).wfTy
        (.wfTy_conv (pRelTy_presented hQ2).wfTy (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA))
        (.wfTm_conv ha2.wf (.eqCtx_refl hGp.wfCtx) hA)
        (.wfTm_conv hb2.wf (.eqCtx_refl hGp.wfCtx)
          (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
            (eqSub_subSingle_cong hGp.wfCtx hPp1.wfTy (.eqCtx_refl hGp.wfCtx) hA ha) hB)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_sigma_cong hA hB)))
    (.eqTm_pair_cong hA hB ha hb)

/-- Induction dispatch step for `Judge.eqTm_fst_cong`. -/
theorem step_eqTm_fst_cong {Γ A₁ A₂ B₁ B₂ p₁ p₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hp : Judge (.eqTm Γ p₁ p₂ (.sigma A₁ B₁)))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihp : CanProp (.eqTm Γ p₁ p₂ (.sigma A₁ B₁)))
    : CanProp (.eqTm Γ (.fst A₁ B₁ p₁) (.fst A₂ B₂ p₂) A₁) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihp with ⟨G1, Psig, hG1, hPsig, hp1, hp2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP1)
  obtain rfl := pRelTy_unique hPsig (.sigma hG hP1 hQ1)
  have hGp := pRelCtx_presented hG
  exact canEqTm_of_left hG hP1 (redTm_fst hGp (pRelTy_presented hP1) (pRelTy_presented hQ1) hp1)
    (.wfTm_conv (.wfTm_fst (pRelTy_presented hP2).wfTy
        (.wfTy_conv (pRelTy_presented hQ2).wfTy (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA))
        (.wfTm_conv hp2.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_cong hA hB)))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm hA))
    (.eqTm_fst_cong hA hB hp)

/-- Induction dispatch step for `Judge.eqTm_snd_cong`. -/
theorem step_eqTm_snd_cong {Γ A₁ A₂ B₁ B₂ p₁ p₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hB : Judge (.eqTy (.ext Γ A₁) B₁ B₂))
    (hp : Judge (.eqTm Γ p₁ p₂ (.sigma A₁ B₁)))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihB : CanProp (.eqTy (.ext Γ A₁) B₁ B₂))
    (ihp : CanProp (.eqTm Γ p₁ p₂ (.sigma A₁ B₁)))
    : CanProp (.eqTm Γ (.snd A₁ B₁ p₁) (.snd A₂ B₂ p₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁
      (.fst A₁ B₁ p₁)))) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩; rcases ihB with ⟨Gext, Q, hGext, hQ1, hQ2⟩
  rcases ihp with ⟨G1, Psig, hG1, hPsig, hp1, hp2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP1)
  obtain rfl := pRelTy_unique hPsig (.sigma hG hP1 hQ1)
  have hGp := pRelCtx_presented hG; have hPp1 := pRelTy_presented hP1
  have hQp1 := pRelTy_presented hQ1
  exact canEqTm_of_left hG
    (.substTy hG (.ext hG hP1) hQ1 (redSub_subSingle hGp hPp1 (redTm_fst hGp hPp1 hQp1 hp1)))
    (redTm_snd hGp hPp1 hQp1 hp1)
    (.wfTm_conv (.wfTm_snd (pRelTy_presented hP2).wfTy
        (.wfTy_conv (pRelTy_presented hQ2).wfTy (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA))
        (.wfTm_conv hp2.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_sigma_cong hA hB)))
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_symm (.eqTy_substTy_cong (.eqCtx_ext (.eqCtx_refl hGp.wfCtx) hA)
        (eqSub_subSingle_cong hGp.wfCtx hPp1.wfTy (.eqCtx_refl hGp.wfCtx) hA
          (.eqTm_fst_cong hA hB hp)) hB)))
    (.eqTm_snd_cong hA hB hp)

/-- Induction dispatch step for `Judge.eqTm_homIntro_cong`. -/
theorem step_eqTm_homIntro_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂ α₁ α₂}
    (hA : Judge (.eqTy Γ A₁ A₂))
    (hM : Judge (.eqTm Γ M₁ M₂ A₁))
    (hN : Judge (.eqTm Γ N₁ N₂ A₁))
    (hα : Judge (.eqTmEq Γ α₁ α₂ M₁ N₁ A₁))
    (ihA : CanProp (.eqTy Γ A₁ A₂))
    (ihM : CanProp (.eqTm Γ M₁ M₂ A₁))
    (ihN : CanProp (.eqTm Γ N₁ N₂ A₁))
    (ihα : CanProp (.eqTmEq Γ α₁ α₂ M₁ N₁ A₁))
    : CanProp (.eqTm Γ (.homIntro A₁ M₁ N₁ α₁) (.homIntro A₂ M₂ N₂ α₂) (.idTy A₁ M₁ N₁)) := by
  rcases ihA with ⟨G, P, hG, hP1, hP2⟩
  rcases ihM with ⟨G1, P1, hG1, hP1', hM1, _⟩; rcases ihN with ⟨G2, P2, hG2, hP2', hN1, _⟩
  rcases ihα with ⟨G3, P3, hG3, hP3', _, _, hα1, hα2⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hG hG3; obtain rfl := pRelTy_unique hP1 hP1'
  obtain rfl := pRelTy_unique hP1 hP2'; obtain rfl := pRelTy_unique hP1 hP3'
  have hGp := pRelCtx_presented hG
  exact canEqTm_of_left hG (.idTy hG hP1 hM1 hN1)
    (redTm_homIntro hGp (pRelTy_presented hP1) hM1 hN1 hα1)
    (.wfTm_conv (.wfTm_homIntro (pRelTy_presented hP2).wfTy
        (.wfTmEq_conv hα2.wf (.eqCtx_refl hGp.wfCtx) hA hM hN))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_idTy_cong hA hM hN)))
    (.eqTm_homIntro_cong hA hM hN hα)

/-- Induction dispatch step for `Judge.eqTm_substTm_comp`. -/
theorem step_eqTm_substTm_comp {Γ Δ Ξ A M θ₁ θ₂}
    (ih1 : CanProp (.wfSub Γ θ₁ Δ))
    (ih2 : CanProp (.wfSub Δ θ₂ Ξ))
    (ihA : CanProp (.wfTy Ξ A))
    (ihM : CanProp (.wfTm Ξ M A))
    : CanProp (.eqTm Γ (.substTm Δ (.substTy Ξ A θ₂) (.substTm Ξ A M θ₂) θ₁) (.substTm Ξ A M (.comp
      Δ θ₁ θ₂)) (.substTy Ξ A (.comp Δ θ₁ θ₂))) := by
  rcases ih1 with ⟨G, D, hG, hD, h1⟩; rcases ih2 with ⟨D1, X, hD1, hX, h2⟩
  rcases ihA with ⟨X1, P, hX1, hP⟩; rcases ihM with ⟨X2, P1, hX2, hP1, hM⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hX hX1
  obtain rfl := pRelCtx_unique hX hX2; obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
  have hPp := pRelTy_presented hP; have hc := redSub_comp hGp hXp h1 h2
  exact canEqTm_of_right hG (.substTy hG hX hP hc)
    (.wfTm_conv (.wfTm_substTm h1.wf (.wfTy_substTy h2.wf hPp.wfTy)
        (.wfTm_substTm h2.wf hPp.wfTy hM.wf))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp h1.wf h2.wf hPp.wfTy))
    (redTm_substTm hGp hXp hPp hc hM) (.eqTm_substTm_comp h1.wf h2.wf hPp.wfTy hM.wf)

/-- Induction dispatch step for `Judge.eqTm_q_ext`. -/
theorem step_eqTm_q_ext {Γ Δ A θ M}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihA : CanProp (.wfTy Δ A))
    (ihM : CanProp (.wfTm Γ M (.substTy Δ A θ)))
    : CanProp (.eqTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.ext Δ A θ M)) M
      (.substTy Δ A θ)) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihA with ⟨D1, P, hD1, hP⟩
  rcases ihM with ⟨G1, Pm, hG1, hPm, hM⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hG hG1
  obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hA := (pRelTy_presented hP).wfTy
  exact canEqTm_of_right hG (.substTy hG hD hP hθ)
    (.wfTm_conv (.wfTm_substTm (.wfSub_ext hθ.wf hA hM.wf)
        (.wfTy_substTy (.wfSub_wk hDp.wfCtx hA) hA) (.wfTm_q hDp.wfCtx hA))
      (.eqCtx_refl hGp.wfCtx)
      (.eqTy_trans (.eqTy_substTy_comp (.wfSub_ext hθ.wf hA hM.wf) (.wfSub_wk hDp.wfCtx hA) hA)
        (.eqTy_substTy_cong (.eqCtx_refl hDp.wfCtx) (.eqSub_ext_wk hθ.wf hA hM.wf) (.eqTy_refl
      hA))))
    hM (.eqTm_q_ext hθ.wf hA hM.wf)

/-- Induction dispatch step for `Judge.eqTm_map_subst`. -/
theorem step_eqTm_map_subst {Γ' Γ Δ A θ₁ θ₂ σ δ M}
    (ihσ : CanProp (.wfSub Γ' σ Γ))
    (ihA : CanProp (.wfTy Δ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM : CanProp (.wfTm Γ M (.substTy Δ A θ₁)))
    : CanProp (.eqTm Γ' (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ) (.map Δ A (.compEq Γ (.refl
      σ) δ) (.substTm Γ (.substTy Δ A θ₁) M σ)) (.substTy Δ A (.comp Γ σ θ₂))) := by
  rcases ihσ with ⟨G', G, hG', hG, hσ⟩; rcases ihA with ⟨D, P, hD, hP⟩
  rcases ihδ with ⟨G1, D1, hG1, hD1, hθ1, hθ2, hδ⟩; rcases ihM with ⟨G2, Pm, hG2, hPm, hM⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
  have hGp' := pRelCtx_presented hG'; have hGp := pRelCtx_presented hG
  have hDp := pRelCtx_presented hD; have hPp := pRelTy_presented hP
  have hc1 := redSub_comp hGp' hDp hσ hθ1; have hc2 := redSub_comp hGp' hDp hσ hθ2
  have hδc := redSubEquiv_compEq hGp' hDp hσ.wf hσ.wf hθ1.wf hθ2.wf (redSubEquiv_refl hσ) hδ
  have hMσ_raw := redTm_substTm hGp' hGp (presentedByTyFamily_substTy hGp hDp hPp hθ1) hσ hM
  have hMσ : RedTm _ (.substTy _ _ (.comp _ _ _)) G' (substTyFam G' _ _ P (.comp _ _ _)) _ :=
    substTyFam_comp hGp' hGp hσ hθ1.wf (P := P) ▸ redTm_of_eq hGp'
      (presentedByTyFamily_substTy hGp' hGp (presentedByTyFamily_substTy hGp hDp hPp hθ1) hσ)
      hGp'.wfCtx (.wfTy_substTy hc1.wf hPp.wfTy) (.eqCtx_refl hGp'.wfCtx)
      (.eqTy_substTy_comp hσ.wf hθ1.wf hPp.wfTy) hMσ_raw
      (.wfTm_conv hMσ_raw.wf (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ1.wf hPp.wfTy))
      (.eqTm_refl hMσ_raw.wf)
  exact canEqTm_of_right hG' (.substTy hG' hD hP hc2)
    (.wfTm_conv (.wfTm_substTm hσ.wf (.wfTy_substTy hθ2.wf hPp.wfTy)
        (.wfTm_map hPp.wfTy hδ.wf hM.wf))
      (.eqCtx_refl hGp'.wfCtx) (.eqTy_substTy_comp hσ.wf hθ2.wf hPp.wfTy))
    (redTm_map hGp' hDp hPp hc1 hc2 hδc hMσ) (.eqTm_map_subst hσ.wf hPp.wfTy hδ.wf hM.wf)

/-- Induction dispatch step for `Judge.eqTm_boolInd_subst`. -/
theorem step_eqTm_boolInd_subst {Γ Δ C t f b θ}
    (ihθ : CanProp (.wfSub Γ θ Δ))
    (ihC : CanProp (.wfTy (.ext Δ .bool) C))
    (iht : CanProp (.wfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true))))
    (ihf : CanProp (.wfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false))))
    (ihb : CanProp (.wfTm Δ b .bool))
    : CanProp (.eqTm Γ (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t
      f b) θ) (.boolInd (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ)) (.substTm Δ (.substTy
      (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ) (.substTm Δ (.substTy (.ext Δ .bool) C
      (subSingle Δ .bool .false)) f θ) (.substTm Δ .bool b θ)) (.substTy (.ext Δ .bool) C (.ext Δ
      .bool θ (.substTm Δ .bool b θ)))) := by
  rcases ihθ with ⟨G, D, hG, hD, hθ⟩; rcases ihC with ⟨Dext, Q, hDext, hQ⟩
  rcases iht with ⟨D1, Pt, hD1, hPt, ht⟩; rcases ihf with ⟨D2, Pf, hD2, hPf, hf⟩
  rcases ihb with ⟨D3, Pb, hD3, hPb, hb⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hD hD3; obtain rfl := pRelCtx_unique hDext (.ext hD (.bool hD))
  obtain rfl := pRelTy_unique hPb (.bool hD)
  have hDp := pRelCtx_presented hD; have hPbD := presentedByTyFamily_bool hDp
  obtain rfl := pRelTy_unique hPt
    (.substTy hD (.ext hD (.bool hD)) hQ (redSub_subSingle hDp hPbD (redTm_true hDp)))
  obtain rfl := pRelTy_unique hPf
    (.substTy hD (.ext hD (.bool hD)) hQ (redSub_subSingle hDp hPbD (redTm_false hDp)))
  exact canCase_eqTm_boolInd_subst hG hD hQ hθ ht hf hb

/-- Induction dispatch step for `Judge.eqTm_map_trans`. -/
theorem step_eqTm_map_trans {Γ Δ A θ₁ θ₂ θ₃ δ₁ δ₂ M}
    (ihA : CanProp (.wfTy Δ A))
    (ih1 : CanProp (.wfSubEq Γ δ₁ θ₁ θ₂ Δ))
    (ih2 : CanProp (.wfSubEq Γ δ₂ θ₂ θ₃ Δ))
    (ihM : CanProp (.wfTm Γ M (.substTy Δ A θ₁)))
    : CanProp (.eqTm Γ (.map Δ A (.trans θ₂ δ₁ δ₂) M) (.map Δ A δ₂ (.map Δ A δ₁ M)) (.substTy Δ A
      θ₃)) := by
  rcases ihA with ⟨D, P, hD, hP⟩; rcases ih1 with ⟨G, D1, hG, hD1, hθ1, _, hd1⟩
  rcases ih2 with ⟨G1, D2, hG1, hD2, _, hθ3, hd2⟩; rcases ihM with ⟨G2, Pm, hG2, hPm, hM⟩
  obtain rfl := pRelCtx_unique hD hD1; obtain rfl := pRelCtx_unique hD hD2
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelTy_unique hPm (.substTy hG hD hP hθ1)
  have hGp := pRelCtx_presented hG; have hDp := pRelCtx_presented hD
  have hPp := pRelTy_presented hP
  exact canEqTm_of_left hG (.substTy hG hD hP hθ3)
    (redTm_map hGp hDp hPp hθ1 hθ3 (redSubEquiv_trans hGp hDp hθ1.wf hθ3.wf hd1 hd2) hM)
    (.wfTm_map hPp.wfTy hd2.wf (.wfTm_map hPp.wfTy hd1.wf hM.wf))
    (.eqTm_map_trans hPp.wfTy hd1.wf hd2.wf hM.wf)

/-- Induction dispatch step for `Judge.eqTm_map_substTy`. -/
theorem step_eqTm_map_substTy {Γ Δ Ξ A θ₁ θ₂ σ δ M}
    (ihσ : CanProp (.wfSub Δ σ Ξ))
    (ihA : CanProp (.wfTy Ξ A))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM : CanProp (.wfTm Γ M (.substTy Ξ A (.comp Δ θ₁ σ))))
    : CanProp (.eqTm Γ (.map Δ (.substTy Ξ A σ) δ M) (.map Ξ A (.compEq Δ δ (.refl σ)) M) (.substTy
      Ξ A (.comp Δ θ₂ σ))) := by
  rcases ihσ with ⟨D, X, hD, hX, hσ⟩; rcases ihA with ⟨X1, P, hX1, hP⟩
  rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩; rcases ihM with ⟨G1, Pm, hG1, hPm, hM⟩
  obtain rfl := pRelCtx_unique hX hX1; obtain rfl := pRelCtx_unique hD hD1
  obtain rfl := pRelCtx_unique hG hG1
  have hGp := pRelCtx_presented hG; have hXp := pRelCtx_presented hX
  have hPp := pRelTy_presented hP
  have hc1 := redSub_comp hGp hXp hθ1 hσ; have hc2 := redSub_comp hGp hXp hθ2 hσ
  obtain rfl := pRelTy_unique hPm (.substTy hG hX hP hc1)
  have hδc := redSubEquiv_compEq hGp hXp hθ1.wf hθ2.wf hσ.wf hσ.wf hδ (redSubEquiv_refl hσ)
  exact canEqTm_of_right hG (.substTy hG hX hP hc2)
    (.wfTm_conv (.wfTm_map (.wfTy_substTy hσ.wf hPp.wfTy) hδ.wf
        (.wfTm_conv hM.wf (.eqCtx_refl hGp.wfCtx) (.eqTy_symm (.eqTy_substTy_comp hθ1.wf hσ.wf
      hPp.wfTy))))
      (.eqCtx_refl hGp.wfCtx) (.eqTy_substTy_comp hθ2.wf hσ.wf hPp.wfTy))
    (redTm_map hGp hXp hPp hc1 hc2 hδc hM) (.eqTm_map_substTy hσ.wf hPp.wfTy hδ.wf hM.wf)

/-- Induction dispatch step for `Judge.eqTm_map_el`. -/
theorem step_eqTm_map_el {Γ Δ c θ₁ θ₂ δ M}
    (ihc : CanProp (.wfTm Δ c .univ))
    (ihδ : CanProp (.wfSubEq Γ δ θ₁ θ₂ Δ))
    (ihM : CanProp (.wfTm Γ M (.el (.substTm Δ .univ c θ₁))))
    : CanProp (.eqTm Γ (.map Δ (.el c) δ M) (coeU Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂)
      (.resp Δ .univ c δ) M) (.el (.substTm Δ .univ c θ₂))) := by
  rcases ihc with ⟨D, Pu, hD, hPu, hc⟩; rcases ihδ with ⟨G, D1, hG, hD1, hθ1, hθ2, hδ⟩
  rcases ihM with ⟨G1, Pel, hG1, hPel, hM⟩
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
  exact canCase_eqTm_map_el hG hD hc hθ1 hθ2 hδ hM

/-- Induction dispatch step for `Judge.eqTm_boolInd_true`. -/
theorem step_eqTm_boolInd_true {Γ C t f}
    (ihC : CanProp (.wfTy (.ext Γ .bool) C))
    (iht : CanProp (.wfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true))))
    (ihf : CanProp (.wfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false))))
    : CanProp (.eqTm Γ (.boolInd C t f .true) t (.substTy (.ext Γ .bool) C (subSingle Γ .bool
      .true))) := by
  rcases ihC with ⟨Gext, Q, hGext, hQ⟩
  rcases iht with ⟨G, Pt, hG, hPt, ht⟩; rcases ihf with ⟨G1, Pf, hG1, hPf, hf⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG (.bool hG))
  have hGp := pRelCtx_presented hG; have hPb := presentedByTyFamily_bool hGp
  have hC := (pRelTy_presented hQ).wfTy
  obtain rfl := pRelTy_unique hPt
    (.substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPb (redTm_true hGp)))
  exact canEqTm_of_right hG
    (.substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPb (redTm_true hGp)))
    (.wfTm_boolInd hC ht.wf hf.wf (.wfTm_true hGp.wfCtx)) ht (.eqTm_boolInd_true hC ht.wf hf.wf)

/-- Induction dispatch step for `Judge.eqTm_boolInd_false`. -/
theorem step_eqTm_boolInd_false {Γ C t f}
    (ihC : CanProp (.wfTy (.ext Γ .bool) C))
    (iht : CanProp (.wfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true))))
    (ihf : CanProp (.wfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false))))
    : CanProp (.eqTm Γ (.boolInd C t f .false) f (.substTy (.ext Γ .bool) C (subSingle Γ .bool
      .false))) := by
  rcases ihC with ⟨Gext, Q, hGext, hQ⟩
  rcases iht with ⟨G, Pt, hG, hPt, ht⟩; rcases ihf with ⟨G1, Pf, hG1, hPf, hf⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG (.bool hG))
  have hGp := pRelCtx_presented hG; have hPb := presentedByTyFamily_bool hGp
  have hC := (pRelTy_presented hQ).wfTy
  obtain rfl := pRelTy_unique hPf
    (.substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPb (redTm_false hGp)))
  exact canEqTm_of_right hG
    (.substTy hG (.ext hG (.bool hG)) hQ (redSub_subSingle hGp hPb (redTm_false hGp)))
    (.wfTm_boolInd hC ht.wf hf.wf (.wfTm_false hGp.wfCtx)) hf (.eqTm_boolInd_false hC ht.wf hf.wf)

/-- Induction dispatch step for `Judge.eqTm_pi_beta`. -/
theorem step_eqTm_pi_beta {Γ A B b a}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (ihb : CanProp (.wfTm (.ext Γ A) b B))
    (iha : CanProp (.wfTm Γ a A))
    : CanProp (.eqTm Γ (.app A B (.lam A B b) a) (.substTm (.ext Γ A) B b (subSingle Γ A a))
      (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases ihb with ⟨Gext1, Q1, hGext1, hQ1, hb⟩; rcases iha with ⟨G1, P1, hG1, hP1, ha⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hGext (.ext hG hP)
  obtain rfl := pRelCtx_unique hGext1 (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  obtain rfl := pRelTy_unique hQ hQ1
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hQp := pRelTy_presented hQ; have hsub := redSub_subSingle hGp hPp ha
  exact canEqTm_of_right hG (.substTy hG (.ext hG hP) hQ hsub)
    (.wfTm_app hPp.wfTy hQp.wfTy (.wfTm_lam hPp.wfTy hQp.wfTy hb.wf) ha.wf)
    (redTm_substTm hGp (presentedByCtx_ext hGp hPp) hQp hsub hb)
    (.eqTm_pi_beta hPp.wfTy hQp.wfTy hb.wf ha.wf)

/-- Induction dispatch step for `Judge.eqTm_sigma_beta2`. -/
theorem step_eqTm_sigma_beta2 {Γ A B a b}
    (ihA : CanProp (.wfTy Γ A))
    (ihB : CanProp (.wfTy (.ext Γ A) B))
    (iha : CanProp (.wfTm Γ a A))
    (ihb : CanProp (.wfTm Γ b (.substTy (.ext Γ A) B (subSingle Γ A a))))
    : CanProp (.eqTm Γ (.snd A B (.pair A B a b)) b (.substTy (.ext Γ A) B (subSingle Γ A a))) := by
  rcases ihA with ⟨G, P, hG, hP⟩; rcases ihB with ⟨Gext, Q, hGext, hQ⟩
  rcases iha with ⟨G1, P1, hG1, hP1, ha⟩; rcases ihb with ⟨G2, Qb, hG2, hQb, hb⟩
  obtain rfl := pRelCtx_unique hG hG1; obtain rfl := pRelCtx_unique hG hG2
  obtain rfl := pRelCtx_unique hGext (.ext hG hP); obtain rfl := pRelTy_unique hP hP1
  have hGp := pRelCtx_presented hG; have hPp := pRelTy_presented hP
  have hA := hPp.wfTy; have hB := (pRelTy_presented hQ).wfTy
  have hsub := redSub_subSingle hGp hPp ha
  obtain rfl := pRelTy_unique hQb (.substTy hG (.ext hG hP) hQ hsub)
  exact canEqTm_of_right hG (.substTy hG (.ext hG hP) hQ hsub)
    (.wfTm_conv (.wfTm_snd hA hB (.wfTm_pair hA hB ha.wf hb.wf)) (.eqCtx_refl hGp.wfCtx)
      (.eqTy_substTy_cong (.eqCtx_refl (.wfCtx_ext hGp.wfCtx hA))
        (eqSub_subSingle_cong hGp.wfCtx hA (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hA)
          (.eqTm_sigma_beta1 hA hB ha.wf hb.wf)) (.eqTy_refl hB)))
    hb (.eqTm_sigma_beta2 hA hB ha.wf hb.wf)

end

end Papers.arxiv_2308_09621
