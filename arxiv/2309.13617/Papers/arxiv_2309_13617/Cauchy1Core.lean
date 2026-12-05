module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1Modal
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Problem 1 Stability, Literal-Formula Disproofs, and Repaired Estimates (`arXiv:2309.13617v1`)

Formalizes Lemma 1.1 (`lem:mlf-stability_est`), the literal-formula disproofs and
standing-hypothesis non-vacuity analysis of Appendix A (`lem:estEalpha`, `eqn:CalphapTT`,
`estthetatil`), the repaired `lem:estEalpha` estimate, Lemma 1.2 (`lem:rateE`), and Lemma 1.3
(`lem:rateEbounds`) of Kaltenbacher and Rundell (`arXiv:2309.13617v1`).

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Stability Estimate (`lem:mlf-stability_est`, `eqn:stability_est`) -/

/-- **Lemma 1.1 (`lem:mlf-stability_est`, `eqn:stability_est`):** for `0 < α < 1`, `0 ≤ llam`, and
`0 ≤ y`, `1 / E_{α,1}(-llam * y^α) ≤ 1 + Γ(1 - α) * llam * y^α`. -/
theorem mlf_stability_est {α llam y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hllam : 0 ≤ llam) (hy : 0 ≤ y) :
    1 / Real.mittagLefflerOne α (-llam * y ^ α) ≤ 1 + Real.Gamma (1 - α) * llam * y ^ α := by
  have hx : 0 ≤ llam * y ^ α := mul_nonneg hllam (Real.rpow_nonneg hy α)
  simpa [mul_assoc, neg_mul] using Real.one_div_mittagLefflerOne_neg_le hα0 hα1 hx

/-- Modal form of Lemma 1.1 on `[0, lbar]` with `llam = √λ_j` (`eqn:approxerr`, `eqn:propnoise`).
-/
theorem mlf_stability_est_mode {α lam_j lbar y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hy0 : 0 ≤ y) (hyl : y ≤ lbar) :
    1 / Real.mittagLefflerOne α (-√lam_j * y ^ α) ≤
      1 + Real.Gamma (1 - α) * lbar ^ α * √lam_j := by
  calc 1 / Real.mittagLefflerOne α (-√lam_j * y ^ α)
      ≤ 1 + Real.Gamma (1 - α) * √lam_j * y ^ α :=
        mlf_stability_est hα0 hα1 (Real.sqrt_nonneg lam_j) hy0
    _ ≤ 1 + Real.Gamma (1 - α) * lbar ^ α * √lam_j := by
        have hΓ : 0 ≤ Real.Gamma (1 - α) := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
        have hpow : y ^ α ≤ lbar ^ α := Real.rpow_le_rpow hy0 hyl hα0.le
        nlinarith [mul_nonneg hΓ (Real.sqrt_nonneg lam_j)]

/-! ### 2. Literal-Formula Disproofs (`lem:estEalpha`, `eqn:CalphapTT`, `estthetatil`) -/

/-- Conjugate-type exponent `p̂ := 1 + 1 / p` in `lem:estEalpha` (`appendixCauchy1.tex:7`). -/
def pHat (p : ℝ) : ℝ := 1 + 1 / p

theorem pHat_def (p : ℝ) : pHat p = 1 + 1 / p := by rfl

/-- Uniform norm `‖E_{α,β}(-·)‖_{L^∞(ℝ^+)}` appearing in `eqn:CalphapTT`. -/
def mlNegSup (α β : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ |Real.mittagLeffler α β (-x)|) '' Set.Ici 0)

theorem mlNegSup_def (α β : ℝ) :
    mlNegSup α β = sSup ((fun x : ℝ ↦ |Real.mittagLeffler α β (-x)|) '' Set.Ici 0) := by rfl

/-- Supremum `\tilde{C}_0(α, β) = sup_{\tilde{α} ∈ (α, 1)} |ψ(\tilde{α} - β) / Γ(\tilde{α} - β)|`
(`eqn:C0C1`). -/
def tildeC0 (α β : ℝ) : ℝ :=
  sSup ((fun a : ℝ ↦ |Real.digamma (a - β) / Real.Gamma (a - β)|) '' Set.Ioo α 1)

theorem tildeC0_def (α β : ℝ) :
    tildeC0 α β =
      sSup ((fun a : ℝ ↦ |Real.digamma (a - β) / Real.Gamma (a - β)|) '' Set.Ioo α 1) := by rfl

/-- Supremum `\tilde{C}_1(α, β) = sup_{\tilde{α} ∈ (α, 1)} |1 / Γ(\tilde{α} - β)|`
(`eqn:C0C1`). -/
def tildeC1 (α β : ℝ) : ℝ :=
  sSup ((fun a : ℝ ↦ |(Real.Gamma (a - β))⁻¹|) '' Set.Ioo α 1)

theorem tildeC1_def (α β : ℝ) :
    tildeC1 α β = sSup ((fun a : ℝ ↦ |(Real.Gamma (a - β))⁻¹|) '' Set.Ioo α 1) := by rfl

/-- Printed constant `C(α, p, \bar l)` in `eqn:CalphapTT` (`appendixCauchy1.tex:10-16`). -/
def paperEstEalphaConst (α p lbar : ℝ) : ℝ :=
  mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
    (pHat p / (α - pHat p)) ^ pHat p * (max 1 √lbar) ^ (α - pHat p)

theorem paperEstEalphaConst_def (α p lbar : ℝ) :
    paperEstEalphaConst α p lbar =
      mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
        (pHat p / (α - pHat p)) ^ pHat p * (max 1 √lbar) ^ (α - pHat p) := by rfl

/-- Candidate repair `C_abs` replacing `α - p̂` by `|α - p̂|` in the base fraction while retaining
`(max 1 √\bar l)^{α - p̂}`. -/
def candAbsEstEalphaConst (α p lbar : ℝ) : ℝ :=
  mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
    (pHat p / |α - pHat p|) ^ pHat p * (max 1 √lbar) ^ (α - pHat p)

theorem candAbsEstEalphaConst_def (α p lbar : ℝ) :
    candAbsEstEalphaConst α p lbar =
      mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
        (pHat p / |α - pHat p|) ^ pHat p * (max 1 √lbar) ^ (α - pHat p) := by rfl

/-- Candidate algebraic repair `C_alg` replacing `α - p̂` by `α - 1 + 1 / p` and `(max 1 √\bar l)`
by `(max 1 \bar l)^{α - 1 + 1 / p}` without fixing the `log y` and `\tilde{α} ↗ 1` growth. -/
def candAlgEstEalphaConst (α p lbar : ℝ) : ℝ :=
  mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
    (pHat p / (α - 1 + 1 / p)) ^ pHat p * (max 1 lbar) ^ (α - 1 + 1 / p)

theorem candAlgEstEalphaConst_def (α p lbar : ℝ) :
    candAlgEstEalphaConst α p lbar =
      mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
        (pHat p / (α - 1 + 1 / p)) ^ pHat p * (max 1 lbar) ^ (α - 1 + 1 / p) := by rfl

/-- Mean-value kernel `\tilde{θ}(y; \tilde{α}, β)` (`appendixCauchy1.tex:113`). -/
def thetaTilde (tildeα β y : ℝ) : ℝ :=
  y ^ (tildeα - β - 1) *
    ((Real.Gamma (tildeα - β))⁻¹ * Real.log y -
      Real.digamma (tildeα - β) / Real.Gamma (tildeα - β))

theorem thetaTilde_def (tildeα β y : ℝ) :
    thetaTilde tildeα β y =
      y ^ (tildeα - β - 1) *
        ((Real.Gamma (tildeα - β))⁻¹ * Real.log y -
          Real.digamma (tildeα - β) / Real.Gamma (tildeα - β)) := by rfl

/-- Printed right-hand side of `estthetatil` (`appendixCauchy1.tex:148-149`). -/
def paperThetaTildeRhs (α p lbar : ℝ) : ℝ :=
  let β := α / 2
  let r := 2 / pHat p
  (tildeC0 α β + tildeC1 α β) *
    (max 1 lbar) ^ ((α - β - 1) + 1 / r) / ((α - β - 1) * r + 1) ^ (1 / r)

theorem paperThetaTildeRhs_def (α p lbar : ℝ) :
    paperThetaTildeRhs α p lbar =
      (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
        (max 1 lbar) ^ ((α - α / 2 - 1) + 1 / (2 / pHat p)) /
        ((α - α / 2 - 1) * (2 / pHat p) + 1) ^ (1 / (2 / pHat p)) := by rfl

/-- Unconditional sign error in `eqn:CalphapTT`: `α - p̂ < 0` for all `α < 1` and `p > 0`. -/
theorem alpha_sub_pHat_neg {α p : ℝ} (hα : α < 1) (hp : 0 < p) : α - pHat p < 0 := by
  rw [pHat_def]
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
  linarith

/-- Standing-hypothesis non-vacuity for `lem:estEalpha`: the parameter regime
`0 ≤ llam₁`, `0 < α < 1`, `1 < p < 1 / (1 - α)`, `0 < lbar` is nonempty. -/
theorem standing_hypotheses_nonempty :
    ∃ (llam₁ α p lbar : ℝ),
      0 ≤ llam₁ ∧ 0 < α ∧ α < 1 ∧ 1 < p ∧ p < 1 / (1 - α) ∧ 0 < lbar :=
  ⟨0, 1 / 2, 3 / 2, 1, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one⟩

/-- Over `ℂ`, the base power `(p̂ / (α - p̂))^{p̂}` at `p = 2` has strictly nonzero imaginary part
for every `α < 1` (`appendixCauchy1.tex:14`). -/
theorem complex_paperBase_rpow_im_ne_zero {α : ℝ} (hα : α < 1) :
    (((pHat 2 / (α - pHat 2) : ℝ) : ℂ) ^ ((pHat 2 : ℝ) : ℂ)).im ≠ 0 := by
  have hneg : pHat 2 / (α - pHat 2) < 0 :=
    div_neg_of_pos_of_neg (by norm_num [pHat_def]) (alpha_sub_pHat_neg hα two_pos)
  have hne : ((pHat 2 / (α - pHat 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_im]
  have him : (Complex.log ((pHat 2 / (α - pHat 2) : ℝ) : ℂ) * ((pHat 2 : ℝ) : ℂ)).im =
      Real.pi + Real.pi / 2 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.log_im,
      Complex.arg_ofReal_of_neg hneg, pHat_def]
    ring
  rw [him, Real.sin_add_pi_div_two, Real.cos_pi, mul_neg_one, neg_ne_zero]
  exact (Real.exp_pos _).ne'

private lemma le_eLpNorm_Ioo_of_subinterval {a b lbar p c : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ lbar) (hp : 0 < p) (hc : 0 ≤ c)
    (hf : ∀ y ∈ Ioo a b, c ≤ |f y|) :
    ENNReal.ofReal (c * (b - a) ^ (1 / p)) ≤
      eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 lbar) :=
    Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
  have hmono : eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal p) (volume.restrict (Ioo a b)) ≤
      eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo a b)) := by
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg hc, Real.norm_eq_abs]
    exact hf y hy
  have hconst : eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal p) (volume.restrict (Ioo a b)) =
      ENNReal.ofReal (c * (b - a) ^ (1 / p)) := by
    rw [eLpNorm_const' c hp0 hpt, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal hp.le, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc,
      ENNReal.ofReal_mul hc, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab)]
  exact hconst ▸ hmono.trans (eLpNorm_mono_measure f hsub)

private lemma bddAbove_mlNegSup {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) :
    BddAbove ((fun x : ℝ ↦ |Real.mittagLeffler α β (-x)|) '' Set.Ici 0) := by
  obtain ⟨M, _, hM⟩ := Real.exists_uniform_bound_mittagLeffler_neg
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hM ⟨hα0, hα1⟩ hβ hx

private lemma mlNegSup_nonneg {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) :
    0 ≤ mlNegSup α β := by
  rw [mlNegSup_def]
  exact (abs_nonneg _).trans
    (le_csSup (bddAbove_mlNegSup hα0 hα1 hβ) ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩)

private lemma bddAbove_tildeC1 {α β : ℝ} (hβ : β < α) :
    BddAbove ((fun a : ℝ ↦ |(Real.Gamma (a - β))⁻¹|) '' Set.Ioo α 1) := by
  have hc : ContinuousOn (fun a : ℝ ↦ |(Real.Gamma (a - β))⁻¹|) (Icc α 1) := by
    refine ContinuousOn.abs (ContinuousOn.inv₀ ?_ ?_)
    · intro a ha
      have hne : ∀ m : ℕ, a - β ≠ -(m : ℝ) := fun m hm ↦ by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [ha.1]
      exact ((Real.differentiableAt_Gamma hne).comp a
        (differentiableAt_id.sub_const β)).continuousAt.continuousWithinAt
    · intro a ha
      exact (Real.Gamma_pos_of_pos (by linarith [ha.1])).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  simpa [Real.norm_eq_abs] using hM a (Ioo_subset_Icc_self ha)

private lemma tildeC1_nonneg {α β : ℝ} (hβ : β < α) (hα1 : α < 1) : 0 ≤ tildeC1 α β := by
  rw [tildeC1_def]
  exact (abs_nonneg _).trans
    (le_csSup (bddAbove_tildeC1 hβ) ⟨(α + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩)

private lemma bddAbove_tildeC0 {α β : ℝ} (hβ : β < α) (hα1 : α < 1) :
    BddAbove ((fun a : ℝ ↦ |Real.digamma (a - β) / Real.Gamma (a - β)|) '' Set.Ioo α 1) := by
  have hcG : ContinuousOn (fun a : ℝ ↦ Real.Gamma (a - β)) (Icc α 1) := by
    intro a ha
    have hne : ∀ m : ℕ, a - β ≠ -(m : ℝ) := fun m hm ↦ by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [ha.1]
    exact ((Real.differentiableAt_Gamma hne).comp a
      (differentiableAt_id.sub_const β)).continuousAt.continuousWithinAt
  obtain ⟨a₀, ha₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨α, left_mem_Icc.mpr hα1.le⟩ hcG
  have hm_pos : 0 < Real.Gamma (a₀ - β) := Real.Gamma_pos_of_pos (by linarith [ha₀.1])
  have hab : 0 < α - β := sub_pos.mpr hβ
  refine ⟨(|Real.log (α - β)| + |Real.log (1 - β)| + (α - β)⁻¹) / Real.Gamma (a₀ - β), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hax : 0 < a - β := by linarith [ha.1]
  have hG_ge : Real.Gamma (a₀ - β) ≤ Real.Gamma (a - β) := hmin (Ioo_subset_Icc_self ha)
  have hG_pos : 0 < Real.Gamma (a - β) := hm_pos.trans_le hG_ge
  have hlog : |Real.log (a - β)| ≤ |Real.log (α - β)| + |Real.log (1 - β)| := by
    rcases le_or_gt (a - β) 1 with h1 | h1
    · rw [abs_of_nonpos (Real.log_nonpos hax.le h1)]
      have hle : Real.log (α - β) ≤ Real.log (a - β) := Real.log_le_log hab (by linarith [ha.1])
      linarith [neg_le_abs (Real.log (α - β)), abs_nonneg (Real.log (1 - β))]
    · rw [abs_of_pos (Real.log_pos h1)]
      have hle : Real.log (a - β) ≤ Real.log (1 - β) := Real.log_le_log hax (by linarith [ha.2])
      linarith [le_abs_self (Real.log (1 - β)), abs_nonneg (Real.log (α - β))]
  have hdig : |Real.digamma (a - β)| ≤ |Real.log (α - β)| + |Real.log (1 - β)| + (α - β)⁻¹ := by
    have hd := Real.abs_digamma_sub_log_le hax
    have hinv : 1 / (a - β) ≤ (α - β)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hab (by linarith [ha.1])
    linarith [abs_sub_abs_le_abs_sub (Real.digamma (a - β)) (Real.log (a - β))]
  dsimp only
  rw [abs_div, abs_of_pos hG_pos]
  exact div_le_div₀ (by positivity) hdig hm_pos hG_ge

private lemma tildeC0_nonneg {α β : ℝ} (hβ : β < α) (hα1 : α < 1) : 0 ≤ tildeC0 α β := by
  rw [tildeC0_def]
  exact (abs_nonneg _).trans
    (le_csSup (bddAbove_tildeC0 hβ hα1) ⟨(α + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩)

/-- Over `ℂ`, the printed constant `paperEstEalphaConst α 2 lbar` of `eqn:CalphapTT` has
strictly nonzero imaginary part for every `0 < α < 1` and `0 < lbar`
(`appendixCauchy1.tex:14`). -/
theorem complex_paperEstEalphaConst_im_ne_zero {α lbar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < lbar) :
    ((((mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2))) : ℝ) : ℂ) *
        (((pHat 2 / (α - pHat 2) : ℝ) : ℂ) ^ ((pHat 2 : ℝ) : ℂ)) *
        ((((max 1 √lbar) ^ (α - pHat 2) : ℝ) : ℂ))).im ≠ 0 := by
  have hml_pos : 0 < mlNegSup α (α / 2) := by
    have h0 : |Real.mittagLeffler α (α / 2) (-0)| = |(Real.Gamma (α / 2))⁻¹| := by
      rw [neg_zero, Real.mittagLeffler_zero]
    have hmem : |(Real.Gamma (α / 2))⁻¹| ∈
        (fun x : ℝ ↦ |Real.mittagLeffler α (α / 2) (-x)|) '' Set.Ici 0 :=
      ⟨0, Set.mem_Ici.mpr le_rfl, h0⟩
    have hle : |(Real.Gamma (α / 2))⁻¹| ≤ mlNegSup α (α / 2) := by
      rw [mlNegSup_def]
      exact le_csSup (bddAbove_mlNegSup hα0 hα1.le (by positivity)) hmem
    have hγ : 0 < |(Real.Gamma (α / 2))⁻¹| :=
      (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hα0))).trans_le (le_abs_self _)
    exact hγ.trans_le hle
  have hc1_pos : 0 < tildeC1 α (α / 2) := by
    have hle : |(Real.Gamma ((α + 1) / 2 - α / 2))⁻¹| ≤ tildeC1 α (α / 2) := by
      rw [tildeC1_def]
      exact le_csSup (bddAbove_tildeC1 (by linarith))
        ⟨(α + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hγ : 0 < |(Real.Gamma ((α + 1) / 2 - α / 2))⁻¹| :=
      (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))).trans_le (le_abs_self _)
    exact hγ.trans_le hle
  have hc0_nn : 0 ≤ tildeC0 α (α / 2) := tildeC0_nonneg (by linarith) hα1
  have hpre_pos : 0 < mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) :=
    mul_pos hml_pos (by linarith)
  have hmax_pos : 0 < max 1 √lbar := (Real.sqrt_pos.mpr hl).trans_le (le_max_right _ _)
  have htail_pos : 0 < (max 1 √lbar) ^ (α - pHat 2) := Real.rpow_pos_of_pos hmax_pos _
  have him :
      ((((mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2))) : ℝ) : ℂ) *
          (((pHat 2 / (α - pHat 2) : ℝ) : ℂ) ^ ((pHat 2 : ℝ) : ℂ)) *
          ((((max 1 √lbar) ^ (α - pHat 2) : ℝ) : ℂ))).im =
        mlNegSup α (α / 2) * (tildeC0 α (α / 2) + tildeC1 α (α / 2)) *
          (((pHat 2 / (α - pHat 2) : ℝ) : ℂ) ^ ((pHat 2 : ℝ) : ℂ)).im *
          (max 1 √lbar) ^ (α - pHat 2) := by
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  rw [him]
  exact mul_ne_zero (mul_ne_zero hpre_pos.ne' (complex_paperBase_rpow_im_ne_zero hα1))
    htail_pos.ne'

/-- **Literal-formula disproof of `estthetatil` (`appendixCauchy1.tex:148-149`):** there exist
valid parameters `0 < α < 1`, `1 < p < 1 / (1 - α)`, `\bar l > 0`, and `\tilde{α} ∈ (α, 1)`
violating `estthetatil` (`α = 1 / 2`, `p = 3 / 2`, `\tilde{α} = 3 / 4`, `\bar l = N^{12}`). -/
theorem disproof_estthetatil :
    ∃ (α p lbar tildeα : ℝ),
      0 < α ∧ α < 1 ∧ 1 < p ∧ p < 1 / (1 - α) ∧ 0 < lbar ∧ α < tildeα ∧ tildeα < 1 ∧
      ENNReal.ofReal (paperThetaTildeRhs α p lbar) <
        eLpNorm (thetaTilde tildeα (α / 2)) (ENNReal.ofReal (2 / pHat p))
          (volume.restrict (Ioo 0 lbar)) := by
  let c₀ : ℝ := Real.digamma (1 / 2) / Real.Gamma (1 / 2)
  let B : ℝ := (tildeC0 (1 / 2) (1 / 4) + tildeC1 (1 / 2) (1 / 4)) / (1 / 10 : ℝ) ^ (5 / 6 : ℝ)
  have hB_nn : 0 ≤ B := div_nonneg (add_nonneg (tildeC0_nonneg (by norm_num) (by norm_num))
    (tildeC1_nonneg (by norm_num) (by norm_num))) (by positivity)
  let N : ℕ := max 2 (max (Nat.ceil (Real.exp (√Real.pi * (|c₀| + 1))) + 1)
    (Nat.ceil (B + 2) + 1))
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNR2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNR_exp : Real.exp (√Real.pi * (|c₀| + 1)) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (√Real.pi * (|c₀| + 1))) + 1 ≤ N :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : (Nat.ceil (Real.exp (√Real.pi * (|c₀| + 1))) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_succ_le h1)
    exact (Nat.le_ceil _).trans h2
  have hNR_B : B + 2 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (B + 2) + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (Nat.ceil (B + 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le h1)
    exact (Nat.le_ceil _).trans h2
  let lbar : ℝ := (N : ℝ) ^ 12
  have hl_pos : 0 < lbar := by dsimp only [lbar]; positivity
  have hl_ge1 : 1 ≤ lbar := one_le_pow₀ (by linarith)
  refine ⟨1 / 2, 3 / 2, lbar, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    hl_pos, by norm_num, by norm_num, ?_⟩
  have hr_eq : (2 : ℝ) / pHat (3 / 2) = 6 / 5 := by norm_num [pHat_def]
  have hrhs_eq : paperThetaTildeRhs (1 / 2) (3 / 2) lbar = B * (N : ℝ) := by
    rw [paperThetaTildeRhs_def, hr_eq, max_eq_right hl_ge1]
    have h1 : ((1 / 2 : ℝ) - (1 / 2 : ℝ) / 2 - 1) + 1 / (6 / 5 : ℝ) = 1 / 12 := by norm_num
    have h2 : ((1 / 2 : ℝ) - (1 / 2 : ℝ) / 2 - 1) * (6 / 5 : ℝ) + 1 = 1 / 10 := by norm_num
    have h3 : (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 := by norm_num
    rw [h1, h2, h3]
    have hpow : lbar ^ (1 / 12 : ℝ) = (N : ℝ) := by
      dsimp only [lbar]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]; dsimp only [B]; ring_nf
  have hlhs_ge : ENNReal.ofReal ((N : ℝ) ^ 4 / 2) ≤
      eLpNorm (thetaTilde (3 / 4) ((1 / 2 : ℝ) / 2)) (ENNReal.ofReal (6 / 5))
        (volume.restrict (Ioo 0 lbar)) := by
    have hsub := le_eLpNorm_Ioo_of_subinterval (a := lbar / 2) (b := lbar) (lbar := lbar)
      (p := 6 / 5) (c := (N : ℝ) ^ (-6 : ℝ)) (f := thetaTilde (3 / 4) ((1 / 2 : ℝ) / 2))
      (by positivity) (half_lt_self hl_pos) le_rfl (by norm_num) (by positivity) fun y hy ↦ by
        have hy0 : 0 < y := (half_pos hl_pos).trans hy.1
        rw [thetaTilde_def, show (3 / 4 : ℝ) - (1 / 2 : ℝ) / 2 = 1 / 2 by norm_num,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.Gamma_one_half_eq]
        have hhalf_ge : (N : ℝ) ≤ lbar / 2 := by
          dsimp only [lbar]
          have hpow11 : (2 : ℝ) ≤ (N : ℝ) ^ 11 := by
            calc (2 : ℝ) ≤ (N : ℝ) := hNR2
              _ = (N : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (N : ℝ) ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith
        have hlog_ge : √Real.pi * (|c₀| + 1) ≤ Real.log y := by
          calc √Real.pi * (|c₀| + 1) = Real.log (Real.exp (√Real.pi * (|c₀| + 1))) :=
                (Real.log_exp _).symm
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNR_exp
            _ ≤ Real.log (lbar / 2) := Real.log_le_log (by positivity) hhalf_ge
            _ ≤ Real.log y := Real.log_le_log (by positivity) hy.1.le
        have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hfac : 1 ≤ (√Real.pi)⁻¹ * Real.log y - Real.digamma (1 / 2) / √Real.pi := by
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hsqrt_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at hmul
          have hc₀_eq : c₀ = Real.digamma (1 / 2) / √Real.pi := by
            dsimp only [c₀]; rw [Real.Gamma_one_half_eq]
          linarith [le_abs_self c₀]
        have hypow : (N : ℝ) ^ (-6 : ℝ) ≤ y ^ (-(1 / 2 : ℝ)) := by
          calc (N : ℝ) ^ (-6 : ℝ) = lbar ^ (-(1 / 2 : ℝ)) := by
                dsimp only [lbar]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
            _ ≤ y ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hy0 hy.2.le (by norm_num)
        rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hy0 _) (by linarith))]
        calc (N : ℝ) ^ (-6 : ℝ) = (N : ℝ) ^ (-6 : ℝ) * 1 := (mul_one _).symm
          _ ≤ y ^ (-(1 / 2 : ℝ)) *
              ((√Real.pi)⁻¹ * Real.log y - Real.digamma (1 / 2) / √Real.pi) :=
              mul_le_mul hypow hfac zero_le_one (Real.rpow_nonneg hy0.le _)
    have hdiff : lbar - lbar / 2 = lbar / 2 := by ring
    rw [hdiff, show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num] at hsub
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsub
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 6 : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hsplit : (lbar / 2) ^ (5 / 6 : ℝ) = (N : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (-(5 / 6 : ℝ)) := by
      dsimp only [lbar]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (12 : ℝ) * (5 / 6 : ℝ) = 10 by norm_num,
        ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [hsplit, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (-6 : ℝ) + 10 = 4 by norm_num, show (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ 4 by norm_cast]
    exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg N) 4)).trans_eq' (by ring)
  rw [hr_eq, hrhs_eq]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_ |>.trans_le hlhs_ge
  have hN3 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc 2 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hNR2 (by positivity)
      _ ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (N : ℝ) ^ 3 := by ring
  have hN4 : (N : ℝ) ^ 3 * (N : ℝ) = (N : ℝ) ^ 4 := by ring
  nlinarith

/-- **Literal-formula disproof of `C_abs` and `C_alg` (`appendixCauchy1.tex:14-16`):** replacing
`α - p̂` by `|α - p̂|` (`candAbsEstEalphaConst`) or by `α - 1 + 1 / p` with
`max 1 \bar l^{α - 1 + 1 / p}` (`candAlgEstEalphaConst`), `lem:estEalpha` fails for large `\bar l`
and small `λ` (`α = 1 / 2`, `p = 3 / 2`, `\bar l = N^6`, `λ = 1 / (4 N^3)`). -/
theorem disproof_candAbs_and_candAlg_estEalpha :
    ∃ (α p lbar llam : ℝ),
      0 < α ∧ α < 1 ∧ 1 < p ∧ p < 1 / (1 - α) ∧ 0 < lbar ∧ 0 < llam ∧
      ENNReal.ofReal (candAbsEstEalphaConst α p lbar * (1 - α)) <
        eLpNorm (fun y ↦ Real.mittagLefflerOne α (-llam * y ^ α) -
            y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α))
          (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) ∧
      ENNReal.ofReal (candAlgEstEalphaConst α p lbar * (1 - α)) <
        eLpNorm (fun y ↦ Real.mittagLefflerOne α (-llam * y ^ α) -
            y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α))
          (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) := by
  let K₀ : ℝ := mlNegSup (1 / 2) (1 / 4) * (tildeC0 (1 / 2) (1 / 4) + tildeC1 (1 / 2) (1 / 4))
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (mlNegSup_nonneg (by norm_num) (by norm_num) (by norm_num))
    (add_nonneg (tildeC0_nonneg (by norm_num) (by norm_num))
      (tildeC1_nonneg (by norm_num) (by norm_num)))
  let A_abs : ℝ := K₀ * (pHat (3 / 2) / |(1 / 2 : ℝ) - pHat (3 / 2)|) ^ pHat (3 / 2) * (1 - 1 / 2)
  let A_alg : ℝ :=
    K₀ * (pHat (3 / 2) / ((1 / 2 : ℝ) - 1 + 1 / (3 / 2))) ^ pHat (3 / 2) * (1 - 1 / 2)
  have hpHat_nn : 0 ≤ pHat (3 / 2) := by norm_num [pHat_def]
  have hA_abs_nn : 0 ≤ A_abs := mul_nonneg (mul_nonneg hK₀_nn
    (Real.rpow_nonneg (div_nonneg hpHat_nn (abs_nonneg _)) _)) (by norm_num)
  have hA_alg_nn : 0 ≤ A_alg := mul_nonneg (mul_nonneg hK₀_nn
    (Real.rpow_nonneg (div_nonneg hpHat_nn (by norm_num)) _)) (by norm_num)
  let N : ℕ := max 2 (Nat.ceil (6 * (A_abs + A_alg)) + 2)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNR2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNR_A : 6 * (A_abs + A_alg) + 1 < (N : ℝ) := by
    have h1 : Nat.ceil (6 * (A_abs + A_alg)) + 2 ≤ N := le_max_right _ _
    have h2 : (Nat.ceil (6 * (A_abs + A_alg)) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (6 * (A_abs + A_alg))]
  let lbar : ℝ := (N : ℝ) ^ 6
  let llam : ℝ := 1 / (4 * (N : ℝ) ^ 3)
  have hl_pos : 0 < lbar := by dsimp only [lbar]; positivity
  have hllam_pos : 0 < llam := by dsimp only [llam]; positivity
  refine ⟨1 / 2, 3 / 2, lbar, llam, by norm_num, by norm_num, by norm_num, by norm_num,
    hl_pos, hllam_pos, ?_⟩
  have hnorm_ge : ENNReal.ofReal ((N : ℝ) ^ 4 / 6) ≤
      eLpNorm (fun y ↦ Real.mittagLefflerOne (1 / 2) (-llam * y ^ (1 / 2 : ℝ)) -
          y ^ ((1 / 2 : ℝ) - 1) * Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ)))
        (ENNReal.ofReal (3 / 2)) (volume.restrict (Ioo 0 lbar)) := by
    have hsub := le_eLpNorm_Ioo_of_subinterval (a := lbar / 2) (b := lbar) (lbar := lbar)
      (p := 3 / 2) (c := 1 / 3)
      (f := fun y ↦ Real.mittagLefflerOne (1 / 2) (-llam * y ^ (1 / 2 : ℝ)) -
        y ^ ((1 / 2 : ℝ) - 1) * Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ)))
      (by positivity) (half_lt_self hl_pos) le_rfl (by norm_num) (by norm_num) fun y hy ↦ by
        have hy0 : 0 < y := (half_pos hl_pos).trans hy.1
        have hN6 : (32 : ℝ) ≤ lbar / 2 := by
          dsimp only [lbar]
          have : (64 : ℝ) ≤ (N : ℝ) ^ 6 :=
            (by norm_num : (64 : ℝ) = (2 : ℝ) ^ 6).le.trans (pow_le_pow_left₀ zero_le_two hNR2 6)
          linarith
        have hy16 : 16 < y := by linarith [hy.1]
        have hy_sqrt : 4 < y ^ (1 / 2 : ℝ) := by
          calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
                rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
                  ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
                  Real.rpow_one]
            _ < y ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by norm_num) hy16 (by norm_num)
        have hy_inv : y ^ ((1 / 2 : ℝ) - 1) < 1 / 4 := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hy0.le]
          exact (inv_lt_comm₀ (by positivity) (by positivity)).mpr (by linarith)
        have hy_up : y ^ (1 / 2 : ℝ) < (N : ℝ) ^ 3 := by
          calc y ^ (1 / 2 : ℝ) < lbar ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hy0.le hy.2 (by norm_num)
            _ = (N : ℝ) ^ 3 := by
                dsimp only [lbar]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
        have harg_le : llam * y ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
          dsimp only [llam]
          have hmul := mul_le_mul_of_nonneg_left hy_up.le
            (by positivity : 0 ≤ 1 / (4 * (N : ℝ) ^ 3))
          refine hmul.trans_eq ?_
          field_simp [(by positivity : (N : ℝ) ^ 3 ≠ 0)]
        have hγ_le2 : Real.Gamma (1 - 1 / 2) ≤ 2 := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
            show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
          exact Real.sqrt_le_sqrt Real.pi_le_four
        have hml1_ge : (2 / 3 : ℝ) ≤ Real.mittagLefflerOne (1 / 2) (-llam * y ^ (1 / 2 : ℝ)) := by
          rw [Real.mittagLefflerOne_def,
            show -llam * y ^ (1 / 2 : ℝ) = -(llam * y ^ (1 / 2 : ℝ)) by ring]
          have hlb := Real.inv_one_add_gamma_mul_le_mittagLefflerOne_neg (α := 1 / 2)
            (x := llam * y ^ (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (mul_nonneg hllam_pos.le (Real.rpow_nonneg hy0.le _))
          rw [Real.mittagLefflerOne_def] at hlb
          have hden : 1 + Real.Gamma (1 - 1 / 2) * (llam * y ^ (1 / 2 : ℝ)) ≤ 3 / 2 := by
            nlinarith [mul_nonneg hllam_pos.le (Real.rpow_nonneg hy0.le (1 / 2 : ℝ))]
          exact (by norm_num : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹).trans_le
            ((inv_anti₀ (by positivity) hden).trans hlb)
        have hml_le1 : |Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ))| ≤ 1 := by
          rw [show -llam * y ^ (1 / 2 : ℝ) = -(llam * y ^ (1 / 2 : ℝ)) by ring]
          exact Real.abs_mittagLeffler_self_neg_le_one (α := 1 / 2) (by norm_num) (by norm_num)
            (mul_nonneg hllam_pos.le (Real.rpow_nonneg hy0.le _))
        have hterm2 : y ^ ((1 / 2 : ℝ) - 1) *
            Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ)) ≤ 1 / 4 := by
          calc y ^ ((1 / 2 : ℝ) - 1) *
                Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ))
              ≤ |y ^ ((1 / 2 : ℝ) - 1) *
                  Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ))| := le_abs_self _
            _ = y ^ ((1 / 2 : ℝ) - 1) *
                  |Real.mittagLeffler (1 / 2) (1 / 2) (-llam * y ^ (1 / 2 : ℝ))| := by
                rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
            _ ≤ (1 / 4) * 1 := mul_le_mul hy_inv.le hml_le1 (abs_nonneg _) (by norm_num)
            _ = 1 / 4 := mul_one _
        exact (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3 - 1 / 4).trans
          ((sub_le_sub hml1_ge hterm2).trans (le_abs_self _))
    have hdiff : lbar - lbar / 2 = lbar / 2 := by ring
    rw [hdiff, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hsub
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsub
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hsplit : (lbar / 2) ^ (2 / 3 : ℝ) = (N : ℝ) ^ 4 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      dsimp only [lbar]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (6 : ℝ) * (2 / 3 : ℝ) = 4 by norm_num,
        show (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ 4 by norm_cast,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg N) 4))
      (by norm_num)).trans_eq' (by ring)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_le_N3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN3_le_N4 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
  refine ⟨?_, ?_⟩
  · have habs_le : candAbsEstEalphaConst (1 / 2) (3 / 2) lbar * (1 - 1 / 2) ≤ A_abs := by
      rw [candAbsEstEalphaConst_def, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
      have hmax1 : 1 ≤ max 1 √lbar := le_max_left _ _
      have hrp : (max 1 √lbar) ^ ((1 / 2 : ℝ) - pHat (3 / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hmax1
          (alpha_sub_pHat_neg (by norm_num) (by norm_num)).le
      have hbase_nn : 0 ≤ K₀ * (pHat (3 / 2) / |(1 / 2 : ℝ) - pHat (3 / 2)|) ^ pHat (3 / 2) :=
        mul_nonneg hK₀_nn
          (Real.rpow_nonneg (div_nonneg (by norm_num [pHat_def]) (abs_nonneg _)) _)
      dsimp only [K₀, A_abs] at hbase_nn ⊢
      nlinarith
    exact ((ENNReal.ofReal_le_ofReal habs_le).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))).trans_le hnorm_ge
  · have halg_eq :
        candAlgEstEalphaConst (1 / 2) (3 / 2) lbar * (1 - 1 / 2) = A_alg * (N : ℝ) := by
      rw [candAlgEstEalphaConst_def, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
      have hl1 : (1 : ℝ) ≤ lbar := one_le_pow₀ hN1
      rw [max_eq_right hl1]
      have hpow : lbar ^ ((1 / 2 : ℝ) - 1 + 1 / (3 / 2 : ℝ)) = (N : ℝ) := by
        dsimp only [lbar]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hpow]; dsimp only [K₀, A_alg]; ring
    rw [halg_eq]
    have hgt : A_alg * (N : ℝ) < (N : ℝ) ^ 4 / 6 := by
      have hN3_gt : 6 * A_alg < (N : ℝ) ^ 3 := by linarith
      have hmul := mul_lt_mul_of_pos_right hN3_gt (by positivity : 0 < (N : ℝ) / 6)
      exact (hmul.trans_eq' (by ring)).trans_eq (by ring)
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt).trans_le hnorm_ge

/-! ### 3. Repaired `lem:estEalpha` (`appendixCauchy1.tex:6-24`) -/

private lemma hasDerivAt_abelKernel_param {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.abelKernel t s)
      ((Real.Gamma x)⁻¹ * (s ^ (x - 1) * Real.log s) -
        (Real.digamma x / Real.Gamma x) * s ^ (x - 1)) x := by
  have hx_ne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hlogG : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma x) x :=
    Real.hasDerivAt_log_Gamma hx_ne
  have hG_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hG_cont : ContinuousAt Real.Gamma x := (Real.differentiableAt_Gamma hx_ne).continuousAt
  have hev : (fun t : ℝ ↦ Real.exp ((Real.log ∘ Real.Gamma) t)) =ᶠ[𝓝 x] Real.Gamma := by
    filter_upwards [hG_cont.eventually (Ioi_mem_nhds hG_pos)] with t ht
    exact Real.exp_log ht
  have hG : HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
    refine (hlogG.exp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    change Real.exp (Real.log (Real.Gamma x)) * Real.digamma x = _
    rw [Real.exp_log hG_pos]
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.Gamma t)⁻¹) (-Real.digamma x / Real.Gamma x) x := by
    refine (hG.inv hG_pos.ne').congr_deriv ?_
    field_simp [hG_pos.ne']
  have hpow : HasDerivAt (fun t : ℝ ↦ s ^ (t - 1)) (s ^ (x - 1) * Real.log s) x := by
    refine (((hasDerivAt_id x).sub_const 1).const_rpow hs).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hev_abel : (fun t : ℝ ↦ (Real.Gamma t)⁻¹ * s ^ (t - 1)) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ Real.abelKernel t s) := by
    filter_upwards with t
    exact (Real.abelKernel_of_pos hs).symm
  refine ((hinv.mul hpow).congr_of_eventuallyEq hev_abel.symm).congr_deriv ?_
  ring

private lemma abs_log_le_inv_mul_rpow {s δ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hδ : 0 < δ) :
    |Real.log s| ≤ δ⁻¹ * s ^ (-δ) := by
  rw [abs_of_nonpos (Real.log_nonpos hs0.le hs1)]
  have hpow_pos : 0 < (s⁻¹) ^ δ := Real.rpow_pos_of_pos (inv_pos.mpr hs0) δ
  have h1 : Real.log ((s⁻¹) ^ δ) ≤ (s⁻¹) ^ δ - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow (inv_pos.mpr hs0), Real.log_inv] at h1
  have h2 : δ * (-Real.log s) ≤ s ^ (-δ) := by
    rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le] at h1
    linarith
  calc -Real.log s = δ⁻¹ * (δ * (-Real.log s)) := by field_simp [hδ.ne']
    _ ≤ δ⁻¹ * s ^ (-δ) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)

private lemma exists_abelKernel_diff_bounds {μ₀ δ lbar : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ ≤ 1) (hδ0 : 0 < δ) (hδμ : δ < μ₀) :
    ∃ (B₁ B₂ : ℝ), 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ ⦃μ₁ μ₂ s : ℝ⦄, μ₀ ≤ μ₂ → μ₂ ≤ μ₁ → μ₁ ≤ 1 → s ∈ Ioo 0 lbar →
        |Real.abelKernel μ₁ s - Real.abelKernel μ₂ s| ≤
          (μ₁ - μ₂) * (B₁ * s ^ (μ₀ - δ - 1) + B₂) := by
  have hcG : ContinuousOn Real.Gamma (Icc μ₀ 1) := by
    refine fun x hx ↦ (Real.differentiableAt_Gamma fun m ↦ ?_).continuousAt.continuousWithinAt
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [hx.1]
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨μ₀, left_mem_Icc.mpr hμ₁⟩ hcG
  have hm_pos : 0 < Real.Gamma x₀ := Real.Gamma_pos_of_pos (hμ₀.trans_le hx₀.1)
  let K₁ : ℝ := (|Real.log μ₀| + μ₀⁻¹) / Real.Gamma x₀
  let K₂ : ℝ := (Real.Gamma x₀)⁻¹
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂ * δ⁻¹, K₁ + K₂ * Real.log (max 1 lbar), by positivity,
    add_nonneg hK₁ (mul_nonneg hK₂ (Real.log_nonneg (le_max_left _ _))), ?_⟩
  intro μ₁ μ₂ s hμ₂ hμ₂₁ hμ₁ hs
  rcases hμ₂₁.eq_or_lt with rfl | hlt
  · simp
  · have hderiv_all : ∀ x ∈ Icc μ₂ μ₁, HasDerivAt (fun t : ℝ ↦ Real.abelKernel t s)
        ((Real.Gamma x)⁻¹ * (s ^ (x - 1) * Real.log s) -
          (Real.digamma x / Real.Gamma x) * s ^ (x - 1)) x :=
      fun x hx ↦ hasDerivAt_abelKernel_param hs.1 (hμ₀.trans_le (hμ₂.trans hx.1))
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.abelKernel t s) (Icc μ₂ μ₁) :=
      fun x hx ↦ (hderiv_all x hx).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.abelKernel t s) _ hlt
      hcont (fun x hx ↦ hderiv_all x (Ioo_subset_Icc_self hx))
    have hdiff_eq : Real.abelKernel μ₁ s - Real.abelKernel μ₂ s =
        ((Real.Gamma x)⁻¹ * (s ^ (x - 1) * Real.log s) -
          (Real.digamma x / Real.Gamma x) * s ^ (x - 1)) * (μ₁ - μ₂) := by
      rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hx_icc : x ∈ Icc μ₀ 1 := ⟨hμ₂.trans hx.1.le, hx.2.le.trans hμ₁⟩
    have hx_pos : 0 < x := hμ₀.trans_le hx_icc.1
    have hG_ge : Real.Gamma x₀ ≤ Real.Gamma x := hmin hx_icc
    have hG_pos : 0 < Real.Gamma x := hm_pos.trans_le hG_ge
    have hinv_le : (Real.Gamma x)⁻¹ ≤ K₂ := inv_anti₀ hm_pos hG_ge
    have hdig_le : |Real.digamma x / Real.Gamma x| ≤ K₁ := by
      have hlog : |Real.log x| ≤ |Real.log μ₀| := by
        rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx_icc.2)]
        exact (neg_le_neg (Real.log_le_log hμ₀ hx_icc.1)).trans (neg_le_abs (Real.log μ₀))
      have hd : |Real.digamma x| ≤ |Real.log μ₀| + μ₀⁻¹ := by
        have h1 := Real.abs_digamma_sub_log_le hx_pos
        have h2 : 1 / x ≤ μ₀⁻¹ := by rw [one_div]; exact inv_anti₀ hμ₀ hx_icc.1
        linarith [abs_sub_abs_le_abs_sub (Real.digamma x) (Real.log x)]
      rw [abs_div, abs_of_pos hG_pos]
      exact div_le_div₀ (by positivity) hd hm_pos hG_ge
    have hderiv_bd : |(Real.Gamma x)⁻¹ * (s ^ (x - 1) * Real.log s) -
        (Real.digamma x / Real.Gamma x) * s ^ (x - 1)| ≤
        K₂ * (s ^ (x - 1) * |Real.log s|) + K₁ * s ^ (x - 1) := by
      calc |(Real.Gamma x)⁻¹ * (s ^ (x - 1) * Real.log s) -
              (Real.digamma x / Real.Gamma x) * s ^ (x - 1)|
          ≤ |(Real.Gamma x)⁻¹ * (s ^ (x - 1) * Real.log s)| +
              |(Real.digamma x / Real.Gamma x) * s ^ (x - 1)| := abs_sub _ _
        _ = (Real.Gamma x)⁻¹ * (s ^ (x - 1) * |Real.log s|) +
              |Real.digamma x / Real.Gamma x| * s ^ (x - 1) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hG_pos),
              abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        _ ≤ K₂ * (s ^ (x - 1) * |Real.log s|) + K₁ * s ^ (x - 1) :=
            add_le_add (mul_le_mul_of_nonneg_right hinv_le
              (mul_nonneg (Real.rpow_nonneg hs.1.le _) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_right hdig_le (Real.rpow_nonneg hs.1.le _))
    have hspatial : K₂ * (s ^ (x - 1) * |Real.log s|) + K₁ * s ^ (x - 1) ≤
        (K₁ + K₂ * δ⁻¹) * s ^ (μ₀ - δ - 1) + (K₁ + K₂ * Real.log (max 1 lbar)) := by
      rcases le_or_gt s 1 with hs1 | hs1
      · have hp1 : s ^ (x - 1) ≤ s ^ (μ₀ - δ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hs.1 hs1 (by linarith [hx_icc.1])
        have hp2 : s ^ (x - 1) * |Real.log s| ≤ δ⁻¹ * s ^ (μ₀ - δ - 1) := by
          calc s ^ (x - 1) * |Real.log s|
              ≤ s ^ (μ₀ - 1) * (δ⁻¹ * s ^ (-δ)) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hs.1 hs1 (by linarith [hx_icc.1]))
                  (abs_log_le_inv_mul_rpow hs.1 hs1 hδ0) (abs_nonneg _)
                  (Real.rpow_nonneg hs.1.le _)
            _ = δ⁻¹ * (s ^ (μ₀ - 1) * s ^ (-δ)) := by ring
            _ = δ⁻¹ * s ^ (μ₀ - δ - 1) := by
                rw [← Real.rpow_add hs.1, show μ₀ - 1 + -δ = μ₀ - δ - 1 by ring]
        have hpos2 : 0 ≤ K₁ + K₂ * Real.log (max 1 lbar) :=
          add_nonneg hK₁ (mul_nonneg hK₂ (Real.log_nonneg (le_max_left _ _)))
        nlinarith
      · have hp1 : s ^ (x - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs1.le (by linarith [hx_icc.2])
        have hlog_s : |Real.log s| ≤ Real.log (max 1 lbar) := by
          rw [abs_of_pos (Real.log_pos hs1)]
          exact Real.log_le_log hs.1 (hs.2.le.trans (le_max_right 1 lbar))
        have hp2 : s ^ (x - 1) * |Real.log s| ≤ Real.log (max 1 lbar) := by
          calc s ^ (x - 1) * |Real.log s| ≤ 1 * Real.log (max 1 lbar) :=
                mul_le_mul hp1 hlog_s (abs_nonneg _) zero_le_one
            _ = Real.log (max 1 lbar) := one_mul _
        have hpos1 : 0 ≤ (K₁ + K₂ * δ⁻¹) * s ^ (μ₀ - δ - 1) := by positivity
        nlinarith
    rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt), mul_comm]
    exact mul_le_mul_of_nonneg_left (hderiv_bd.trans hspatial) (sub_nonneg.mpr hlt.le)

private lemma eLpNorm_ofReal_eq_ofReal_integral {f : ℝ → ℝ} {r : ℝ} {μ : Measure ℝ}
    (hr : 0 < r) (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ |f x| ^ r) μ) :
    eLpNorm f (ENNReal.ofReal r) μ = ENNReal.ofReal ((∫ x, |f x| ^ r ∂μ) ^ (1 / r)) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hrt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hf, ENNReal.toReal_ofReal hr.le]
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) = ENNReal.ofReal (∫ x, |f x| ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) (by positivity)]

private lemma integrableOn_rpow_Ioo {γ lbar : ℝ} (hγ : -1 < γ) (hl : 0 < lbar) :
    IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 lbar) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hγ)

private lemma eLpNorm_rpow_Ioo_lt_top {γ r lbar : ℝ}
    (hr : 0 < r) (hγr : -1 < γ * r) (hl : 0 < lbar) :
    eLpNorm (fun s : ℝ ↦ s ^ γ) (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) < ⊤ := by
  have haesm : AEStronglyMeasurable (fun s : ℝ ↦ s ^ γ) (volume.restrict (Ioo 0 lbar)) :=
    (ContinuousOn.rpow_const (s := Ioo 0 lbar) continuousOn_id
      fun _ hs ↦ Or.inl hs.1.ne').aestronglyMeasurable measurableSet_Ioo
  have hint : IntegrableOn (fun s : ℝ ↦ |s ^ γ| ^ r) (Ioo 0 lbar) := by
    refine (integrableOn_rpow_Ioo hγr hl).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos (Real.rpow_pos_of_pos hs.1 γ), ← Real.rpow_mul hs.1.le]
  rw [eLpNorm_ofReal_eq_ofReal_integral hr haesm hint]
  exact ENNReal.ofReal_lt_top

/-- **Repaired `lem:estEalpha` (`appendixCauchy1.tex:6-24`):** for any `0 < α₀ < 1`,
`1 ≤ p < 1 / (1 - α₀)`, `\bar l > 0`, and `llam₁ ≥ 0`, there exists `C > 0` independent of
`α ∈ [α₀, 1)` and `llam > llam₁` such that
`‖E_{α,1}(-llam ·^α) - ·^{α-1} E_{α,α}(-llam ·^α)‖_{L^p(0, \bar l)} ≤ C (1 - α)`. -/
theorem repaired_estEalpha_eLpNorm {α₀ p lbar llam₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₀_lt : α₀ < 1) (hp1 : 1 ≤ p) (hp_lt : p < 1 / (1 - α₀))
    (hl : 0 < lbar) (hllam₁ : 0 ≤ llam₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃α llam : ℝ⦄, α ∈ Ico α₀ 1 → llam₁ < llam →
      eLpNorm (fun y ↦ Real.mittagLefflerOne α (-llam * y ^ α) -
          y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α))
        (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) ≤
        ENNReal.ofReal (C * (1 - α)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have h1α₀ : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt
  have hε : 0 < α₀ - 1 + 1 / p := by
    have hmul : p * (1 - α₀) < 1 := (lt_div_iff₀ h1α₀).mp hp_lt
    have hdiv : 1 - α₀ < 1 / p := (lt_div_iff₀ hp_pos).mpr (by linarith)
    linarith
  have hε_le : α₀ - 1 + 1 / p ≤ α₀ := by
    have hp_inv : 1 / p ≤ 1 := div_le_one_of_le₀ hp1 hp_pos.le
    linarith
  let β : ℝ := α₀ / 2
  let r : ℝ := 2 * p / (p + 1)
  let δ : ℝ := (α₀ - 1 + 1 / p) / 4
  have hβ_pos : 0 < β := half_pos hα₀
  have hβ_le1 : β ≤ 1 := by dsimp only [β]; linarith
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_inv : r⁻¹ + r⁻¹ = 1 + p⁻¹ := by
    dsimp only [r]; field_simp [hp_pos.ne']; ring
  have hβr : -1 < (β - 1) * r := by
    have h1 : (β - 1) * r + 1 = r * (α₀ - 1 + 1 / p) / 2 := by
      dsimp only [β, r]; field_simp [hp_pos.ne']; ring
    linarith [show 0 < r * (α₀ - 1 + 1 / p) / 2 by positivity]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδβ : δ < β := by dsimp only [δ, β]; linarith
  have hβδr : -1 < (β - δ - 1) * r := by
    have h1 : (β - δ - 1) * r + 1 = r * (α₀ - 1 + 1 / p) / 4 := by
      dsimp only [β, r, δ]; field_simp [hp_pos.ne']; ring
    linarith [show 0 < r * (α₀ - 1 + 1 / p) / 4 by positivity]
  obtain ⟨M, hM_pos, hM⟩ := Real.exists_uniform_bound_mittagLeffler_neg
  obtain ⟨B₁, B₂, hB₁, hB₂, habel⟩ := exists_abelKernel_diff_bounds hβ_pos hβ_le1 hδ0 hδβ
  let N₁ : ℝ := M * (eLpNorm (fun s : ℝ ↦ s ^ (β - 1)) (ENNReal.ofReal r)
    (volume.restrict (Ioo 0 lbar))).toReal
  let N₂ : ℝ := B₁ * (eLpNorm (fun s : ℝ ↦ s ^ (β - δ - 1)) (ENNReal.ofReal r)
    (volume.restrict (Ioo 0 lbar))).toReal +
    B₂ * (eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal r)
      (volume.restrict (Ioo 0 lbar))).toReal
  have hN₁_nn : 0 ≤ N₁ := mul_nonneg hM_pos.le ENNReal.toReal_nonneg
  have hN₂_nn : 0 ≤ N₂ := add_nonneg (mul_nonneg hB₁ ENNReal.toReal_nonneg)
    (mul_nonneg hB₂ ENNReal.toReal_nonneg)
  refine ⟨N₁ * N₂ + 1, by positivity, ?_⟩
  intro α llam hα hllam
  have hα_pos : 0 < α := hα₀.trans_le hα.1
  have hα_lt1 : α < 1 := hα.2
  have hllam_pos : 0 < llam := hllam₁.trans_lt hllam
  have hβα : β < α := by dsimp only [β]; linarith [hα.1]
  let f : ℝ → ℝ := Real.mittagLefflerKernel α β llam
  let g : ℝ → ℝ := fun s ↦ Real.abelKernel (1 - β) s - Real.abelKernel (α - β) s
  have hae : (fun y ↦ Real.mittagLefflerOne α (-llam * y ^ α) -
        y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α)) =ᵐ[volume.restrict (Ioo 0 lbar)]
      Real.causalConv f g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [← Real.mittagLefflerKernel_of_pos hy.1,
      Real.mittagLefflerOne_sub_mittagLefflerKernel_eq_causalConv hα_pos hα_lt1 hβ_pos hβα llam
        hy.1]
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 lbar)) :=
    (Real.integrableOn_mittagLefflerKernel_Ioo hα_pos hβ_pos llam lbar).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 lbar)) :=
    ((Real.integrableOn_abelKernel_Ioo (sub_pos.mpr (hβα.trans hα_lt1)) lbar).sub
      (Real.integrableOn_abelKernel_Ioo (sub_pos.mpr hβα) lbar)).aestronglyMeasurable
  have hqrp : (ENNReal.ofReal r)⁻¹ + (ENNReal.ofReal r)⁻¹ = 1 + (ENNReal.ofReal p)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hr_inv,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have hyoung := Real.eLpNorm_causalConv_Ioo_le (T := lbar) (p := ENNReal.ofReal p)
    (q := ENNReal.ofReal r) (r := ENNReal.ofReal r)
    (ENNReal.one_le_ofReal.mpr hr1) (ENNReal.one_le_ofReal.mpr hr1) hqrp hf_meas hg_meas
  have hf_le :
      eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) ≤ ENNReal.ofReal N₁ := by
    have hmono : eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) ≤
        eLpNorm (fun s : ℝ ↦ M * s ^ (β - 1)) (ENNReal.ofReal r)
          (volume.restrict (Ioo 0 lbar)) := by
      refine eLpNorm_mono_ae_real hf_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [f]
      rw [Real.norm_eq_abs, Real.mittagLefflerKernel_of_pos hs.1, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
        show -llam * s ^ α = -(llam * s ^ α) by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hM ⟨hα_pos, hα_lt1.le⟩ hβ_pos.le (mul_nonneg hllam_pos.le (Real.rpow_nonneg hs.1.le _)))
        (Real.rpow_nonneg hs.1.le _)
    have hsmul : eLpNorm (fun s : ℝ ↦ M * s ^ (β - 1)) (ENNReal.ofReal r)
          (volume.restrict (Ioo 0 lbar)) = ENNReal.ofReal N₁ := by
      have h1 := eLpNorm_const_smul M (fun s : ℝ ↦ s ^ (β - 1)) (ENNReal.ofReal r)
        (volume.restrict (Ioo 0 lbar))
      have h2 : (M • fun s : ℝ ↦ s ^ (β - 1)) = fun s : ℝ ↦ M * s ^ (β - 1) := by ext s; simp
      rw [h2, Real.eNorm_eq_ofReal_abs, abs_of_pos hM_pos,
        ← ENNReal.ofReal_toReal (eLpNorm_rpow_Ioo_lt_top hr_pos hβr hl).ne,
        ← ENNReal.ofReal_mul hM_pos.le] at h1
      exact h1
    exact hmono.trans_eq hsmul
  have hg_le : eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) ≤
      ENNReal.ofReal ((1 - α) * N₂) := by
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_lt1.le
    have hmono : eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) ≤
        eLpNorm (((1 - α) * B₁) • (fun s : ℝ ↦ s ^ (β - δ - 1)) +
          ((1 - α) * B₂) • (fun _ : ℝ ↦ (1 : ℝ)))
          (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) := by
      refine eLpNorm_mono_ae_real hg_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Real.norm_eq_abs]
      have hbd := habel (μ₁ := 1 - β) (μ₂ := α - β) (by dsimp only [β]; linarith [hα.1])
        (by linarith [hα_lt1]) (by linarith [hβ_pos]) hs
      rw [show (1 - β) - (α - β) = 1 - α by ring] at hbd
      exact hbd.trans_eq (by ring)
    have h1_lt : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal r)
        (volume.restrict (Ioo 0 lbar)) < ⊤ := by
      refine (eLpNorm_le_of_ae_bound (C := 1) aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ by simp)).trans_lt ?_
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    calc eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar))
        ≤ eLpNorm (((1 - α) * B₁) • (fun s : ℝ ↦ s ^ (β - δ - 1)) +
            ((1 - α) * B₂) • (fun _ : ℝ ↦ (1 : ℝ)))
            (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) := hmono
      _ ≤ eLpNorm (((1 - α) * B₁) • (fun s : ℝ ↦ s ^ (β - δ - 1)))
            (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) +
          eLpNorm (((1 - α) * B₂) • (fun _ : ℝ ↦ (1 : ℝ)))
            (ENNReal.ofReal r) (volume.restrict (Ioo 0 lbar)) :=
          eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hr1)
      _ = ENNReal.ofReal ((1 - α) * N₂) := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg h1α hB₁),
            abs_of_nonneg (mul_nonneg h1α hB₂),
            ← ENNReal.ofReal_toReal (eLpNorm_rpow_Ioo_lt_top hr_pos hβδr hl).ne,
            ← ENNReal.ofReal_toReal h1_lt.ne,
            ← ENNReal.ofReal_mul (mul_nonneg h1α hB₁), ← ENNReal.ofReal_mul (mul_nonneg h1α hB₂),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [N₂]; ring
  have hprod : ENNReal.ofReal N₁ * ENNReal.ofReal ((1 - α) * N₂) ≤
      ENNReal.ofReal ((N₁ * N₂ + 1) * (1 - α)) := by
    rw [← ENNReal.ofReal_mul hN₁_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sub_pos.mpr hα_lt1]
  exact (eLpNorm_congr_ae hae).trans_le
    ((hyoung.trans (mul_le_mul' hf_le hg_le)).trans hprod)

/-! ### 4. Convergence Rates for `d_α` (`lem:rateE`, `eqn:rateE`) -/

/-- First-order linear ODE satisfied by `mlExpDiff α llam` for `α > 0`, `y > 0`
(`appendixCauchy1.tex:185-188`). -/
theorem hasDerivAt_mlExpDiff {α llam y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (mlExpDiff α llam)
      (llam * ((Real.mittagLefflerOne α (-llam * y ^ α) -
        y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α)) - mlExpDiff α llam y)) y := by
  have h1 := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα (-llam) hy
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-llam * t)) (-llam * Real.exp (-llam * y)) y := by
    refine (((hasDerivAt_id y).const_mul (-llam)).exp).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hfn : (fun t : ℝ ↦ Real.mittagLefflerOne α (-llam * t ^ α) - Real.exp (-llam * t)) =
      mlExpDiff α llam := by
    ext t; exact (mlExpDiff_def α llam t).symm
  rw [← hfn]
  refine (h1.sub h2).congr_deriv ?_
  dsimp only; ring

private lemma continuous_mlExpDiff {α : ℝ} (hα : 0 < α) (llam : ℝ) :
    Continuous (mlExpDiff α llam) := by
  have hfn : mlExpDiff α llam = fun t : ℝ ↦
      Real.mittagLeffler α 1 (-llam * t ^ α) - Real.exp (-llam * t) := by
    ext t; rw [mlExpDiff_def, Real.mittagLefflerOne_def]
  rw [hfn]
  exact ((Real.contDiff_mittagLeffler hα 1).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))).sub
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- **Lemma 1.2 (`lem:rateE`, `eqn:rateE`):** for `0 < α₀ < 1`, `1 ≤ p < 1 / (1 - α₀)`,
`\bar l > 0`, and `llam₁ ≥ 0`, there exists `C > 0` such that for all `α ∈ [α₀, 1)` and
`llam > llam₁`, `‖d_α‖_{L^∞(0, \bar l)} ≤ C llam^{1/p} (1 - α)` and
`‖d_α‖_{L^p(0, \bar l)} ≤ C (1 - α)`. -/
theorem rateE_estimates {α₀ p lbar llam₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₀_lt : α₀ < 1) (hp1 : 1 ≤ p) (hp_lt : p < 1 / (1 - α₀))
    (hl : 0 < lbar) (hllam₁ : 0 ≤ llam₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃α llam : ℝ⦄, α ∈ Ico α₀ 1 → llam₁ < llam →
      (∀ y ∈ Icc 0 lbar, |mlExpDiff α llam y| ≤ C * llam ^ (1 / p) * (1 - α)) ∧
      eLpNorm (mlExpDiff α llam) ⊤ (volume.restrict (Ioo 0 lbar)) ≤
        ENNReal.ofReal (C * llam ^ (1 / p) * (1 - α)) ∧
      eLpNorm (mlExpDiff α llam) (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) ≤
        ENNReal.ofReal (C * (1 - α)) := by
  obtain ⟨C, hC_pos, hC⟩ := repaired_estEalpha_eLpNorm hα₀ hα₀_lt hp1 hp_lt hl hllam₁
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨C, hC_pos, fun α llam hα hllam ↦ ?_⟩
  have hα_pos : 0 < α := hα₀.trans_le hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  have hllam_pos : 0 < llam := hllam₁.trans_lt hllam
  let w : ℝ → ℝ := fun y ↦ Real.mittagLefflerOne α (-llam * y ^ α) -
    y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α)
  have hw_cont : ContinuousOn w (Ioo 0 lbar) := by
    have hfn : w = fun y ↦ Real.mittagLeffler α 1 (-llam * y ^ α) -
        y ^ (α - 1) * Real.mittagLeffler α α (-llam * y ^ α) := by
      ext y; dsimp only [w]; rw [Real.mittagLefflerOne_def]
    rw [hfn]
    exact (((Real.contDiff_mittagLeffler hα_pos 1).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le))).continuousOn.sub
      ((ContinuousOn.rpow_const (s := Ioo 0 lbar) continuousOn_id
        fun _ hy ↦ Or.inl hy.1.ne').mul
        ((Real.contDiff_mittagLeffler hα_pos α).continuous.comp
          (continuous_const.mul
            (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le))).continuousOn))
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo 0 lbar)) :=
    hw_cont.aestronglyMeasurable measurableSet_Ioo
  have hw_elp : eLpNorm w (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) ≤
      ENNReal.ofReal (C * (1 - α)) := hC hα hllam
  have hmem : MemLp w (ENNReal.ofReal p) (volume.restrict (Ioo 0 lbar)) :=
    hw_elp.trans_lt ENNReal.ofReal_lt_top
  have hw_int : IntegrableOn (fun τ ↦ |w τ| ^ p) (Ioo 0 lbar) := by
    change Integrable (fun τ ↦ |w τ| ^ p) (volume.restrict (Ioo 0 lbar))
    simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow hp0 hpt
  have hw_eq := eLpNorm_ofReal_eq_ofReal_integral hp_pos hw_meas hw_int
  have hw_rpow_le : (∫ τ in Ioo 0 lbar, |w τ| ^ p) ^ (1 / p) ≤ C * (1 - α) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le h1α)).mp (hw_eq ▸ hw_elp)
  have hv_cont : ContinuousOn (mlExpDiff α llam) (Icc 0 lbar) :=
    (continuous_mlExpDiff hα_pos llam).continuousOn
  have hv0 : mlExpDiff α llam 0 = 0 := mlExpDiff_zero_right α llam hα_pos.ne'
  have hv_deriv : ∀ t ∈ Ioo 0 lbar,
      HasDerivAt (mlExpDiff α llam) (llam * (w t - mlExpDiff α llam t)) t :=
    fun t ht ↦ hasDerivAt_mlExpDiff hα_pos ht.1
  have hpt_bd : ∀ y ∈ Icc 0 lbar, |mlExpDiff α llam y| ≤ C * llam ^ (1 / p) * (1 - α) := by
    intro y hy
    calc |mlExpDiff α llam y|
        ≤ llam ^ (1 / p) * (∫ τ in Ioo 0 lbar, |w τ| ^ p) ^ (1 / p) :=
          Real.abs_le_rpow_mul_integral_rpow_of_ode hllam_pos.le hp1 hv_cont hv0 hv_deriv hw_int
            hy
      _ ≤ llam ^ (1 / p) * (C * (1 - α)) :=
          mul_le_mul_of_nonneg_left hw_rpow_le (Real.rpow_nonneg hllam_pos.le _)
      _ = C * llam ^ (1 / p) * (1 - α) := by ring
  refine ⟨hpt_bd, ?_, ?_⟩
  · rw [eLpNorm_exponent_top (continuous_mlExpDiff hα_pos llam).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact hpt_bd y (Ioo_subset_Icc_self hy)
  · have hv_int : IntegrableOn (fun τ ↦ |mlExpDiff α llam τ| ^ p) (Ioo 0 lbar) :=
      (Continuous.rpow_const (continuous_abs.comp (continuous_mlExpDiff hα_pos llam))
        fun _ ↦ Or.inr hp_pos.le).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_le : (∫ τ in Ioo 0 lbar, |mlExpDiff α llam τ| ^ p) ≤
        ∫ τ in Ioo 0 lbar, |w τ| ^ p :=
      Real.integral_rpow_le_of_ode hl.le hllam_pos.le hp1 hv_cont hv0 hv_deriv hw_int
    rw [eLpNorm_ofReal_eq_ofReal_integral hp_pos
      (continuous_mlExpDiff hα_pos llam).aestronglyMeasurable hv_int]
    refine ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow ?_ hint_le (by positivity)).trans hw_rpow_le)
    exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-! ### 5. Interior-Interval `L^∞` Bounds for `d_α` and `∂_y d_α` (`lem:rateEbounds`,
`eqn:rateEbounds`) -/

private lemma integrableOn_causalConv_Ioo {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T)) :
    IntegrableOn (Real.causalConv f g) (Ioo 0 T) := by
  let F : ℝ → ℝ := (Ioo 0 T).indicator f
  let G : ℝ → ℝ := (Ioo 0 T).indicator g
  have hF : Integrable F volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hG : Integrable G volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hconv : IntegrableOn
      (MeasureTheory.convolution F G (ContinuousLinearMap.mul ℝ ℝ) volume) (Ioo 0 T) :=
    (hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG).integrableOn
  have hae : MeasureTheory.convolution F G (ContinuousLinearMap.mul ℝ ℝ) volume
      =ᵐ[volume.restrict (Ioo 0 T)] Real.causalConv f g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.causalConv_comm, Real.causalConv_def, MeasureTheory.convolution_def,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext s
    simp only [ContinuousLinearMap.mul_apply', F, G]
    by_cases hs : s ∈ Ioo 0 t
    · simp [hs, show s ∈ Ioo 0 T from ⟨hs.1, hs.2.trans ht.2⟩,
        show t - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩, mul_comm]
    · rw [indicator_of_notMem hs]
      rcases le_or_gt s 0 with hs0 | hs0
      · simp [show s ∉ Ioo 0 T from fun h ↦ not_lt.mpr hs0 h.1]
      · simp [show t - s ∉ Ioo 0 T from fun h ↦
          not_lt.mpr (sub_nonpos.mpr (not_lt.mp fun hlt ↦ hs ⟨hs0, hlt⟩)) h.1]
  exact hconv.congr hae

private lemma integral_abs_causalConv_Ioo_le {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T)) :
    (∫ t in Ioo 0 T, |Real.causalConv f g t|) ≤
      (∫ u in Ioo 0 T, |f u|) * (∫ s in Ioo 0 T, |g s|) := by
  have hc_int := integrableOn_causalConv_Ioo hf hg
  have h_one : ∀ {u : ℝ → ℝ}, IntegrableOn u (Ioo 0 T) →
      eLpNorm u 1 (volume.restrict (Ioo 0 T)) = ENNReal.ofReal (∫ x in Ioo 0 T, |u x|) := by
    intro u hu
    have hu1 : Integrable (fun x ↦ |u x| ^ (1 : ℝ)) (volume.restrict (Ioo 0 T)) := by
      simpa using hu.abs
    have heq := eLpNorm_ofReal_eq_ofReal_integral zero_lt_one hu.aestronglyMeasurable hu1
    simpa [ENNReal.ofReal_one] using heq
  have hy := Real.eLpNorm_causalConv_Ioo_le (T := T) (p := 1) (q := 1) (r := 1)
    le_rfl le_rfl (by simp) hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [h_one hc_int, h_one hf, h_one hg,
    ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)] at hy
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _))).mp hy

private lemma exists_causalConv_ml_abelDiff_bounds {μ₀ β l₁ l₂ lbar : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₀_le : μ₀ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) (hl₂₃ : l₂ ≤ lbar) :
    ∃ (K₁ K_inf : ℝ), 0 < K₁ ∧ 0 < K_inf ∧
      ∀ ⦃α llam μ₁ μ₂ : ℝ⦄, α ∈ Ioc 0 1 → 0 ≤ llam → μ₀ ≤ μ₂ → μ₂ ≤ μ₁ → μ₁ ≤ 1 →
        let H := Real.causalConv (Real.mittagLefflerKernel α β llam)
          (fun s ↦ Real.abelKernel μ₁ s - Real.abelKernel μ₂ s)
        IntegrableOn H (Ioo 0 lbar) ∧
          (∫ s in Ioo 0 lbar, |H s|) ≤ K₁ * (μ₁ - μ₂) ∧
          ∀ s ∈ Icc l₂ lbar, |H s| ≤ K_inf * (μ₁ - μ₂) := by
  have hl_pos : 0 < lbar := hl₁.trans (hl₁₂.trans_le hl₂₃)
  have hδ0 : 0 < μ₀ / 2 := half_pos hμ₀
  have hδμ : μ₀ / 2 < μ₀ := half_lt_self hμ₀
  obtain ⟨M, hM_pos, hM⟩ := Real.exists_uniform_bound_mittagLeffler_neg
  obtain ⟨B₁, B₂, hB₁, hB₂, habel⟩ :=
    exists_abelKernel_diff_bounds (lbar := lbar) hμ₀ hμ₀_le hδ0 hδμ
  let I_g0 : ℝ := B₁ * (∫ s in Ioo 0 lbar, s ^ (μ₀ - μ₀ / 2 - 1)) + B₂ * lbar
  let Mg0 : ℝ := B₁ * (l₂ - l₁) ^ (μ₀ - μ₀ / 2 - 1) + B₂
  let I_f_lbar : ℝ := M * (∫ u in Ioo 0 lbar, u ^ (β - 1))
  let I_f_l1 : ℝ := M * (∫ u in Ioo 0 l₁, u ^ (β - 1))
  let Mf0 : ℝ := M * l₁ ^ (β - 1)
  have hI_g0 : 0 ≤ I_g0 := add_nonneg (mul_nonneg hB₁
    (setIntegral_nonneg measurableSet_Ioo fun _ hs ↦ Real.rpow_nonneg hs.1.le _))
    (mul_nonneg hB₂ hl_pos.le)
  have hMg0 : 0 ≤ Mg0 := add_nonneg
    (mul_nonneg hB₁ (Real.rpow_nonneg (sub_pos.mpr hl₁₂).le _)) hB₂
  have hI_f_lbar : 0 ≤ I_f_lbar := mul_nonneg hM_pos.le
    (setIntegral_nonneg measurableSet_Ioo fun _ hs ↦ Real.rpow_nonneg hs.1.le _)
  have hI_f_l1 : 0 ≤ I_f_l1 := mul_nonneg hM_pos.le
    (setIntegral_nonneg measurableSet_Ioo fun _ hs ↦ Real.rpow_nonneg hs.1.le _)
  have hMf0 : 0 ≤ Mf0 := mul_nonneg hM_pos.le (Real.rpow_nonneg hl₁.le _)
  let K₁ : ℝ := I_f_lbar * I_g0 + 1
  let K_inf : ℝ := Mf0 * I_g0 + Mg0 * I_f_l1 + 1
  refine ⟨K₁, K_inf, by positivity, by positivity, ?_⟩
  intro α llam μ₁ μ₂ hα hllam hμ₂ hμ₂₁ hμ₁
  let f : ℝ → ℝ := Real.mittagLefflerKernel α β llam
  let g : ℝ → ℝ := fun s ↦ Real.abelKernel μ₁ s - Real.abelKernel μ₂ s
  let H : ℝ → ℝ := Real.causalConv f g
  have hf_int : IntegrableOn f (Ioo 0 lbar) :=
    Real.integrableOn_mittagLefflerKernel_Ioo hα.1 hβ0 llam lbar
  have hμ₂_pos : 0 < μ₂ := hμ₀.trans_le hμ₂
  have hμ₁_pos : 0 < μ₁ := hμ₂_pos.trans_le hμ₂₁
  have hg_int : IntegrableOn g (Ioo 0 lbar) :=
    (Real.integrableOn_abelKernel_Ioo hμ₁_pos lbar).sub
      (Real.integrableOn_abelKernel_Ioo hμ₂_pos lbar)
  have hH_int : IntegrableOn H (Ioo 0 lbar) := integrableOn_causalConv_Ioo hf_int hg_int
  have hf_pt : ∀ u : ℝ, 0 < u → |f u| ≤ M * u ^ (β - 1) := fun u hu ↦ by
    dsimp only [f]
    rw [Real.mittagLefflerKernel_of_pos hu, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _),
      show -llam * u ^ α = -(llam * u ^ α) by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM hα hβ0.le (mul_nonneg hllam (Real.rpow_nonneg hu.le _))) (Real.rpow_nonneg hu.le _)
  have hf_int_bd : ∀ {T : ℝ}, 0 < T →
      (∫ u in Ioo 0 T, |f u|) ≤ M * (∫ u in Ioo 0 T, u ^ (β - 1)) := fun {T} hT ↦ by
    have h1 := (Real.integrableOn_mittagLefflerKernel_Ioo hα.1 hβ0 llam T).abs
    have h2 := (integrableOn_rpow_Ioo (by linarith : -1 < β - 1) hT).const_mul M
    refine (setIntegral_mono_on h1 h2 measurableSet_Ioo fun u hu ↦ hf_pt u hu.1).trans_eq ?_
    exact integral_const_mul M _
  have hf_bd : ∀ u ∈ Ioo l₁ lbar, |f u| ≤ Mf0 := fun u hu ↦
    (hf_pt u (hl₁.trans hu.1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hl₁ hu.1.le (by linarith)) hM_pos.le)
  have hpow_g : IntegrableOn (fun s : ℝ ↦ s ^ (μ₀ - μ₀ / 2 - 1)) (Ioo 0 lbar) :=
    integrableOn_rpow_Ioo (by linarith) hl_pos
  have hconst_g : IntegrableOn (fun _ : ℝ ↦ B₂) (Ioo 0 lbar) :=
    integrableOn_const (C := B₂) measure_Ioo_lt_top.ne
  have hdom_g : IntegrableOn (fun s : ℝ ↦ B₁ * s ^ (μ₀ - μ₀ / 2 - 1) + B₂) (Ioo 0 lbar) :=
    (hpow_g.const_mul B₁).add hconst_g
  have hIg_eq : (∫ s in Ioo 0 lbar, B₁ * s ^ (μ₀ - μ₀ / 2 - 1) + B₂) = I_g0 := by
    rw [integral_add (hpow_g.const_mul B₁) hconst_g, integral_const_mul, setIntegral_const,
      Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hl_pos.le, smul_eq_mul,
      mul_comm lbar B₂]
  have hg_int_bd : (∫ s in Ioo 0 lbar, |g s|) ≤ (μ₁ - μ₂) * I_g0 := by
    have hmono := setIntegral_mono_on hg_int.abs (hdom_g.const_mul (μ₁ - μ₂)) measurableSet_Ioo
      fun s hs ↦ habel hμ₂ hμ₂₁ hμ₁ hs
    rwa [integral_const_mul, hIg_eq] at hmono
  have hg_int_sub : (∫ s in Ioo 0 (lbar - l₁), |g s|) ≤ (μ₁ - μ₂) * I_g0 :=
    (setIntegral_mono_set hg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right (by linarith) h)).trans hg_int_bd
  have hg_bd : ∀ s ∈ Ioo (l₂ - l₁) lbar, |g s| ≤ (μ₁ - μ₂) * Mg0 := fun s hs ↦ by
    have hs0 : 0 < l₂ - l₁ := sub_pos.mpr hl₁₂
    have hsub_mem : s ∈ Ioo 0 lbar := ⟨hs0.trans hs.1, hs.2⟩
    refine (habel hμ₂ hμ₂₁ hμ₁ hsub_mem).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hμ₂₁)
    have hpow_le : s ^ (μ₀ - μ₀ / 2 - 1) ≤ (l₂ - l₁) ^ (μ₀ - μ₀ / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hs0 hs.1.le (by linarith)
    nlinarith
  have hμdiff : 0 ≤ μ₁ - μ₂ := sub_nonneg.mpr hμ₂₁
  refine ⟨hH_int, ?_, ?_⟩
  · calc ∫ s in Ioo 0 lbar, |H s|
        ≤ (∫ u in Ioo 0 lbar, |f u|) * (∫ s in Ioo 0 lbar, |g s|) :=
          integral_abs_causalConv_Ioo_le hf_int hg_int
      _ ≤ I_f_lbar * ((μ₁ - μ₂) * I_g0) :=
          mul_le_mul (hf_int_bd hl_pos) hg_int_bd
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) hI_f_lbar
      _ = (I_f_lbar * I_g0) * (μ₁ - μ₂) := by ring
      _ ≤ K₁ * (μ₁ - μ₂) := mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) hμdiff
  · intro s hs
    have hsplit := Real.abs_causalConv_le_of_split hl₁ hl₁₂ hs hf_int hg_int hf_bd hg_bd
    have h1 : Mf0 * (∫ r in Ioo 0 (lbar - l₁), |g r|) ≤ Mf0 * ((μ₁ - μ₂) * I_g0) :=
      mul_le_mul_of_nonneg_left hg_int_sub hMf0
    have h2 : ((μ₁ - μ₂) * Mg0) * (∫ u in Ioo 0 l₁, |f u|) ≤
        ((μ₁ - μ₂) * Mg0) * I_f_l1 :=
      mul_le_mul_of_nonneg_left (hf_int_bd hl₁) (mul_nonneg hμdiff hMg0)
    calc |H s| ≤ Mf0 * ((μ₁ - μ₂) * I_g0) + ((μ₁ - μ₂) * Mg0) * I_f_l1 :=
          hsplit.trans (add_le_add h1 h2)
      _ = (Mf0 * I_g0 + Mg0 * I_f_l1) * (μ₁ - μ₂) := by ring
      _ ≤ K_inf * (μ₁ - μ₂) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K_inf]; linarith) hμdiff

private lemma integrableOn_continuousOn_Icc_mul {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn (fun x ↦ f x * g x) (Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.const_mul (max M 0)).mono'
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
    ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) (norm_nonneg _))

private lemma mlExpDiff_eq_causalConv_exp {α llam y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    mlExpDiff α llam y = Real.causalConv (fun u ↦ llam * Real.exp (-llam * u))
      (fun s ↦ Real.mittagLefflerOne α (-llam * s ^ α) -
        Real.mittagLefflerKernel α α llam s) y := by
  let w : ℝ → ℝ := fun s ↦
    Real.mittagLefflerOne α (-llam * s ^ α) - Real.mittagLefflerKernel α α llam s
  have hw_cont1 : ContinuousOn (fun s : ℝ ↦ Real.mittagLefflerOne α (-llam * s ^ α)) (Icc 0 y) :=
    ((Real.contDiff_mittagLefflerOne hα).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))).continuousOn
  have hw_int : IntegrableOn w (Ioo 0 y) :=
    (hw_cont1.integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub
      (Real.integrableOn_mittagLefflerKernel_Ioo hα hα llam y)
  have hG_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (llam * t) * mlExpDiff α llam t) (Icc 0 y) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuous_mlExpDiff hα llam).continuousOn
  have hG_deriv : ∀ t ∈ Ioo 0 y, HasDerivAt (fun τ ↦ Real.exp (llam * τ) * mlExpDiff α llam τ)
      (llam * Real.exp (llam * t) * w t) t := fun t ht ↦ by
    have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (llam * τ))
        (llam * Real.exp (llam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul llam).exp
    have hv := hasDerivAt_mlExpDiff (llam := llam) hα ht.1
    refine (he.mul hv).congr_deriv ?_
    dsimp only [w]
    rw [Real.mittagLefflerKernel_of_pos ht.1]
    ring
  have hG_int : IntervalIntegrable (fun t ↦ llam * Real.exp (llam * t) * w t) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mpr
      (integrableOn_continuousOn_Icc_mul (Continuous.continuousOn (by fun_prop)) hw_int)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le hG_cont hG_deriv hG_int
  rw [mlExpDiff_zero_right α llam hα.ne', mul_zero, sub_zero,
    intervalIntegral.integral_of_le hy.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hmul := congrArg (fun x ↦ Real.exp (-llam * y) * x) hftc.symm
  rw [← mul_assoc, ← Real.exp_add, show -llam * y + llam * y = 0 by ring, Real.exp_zero,
    one_mul, ← integral_const_mul] at hmul
  rw [hmul, Real.causalConv_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hexp : Real.exp (-llam * y) * Real.exp (llam * s) = Real.exp (-llam * (y - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination llam * w s * hexp

/-- **Lemma 1.3 (`lem:rateEbounds`, `eqn:rateEbounds`):** for `0 < l_lo < \bar l`, `llam₁ ≥ 0`,
and `0 < α₀ < 1`, there exist constants `C_tilde > 0` and `C_hat > 0` (depending on
`(α₀, l_lo, \bar l)`) such that for all `α ∈ [α₀, 1)` and `llam > llam₁`,
`‖d_α‖_{L^∞(l_lo, \bar l)} ≤ C_tilde (1 - α)` and
`‖∂_y d_α‖_{L^∞(l_lo, \bar l)} ≤ C_hat llam (1 - α)`. -/
theorem rateEbounds {l_lo lbar llam₁ α₀ : ℝ}
    (hl_lo : 0 < l_lo) (hl : l_lo < lbar) (hllam₁ : 0 ≤ llam₁)
    (hα₀ : 0 < α₀) (hα₀_lt : α₀ < 1) :
    ∃ (C_tilde C_hat : ℝ), 0 < C_tilde ∧ 0 < C_hat ∧
      ∀ ⦃α llam : ℝ⦄, α ∈ Ico α₀ 1 → llam₁ < llam →
        (∀ y ∈ Icc l_lo lbar, |mlExpDiff α llam y| ≤ C_tilde * (1 - α)) ∧
        eLpNorm (mlExpDiff α llam) ⊤ (volume.restrict (Ioo l_lo lbar)) ≤
          ENNReal.ofReal (C_tilde * (1 - α)) ∧
        (∀ y ∈ Icc l_lo lbar, |deriv (mlExpDiff α llam) y| ≤ C_hat * llam * (1 - α)) ∧
        eLpNorm (deriv (mlExpDiff α llam)) ⊤ (volume.restrict (Ioo l_lo lbar)) ≤
          ENNReal.ofReal (C_hat * llam * (1 - α)) := by
  obtain ⟨K₁_1, K_inf_1, hK₁_1, hK_inf_1, hbd1⟩ := exists_causalConv_ml_abelDiff_bounds
    (μ₀ := α₀ / 2) (β := α₀ / 2) (l₁ := l_lo / 4) (l₂ := l_lo / 2) (lbar := lbar)
    (half_pos hα₀) (by linarith) (half_pos hα₀) (by linarith)
    (by positivity) (by linarith) (by linarith)
  obtain ⟨K₁_2, K_inf_2, hK₁_2, hK_inf_2, hbd2⟩ := exists_causalConv_ml_abelDiff_bounds
    (μ₀ := α₀ / 3) (β := α₀ / 3) (l₁ := l_lo / 3) (l₂ := 2 * l_lo / 3) (lbar := lbar)
    (by positivity) (by linarith) (by positivity) (by linarith)
    (by positivity) (by linarith) (by linarith)
  obtain ⟨M, hM_pos, hM⟩ := Real.exists_uniform_bound_mittagLeffler_neg
  let β₁ : ℝ := α₀ / 2
  let β₂ : ℝ := α₀ / 3
  have hβ₁_pos : 0 < β₁ := half_pos hα₀
  have hβ₂_pos : 0 < β₂ := div_pos hα₀ zero_lt_three
  let Mf2 : ℝ := M * (l_lo / 3) ^ (β₂ - 1)
  let If2 : ℝ := M * ∫ u in Ioo 0 (l_lo / 3), u ^ (β₂ - 1)
  let C_tilde : ℝ := (2 / l_lo) * K₁_1 + K_inf_1
  let C_hat : ℝ := Mf2 * K₁_2 + K_inf_2 * If2 + 1
  have hMf2 : 0 ≤ Mf2 := mul_nonneg hM_pos.le (Real.rpow_nonneg (by positivity) _)
  have hIf2 : 0 ≤ If2 := mul_nonneg hM_pos.le
    (setIntegral_nonneg measurableSet_Ioo fun _ hs ↦ Real.rpow_nonneg hs.1.le _)
  refine ⟨C_tilde, C_hat, by positivity, by positivity, fun α llam hα hllam ↦ ?_⟩
  have hα_pos : 0 < α := hα₀.trans_le hα.1
  have hα_lt1 : α < 1 := hα.2
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_lt1.le
  have hllam_pos : 0 < llam := hllam₁.trans_lt hllam
  have hβ₁_lt : β₁ < α := by dsimp only [β₁]; linarith [hα.1]
  have hβ₂_lt : β₂ + β₂ < α := by dsimp only [β₂]; linarith [hα.1]
  have hH₁ := hbd1 (α := α) (llam := llam) (μ₁ := 1 - β₁) (μ₂ := α - β₁)
    ⟨hα_pos, hα_lt1.le⟩ hllam_pos.le (by dsimp only [β₁]; linarith [hα.1])
    (by linarith [hα_lt1]) (by dsimp only [β₁]; linarith [hα₀])
  dsimp only at hH₁
  rw [show (1 - β₁) - (α - β₁) = 1 - α by ring] at hH₁
  obtain ⟨hH₁_int, hH₁_L1, hH₁_Linf⟩ := hH₁
  let e : ℝ → ℝ := fun u ↦ llam * Real.exp (-llam * u)
  let H₁ := Real.causalConv (Real.mittagLefflerKernel α β₁ llam)
    (fun s ↦ Real.abelKernel (1 - β₁) s - Real.abelKernel (α - β₁) s)
  have he_int : IntegrableOn e (Ioo 0 lbar) :=
    (Continuous.continuousOn (by dsimp only [e]; fun_prop)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have he_bd : ∀ u ∈ Ioo (l_lo / 2) lbar, |e u| ≤ 2 / l_lo := fun u hu ↦ by
    have hu_pos : 0 < u := (half_pos hl_lo).trans hu.1
    dsimp only [e]
    rw [abs_of_nonneg (mul_nonneg hllam_pos.le (Real.exp_pos _).le)]
    have h1 : llam * u ≤ Real.exp (llam * u) := by linarith [Real.add_one_le_exp (llam * u)]
    have h2 : llam * u * Real.exp (-llam * u) ≤ 1 := by
      calc llam * u * Real.exp (-llam * u)
          ≤ Real.exp (llam * u) * Real.exp (-llam * u) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add, show llam * u + -llam * u = 0 by ring, Real.exp_zero]
    have h3 : llam * Real.exp (-llam * u) ≤ 1 / u := by
      rw [le_div_iff₀ hu_pos]
      linarith
    exact h3.trans ((one_div_le_one_div_of_le (half_pos hl_lo) hu.1.le).trans_eq
      (by rw [one_div_div]))
  have he_int_sub : (∫ u in Ioo 0 (l_lo / 2), |e u|) ≤ 1 := by
    have hpos_ae : EqOn (fun u ↦ |e u|) e (Ioo 0 (l_lo / 2)) := fun u _ ↦
      abs_of_nonneg (mul_nonneg hllam_pos.le (Real.exp_pos _).le)
    rw [setIntegral_congr_fun measurableSet_Ioo hpos_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ l_lo / 2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u ↦ -Real.exp (-llam * u))
        (by positivity : (0 : ℝ) ≤ l_lo / 2)
        (Continuous.continuousOn (by fun_prop))
        (fun u _ ↦ ((((hasDerivAt_id u).const_mul (-llam)).exp).neg).congr_deriv
          (by dsimp only [id_eq, e]; ring))
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    have hexp : 0 ≤ Real.exp (-llam * (l_lo / 2)) := (Real.exp_pos _).le
    rw [mul_zero, Real.exp_zero]
    linarith
  have hpt1 : ∀ y ∈ Icc l_lo lbar, |mlExpDiff α llam y| ≤ C_tilde * (1 - α) := by
    intro y hy
    have hy0 : 0 < y := hl_lo.trans_le hy.1
    have heq_conv : mlExpDiff α llam y = Real.causalConv e H₁ y := by
      rw [mlExpDiff_eq_causalConv_exp hα_pos hy0, Real.causalConv_def, Real.causalConv_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [Real.mittagLefflerOne_sub_mittagLefflerKernel_eq_causalConv hα_pos hα_lt1
        hβ₁_pos hβ₁_lt llam hs.1]
    have hsplit := Real.abs_causalConv_le_of_split (l₁ := l_lo / 2) (l₂ := l_lo) (l₃ := lbar)
      (Mf := 2 / l_lo) (Mg := K_inf_1 * (1 - α)) (half_pos hl_lo) (by linarith) hy
      he_int hH₁_int he_bd (fun s hs ↦ hH₁_Linf s ⟨by linarith [hs.1], hs.2.le⟩)
    have hH₁_sub : (∫ s in Ioo 0 (lbar - l_lo / 2), |H₁ s|) ≤ K₁_1 * (1 - α) :=
      (setIntegral_mono_set hH₁_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right (by linarith) h)).trans hH₁_L1
    rw [heq_conv]
    calc |Real.causalConv e H₁ y|
        ≤ (2 / l_lo) * (∫ s in Ioo 0 (lbar - l_lo / 2), |H₁ s|) +
            (K_inf_1 * (1 - α)) * (∫ u in Ioo 0 (l_lo / 2), |e u|) := hsplit
      _ ≤ (2 / l_lo) * (K₁_1 * (1 - α)) + (K_inf_1 * (1 - α)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hH₁_sub (by positivity))
            (mul_le_mul_of_nonneg_left he_int_sub (mul_nonneg hK_inf_1.le h1α))
      _ = C_tilde * (1 - α) := by dsimp only [C_tilde]; ring
  have hH₂ := hbd2 (α := α) (llam := llam) (μ₁ := 1 - β₂ - β₂) (μ₂ := α - β₂ - β₂)
    ⟨hα_pos, hα_lt1.le⟩ hllam_pos.le (by dsimp only [β₂]; linarith [hα.1])
    (by linarith [hα_lt1]) (by dsimp only [β₂]; linarith [hα₀])
  dsimp only at hH₂
  rw [show (1 - β₂ - β₂) - (α - β₂ - β₂) = 1 - α by ring] at hH₂
  obtain ⟨hH₂_int, hH₂_L1, hH₂_Linf⟩ := hH₂
  let k : ℝ → ℝ := Real.mittagLefflerKernel 1 β₂ llam
  let H₂ := Real.causalConv (Real.mittagLefflerKernel α β₂ llam)
    (fun s ↦ Real.abelKernel (1 - β₂ - β₂) s - Real.abelKernel (α - β₂ - β₂) s)
  have hk_int : IntegrableOn k (Ioo 0 lbar) :=
    Real.integrableOn_mittagLefflerKernel_Ioo zero_lt_one hβ₂_pos llam lbar
  have hk_pt : ∀ u : ℝ, 0 < u → |k u| ≤ M * u ^ (β₂ - 1) := fun u hu ↦ by
    dsimp only [k]
    rw [Real.mittagLefflerKernel_of_pos hu, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _),
      show -llam * u ^ (1 : ℝ) = -(llam * u ^ (1 : ℝ)) by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM ⟨zero_lt_one, le_rfl⟩ hβ₂_pos.le
        (mul_nonneg hllam_pos.le (Real.rpow_nonneg hu.le _)))
      (Real.rpow_nonneg hu.le _)
  have hk_bd : ∀ u ∈ Ioo (l_lo / 3) lbar, |k u| ≤ Mf2 := fun u hu ↦
    (hk_pt u ((by positivity : 0 < l_lo / 3).trans hu.1)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hu.1.le
          (by dsimp only [β₂]; linarith [hα₀_lt]))
        hM_pos.le)
  have hk_int_sub : (∫ u in Ioo 0 (l_lo / 3), |k u|) ≤ If2 := by
    have h1 :=
      (Real.integrableOn_mittagLefflerKernel_Ioo zero_lt_one hβ₂_pos llam (l_lo / 3)).abs
    have h2 := (integrableOn_rpow_Ioo (lbar := l_lo / 3)
      (by dsimp only [β₂]; linarith : -1 < β₂ - 1) (by positivity)).const_mul M
    refine (setIntegral_mono_on h1 h2 measurableSet_Ioo fun u hu ↦ hk_pt u hu.1).trans_eq ?_
    exact integral_const_mul M _
  have hpt2 : ∀ y ∈ Icc l_lo lbar, |deriv (mlExpDiff α llam) y| ≤ C_hat * llam * (1 - α) := by
    intro y hy
    have hy0 : 0 < y := hl_lo.trans_le hy.1
    have hderiv_eq : deriv (mlExpDiff α llam) y =
        -llam * (Real.mittagLefflerKernel α α llam y - Real.exp (-llam * y)) := by
      rw [(hasDerivAt_mlExpDiff hα_pos hy0).deriv, Real.mittagLefflerKernel_of_pos hy0,
        mlExpDiff_def]
      ring
    have hsub_eq := Real.mittagLefflerKernel_self_sub_exp_eq_causalConv hα_pos hα_lt1
      hβ₂_pos hβ₂_pos hβ₂_lt llam hy0
    have hsplit := Real.abs_causalConv_le_of_split (l₁ := l_lo / 3) (l₂ := l_lo) (l₃ := lbar)
      (Mf := Mf2) (Mg := K_inf_2 * (1 - α)) (by positivity) (by linarith) hy hk_int hH₂_int
      hk_bd (fun s hs ↦ hH₂_Linf s ⟨by linarith [hs.1], hs.2.le⟩)
    have hH₂_sub : (∫ s in Ioo 0 (lbar - l_lo / 3), |H₂ s|) ≤ K₁_2 * (1 - α) :=
      (setIntegral_mono_set hH₂_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right (by linarith) h)).trans hH₂_L1
    have hconv_le : |Real.causalConv k H₂ y| ≤ C_hat * (1 - α) := by
      calc |Real.causalConv k H₂ y|
          ≤ Mf2 * (∫ s in Ioo 0 (lbar - l_lo / 3), |H₂ s|) +
              (K_inf_2 * (1 - α)) * (∫ u in Ioo 0 (l_lo / 3), |k u|) := hsplit
        _ ≤ Mf2 * (K₁_2 * (1 - α)) + (K_inf_2 * (1 - α)) * If2 :=
            add_le_add (mul_le_mul_of_nonneg_left hH₂_sub hMf2)
              (mul_le_mul_of_nonneg_left hk_int_sub (mul_nonneg hK_inf_2.le h1α))
        _ = (Mf2 * K₁_2 + K_inf_2 * If2) * (1 - α) := by ring
        _ ≤ C_hat * (1 - α) := mul_le_mul_of_nonneg_right (by dsimp only [C_hat]; linarith) h1α
    rw [hderiv_eq, abs_mul, abs_neg, abs_of_pos hllam_pos, hsub_eq, abs_neg]
    exact (mul_le_mul_of_nonneg_left hconv_le hllam_pos.le).trans_eq (by ring)
  refine ⟨hpt1, ?_, hpt2, ?_⟩
  · rw [eLpNorm_exponent_top (continuous_mlExpDiff hα_pos llam).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact hpt1 y (Ioo_subset_Icc_self hy)
  · rw [eLpNorm_exponent_top (measurable_deriv (mlExpDiff α llam)).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact hpt2 y (Ioo_subset_Icc_self hy)

end Papers.arxiv_2309_13617
