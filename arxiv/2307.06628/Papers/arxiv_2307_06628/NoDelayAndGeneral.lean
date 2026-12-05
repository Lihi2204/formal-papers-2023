/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import Papers.arxiv_2307_06628.Model

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# No-Delay Stability and General Distributed-Delay Analysis

Formalization of Sections 3.1 and 3.2 (Theorems 3.1–3.5) of Kaslik–Kökövics–Rădulescu
(`arXiv:2307.06628`) under standard Lean axioms:

1. **Section 3.1 (No-delay case, Theorem 3.1)**:
   `inNoDelayStabilityRegion`, `aeval_charpoly_wcJacobian`,
   `forall_re_neg_wcReducedCharExpr_one_iff`, `isHurwitzStable_wcJacobian_iff`,
   `thm_noDelay_localExpDecay`, `exists_re_nonneg_wcReducedCharExpr_one_of_not_inNoDelay`.
2. **Section 3.2 (General delay distribution, Theorems 3.2–3.5)**:
   `wcQ`, `wcNormCharF`, `thm_delayIndep_instability`, `thm_delayIndep_instability_mode`,
   `thm_saddleNode_derivs`, `thm_saddleNode_branch`, `thm_saddleNode_branch_of_delayKernel`,
   `thm_simple_delayIndep_stability`, `inDelayIndepRegion`, `thm_delayIndep_stability_region`,
   and `noDelayAndGeneral_witnesses`.

## Source correspondence

- `main2.tex` lines 200–404.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter Matrix MeasureTheory Metric Polynomial Set Topology

/-! ### 1. Section 3.1: The No-Delay Case (Theorem 3.1) -/

/-- No-delay stability region `\mathcal{S} = {(α, β) | α < 2 ∧ α - 1 < β < (α - 4)²/4}`. -/
def inNoDelayStabilityRegion (α β : ℝ) : Prop :=
  α < 2 ∧ α - 1 < β ∧ β < (α - 4) ^ 2 / 4

/-- Equational characterization of `inNoDelayStabilityRegion`. -/
@[simp]
lemma inNoDelayStabilityRegion_iff {α β : ℝ} :
    inNoDelayStabilityRegion α β ↔ α < 2 ∧ α - 1 < β ∧ β < (α - 4) ^ 2 / 4 := Iff.rfl

/-- Definitional unfolding of `inNoDelayStabilityRegion`. -/
lemma inNoDelayStabilityRegion_def (α β : ℝ) :
    inNoDelayStabilityRegion α β = (α < 2 ∧ α - 1 < β ∧ β < (α - 4) ^ 2 / 4) :=
  propext inNoDelayStabilityRegion_iff

/-- `aeval z (wcJacobian τbar C φ).charpoly` equals `wcCharDet τbar C φ 1 z`. -/
theorem aeval_charpoly_wcJacobian (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (φ : Fin 4 → ℝ) (z : ℂ) :
    aeval z (wcJacobian τbar C φ).charpoly = wcCharDet τbar C φ 1 z := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    wcCharDet_def]
  congr 1; ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    wcJacobian_apply, wcCharMatrix_def, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_mul, smul_eq_mul, Complex.coe_algebraMap, mul_one, mul_ite, mul_zero]
  by_cases hij : i = j <;> simp [hij]; ring

private lemma wcReducedCharExpr_one_eq_quartic {τbar : ℝ} (hτbar : τbar ≠ 0) (α β : ℝ) (z : ℂ) :
    (τbar : ℂ) ^ 4 * wcReducedCharExpr τbar α β 1 z =
      ((τbar : ℂ) * z) ^ 4 + (4 : ℂ) * ((τbar : ℂ) * z) ^ 3 +
        ((6 - α : ℝ) : ℂ) * ((τbar : ℂ) * z) ^ 2 +
        ((4 - 2 * α : ℝ) : ℂ) * ((τbar : ℂ) * z) + ((1 - α + β : ℝ) : ℂ) := by
  have hτc : (τbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτbar
  simp only [wcReducedCharExpr_def, mul_one]; push_cast; field_simp [hτc]; ring

/-- **Theorem 3.1 (No-delay characteristic roots)**: for `τbar > 0`, all complex roots of
`wcReducedCharExpr τbar α β 1 z = 0` satisfy `z.re < 0` iff `inNoDelayStabilityRegion α β`. -/
theorem forall_re_neg_wcReducedCharExpr_one_iff {τbar : ℝ} (hτbar : 0 < τbar) (α β : ℝ) :
    (∀ z : ℂ, wcReducedCharExpr τbar α β 1 z = 0 → z.re < 0) ↔
      inNoDelayStabilityRegion α β := by
  have hτc : (τbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτbar.ne'
  have hτc4 : (τbar : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hτc
  have hroot_equiv :
      (∀ z : ℂ, wcReducedCharExpr τbar α β 1 z = 0 → z.re < 0) ↔
        (∀ x : ℂ, x ^ 4 + ((4 : ℝ) : ℂ) * x ^ 3 + ((6 - α : ℝ) : ℂ) * x ^ 2 +
            ((4 - 2 * α : ℝ) : ℂ) * x + ((1 - α + β : ℝ) : ℂ) = 0 → x.re < 0) := by
    refine ⟨fun hz x hx ↦ ?_, fun hx z hz ↦ ?_⟩
    · have hz' := hz ((τbar : ℂ)⁻¹ * x) (by
        rw [← mul_eq_zero_iff_left hτc4, wcReducedCharExpr_one_eq_quartic hτbar.ne']
        simpa [← mul_assoc, mul_inv_cancel₀ hτc] using hx)
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at hz'; nlinarith [inv_pos.mpr hτbar]
    · have hx' := hx ((τbar : ℂ) * z) (by
        have hmul := congrArg ((τbar : ℂ) ^ 4 * ·) hz
        rw [mul_zero, wcReducedCharExpr_one_eq_quartic hτbar.ne'] at hmul; simpa using hmul)
      rw [Complex.re_ofReal_mul] at hx'; nlinarith
  rw [hroot_equiv,
    Polynomial.forall_re_neg_of_quartic_iff_minimal 4 (6 - α) (4 - 2 * α) (1 - α + β),
    inNoDelayStabilityRegion_iff]
  have hid : 4 * (6 - α) * (4 - 2 * α) - ((4 - 2 * α) ^ 2 + 4 ^ 2 * (1 - α + β)) =
      4 * (α - 4) ^ 2 - 16 * β := by ring
  exact ⟨fun ⟨_, h1, h0, hH⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨hα, hβ1, hβ2⟩ ↦ ⟨by norm_num, by linarith, by linarith, by linarith⟩⟩

/-- **Theorem 3.1 (Jacobian Hurwitz equivalence)**: for `τbar > 0`, whenever `wcCharDet τbar C φ`
reduces to `wcReducedCharExpr τbar α β`, `(wcJacobian τbar C φ).IsHurwitzStable` iff
`inNoDelayStabilityRegion α β`. -/
theorem isHurwitzStable_wcJacobian_iff {τbar : ℝ} (hτbar : 0 < τbar)
    {C : Matrix (Fin 4) (Fin 4) ℝ} {φ : Fin 4 → ℝ} {α β : ℝ}
    (hdet : ∀ H z : ℂ, wcCharDet τbar C φ H z = wcReducedCharExpr τbar α β H z) :
    (wcJacobian τbar C φ).IsHurwitzStable ↔ inNoDelayStabilityRegion α β := by
  rw [Matrix.isHurwitzStable_iff]; simp_rw [aeval_charpoly_wcJacobian, hdet 1]
  exact forall_re_neg_wcReducedCharExpr_one_iff hτbar α β

/-- **Theorem 3.1 (Nonlinear local exponential stability without delay)**: when `0 < τbar`,
`IsWcEquilibrium F C P xStar`, `inNoDelayStabilityRegion α β`, and `0 < r`, solutions starting
sufficiently close to `xStar` stay in the `r`-ball and decay exponentially to `xStar`. -/
theorem thm_noDelay_localExpDecay {τbar : ℝ} (hτbar : 0 < τbar) {F : Fin 4 → ℝ → ℝ}
    {C : Matrix (Fin 4) (Fin 4) ℝ} {P xStar φ : Fin 4 → ℝ} {α β r : ℝ} (hr : 0 < r)
    (hx : IsWcEquilibrium F C P xStar)
    (hF : ∀ j : Fin 4, HasDerivAt (F j) (φ j) ((C *ᵥ xStar) j + P j))
    (hdet : ∀ H z : ℂ, wcCharDet τbar C φ H z = wcReducedCharExpr τbar α β H z)
    (hreg : inNoDelayStabilityRegion α β) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ a > (0 : ℝ),
      ∀ x : ℝ → Fin 4 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (wcNoDelayField τbar F C P (x t)) (Set.Ici 0) t) →
        ‖x 0 - xStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < r ∧
          ‖x t - xStar‖ ≤ K * Real.exp (-a * t) * ‖x 0 - xStar‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (wcNoDelayField_eq_zero_of_isWcEquilibrium hx) (hasFDerivAt_wcNoDelayField hF)
    ((isHurwitzStable_wcJacobian_iff hτbar hdet).mpr hreg)

/-- Converse instability witness for Theorem 3.1 outside `inNoDelayStabilityRegion α β`. -/
theorem exists_re_nonneg_wcReducedCharExpr_one_of_not_inNoDelay {τbar α β : ℝ}
    (hτbar : 0 < τbar) (hnot : ¬ inNoDelayStabilityRegion α β) :
    ∃ z : ℂ, wcReducedCharExpr τbar α β 1 z = 0 ∧ 0 ≤ z.re := by
  have h := (forall_re_neg_wcReducedCharExpr_one_iff hτbar α β).not.mpr hnot
  push Not at h; exact h

/-! ### 2. Section 3.2: Normalized Characteristic Equation and General Delay Theorems -/

/-- Auxiliary normalized ratio `Q_{\tilde{τ}}(z) = ((z + \tilde{τ}) / (\tilde{τ} \hat{H}(z)))^2`
(`main2.tex` line 230). -/
@[expose] noncomputable def wcQ (Hhat : ℂ → ℂ) (ttau : ℝ) (z : ℂ) : ℂ :=
  ((z + (ttau : ℂ)) / ((ttau : ℂ) * Hhat z)) ^ 2

/-- Definitional unfolding of `wcQ`. -/
lemma wcQ_def (Hhat : ℂ → ℂ) (ttau : ℝ) (z : ℂ) :
    wcQ Hhat ttau z = ((z + (ttau : ℂ)) / ((ttau : ℂ) * Hhat z)) ^ 2 := rfl

/-- Pointwise evaluation of `wcQ`. -/
@[simp, grind =]
lemma wcQ_apply (Hhat : ℂ → ℂ) (ttau : ℝ) (z : ℂ) :
    wcQ Hhat ttau z = ((z + (ttau : ℂ)) / ((ttau : ℂ) * Hhat z)) ^ 2 := rfl

/-- Normalized characteristic function `F(z) = Q_{\tilde{τ}}(z)^2 - α Q_{\tilde{τ}}(z) + β`
(`\eqref{char.eq.Q}`). -/
@[expose] noncomputable def wcNormCharF (Hhat : ℂ → ℂ) (ttau α β : ℝ) (z : ℂ) : ℂ :=
  wcQ Hhat ttau z ^ 2 - (α : ℂ) * wcQ Hhat ttau z + (β : ℂ)

/-- Definitional unfolding of `wcNormCharF`. -/
lemma wcNormCharF_def (Hhat : ℂ → ℂ) (ttau α β : ℝ) (z : ℂ) :
    wcNormCharF Hhat ttau α β z =
      wcQ Hhat ttau z ^ 2 - (α : ℂ) * wcQ Hhat ttau z + (β : ℂ) := rfl

/-- Pointwise evaluation of `wcNormCharF`. -/
@[simp, grind =]
lemma wcNormCharF_apply (Hhat : ℂ → ℂ) (ttau α β : ℝ) (z : ℂ) :
    wcNormCharF Hhat ttau α β z =
      wcQ Hhat ttau z ^ 2 - (α : ℂ) * wcQ Hhat ttau z + (β : ℂ) := rfl

/-- Scaling identity between `wcReducedCharExpr` at `z / τ` and `wcNormCharF` at `τ / τbar`. -/
theorem wcReducedCharExpr_div_tau_eq {Hhat : ℂ → ℂ} {τbar τ α β : ℝ}
    (hτbar : τbar ≠ 0) (hτ : τ ≠ 0) {z : ℂ} (hH : Hhat z ≠ 0) :
    wcReducedCharExpr τbar α β (Hhat z) (z / (τ : ℂ)) =
      ((τbar⁻¹ : ℂ) * Hhat z) ^ 4 * wcNormCharF Hhat (τ / τbar) α β z := by
  have hτbarc : (τbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτbar
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  simp only [wcReducedCharExpr_def, wcNormCharF_apply, wcQ_apply]
  push_cast; field_simp [hτbarc, hτc, hH]

/-- Root equivalence between `wcNormCharF` and `wcReducedCharExpr` guarded by
`normLaplaceTransform μ τ z ≠ 0` (preventing spurious division-by-zero roots when `β = 0`). -/
theorem wcNormCharF_eq_zero_iff_wcReducedCharExpr {μ : Measure ℝ} {τbar τ α β : ℝ}
    (hτbar : τbar ≠ 0) (hτ : τ ≠ 0) {z : ℂ} (hH : normLaplaceTransform μ τ z ≠ 0) :
    wcNormCharF (normLaplaceTransform μ τ) (τ / τbar) α β z = 0 ↔
      wcReducedCharExpr τbar α β (laplaceTransform μ (z / (τ : ℂ))) (z / (τ : ℂ)) = 0 := by
  have hτbarc : ((τbar : ℂ)⁻¹ * normLaplaceTransform μ τ z) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hτbar)) hH)
  rw [← normLaplaceTransform_def μ τ z,
    wcReducedCharExpr_div_tau_eq (Hhat := normLaplaceTransform μ τ) hτbar hτ hH]
  exact (mul_eq_zero_iff_left hτbarc).symm

private lemma quartic_dom_gt {A B u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 1 + A + B < u) :
    A * u ^ 2 + B < u ^ 4 := by
  have hu1 : 1 ≤ u := by linarith
  have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have hB3 : 1 ≤ u ^ 3 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hu (by positivity : 0 < u ^ 3),
    mul_le_mul_of_nonneg_left hu3 hA, le_mul_of_one_le_right hB hB3]

/-- **Theorem 3.2 (Delay-independent instability for `β < α - 1`)**: for every delay kernel `μ`,
`0 < τbar`, and `0 < τ`, if `β < α - 1` then there is a positive real root `r > 0` (and scaled
root `τ * r > 0` for `wcNormCharF`). -/
theorem thm_delayIndep_instability {μ : Measure ℝ} (hμ : IsDelayKernel μ) {τbar τ α β : ℝ}
    (hτbar : 0 < τbar) (hτ : 0 < τ) (hβ : β < α - 1) :
    ∃ r : ℝ, 0 < r ∧
      wcReducedCharExpr τbar α β (laplaceTransform μ (r : ℂ)) (r : ℂ) = 0 ∧
      wcNormCharF (normLaplaceTransform μ τ) (τ / τbar) α β ((τ * r : ℝ) : ℂ) = 0 := by
  have hprob : IsProbabilityMeasure μ := (isDelayKernel_iff.mp hμ).1
  let L : ℝ → ℝ := fun x ↦ (laplaceTransform μ (x : ℂ)).re
  let f : ℝ → ℝ := fun x ↦
    (x + τbar⁻¹) ^ 4 - α * (x + τbar⁻¹) ^ 2 * (τbar⁻¹ * L x) ^ 2 + β * (τbar⁻¹ * L x) ^ 4
  have hf_eq : ∀ x : ℝ, 0 ≤ x →
      wcReducedCharExpr τbar α β (laplaceTransform μ (x : ℂ)) (x : ℂ) = (f x : ℂ) := fun x hx ↦ by
    have hL : laplaceTransform μ (x : ℂ) = (L x : ℂ) :=
      Complex.ext rfl (by simp [(laplaceTransform_ofReal_pos hμ hx).1])
    rw [wcReducedCharExpr_def, hL]; simp only [f]; push_cast; ring
  have hf0 : f 0 < 0 := by
    have hL0 : L 0 = 1 := by simp [L, laplaceTransform_zero]
    rw [show f 0 = τbar⁻¹ ^ 4 * (1 - α + β) by dsimp only [f]; rw [hL0]; ring]
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hτbar) 4) (by linarith)
  set A : ℝ := |α| * τbar⁻¹ ^ 2; set B : ℝ := |β| * τbar⁻¹ ^ 4; set M : ℝ := 1 + A + B
  have hM_pos : 0 < M := by positivity
  have hfM : 0 < f M := by
    have hreal := laplaceTransform_ofReal_pos hμ hM_pos.le
    have hL_nn : 0 ≤ L M := hreal.2.1.le; have hL_le : L M ≤ 1 := hreal.2.2
    have hL2 : L M ^ 2 ≤ 1 := by nlinarith
    have hL_abs : (τbar⁻¹ * L M) ^ 2 ≤ τbar⁻¹ ^ 2 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)).trans_eq (mul_one _)
    have hL4 : (τbar⁻¹ * L M) ^ 4 ≤ τbar⁻¹ ^ 4 := by
      have : 0 ≤ (τbar⁻¹ * L M) ^ 2 := sq_nonneg _; nlinarith
    set u : ℝ := M + τbar⁻¹
    have hdom := quartic_dom_gt (show 0 ≤ A by positivity) (show 0 ≤ B by positivity)
      (show 1 + A + B < u by dsimp [u, M]; linarith [inv_pos.mpr hτbar])
    have hterm1 : α * u ^ 2 * (τbar⁻¹ * L M) ^ 2 ≤ A * u ^ 2 := by
      have : α * u ^ 2 * (τbar⁻¹ * L M) ^ 2 ≤ |α| * (u ^ 2 * (τbar⁻¹ * L M) ^ 2) := by
        nlinarith [le_abs_self α, sq_nonneg (u * (τbar⁻¹ * L M))]
      dsimp [A]; nlinarith [mul_nonneg (abs_nonneg α) (sq_nonneg u), hL_abs]
    have hterm2 : -B ≤ β * (τbar⁻¹ * L M) ^ 4 := by
      dsimp [B]; nlinarith [neg_abs_le β, abs_nonneg β, sq_nonneg ((τbar⁻¹ * L M) ^ 2), hL4]
    dsimp only [f]; linarith
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    let hl := continuousOn_id.add (continuousOn_const (c := τbar⁻¹))
    let hL := continuousOn_re_laplaceTransform_Ici hμ
    ((hl.pow 4).sub ((continuousOn_const.mul (hl.pow 2)).mul
      ((continuousOn_const.mul hL).pow 2))).add
      (continuousOn_const.mul ((continuousOn_const.mul hL).pow 4))
  obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc hM_pos.le
    (hf_cont.mono Set.Icc_subset_Ici_self) ⟨hf0.le, hfM.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hrIcc.1 (fun hr0 ↦ by rw [← hr0] at hfr; linarith [hf0])
  have hred : wcReducedCharExpr τbar α β (laplaceTransform μ (r : ℂ)) (r : ℂ) = 0 := by
    rw [hf_eq r hr_pos.le, hfr, Complex.ofReal_zero]
  have hdiv : ((τ * r : ℝ) : ℂ) / (τ : ℂ) = (r : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
  have hH_ne : normLaplaceTransform μ τ ((τ * r : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    rw [normLaplaceTransform_def, hdiv] at h0
    have hre := (laplaceTransform_ofReal_pos hμ hr_pos.le).2.1
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  exact ⟨r, hr_pos, hred,
    (wcNormCharF_eq_zero_iff_wcReducedCharExpr hτbar.ne' hτ.ne' hH_ne).mpr (hdiv ▸ hred)⟩

/-- **Theorem 3.2 (Unstable real exponential mode)**: for `β < α - 1`, the linearized
distributed-delay system admits a nontrivial growing real exponential solution
`t ↦ exp (r * t) • v` (`r > 0`, `v ≠ 0`). -/
theorem thm_delayIndep_instability_mode {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τbar α β : ℝ} (hτbar : 0 < τbar) {C : Matrix (Fin 4) (Fin 4) ℝ} {φ : Fin 4 → ℝ}
    (hdet : ∀ H z : ℂ, wcCharDet τbar C φ H z = wcReducedCharExpr τbar α β H z)
    (hβ : β < α - 1) :
    ∃ r > (0 : ℝ), ∃ v : Fin 4 → ℝ, v ≠ 0 ∧
      IsDistDelayLinearSol τbar C φ μ (fun t ↦ Real.exp (r * t) • v) := by
  obtain ⟨r, hr, hred, _⟩ := thm_delayIndep_instability hμ hτbar one_pos hβ
  let M := wcCharMatrix τbar C φ (laplaceTransform μ (r : ℂ)) (r : ℂ)
  have hdet0 : M.det = 0 := by rw [← wcCharDet_def, hdet]; exact hred
  obtain ⟨w, hw_ne, hmw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hH_cast : laplaceTransform μ (r : ℂ) = (((laplaceTransform μ (r : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (laplaceTransform_ofReal_pos hμ hr.le).1
  have hMim : ∀ i j : Fin 4, (M i j).im = 0 := fun i j ↦ by
    dsimp only [M]; rw [hH_cast]
    simp only [wcCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, Matrix.diagonal_mul, smul_eq_mul, Complex.coe_algebraMap,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      mul_ite, mul_one]
    split_ifs <;> simp
  let u : Fin 4 → ℝ := fun j ↦ (w j).re; let v : Fin 4 → ℝ := fun j ↦ (w j).im
  have hmv (x : Fin 4 → ℝ) (hx : ∀ i, ((M *ᵥ (fun j ↦ (x j : ℂ))) i).re = 0) :
      M *ᵥ (fun j ↦ (x j : ℂ)) = 0 := funext fun i ↦
    Complex.ext (hx i) (by simp [Matrix.mulVec, dotProduct, Complex.im_sum, hMim])
  have hre : M *ᵥ (fun j ↦ (u j : ℂ)) = 0 := hmv u fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, hMim] using
      congrArg Complex.re (congrFun hmw i)
  have him : M *ᵥ (fun j ↦ (v j : ℂ)) = 0 := hmv v fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.re_sum, hMim] using
      congrArg Complex.im (congrFun hmw i)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hw_ne (funext fun j ↦ Complex.ext (congrFun hboth.1 j) (congrFun hboth.2 j))
  rcases huv_ne with hu | hv
  · exact ⟨r, hr, u, hu, (isDistDelayLinearSol_rexp_iff hr.le hμ u).mpr hre⟩
  · exact ⟨r, hr, v, hv, (isDistDelayLinearSol_rexp_iff hr.le hμ v).mpr him⟩

/-- **Theorem 3.3 (Derivatives along the saddle-node curve `β = α - 1`)**: when `0 < ttau`,
`Hhat 0 = 1`, and `HasDerivAt Hhat (-1) 0`, gives `wcQ Hhat ttau 0 = 1`,
`wcQ' Hhat ttau 0 = 2 * (1 + ttau⁻¹)`, `wcNormCharF Hhat ttau α (α - 1) 0 = 0`, the derivative
at `0`, and degeneracy `deriv (wcNormCharF Hhat ttau 2 1) 0 = 0`. -/
theorem thm_saddleNode_derivs {Hhat : ℂ → ℂ} {ttau : ℝ} (httau : 0 < ttau)
    (hH0 : Hhat 0 = 1) (hHd : HasDerivAt Hhat (-1) 0) (α β : ℝ) :
    wcQ Hhat ttau 0 = 1 ∧
    HasDerivAt (wcQ Hhat ttau) ((2 * (1 + ttau⁻¹) : ℝ) : ℂ) 0 ∧
    wcNormCharF Hhat ttau α (α - 1) 0 = 0 ∧
    HasDerivAt (wcNormCharF Hhat ttau α β)
      (((2 - α) * (2 * (1 + ttau⁻¹)) : ℝ) : ℂ) 0 ∧
    deriv (wcNormCharF Hhat ttau 2 1) 0 = 0 := by
  have httau_c : (ttau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau.ne'
  have hQ0 : wcQ Hhat ttau 0 = 1 := by simp [wcQ_apply, hH0, div_self httau_c]
  have hquot : HasDerivAt (fun z : ℂ ↦ (z + (ttau : ℂ)) / ((ttau : ℂ) * Hhat z))
      ((1 + ttau⁻¹ : ℝ) : ℂ) 0 := by
    refine (((hasDerivAt_id (0 : ℂ)).add_const (ttau : ℂ)).div
      (hHd.const_mul (ttau : ℂ)) (by simp [hH0, httau_c])).congr_deriv ?_
    simp only [id_eq, zero_add, hH0, mul_one, mul_neg]; push_cast; field_simp [httau_c]; ring
  have hQ_deriv : HasDerivAt (wcQ Hhat ttau) ((2 * (1 + ttau⁻¹) : ℝ) : ℂ) 0 := by
    refine (hquot.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, zero_add, hH0, mul_one, div_self httau_c]; push_cast; ring
  have hF_zero : wcNormCharF Hhat ttau α (α - 1) 0 = 0 := by
    simp only [wcNormCharF_apply, hQ0, one_pow, mul_one]; push_cast; ring
  have hF_deriv (a b : ℝ) : HasDerivAt (wcNormCharF Hhat ttau a b)
      (((2 - a) * (2 * (1 + ttau⁻¹)) : ℝ) : ℂ) 0 := by
    refine (((hQ_deriv.pow 2).sub (hQ_deriv.const_mul (a : ℂ))).add_const (b : ℂ)).congr_deriv ?_
    simp only [hQ0, Nat.cast_ofNat]; push_cast; ring
  exact ⟨hQ0, hQ_deriv, hF_zero, hF_deriv α β, by simpa using (hF_deriv 2 1).deriv⟩

/-- **Theorem 3.3 (Saddle-node implicit branch `\label{SNcurve}`)**: for `Hhat` holomorphic near
`0` with `Hhat 0 = 1`, `HasDerivAt Hhat (-1) 0`, `0 < ttau`, and `α ≠ 2`, there is a local root
branch `z : ℝ → ℂ` with `z (α - 1) = 0` and transverse derivative
`ttau / (2 * (ttau + 1) * (α - 2))` (negative for `α < 2` and positive for `α > 2`). -/
theorem thm_saddleNode_branch {Hhat : ℂ → ℂ} {s : Set ℂ} (hs_open : IsOpen s)
    (h0s : (0 : ℂ) ∈ s) (hH_diff : DifferentiableOn ℂ Hhat s) (hH0 : Hhat 0 = 1)
    (hHd : HasDerivAt Hhat (-1) 0) {ttau α : ℝ} (httau : 0 < ttau) (hα : α ≠ 2) :
    ∃ z : ℝ → ℂ, z (α - 1) = 0 ∧
      (∀ᶠ β in 𝓝 (α - 1), wcNormCharF Hhat ttau α β (z β) = 0) ∧
      HasDerivAt z ((ttau / (2 * (ttau + 1) * (α - 2)) : ℝ) : ℂ) (α - 1) ∧
      HasDerivAt (fun β ↦ (z β).re) (ttau / (2 * (ttau + 1) * (α - 2))) (α - 1) ∧
      (α < 2 → ttau / (2 * (ttau + 1) * (α - 2)) < 0 ∧
        ∀ᶠ β in 𝓝[>] (α - 1), (z β).re < 0) ∧
      (2 < α → 0 < ttau / (2 * (ttau + 1) * (α - 2)) ∧
        ∀ᶠ β in 𝓝[>] (α - 1), 0 < (z β).re) := by
  have httau_c : (ttau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau.ne'
  obtain ⟨_, _, hF0, hF_deriv, _⟩ := thm_saddleNode_derivs httau hH0 hHd α (α - 1)
  have hH_cdC : ContDiffAt ℂ 1 Hhat 0 :=
    (hH_diff.contDiffOn hs_open).contDiffAt (hs_open.mem_nhds h0s)
  have hQ_cdC : ContDiffAt ℂ 1 (wcQ Hhat ttau) 0 :=
    ((contDiffAt_id.add contDiffAt_const).div (contDiffAt_const.mul hH_cdC)
      (by simp [hH0, httau_c])).pow 2
  let f : ℝ × ℂ → ℂ := fun p ↦ wcNormCharF Hhat ttau α p.1 p.2
  have hf_cd : ContDiffAt ℝ 1 f (α - 1, 0) :=
    (((hQ_cdC.pow 2).sub (contDiffAt_const.mul hQ_cdC)).restrict_scalars ℝ).comp (α - 1, 0)
      contDiffAt_snd |>.add
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (α - 1, 0) contDiffAt_fst)
  let dz : ℂ := (((2 - α) * (2 * (1 + ttau⁻¹)) : ℝ) : ℂ)
  have hdz_ne : dz ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hα.symm) (by positivity))
  let mulDz : ℂ →L[ℝ] ℂ :=
    { toLinearMap := LinearMap.mul ℝ ℂ dz, cont := continuous_const.mul continuous_id }
  let equivDz : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse mulDz
    { toLinearMap := LinearMap.mul ℝ ℂ dz⁻¹, cont := continuous_const.mul continuous_id }
    (fun w ↦ by change dz⁻¹ * (dz * w) = w; rw [← mul_assoc, inv_mul_cancel₀ hdz_ne, one_mul])
    (fun w ↦ by change dz * (dz⁻¹ * w) = w; rw [← mul_assoc, mul_inv_cancel₀ hdz_ne, one_mul])
  have h_diff := (hf_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hfd_inr :
      (equivDz : ℂ →L[ℝ] ℂ) = fderiv ℝ f (α - 1, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ := by
    have h_line : HasFDerivAt (wcNormCharF Hhat ttau α (α - 1)) mulDz 0 := by
      convert (hF_deriv.hasFDerivAt).restrictScalars ℝ using 1
      ext w; change dz * w = w * dz; ring
    exact ((h_diff.comp 0 (hasFDerivAt_prodMk_right (α - 1) 0)).unique h_line).symm
  have hinv_inr : (fderiv ℝ f (α - 1, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
    ⟨equivDz, hfd_inr⟩
  let z : ℝ → ℂ := hf_cd.implicitFunction one_ne_zero hinv_inr
  have hz0 : z (α - 1) = 0 := hf_cd.implicitFunction_apply_self one_ne_zero hinv_inr
  have hz_ev : ∀ᶠ β in 𝓝 (α - 1), wcNormCharF Hhat ttau α β (z β) = 0 := by
    have h := hf_cd.eventually_apply_implicitFunction one_ne_zero hinv_inr
    dsimp only [f] at h ⊢; rwa [hF0] at h
  have hz_diff : DifferentiableAt ℝ z (α - 1) :=
    (hf_cd.contDiffAt_implicitFunction one_ne_zero hinv_inr).differentiableAt one_ne_zero
  let dslope : ℝ := ttau / (2 * (ttau + 1) * (α - 2))
  have hz_deriv : HasDerivAt z (dslope : ℂ) (α - 1) := by
    have hL : HasDerivAt z (deriv z (α - 1)) (α - 1) := hz_diff.hasDerivAt
    have h_diff' : HasFDerivAt f (fderiv ℝ f (α - 1, 0)) (α - 1, z (α - 1)) := hz0.symm ▸ h_diff
    have h_comp : HasDerivAt (fun β ↦ f (β, z β))
        (fderiv ℝ f (α - 1, 0) (1, deriv z (α - 1))) (α - 1) := by
      simpa only [Function.comp_def, id_eq] using
        h_diff'.comp_hasDerivAt (α - 1) ((hasDerivAt_id (α - 1)).prodMk hL)
    have h_sum_zero : fderiv ℝ f (α - 1, 0) (1, deriv z (α - 1)) = 0 :=
      h_comp.unique ((hasDerivAt_const (α - 1) (0 : ℂ)).congr_of_eventuallyEq hz_ev)
    have h_inl : fderiv ℝ f (α - 1, 0) (1, 0) = 1 := by
      have h1 : HasDerivAt (fun β ↦ f (β, 0)) (fderiv ℝ f (α - 1, 0) (1, 0)) (α - 1) := by
        simpa only [Function.comp_def, id_eq] using
          h_diff.comp_hasDerivAt (α - 1) ((hasDerivAt_id (α - 1)).prodMk (hasDerivAt_const _ 0))
      have h2 : HasDerivAt (fun β : ℝ ↦ f (β, 0)) 1 (α - 1) := by
        simpa [f, wcNormCharF_apply] using (Complex.ofRealCLM.hasDerivAt (x := α - 1)).const_add
          (wcQ Hhat ttau 0 ^ 2 - (α : ℂ) * wcQ Hhat ttau 0)
      exact h1.unique h2
    have h_inr_apply : fderiv ℝ f (α - 1, 0) (0, deriv z (α - 1)) = dz * deriv z (α - 1) :=
      congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (deriv z (α - 1))) hfd_inr.symm
    have h_split : fderiv ℝ f (α - 1, 0) (1, deriv z (α - 1)) =
        fderiv ℝ f (α - 1, 0) (1, 0) + fderiv ℝ f (α - 1, 0) (0, deriv z (α - 1)) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [h_split, h_inl, h_inr_apply] at h_sum_zero
    have h_real_prod : ((2 - α) * (2 * (1 + ttau⁻¹))) * dslope = -1 := by
      dsimp only [dslope]
      field_simp [httau.ne', show ttau + 1 ≠ 0 by linarith, sub_ne_zero.mpr hα]; ring
    have h_dz_prod : dz * (dslope : ℂ) = -1 := by
      dsimp only [dz]
      rw [← Complex.ofReal_mul, h_real_prod, Complex.ofReal_neg, Complex.ofReal_one]
    have h_eq : dz * deriv z (α - 1) = dz * (dslope : ℂ) := by
      rw [h_dz_prod]; exact eq_neg_of_add_eq_zero_right h_sum_zero
    exact (mul_left_cancel₀ hdz_ne h_eq) ▸ hL
  have hre_deriv : HasDerivAt (fun β ↦ (z β).re) dslope (α - 1) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (α - 1) hz_deriv
  have hsign_lt : α < 2 → dslope < 0 := fun hlt ↦
    div_neg_of_pos_of_neg httau (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have hsign_gt : 2 < α → 0 < dslope := fun hgt ↦
    div_pos httau (mul_pos (by linarith) (by linarith))
  have hslope_within := (hasDerivAt_iff_tendsto_slope.mp hre_deriv).mono_left
    (nhdsWithin_mono (α - 1) fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  refine ⟨z, hz0, hz_ev, hz_deriv, hre_deriv, fun hlt ↦ ⟨hsign_lt hlt, ?_⟩,
    fun hgt ↦ ⟨hsign_gt hgt, ?_⟩⟩
  · filter_upwards [hslope_within.eventually (Iio_mem_nhds (hsign_lt hlt)), self_mem_nhdsWithin]
      with β hβ_slope hβ_gt
    have hsub : 0 < β - (α - 1) := sub_pos.mpr (mem_Ioi.mp hβ_gt)
    rw [slope_def_field, show (z (α - 1)).re = 0 by simp [hz0], sub_zero, div_neg_iff] at hβ_slope
    exact hβ_slope.elim (fun h ↦ absurd hsub (not_lt.mpr h.2.le)) (fun h ↦ h.1)
  · filter_upwards [hslope_within.eventually (Ioi_mem_nhds (hsign_gt hgt)), self_mem_nhdsWithin]
      with β hβ_slope hβ_gt
    rwa [slope_def_field, show (z (α - 1)).re = 0 by simp [hz0], sub_zero,
      div_pos_iff_of_pos_right (sub_pos.mpr (mem_Ioi.mp hβ_gt))] at hβ_slope

/-- Specialization of `thm_saddleNode_branch` to a delay kernel `μ` satisfying
`HasLaplaceExpMoment μ ε` (`0 < ε`) with `0 < τ`, `∫ s, s ∂μ = τ`, and `0 < τbar`. -/
theorem thm_saddleNode_branch_of_delayKernel {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {ε τ τbar α : ℝ} (hε : 0 < ε) (hmom : HasLaplaceExpMoment μ ε) (hτ : 0 < τ)
    (hmean : ∫ s : ℝ, s ∂μ = τ) (hτbar : 0 < τbar) (hα : α ≠ 2) :
    ∃ z : ℝ → ℂ, z (α - 1) = 0 ∧
      (∀ᶠ β in 𝓝 (α - 1),
        wcNormCharF (normLaplaceTransform μ τ) (τ / τbar) α β (z β) = 0 ∧
        wcReducedCharExpr τbar α β (laplaceTransform μ (z β / (τ : ℂ))) (z β / (τ : ℂ)) = 0) ∧
      HasDerivAt z (((τ / τbar) / (2 * ((τ / τbar) + 1) * (α - 2)) : ℝ) : ℂ) (α - 1) ∧
      HasDerivAt (fun β ↦ (z β).re)
        ((τ / τbar) / (2 * ((τ / τbar) + 1) * (α - 2))) (α - 1) := by
  have hprob : IsProbabilityMeasure μ := (isDelayKernel_iff.mp hμ).1
  let s : Set ℂ := {w : ℂ | -(τ * ε / 2) < w.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const Complex.continuous_re
  have h0s : (0 : ℂ) ∈ s := by change -(τ * ε / 2) < (0 : ℂ).re; simp [half_pos (mul_pos hτ hε)]
  have hdiff := differentiableOn_normLaplaceTransform_of_hasLaplaceExpMoment hμ hmom hτ
  have h0 := normLaplaceTransform_zero μ τ
  obtain ⟨z, hz0, hz_ev, hz_deriv, hre_deriv, _, _⟩ := thm_saddleNode_branch hs_open h0s hdiff h0
    (hasDerivAt_normLaplaceTransform_zero hμ hmom hτ hmean) (div_pos hτ hτbar) hα
  have hcont : ContinuousAt (normLaplaceTransform μ τ) (z (α - 1)) := by
    rw [hz0]
    exact ((hdiff.analyticOnNhd hs_open).continuousOn).continuousAt (hs_open.mem_nhds h0s)
  have hH_ne : ∀ᶠ β in 𝓝 (α - 1), normLaplaceTransform μ τ (z β) ≠ 0 :=
    (hcont.comp hz_deriv.continuousAt).eventually_ne (by simp [hz0, h0])
  refine ⟨z, hz0, ?_, hz_deriv, hre_deriv⟩
  filter_upwards [hz_ev, hH_ne] with β hF hne
  exact ⟨hF, (wcNormCharF_eq_zero_iff_wcReducedCharExpr hτbar.ne' hτ.ne' hne).mp hF⟩

private lemma norm_ofReal_inv {r : ℝ} (hr : 0 < r) : ‖(r⁻¹ : ℂ)‖ = r⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

private lemma norm_pow_four_le_of_quartic {α β C : ℝ} {A B : ℂ}
    (hA4 : A ^ 4 = (α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4) (hB : ‖B‖ ≤ C) :
    ‖A‖ ^ 4 ≤ (|α| * C ^ 2) * ‖A‖ ^ 2 + |β| * C ^ 4 :=
  calc ‖A‖ ^ 4 = ‖(α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4‖ := by rw [← norm_pow A 4, hA4]
    _ ≤ |α| * ‖A‖ ^ 2 * ‖B‖ ^ 2 + |β| * ‖B‖ ^ 4 := (norm_sub_le _ _).trans_eq (by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs])
    _ ≤ (|α| * C ^ 2) * ‖A‖ ^ 2 + |β| * C ^ 4 := by
        rw [mul_right_comm (|α|) (‖A‖ ^ 2)]; gcongr

/-- **Theorem 3.4 (Simple delay-independent stability `\label{thm.stability.simple}`)**: if `μ`
is a delay kernel, `0 < τbar`, and `|α| + |β| < 1`, then every complex root of
`wcReducedCharExpr τbar α β (laplaceTransform μ z) z = 0` has `z.re < 0`. -/
theorem thm_simple_delayIndep_stability {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τbar α β : ℝ} (hτbar : 0 < τbar) (hab : |α| + |β| < 1) :
    ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform μ z) z = 0 → z.re < 0 := by
  intro z hz; by_contra hge; push Not at hge
  have hH_le : ‖laplaceTransform μ z‖ ≤ 1 := norm_laplaceTransform_le_one hμ hge
  set A : ℂ := z + (τbar⁻¹ : ℂ); set B : ℂ := (τbar⁻¹ : ℂ) * laplaceTransform μ z
  have hA_ge : τbar⁻¹ ≤ ‖A‖ :=
    ((by simp [A]; linarith : τbar⁻¹ ≤ A.re).trans (le_abs_self A.re)).trans
      (Complex.abs_re_le_norm A)
  have hB_le : ‖B‖ ≤ ‖A‖ := by
    have : ‖B‖ = τbar⁻¹ * ‖laplaceTransform μ z‖ := by simp [B, norm_ofReal_inv hτbar]
    nlinarith [inv_pos.mpr hτbar]
  have hA4 : A ^ 4 = (α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4 := by
    simp only [wcReducedCharExpr_def] at hz; dsimp only [A, B]; linear_combination hz
  have hbound := norm_pow_four_le_of_quartic hA4 hB_le
  have hA4_pos : 0 < ‖A‖ ^ 4 := pow_pos (lt_of_lt_of_le (inv_pos.mpr hτbar) hA_ge) 4
  have hmul : (|α| + |β|) * ‖A‖ ^ 4 < ‖A‖ ^ 4 := by nlinarith
  linarith [show (|α| * ‖A‖ ^ 2) * ‖A‖ ^ 2 + |β| * ‖A‖ ^ 4 = (|α| + |β|) * ‖A‖ ^ 4 by ring]

/-- Normalized `wcNormCharF` variant of Theorem 3.4 under `normLaplaceTransform μ τ z ≠ 0`. -/
theorem thm_simple_delayIndep_stability_norm {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τbar τ α β : ℝ} (hτbar : 0 < τbar) (hτ : 0 < τ) (hab : |α| + |β| < 1) {z : ℂ}
    (hH : normLaplaceTransform μ τ z ≠ 0)
    (hz : wcNormCharF (normLaplaceTransform μ τ) (τ / τbar) α β z = 0) : z.re < 0 := by
  rw [wcNormCharF_eq_zero_iff_wcReducedCharExpr hτbar.ne' hτ.ne' hH] at hz
  have hre := thm_simple_delayIndep_stability hμ hτbar hab (z / (τ : ℂ)) hz
  rwa [Complex.div_ofReal_re, div_lt_iff₀ hτ, zero_mul] at hre

/-- Delay-independent stability region `\mathcal{R} = {(α, β) | |α| - 1 < β < 1}`. -/
def inDelayIndepRegion (α β : ℝ) : Prop :=
  |α| - 1 < β ∧ β < 1

/-- Equational characterization of `inDelayIndepRegion`. -/
@[simp]
lemma inDelayIndepRegion_iff {α β : ℝ} :
    inDelayIndepRegion α β ↔ |α| - 1 < β ∧ β < 1 := Iff.rfl

/-- Definitional unfolding of `inDelayIndepRegion`. -/
lemma inDelayIndepRegion_def (α β : ℝ) :
    inDelayIndepRegion α β = (|α| - 1 < β ∧ β < 1) :=
  propext inDelayIndepRegion_iff

/-- Inclusion `\mathcal{R} ⊂ \mathcal{S}` (`main2.tex` line 397). -/
theorem inDelayIndepRegion.subset_noDelay {α β : ℝ} (h : inDelayIndepRegion α β) :
    inNoDelayStabilityRegion α β := by
  rw [inDelayIndepRegion_iff] at h; rw [inNoDelayStabilityRegion_iff]
  have hα_lt : α < 2 := (le_abs_self α).trans_lt (by linarith)
  refine ⟨hα_lt, by linarith [le_abs_self α], by nlinarith⟩

private noncomputable def clampedLaplaceHomotopy (μ : Measure ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  laplaceTransform μ (((max 0 t : ℝ) : ℂ) * (((max 0 z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I))

private lemma clampedLaplaceHomotopy_eq_of_re_nonneg {μ : Measure ℝ} {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 ≤ z.re) :
    clampedLaplaceHomotopy μ t z = laplaceTransform μ ((t : ℂ) * z) := by
  have hz_eq : ((max 0 z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z :=
    Complex.ext (by simp [max_eq_right hz]) (by simp)
  rw [clampedLaplaceHomotopy, max_eq_right ht, hz_eq]

private lemma continuous_clampedLaplaceHomotopy {μ : Measure ℝ} (hμ : IsDelayKernel μ) :
    Continuous (Function.uncurry (clampedLaplaceHomotopy μ)) := by
  have hprob : IsProbabilityMeasure μ := (isDelayKernel_iff.mp hμ).1
  let w : ℝ × ℂ → ℂ := fun p ↦
    ((max 0 p.1 : ℝ) : ℂ) * (((max 0 p.2.re : ℝ) : ℂ) + (p.2.im : ℂ) * Complex.I)
  have hw_cont : Continuous w :=
    (Complex.continuous_ofReal.comp (continuous_const.max continuous_fst)).mul
      ((Complex.continuous_ofReal.comp
        (continuous_const.max (Complex.continuous_re.comp continuous_snd))).add
        ((Complex.continuous_ofReal.comp
          (Complex.continuous_im.comp continuous_snd)).mul continuous_const))
  have hw_re : ∀ p : ℝ × ℂ, 0 ≤ (w p).re := fun p ↦ by
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    exact mul_nonneg (le_max_left 0 p.1) (le_max_left 0 p.2.re)
  let F : ℝ × ℂ → ℝ → ℂ := fun p s ↦ Complex.exp (-w p * (s : ℂ))
  have hc := MeasureTheory.continuous_of_dominated (F := F) (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (fun p ↦ by
      filter_upwards [hμ.ae_nonneg] with s hs
      rw [Complex.norm_exp, show (-w p * (s : ℂ)).re = -((w p).re * s) by simp,
        Real.exp_le_one_iff]; exact neg_nonpos.mpr (mul_nonneg (hw_re p) hs))
    (integrable_const 1)
    (Eventually.of_forall fun _ ↦
      Complex.continuous_exp.comp ((hw_cont.neg).mul continuous_const))
  simpa only [Function.uncurry_def, clampedLaplaceHomotopy, laplaceTransform_def, F, w] using hc

private lemma differentiableOn_clampedLaplaceHomotopy {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (clampedLaplaceHomotopy μ t) {z : ℂ | 0 < z.re} := by
  have hprob : IsProbabilityMeasure μ := (isDelayKernel_iff.mp hμ).1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact (differentiableOn_const (1 : ℂ)).congr fun z hz ↦ by
      rw [clampedLaplaceHomotopy_eq_of_re_nonneg le_rfl (le_of_lt hz)]
      simp [laplaceTransform_zero]
  · refine DifferentiableOn.congr (f := fun z ↦ laplaceTransform μ ((t : ℂ) * z)) ?_
      fun z hz ↦ clampedLaplaceHomotopy_eq_of_re_nonneg ht (le_of_lt hz)
    intro z₀ hz₀
    have hz₀_re : 0 < z₀.re := hz₀
    set r : ℝ := z₀.re / 2; have hr_pos : 0 < r := half_pos hz₀_re
    set c : ℝ := t * r; have hc_pos : 0 < c := mul_pos ht_pos hr_pos
    set B : ℝ := 2 / z₀.re
    let F : ℂ → ℝ → ℂ := fun z s ↦ Complex.exp (-(t : ℂ) * z * (s : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z s ↦ (-(t : ℂ) * (s : ℂ)) * Complex.exp (-(t : ℂ) * z * (s : ℂ))
    have h_bound : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z s‖ ≤ B := by
      filter_upwards [hμ.ae_nonneg] with s hs; intro z hz
      have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hz_re : r ≤ z.re := by
        have hlt : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        linarith [(abs_le.mp (hdist.trans hlt.le)).1, show r = z₀.re / 2 from rfl]
      have hre_exp : (-(t : ℂ) * z * (s : ℂ)).re ≤ -(c * s) := by
        rw [show (-(t : ℂ) * z * (s : ℂ)).re = -(t * z.re * s) by simp]
        nlinarith [mul_le_mul_of_nonneg_left hz_re ht_pos.le]
      have hexp_le : (c * s) * Real.exp (-(c * s)) ≤ 1 := by
        have h0 : c * s ≤ Real.exp (c * s) := by linarith [Real.add_one_le_exp (c * s)]
        simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-(c * s))).le
      calc ‖F' z s‖ = (t * s) * Real.exp ((-(t : ℂ) * z * (s : ℂ)).re) := by
            simp [F', abs_of_pos ht_pos, abs_of_nonneg hs, Complex.norm_exp]
        _ ≤ (t * s) * Real.exp (-(c * s)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_exp) (mul_nonneg ht_pos.le hs)
        _ = (t / c) * ((c * s) * Real.exp (-(c * s))) := by field_simp [hc_pos.ne']
        _ ≤ (t / c) * 1 := mul_le_mul_of_nonneg_left hexp_le (div_nonneg ht_pos.le hc_pos.le)
        _ = B := by dsimp only [B, c, r]; field_simp [ht_pos.ne', hz₀_re.ne']
    have h_diff : ∀ᵐ (s : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ r,
        HasDerivAt (fun w : ℂ ↦ F w s) (F' z s) z := ae_of_all μ fun s z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -(t : ℂ) * w * (s : ℂ)) (-(t : ℂ) * (s : ℂ)) z := by
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id z).const_mul (-(t : ℂ))).mul_const (s : ℂ)
      exact h1.cexp.congr_deriv (by dsimp only [F']; ring)
    have hF_int : Integrable (F z₀) μ := by
      simpa [F, mul_assoc] using integrable_exp_neg_mul_of_re_nonneg hμ
        (show 0 ≤ ((t : ℂ) * z₀).re by simp [mul_nonneg ht_pos.le hz₀_re.le])
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ B) (Metric.ball_mem_nhds z₀ hr_pos)
      (Eventually.of_forall fun _ ↦ (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      hF_int ((continuous_const.mul Complex.continuous_ofReal).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      h_bound (integrable_const B) h_diff).2
    have hfn : (fun z : ℂ ↦ ∫ s : ℝ, F z s ∂μ) = fun z ↦ laplaceTransform μ ((t : ℂ) * z) := by
      ext z; simp [F, laplaceTransform_def, mul_assoc]
    rw [hfn] at hd; exact hd.differentiableAt.differentiableWithinAt

private lemma no_imag_roots_clampedLaplaceHomotopy {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τbar α β : ℝ} (hτbar : 0 < τbar) (hreg : inDelayIndepRegion α β) {t : ℝ} (ht : 0 ≤ t)
    (ω : ℝ) :
    wcReducedCharExpr τbar α β
      (clampedLaplaceHomotopy μ t (Complex.I * (ω : ℂ))) (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hz
  set H : ℂ := clampedLaplaceHomotopy μ t (Complex.I * (ω : ℂ))
  have hH_le : ‖H‖ ≤ 1 := by
    rw [show H = laplaceTransform μ ((t : ℂ) * (Complex.I * (ω : ℂ))) from
      clampedLaplaceHomotopy_eq_of_re_nonneg ht (by simp)]
    exact norm_laplaceTransform_le_one hμ (by simp [Complex.mul_re])
  set A : ℂ := Complex.I * (ω : ℂ) + (τbar⁻¹ : ℂ); set B : ℂ := (τbar⁻¹ : ℂ) * H
  have hA_ge : τbar⁻¹ ≤ ‖A‖ := by
    simpa [A, abs_of_pos (inv_pos.mpr hτbar)] using Complex.abs_re_le_norm A
  have hA_ne : A ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hτbar) hA_ge)
  have hB_le : ‖B‖ ≤ τbar⁻¹ := by
    have : ‖B‖ = τbar⁻¹ * ‖H‖ := by simp [B, norm_ofReal_inv hτbar]
    nlinarith [inv_pos.mpr hτbar]
  have hB_ne : B ≠ 0 := fun hB0 ↦ pow_ne_zero 4 hA_ne <| by
    rw [wcReducedCharExpr_def] at hz; change A ^ 4 - _ * A ^ 2 * B ^ 2 + _ * B ^ 4 = 0 at hz
    simpa [hB0] using hz
  set Q : ℂ := (A / B) ^ 2
  have hQ_eq : Q ^ 2 - (α : ℂ) * Q + (β : ℂ) = 0 := by
    simp only [wcReducedCharExpr_def] at hz
    rw [← mul_eq_zero_iff_right (pow_ne_zero 4 hB_ne)]
    convert hz using 1; dsimp only [Q, A, B]
    field_simp [hB_ne, right_ne_zero_of_mul hB_ne, Complex.ofReal_ne_zero.mpr hτbar.ne']
  have hQ_ge : 1 ≤ ‖Q‖ := by
    have hAB : 1 ≤ ‖A‖ / ‖B‖ := (one_le_div (norm_pos_iff.mpr hB_ne)).mpr (hB_le.trans hA_ge)
    rw [show ‖Q‖ = (‖A‖ / ‖B‖) ^ 2 by simp [Q]]; nlinarith
  rw [inDelayIndepRegion_iff] at hreg
  by_cases hQim : Q.im = 0
  · set q : ℝ := Q.re
    have hq_eq : q ^ 2 - α * q + β = 0 := by
      have h := congrArg Complex.re hQ_eq
      simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hQim, mul_zero, sub_zero, Complex.zero_re] at h; linarith
    have hq_abs : 1 ≤ |q| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by
      rw [Complex.sq_norm, Complex.normSq_apply, hQim, mul_zero, add_zero, sq_abs]; ring) ▸ hQ_ge
    have hα2 : |α| < 2 := by linarith
    rcases le_or_gt 1 q with hge1 | hlt1
    · have : q ^ 2 - α * q + β = (q - 1) ^ 2 + (2 - α) * (q - 1) + (1 - α + β) := by ring
      have := (le_abs_self α).trans_lt hα2; have := le_abs_self α; nlinarith [sq_nonneg (q - 1)]
    · have : q ≤ -1 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have : q ^ 2 - α * q + β = (-q - 1) ^ 2 + (2 + α) * (-q - 1) + (1 + α + β) := by ring
      have := (neg_le_abs α).trans_lt hα2; have := neg_le_abs α; nlinarith [sq_nonneg (-q - 1)]
  · have him := congrArg Complex.im hQ_eq
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
    have hre_val : α = 2 * Q.re := by
      linarith [(mul_eq_zero_iff_right hQim).mp (by linarith : (2 * Q.re - α) * Q.im = 0)]
    have hre := congrArg Complex.re hQ_eq
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at hre
    rw [hre_val] at hre; nlinarith [hreg.2, Complex.sq_norm Q, Complex.normSq_apply Q]

/-- **Theorem 3.5 (Delay-independent stability in `\mathcal{R}` `\label{stability_theorem}`)**:
for every delay kernel `μ`, `0 < τbar`, and `inDelayIndepRegion α β` (`|α| - 1 < β < 1`), every
complex root of `wcReducedCharExpr τbar α β (laplaceTransform μ z) z = 0` has `z.re < 0`. -/
theorem thm_delayIndep_stability_region {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τbar α β : ℝ} (hτbar : 0 < τbar) (hreg : inDelayIndepRegion α β) :
    ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform μ z) z = 0 → z.re < 0 := by
  have hprob : IsProbabilityMeasure μ := (isDelayKernel_iff.mp hμ).1
  let q : ℝ → ℂ → ℂ := fun t z ↦ wcReducedCharExpr τbar α β (clampedLaplaceHomotopy μ t z) z
  let R : ℝ := 1 + |α| * τbar⁻¹ ^ 2 + |β| * τbar⁻¹ ^ 4 + τbar⁻¹
  have hq_cont : Continuous (Function.uncurry q) := by
    have hL := continuous_clampedLaplaceHomotopy hμ
    simp only [q, wcReducedCharExpr_def]
    exact (((continuous_snd.add continuous_const).pow 4).sub ((continuous_const.mul
      ((continuous_snd.add continuous_const).pow 2)).mul ((continuous_const.mul hL).pow 2))).add
      (continuous_const.mul ((continuous_const.mul hL).pow 4))
  have hq_diff : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (q t) {z : ℂ | 0 < z.re} := fun t ht ↦ by
    have hL := differentiableOn_clampedLaplaceHomotopy hμ ht
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (z + (τbar⁻¹ : ℂ)) ^ 2) {z : ℂ | 0 < z.re} :=
      (differentiableOn_id.add (differentiableOn_const _)).pow 2
    simp only [q, wcReducedCharExpr_def]
    exact (((differentiableOn_id.add (differentiableOn_const _)).pow 4).sub
      (((differentiableOn_const _).mul h1).mul (((differentiableOn_const _).mul hL).pow 2))).add
      ((differentiableOn_const _).mul (((differentiableOn_const _).mul hL).pow 4))
  have hq_bdd : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, 0 ≤ z.re → q t z = 0 → ‖z‖ ≤ R := by
    intro t ht z hzre hz
    have hH_le : ‖clampedLaplaceHomotopy μ t z‖ ≤ 1 := by
      rw [clampedLaplaceHomotopy_eq_of_re_nonneg ht hzre]
      exact norm_laplaceTransform_le_one hμ (by simpa [Complex.mul_re] using mul_nonneg ht hzre)
    set A : ℂ := z + (τbar⁻¹ : ℂ); set B : ℂ := (τbar⁻¹ : ℂ) * clampedLaplaceHomotopy μ t z
    have hB_le : ‖B‖ ≤ τbar⁻¹ := by
      have : ‖B‖ = τbar⁻¹ * ‖clampedLaplaceHomotopy μ t z‖ := by simp [B, norm_ofReal_inv hτbar]
      nlinarith [inv_pos.mpr hτbar]
    have hA4 : A ^ 4 = (α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4 := by
      dsimp only [q, A, B] at hz ⊢; rw [wcReducedCharExpr_def] at hz; linear_combination hz
    have hA_bound := norm_pow_four_le_of_quartic hA4 hB_le
    have hA_le : ‖A‖ ≤ 1 + |α| * τbar⁻¹ ^ 2 + |β| * τbar⁻¹ ^ 4 := by
      by_contra hgt; push Not at hgt
      linarith [quartic_dom_gt (by positivity : 0 ≤ |α| * τbar⁻¹ ^ 2) (by positivity) hgt]
    have hz_sub : ‖z‖ ≤ ‖A‖ + ‖(τbar⁻¹ : ℂ)‖ := by
      simpa [A, add_sub_cancel_right] using norm_sub_le A (τbar⁻¹ : ℂ)
    rw [norm_ofReal_inv hτbar] at hz_sub; dsimp only [R]; linarith
  have hq_nc : ∀ t : ℝ, 0 ≤ t → ¬ ∀ z ∈ {z : ℂ | 0 < z.re}, q t z = 0 := fun t ht hall ↦ by
    have hR_pos : 0 < R := by positivity
    have hle := hq_bdd t ht ((R + 1 : ℝ) : ℂ) (by simp; linarith) (hall _ (by simp; linarith))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
  have h0 : ∀ z : ℂ, q 0 z = 0 → z.re < 0 := fun z hz ↦ by
    simp only [q, clampedLaplaceHomotopy, max_self, Complex.ofReal_zero, zero_mul,
      laplaceTransform_zero] at hz
    exact (forall_re_neg_wcReducedCharExpr_one_iff hτbar α β).mpr hreg.subset_noDelay z hz
  have hhom := ODE.forall_re_neg_of_homotopy_no_imag_roots hq_cont hq_diff hq_nc hq_bdd h0
    (fun t ht ω ↦ no_imag_roots_clampedLaplaceHomotopy hμ hτbar hreg ht ω)
  intro z hz; by_contra hge; push Not at hge
  have hq1 : q 1 z = 0 := by
    simpa [q, clampedLaplaceHomotopy_eq_of_re_nonneg zero_le_one hge] using hz
  exact absurd (hhom 1 zero_le_one z hq1) (not_lt.mpr hge)

/-- Normalized `wcNormCharF` variant of Theorem 3.5 under `normLaplaceTransform μ τ z ≠ 0`. -/
theorem thm_delayIndep_stability_region_norm {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τbar τ α β : ℝ} (hτbar : 0 < τbar) (hτ : 0 < τ) (hreg : inDelayIndepRegion α β)
    {z : ℂ} (hH : normLaplaceTransform μ τ z ≠ 0)
    (hz : wcNormCharF (normLaplaceTransform μ τ) (τ / τbar) α β z = 0) : z.re < 0 := by
  rw [wcNormCharF_eq_zero_iff_wcReducedCharExpr hτbar.ne' hτ.ne' hH] at hz
  have hre := thm_delayIndep_stability_region hμ hτbar hreg (z / (τ : ℂ)) hz
  rwa [Complex.div_ofReal_re, div_lt_iff₀ hτ, zero_mul] at hre

/-- Non-vacuity and separation witnesses for Sections 3.1–3.2:
1. `(3 / 2, 4 / 5)` lies in `inDelayIndepRegion` and `inNoDelayStabilityRegion` while violating
   `|α| + |β| < 1`, strictly separating Theorem 3.5 from Theorem 3.4.
2. `(0, -2)` violates `β ≥ α - 1`, lies outside both regions, and produces a positive real
   unstable root under `diracDelayMeasure 1`. -/
theorem noDelayAndGeneral_witnesses :
    (inDelayIndepRegion (3 / 2) (4 / 5) ∧ inNoDelayStabilityRegion (3 / 2) (4 / 5) ∧
      1 ≤ |(3 / 2 : ℝ)| + |(4 / 5 : ℝ)| ∧
      ∀ μ : Measure ℝ, IsDelayKernel μ →
        ∀ z : ℂ, wcReducedCharExpr 1 (3 / 2) (4 / 5) (laplaceTransform μ z) z = 0 →
          z.re < 0) ∧
    (((-2 : ℝ) < 0 - 1) ∧ ¬ inNoDelayStabilityRegion 0 (-2) ∧ ¬ inDelayIndepRegion 0 (-2) ∧
      ∃ r : ℝ, 0 < r ∧
        wcReducedCharExpr 1 0 (-2) (laplaceTransform (diracDelayMeasure 1) (r : ℂ)) (r : ℂ) =
          0) := by
  have hreg : inDelayIndepRegion (3 / 2) (4 / 5) := by rw [inDelayIndepRegion_iff]; norm_num
  obtain ⟨r, hr, hred, _⟩ :=
    thm_delayIndep_instability (isDelayKernel_diracDelayMeasure zero_le_one) one_pos one_pos
      (by norm_num : (-2 : ℝ) < 0 - 1)
  exact ⟨⟨hreg, hreg.subset_noDelay, by norm_num, fun μ hμ z hz ↦
      thm_delayIndep_stability_region hμ one_pos hreg z hz⟩,
    ⟨by norm_num, by rw [inNoDelayStabilityRegion_iff]; norm_num,
      by rw [inDelayIndepRegion_iff]; norm_num, r, hr, hred⟩⟩

end Papers.arxiv_2307_06628
