module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, Abdeslam
   Touri, "Continuous generalized atomic subspaces for operators in Hilbert spaces",
   arXiv:2306.03108, https://arxiv.org/abs/2306.03108v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03108.WeakIntegrals

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Continuous Resolutions of the Identity for Continuous $g$-Fusion Frames

This module formalizes Section 2 (Theorems 5–8) of Mohamed Rossafi, Fakhr-dine Nhari, and
Abdeslam Touri, *"Continuous generalized atomic subspaces for operators in Hilbert spaces"*
(`arXiv:2306.03108v2`) under standard Lean axioms, together with a counterexample and sharp
repair for Theorem 8.

## Main declarations

- Canonical dual operator family and Theorem 5 (`Papers.arxiv_2306_03108`):
  `canonicalDualGFusionOp`, `isContinuousResolutionOfIdentity_canonicalDualGFusionOp`,
  `integrable_norm_canonicalDualGFusionOp_sq`, `lower_bound_integral_canonicalDualGFusionOp`,
  `integral_canonicalDualGFusionOp_le`, `canonicalDualGFusionOp_resolution_and_bounds`.
- Lower norm bound for resolutions of the identity — Theorem 6 (`Papers.arxiv_2306_03108`):
  `one_div_mul_norm_weakIntegral_sq_le`,
  `one_div_mul_norm_sq_le_of_isContinuousResolutionOfIdentity`,
  `one_div_mul_norm_weakIntegral_sq_le_lintegral`,
  `one_div_mul_norm_sq_le_lintegral_of_isContinuousResolutionOfIdentity`.
- Two-sided bounds under adjoint-intertwining — Theorem 7 (`Papers.arxiv_2306_03108`):
  `integrable_norm_sq_of_adjoint_comp_eq`, `integral_norm_sq_le_of_adjoint_comp_eq`,
  `resolution_bounds_of_adjoint_comp_eq`, `resolution_bounds_of_adjoint_comp_eq_sSup`.
- Sufficient frame condition, counterexample, and sharp repair — Theorem 8
  (`Papers.arxiv_2306_03108`):
  `isContinuousGFusionFrameWithBounds_of_isContinuousResolutionOfIdentity`,
  `isContinuousGFusionFrame_of_isContinuousResolutionOfIdentity`,
  `counterexampleSubspace`, `counterexampleOp`, `counterexampleWeight`,
  `counterexampleFiberSeq`,
  `exists_isContinuousResolutionOfIdentity_not_isContinuousGFusionFrame`.

## Source correspondence

From `RMOH.tex` (Section 2, lines 232–337):

- Theorem 5 (lines 233–270): `canonicalDualGFusionOp`,
  `isContinuousResolutionOfIdentity_canonicalDualGFusionOp`,
  `integrable_norm_canonicalDualGFusionOp_sq`, `lower_bound_integral_canonicalDualGFusionOp`,
  `integral_canonicalDualGFusionOp_le`, `canonicalDualGFusionOp_resolution_and_bounds`.
- Theorem 6 (lines 272–291): `one_div_mul_norm_weakIntegral_sq_le`,
  `one_div_mul_norm_sq_le_of_isContinuousResolutionOfIdentity`,
  `one_div_mul_norm_weakIntegral_sq_le_lintegral`,
  `one_div_mul_norm_sq_le_lintegral_of_isContinuousResolutionOfIdentity`.
- Theorem 7 (lines 292–308): `integrable_norm_sq_of_adjoint_comp_eq`,
  `integral_norm_sq_le_of_adjoint_comp_eq`, `resolution_bounds_of_adjoint_comp_eq`,
  `resolution_bounds_of_adjoint_comp_eq_sSup`.
- Theorem 8 (lines 309–337):
  `isContinuousGFusionFrameWithBounds_of_isContinuousResolutionOfIdentity`,
  `isContinuousGFusionFrame_of_isContinuousResolutionOfIdentity`,
  `exists_isContinuousResolutionOfIdentity_not_isContinuousGFusionFrame`.

## Formalization Notes

- In Theorem 6 (`RMOH.tex`, lines 272–291), the `ℝ`-valued Bochner-integral statements
  `one_div_mul_norm_weakIntegral_sq_le` and
  `one_div_mul_norm_sq_le_of_isContinuousResolutionOfIdentity` take an explicit `Integrable`
  hypothesis on `w ↦ (v w)^2 * ‖T w f‖^2` because Mathlib's Bochner integral defaults to `0` on
  non-integrable functions. The extended-real (`ENNReal`) Lebesgue-integral counterparts
  `one_div_mul_norm_weakIntegral_sq_le_lintegral` and
  `one_div_mul_norm_sq_le_lintegral_of_isContinuousResolutionOfIdentity` hold without
  `Integrable` (assuming only `AEMeasurable`). Note also that `RMOH.tex` line 289 omits `^2` in
  its concluding display as a typographical slip, while line 275 states the squared bound.
- In Theorem 7 (`RMOH.tex`, lines 292–308), the hypothesis `T_w^* χ_w π_{F(w)} = T_w` equates an
  operator `U → U` with `T_w : U → U_w`, which requires `U_w = U` (consistent with `RMOH.tex`
  line 152 conflating `B(U, U_w)` with `B(U)`). The formalization therefore specializes the fiber
  spaces to `U_w = U`, includes explicit measurability hypotheses `hv_meas` (matching `RMOH.tex`
  line 152) and `hmeasT`, and adds `BddAbove` for `sSup` totalization in
  `resolution_bounds_of_adjoint_comp_eq_sSup`.
- In Theorem 8 (`RMOH.tex`, lines 309–337), the proof sets `B = sup_{w ∈ Θ} v^2(w)` on line 336
  to deduce the upper Bessel bound, but the theorem statement omits essential boundedness of `v`
  (and places `∃ A > 0` inside `∀ f ∈ U` in item (1)). On `U = ℓ²(ℕ)` over `(ℕ, Measure.count)`
  with `F(n) = ℂ e_n`, `v(n) = n + 1`, and `χ_n f = (n + 1)^(-1/2) ⟪e_n, f⟫`, both hypotheses
  (1) (with uniform `A = 1`) and (2) hold while `(F, χ, v)` is not even a continuous $g$-fusion
  Bessel family (`exists_isContinuousResolutionOfIdentity_not_isContinuousGFusionFrame`).
  Restoring uniform `A > 0` and `∃ B > 0, ∀ᵐ w ∂μ, (v w)^2 ≤ B` yields frame bounds
  `(A, max A (B / A))` (`isContinuousGFusionFrameWithBounds_of_isContinuousResolutionOfIdentity`).
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2306_03108

/-! ### Helper: Cauchy–Schwarz inequality for fiberwise inner products -/

section CauchySchwarzHelper

private lemma integral_re_inner_sq_le {𝕜 Θ : Type*} [RCLike 𝕜] [MeasurableSpace Θ]
    {μ : Measure Θ} {W : Θ → Type*} [∀ w, NormedAddCommGroup (W w)]
    [∀ w, InnerProductSpace 𝕜 (W w)] {u z : ∀ w : Θ, W w}
    (huz : Integrable (fun w ↦ RCLike.re ⟪u w, z w⟫_𝕜) μ)
    (hu : Integrable (fun w ↦ ‖u w‖ ^ 2) μ)
    (hz : Integrable (fun w ↦ ‖z w‖ ^ 2) μ) :
    (∫ w, RCLike.re ⟪u w, z w⟫_𝕜 ∂μ) ^ 2 ≤
      (∫ w, ‖u w‖ ^ 2 ∂μ) * (∫ w, ‖z w‖ ^ 2 ∂μ) := by
  set I := ∫ w, RCLike.re ⟪u w, z w⟫_𝕜 ∂μ
  set A := ∫ w, ‖u w‖ ^ 2 ∂μ
  set B := ∫ w, ‖z w‖ ^ 2 ∂μ
  have hA_nonneg : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nonneg : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have h_young : ∀ t : ℝ, 0 < t → 2 * |I| ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hpt : ∀ w : Θ,
        2 * |RCLike.re ⟪u w, z w⟫_𝕜| ≤ t * ‖u w‖ ^ 2 + t⁻¹ * ‖z w‖ ^ 2 := by
      intro w
      have h1 : |RCLike.re ⟪u w, z w⟫_𝕜| ≤ ‖u w‖ * ‖z w‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm (u w) (z w))
      have hsq : 0 ≤ (Real.sqrt t * ‖u w‖ - (Real.sqrt t)⁻¹ * ‖z w‖) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hst_inv : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hst]
      have hmul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht)
      have h2 : 2 * (‖u w‖ * ‖z w‖) ≤ t * ‖u w‖ ^ 2 + t⁻¹ * ‖z w‖ ^ 2 := by
        have hsq' : 0 ≤ t * ‖u w‖ ^ 2 - 2 * (‖u w‖ * ‖z w‖) + t⁻¹ * ‖z w‖ ^ 2 := by
          calc 0 ≤ (Real.sqrt t * ‖u w‖ - (Real.sqrt t)⁻¹ * ‖z w‖) ^ 2 := hsq
            _ = (Real.sqrt t ^ 2) * ‖u w‖ ^ 2 -
                  2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖u w‖ * ‖z w‖) +
                  ((Real.sqrt t)⁻¹ ^ 2) * ‖z w‖ ^ 2 := by ring
            _ = t * ‖u w‖ ^ 2 - 2 * (‖u w‖ * ‖z w‖) + t⁻¹ * ‖z w‖ ^ 2 := by
                  rw [hst, hst_inv, hmul, mul_one]
        linarith
      linarith
    have hint_lhs : Integrable (fun w ↦ 2 * |RCLike.re ⟪u w, z w⟫_𝕜|) μ :=
      huz.abs.const_mul 2
    have hint_rhs : Integrable (fun w ↦ t * ‖u w‖ ^ 2 + t⁻¹ * ‖z w‖ ^ 2) μ :=
      (hu.const_mul t).add (hz.const_mul t⁻¹)
    calc 2 * |I|
        ≤ 2 * ∫ w, |RCLike.re ⟪u w, z w⟫_𝕜| ∂μ :=
          mul_le_mul_of_nonneg_left
            (abs_integral_le_integral_abs (f := fun w ↦ RCLike.re ⟪u w, z w⟫_𝕜)) zero_le_two
      _ = ∫ w, 2 * |RCLike.re ⟪u w, z w⟫_𝕜| ∂μ :=
          (integral_const_mul 2 _).symm
      _ ≤ ∫ w, (t * ‖u w‖ ^ 2 + t⁻¹ * ‖z w‖ ^ 2) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
      _ = t * A + t⁻¹ * B := by
          rw [integral_add (hu.const_mul t) (hz.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · have hI0 : I = 0 := by
      by_contra hIne
      have hIpos : 0 < |I| := abs_pos.mpr hIne
      have h1 := h_young ((B + 1) / |I|) (by positivity)
      rw [hA0, mul_zero, zero_add, inv_div] at h1
      have h2 : |I| / (B + 1) * B ≤ |I| := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    simp [hI0, hA0]
  · by_cases hB0 : B = 0
    · have hI0 : I = 0 := by
        by_contra hIne
        have hIpos : 0 < |I| := abs_pos.mpr hIne
        have h1 := h_young (|I| / A) (div_pos hIpos (lt_of_le_of_ne hA_nonneg (Ne.symm hA0)))
        rw [hB0, mul_zero, add_zero, div_mul_cancel₀ _ hA0] at h1
        linarith
      simp [hI0, hB0]
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
      have h1 := h_young (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
      have hBA : Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B = 2 * Real.sqrt (A * B) := by
        have hsq1 : Real.sqrt (B / A) ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB_nonneg hA_nonneg)
        have hne1 : Real.sqrt (B / A) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hBpos hApos)).ne'
        have hsq2 : (2 * Real.sqrt (A * B)) ^ 2 =
            (Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B) ^ 2 := by
          calc (2 * Real.sqrt (A * B)) ^ 2
              = 4 * (A * B) := by
                rw [mul_pow, Real.sq_sqrt (mul_nonneg hA_nonneg hB_nonneg)]
                ring
            _ = (B / A) * A ^ 2 + 2 * (A * B) + (B / A)⁻¹ * B ^ 2 := by field_simp; ring
            _ = Real.sqrt (B / A) ^ 2 * A ^ 2 +
                  2 * (Real.sqrt (B / A) * (Real.sqrt (B / A))⁻¹) * (A * B) +
                  (Real.sqrt (B / A))⁻¹ ^ 2 * B ^ 2 := by
                rw [hsq1, inv_pow, hsq1, mul_inv_cancel₀ hne1, mul_one]
            _ = (Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B) ^ 2 := by ring
        have hpos_lhs : 0 ≤ Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B := by positivity
        have hpos_rhs : 0 ≤ 2 * Real.sqrt (A * B) := by positivity
        nlinarith [sq_eq_sq₀ hpos_rhs hpos_lhs |>.mp hsq2]
      have hI_le : |I| ≤ Real.sqrt (A * B) := by linarith
      calc I ^ 2 = |I| ^ 2 := (sq_abs I).symm
        _ ≤ Real.sqrt (A * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg I) hI_le 2
        _ = A * B := Real.sq_sqrt (mul_nonneg hA_nonneg hB_nonneg)

end CauchySchwarzHelper

/-! ### Section 2A: Canonical dual operator family and resolution of the identity -/

section CanonicalDual

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]

/-- The **canonical dual operator family** `T_w := χ_w ∘L π_{F(w)} ∘L S_χ⁻¹ : U →L[𝕜] U_w w`
associated with a continuous $g$-fusion frame `(F, χ, v)` and measurable fiber sequence `e`. -/
@[expose] noncomputable def canonicalDualGFusionOp {e : ℕ → ∀ w : Θ, U_w w}
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (w : Θ) : U →L[𝕜] U_w w :=
  (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L
    Ring.inverse (gFusionFrameCLM he μ F χ v)

theorem canonicalDualGFusionOp_def {e : ℕ → ∀ w : Θ, U_w w}
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (w : Θ) :
    canonicalDualGFusionOp he μ F χ v w =
      (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L
        Ring.inverse (gFusionFrameCLM he μ F χ v) := rfl

@[simp, grind =]
theorem canonicalDualGFusionOp_apply {e : ℕ → ∀ w : Θ, U_w w}
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (w : Θ) (f : U) :
    canonicalDualGFusionOp he μ F χ v w f =
      χ w ((F w : Submodule 𝕜 U).starProjection
        (Ring.inverse (gFusionFrameCLM he μ F χ v) f)) := rfl

variable {e : ℕ → ∀ w : Θ, U_w w} {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- For a continuous $g$-fusion frame `(F, χ, v)`, the canonical dual family
`T_w = χ_w ∘L π_{F(w)} ∘L S_χ⁻¹` yields a continuous resolution of the identity
`w ↦ v(w)^2 • (π_{F(w)} ∘L χ_w^* ∘L T_w)`. -/
theorem isContinuousResolutionOfIdentity_canonicalDualGFusionOp
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D) :
    IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) •
        ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L
          canonicalDualGFusionOp he μ F χ v w)) := by
  intro f
  have hweak := hasWeakIntegral_gFusionFrameCLM he
    hframe.isContinuousGFusionBesselWithBound.isContinuousGFusionBessel
    (Ring.inverse (gFusionFrameCLM he μ F χ v) f)
  rw [gFusionFrameCLM_ringInverse_apply he hframe.isContinuousGFusionFrame f] at hweak
  exact hweak

/-- Integrability of `w ↦ v(w)^2 * ‖T_w f‖^2` for the canonical dual family of a continuous
$g$-fusion frame. -/
theorem integrable_norm_canonicalDualGFusionOp_sq
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2) μ := by
  simpa only [canonicalDualGFusionOp_apply] using
    hframe.integrable (Ring.inverse (gFusionFrameCLM he μ F χ v) f)

/-- Lower norm-squared bound `(C / D^2) * ‖f‖^2 ≤ ∫ w, v(w)^2 * ‖T_w f‖^2 ∂μ` for the canonical
dual family of a continuous $g$-fusion frame with bounds `(C, D)`. -/
theorem lower_bound_integral_canonicalDualGFusionOp
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D) (f : U) :
    (C / D ^ 2) * ‖f‖ ^ 2 ≤
      ∫ w, (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2 ∂μ := by
  set S := gFusionFrameCLM he μ F χ v
  set Sinv := Ring.inverse S
  have hC : 0 < C := hframe.lower_pos
  have hD : 0 < D := hframe.upper_pos
  have hf_norm : ‖f‖ ≤ D * ‖Sinv f‖ := by
    calc ‖f‖ = ‖S (Sinv f)‖ := by
          rw [gFusionFrameCLM_ringInverse_apply he hframe.isContinuousGFusionFrame f]
      _ ≤ ‖S‖ * ‖Sinv f‖ := S.le_opNorm (Sinv f)
      _ ≤ D * ‖Sinv f‖ :=
          mul_le_mul_of_nonneg_right
            (opNorm_gFusionFrameCLM_le he hframe.isContinuousGFusionBesselWithBound)
            (norm_nonneg _)
  have hdiv_le : ‖f‖ / D ≤ ‖Sinv f‖ := (div_le_iff₀ hD).mpr (by linarith)
  have hsq_le : (‖f‖ / D) ^ 2 ≤ ‖Sinv f‖ ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg f) hD.le) hdiv_le 2
  calc (C / D ^ 2) * ‖f‖ ^ 2
      = C * (‖f‖ / D) ^ 2 := by ring
    _ ≤ C * ‖Sinv f‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC.le
    _ ≤ ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (Sinv f))‖ ^ 2 ∂μ :=
        hframe.lower_le (Sinv f)
    _ = ∫ w, (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2 ∂μ := rfl

/-- Upper norm-squared bound `∫ w, v(w)^2 * ‖T_w f‖^2 ∂μ ≤ (D / C^2) * ‖f‖^2` for the canonical
dual family of a continuous $g$-fusion frame with bounds `(C, D)`. -/
theorem integral_canonicalDualGFusionOp_le
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D) (f : U) :
    (∫ w, (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2 ∂μ) ≤
      (D / C ^ 2) * ‖f‖ ^ 2 := by
  set Sinv := Ring.inverse (gFusionFrameCLM he μ F χ v)
  have hC : 0 < C := hframe.lower_pos
  have hD : 0 < D := hframe.upper_pos
  have hSinv_norm : ‖Sinv f‖ ≤ C⁻¹ * ‖f‖ := by
    calc ‖Sinv f‖ ≤ ‖Sinv‖ * ‖f‖ := Sinv.le_opNorm f
      _ ≤ C⁻¹ * ‖f‖ :=
          mul_le_mul_of_nonneg_right (opNorm_ringInverse_gFusionFrameCLM_le he hframe)
            (norm_nonneg f)
  have hSinv_sq : ‖Sinv f‖ ^ 2 ≤ (C⁻¹ * ‖f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hSinv_norm 2
  calc (∫ w, (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2 ∂μ)
      = ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (Sinv f))‖ ^ 2 ∂μ := rfl
    _ ≤ D * ‖Sinv f‖ ^ 2 := hframe.le_upper (Sinv f)
    _ ≤ D * (C⁻¹ * ‖f‖) ^ 2 := mul_le_mul_of_nonneg_left hSinv_sq hD.le
    _ = (D / C ^ 2) * ‖f‖ ^ 2 := by ring

/-- Combined statement of the canonical dual resolution of the identity and its frame bounds
`(C / D^2, D / C^2)`. -/
theorem canonicalDualGFusionOp_resolution_and_bounds
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D) :
    IsContinuousResolutionOfIdentity μ
        (fun w ↦ ((v w) ^ 2 : 𝕜) •
          ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L
            canonicalDualGFusionOp he μ F χ v w)) ∧
      ∀ f : U,
        Integrable (fun w ↦ (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2) μ ∧
        (C / D ^ 2) * ‖f‖ ^ 2 ≤
          (∫ w, (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2 ∂μ) ∧
        (∫ w, (v w) ^ 2 * ‖canonicalDualGFusionOp he μ F χ v w f‖ ^ 2 ∂μ) ≤
          (D / C ^ 2) * ‖f‖ ^ 2 :=
  ⟨isContinuousResolutionOfIdentity_canonicalDualGFusionOp he hframe, fun f ↦
    ⟨integrable_norm_canonicalDualGFusionOp_sq he hframe f,
      lower_bound_integral_canonicalDualGFusionOp he hframe f,
      integral_canonicalDualGFusionOp_le he hframe f⟩⟩

end CanonicalDual

/-! ### Section 2B: Lower bound for continuous resolutions of the identity -/

section ResolutionLowerBound

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

private lemma one_div_mul_norm_sq_le_of_hasWeakIntegral
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : ∀ w : Θ, U →L[𝕜] U_w w) {f g : U}
    (hg : HasWeakIntegral 𝕜 μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) •
        (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f))) g)
    (hint : Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ) :
    (1 / D) * ‖g‖ ^ 2 ≤ ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ := by
  have hD : 0 < D := hframe.upper_pos
  have hint_pos : 0 ≤ ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hg0 : g = 0
  · simp [hg0, hint_pos]
  · have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
    let u : ∀ w : Θ, U_w w := fun w ↦ (v w : 𝕜) • χ w ((F w : Submodule 𝕜 U).starProjection g)
    let z : ∀ w : Θ, U_w w := fun w ↦ (v w : 𝕜) • T w f
    have hinner_pt : ∀ w : Θ,
        ⟪g, ((v w) ^ 2 : 𝕜) •
          (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f))⟫_𝕜 =
        ⟪u w, z w⟫_𝕜 := by
      intro w
      rw [inner_smul_right, ← Submodule.inner_starProjection_left_eq_right,
        (χ w).adjoint_inner_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal, sq, mul_assoc]
    have hinner_g :
        ⟪g, g⟫_𝕜 = ∫ w, ⟪u w, z w⟫_𝕜 ∂μ := by
      rw [hg.inner_right_eq_integral g]
      exact integral_congr_ae (Eventually.of_forall hinner_pt)
    have hint_uz_c : Integrable (fun w ↦ ⟪u w, z w⟫_𝕜) μ :=
      (hg.integrable_inner_right g).congr (Eventually.of_forall hinner_pt)
    have hint_uz : Integrable (fun w ↦ RCLike.re ⟪u w, z w⟫_𝕜) μ :=
      RCLike.reCLM.integrable_comp hint_uz_c
    have hnorm_g_sq : ‖g‖ ^ 2 = ∫ w, RCLike.re ⟪u w, z w⟫_𝕜 ∂μ := by
      have hre : RCLike.re ⟪g, g⟫_𝕜 = ‖g‖ ^ 2 := by rw [inner_self_eq_norm_sq]
      rw [← hre, hinner_g]
      exact (RCLike.reCLM.integral_comp_comm hint_uz_c).symm
    have hu_sq : (fun w ↦ ‖u w‖ ^ 2) =
        fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection g)‖ ^ 2 := by
      ext w; simp [u, norm_smul, mul_pow, sq_abs]
    have hz_sq : (fun w ↦ ‖z w‖ ^ 2) = fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2 := by
      ext w; simp [z, norm_smul, mul_pow, sq_abs]
    have hcs := integral_re_inner_sq_le hint_uz (hu_sq ▸ hframe.integrable g) (hz_sq ▸ hint)
    rw [← hnorm_g_sq, hu_sq, hz_sq] at hcs
    have hbound : (‖g‖ ^ 2) ^ 2 ≤ (D * ‖g‖ ^ 2) * ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ :=
      hcs.trans (mul_le_mul_of_nonneg_right (hframe.le_upper g) hint_pos)
    have hcancel : ‖g‖ ^ 2 ≤ D * ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ :=
      le_of_mul_le_mul_right
        (by calc ‖g‖ ^ 2 * ‖g‖ ^ 2 = (‖g‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (D * ‖g‖ ^ 2) * ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ := hbound
          _ = (D * ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ) * ‖g‖ ^ 2 := by ring) hg_pos
    rw [one_div, inv_mul_le_iff₀ hD]
    exact hcancel

/-- Weak-integral form of the lower norm-squared bound for a continuous resolution of the
identity generated by a continuous $g$-fusion frame with upper bound `D`. -/
theorem one_div_mul_norm_weakIntegral_sq_le
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : ∀ w : Θ, U →L[𝕜] U_w w)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    {f : U} (hint : Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ) :
    (1 / D) * ‖weakIntegral 𝕜 μ
        (fun w ↦ ((v w) ^ 2 : 𝕜) •
          (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f)))‖ ^ 2 ≤
      ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ := by
  have hg : HasWeakIntegral 𝕜 μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) •
        (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f)))
      (weakIntegral 𝕜 μ
        (fun w ↦ ((v w) ^ 2 : 𝕜) •
          (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f)))) :=
    hasWeakIntegral_weakIntegral ⟨f, hres f⟩
  exact one_div_mul_norm_sq_le_of_hasWeakIntegral hframe T hg hint

/-- Simplified lower norm-squared bound `(1 / D) * ‖f‖^2 ≤ ∫ w, v(w)^2 * ‖T_w f‖^2 ∂μ` for a
continuous resolution of the identity generated by a continuous $g$-fusion frame with upper bound
`D`. -/
theorem one_div_mul_norm_sq_le_of_isContinuousResolutionOfIdentity
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : ∀ w : Θ, U →L[𝕜] U_w w)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    {f : U} (hint : Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ) :
    (1 / D) * ‖f‖ ^ 2 ≤ ∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ :=
  one_div_mul_norm_sq_le_of_hasWeakIntegral hframe T (hres f) hint

/-- Extended-real (`ENNReal`) Lebesgue-integral form of Theorem 6 (`RMOH.tex:272-291`) for
`weakIntegral`, requiring only `AEMeasurable` (no `Integrable` hypothesis). -/
theorem one_div_mul_norm_weakIntegral_sq_le_lintegral
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : ∀ w : Θ, U →L[𝕜] U_w w)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    {f : U} (hmeasT : AEMeasurable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ) :
    ENNReal.ofReal ((1 / D) * ‖weakIntegral 𝕜 μ
        (fun w ↦ ((v w) ^ 2 : 𝕜) •
          (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f)))‖ ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal ((v w) ^ 2 * ‖T w f‖ ^ 2) ∂μ := by
  by_cases hint : Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (one_div_mul_norm_weakIntegral_sq_le hframe T hres hint)
  · have htop : ∫⁻ w, ENNReal.ofReal ((v w) ^ 2 * ‖T w f‖ ^ 2) ∂μ = ⊤ := by
      by_contra hlt
      have hfin : HasFiniteIntegral (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ := by
        have hnn : ∀ w, ‖(v w) ^ 2 * ‖T w f‖ ^ 2‖ₑ =
            ENNReal.ofReal ((v w) ^ 2 * ‖T w f‖ ^ 2) := fun w ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        simpa only [HasFiniteIntegral, hnn] using lt_top_iff_ne_top.mpr hlt
      exact hint ⟨hmeasT.aestronglyMeasurable, hfin⟩
    rw [htop]
    exact le_top

/-- Extended-real (`ENNReal`) Lebesgue-integral form of Theorem 6 (`RMOH.tex:272-291`):
`ENNReal.ofReal ((1 / D) * ‖f‖ ^ 2) ≤ ∫⁻ w, ENNReal.ofReal ((v w) ^ 2 * ‖T w f‖ ^ 2) ∂μ`,
holding without an `Integrable` hypothesis. -/
theorem one_div_mul_norm_sq_le_lintegral_of_isContinuousResolutionOfIdentity
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : ∀ w : Θ, U →L[𝕜] U_w w)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    {f : U} (hmeasT : AEMeasurable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ) :
    ENNReal.ofReal ((1 / D) * ‖f‖ ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal ((v w) ^ 2 * ‖T w f‖ ^ 2) ∂μ := by
  have heq : weakIntegral 𝕜 μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) •
        (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (T w f))) = f := by
    simpa only [smul_apply, comp_apply] using hres.weakIntegral_eq f
  simpa only [heq] using one_div_mul_norm_weakIntegral_sq_le_lintegral hframe T hres hmeasT

end ResolutionLowerBound

/-! ### Section 2C: Two-sided bounds for adjoint-intertwining dual operators -/

section AdjointIntertwining

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {e : ℕ → Θ → U} {μ : Measure Θ}
  {F : Θ → ClosedSubmodule 𝕜 U} {χ : Θ → U →L[𝕜] U} {v : Θ → ℝ}

omit [MeasurableSpace Θ] in
private lemma norm_apply_sq_le_of_adjoint_comp_eq
    {T : Θ → U →L[𝕜] U}
    (hadj : ∀ w : Θ,
      (T w).adjoint ∘L (χ w) ∘L (F w : Submodule 𝕜 U).starProjection = T w)
    {E : ℝ} (hE : ∀ w : Θ, ‖T w‖ ^ 2 ≤ E) (w : Θ) (f : U) :
    ‖T w f‖ ^ 2 ≤ E * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 := by
  have hTw : T w f = (T w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f)) :=
    (DFunLike.congr_fun (hadj w) f).symm
  have hnorm : ‖T w f‖ ≤ ‖T w‖ * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ := by
    calc ‖T w f‖
        = ‖(T w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))‖ := by rw [hTw]
      _ ≤ ‖(T w).adjoint‖ * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ :=
          (T w).adjoint.le_opNorm _
      _ = ‖T w‖ * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ := by
          rw [LinearIsometryEquiv.norm_map]
  calc ‖T w f‖ ^ 2
      ≤ (‖T w‖ * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ‖T w‖ ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 := mul_pow _ _ 2
    _ ≤ E * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hE w) (sq_nonneg _)

/-- Integrability of `w ↦ v(w)^2 * ‖T_w f‖^2` when `T_w^* ∘L χ_w ∘L π_{F(w)} = T_w` and
`sup_w ‖T_w‖^2 ≤ E`. -/
theorem integrable_norm_sq_of_adjoint_comp_eq
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : Θ → U →L[𝕜] U)
    (hadj : ∀ w : Θ,
      (T w).adjoint ∘L (χ w) ∘L (F w : Submodule 𝕜 U).starProjection = T w)
    (hv_meas : AEStronglyMeasurable v μ)
    (hmeasT : ∀ f : U, AEStronglyMeasurable (fun w ↦ ‖T w f‖) μ)
    {E : ℝ} (hE : ∀ w : Θ, ‖T w‖ ^ 2 ≤ E) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ :=
    (hv_meas.pow 2).mul ((hmeasT f).pow 2)
  refine ((hframe.integrable f).const_mul E).mono' hmeas (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc (v w) ^ 2 * ‖T w f‖ ^ 2
      ≤ (v w) ^ 2 * (E * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_apply_sq_le_of_adjoint_comp_eq hadj hE w f) (sq_nonneg _)
    _ = E * ((v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) := by ring

/-- Upper bound `∫ w, v(w)^2 * ‖T_w f‖^2 ∂μ ≤ D * E * ‖f‖^2` when
`T_w^* ∘L χ_w ∘L π_{F(w)} = T_w` and `‖T_w‖^2 ≤ E`. -/
theorem integral_norm_sq_le_of_adjoint_comp_eq
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : Θ → U →L[𝕜] U)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    (hadj : ∀ w : Θ,
      (T w).adjoint ∘L (χ w) ∘L (F w : Submodule 𝕜 U).starProjection = T w)
    (hv_meas : AEStronglyMeasurable v μ)
    (hmeasT : ∀ f : U, AEStronglyMeasurable (fun w ↦ ‖T w f‖) μ)
    {E : ℝ} (hE : ∀ w : Θ, ‖T w‖ ^ 2 ≤ E) (f : U) :
    (∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ) ≤ D * E * ‖f‖ ^ 2 := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨w₀⟩ := hΘ
    have hE_nonneg : 0 ≤ E := (sq_nonneg ‖T w₀‖).trans (hE w₀)
    have hint := integrable_norm_sq_of_adjoint_comp_eq hframe T hadj hv_meas hmeasT hE f
    calc (∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ)
        ≤ ∫ w, E * ((v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) ∂μ := by
          refine integral_mono hint ((hframe.integrable f).const_mul E) fun w ↦ ?_
          calc (v w) ^ 2 * ‖T w f‖ ^ 2
              ≤ (v w) ^ 2 * (E * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (norm_apply_sq_le_of_adjoint_comp_eq hadj hE w f) (sq_nonneg _)
            _ = E * ((v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) := by ring
      _ = E * ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ :=
          integral_const_mul E _
      _ ≤ E * (D * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left (hframe.le_upper f) hE_nonneg
      _ = D * E * ‖f‖ ^ 2 := by ring
  · rw [not_nonempty_iff] at hΘ
    have hf0 : f = 0 := by
      have hff := hres.inner_eq_integral f f
      rw [integral_of_isEmpty] at hff
      exact inner_self_eq_zero.mp hff
    simp [hf0]

/-- **Theorem 7 (`RMOH.tex:292-308`)**: two-sided frame-type bounds `(1 / D, D * E)` for a
resolution of the identity generated by an adjoint-intertwining family
`T_w^* ∘L χ_w ∘L π_{F(w)} = T_w` with `‖T_w‖^2 ≤ E`. The fiber spaces are specialized to `U_w = U`
so that `T_w^* ∘L χ_w ∘L π_{F(w)} = T_w` is well-typed, with explicit measurability hypotheses
`hv_meas` and `hmeasT`. -/
theorem resolution_bounds_of_adjoint_comp_eq
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : Θ → U →L[𝕜] U)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    (hadj : ∀ w : Θ,
      (T w).adjoint ∘L (χ w) ∘L (F w : Submodule 𝕜 U).starProjection = T w)
    (hv_meas : AEStronglyMeasurable v μ)
    (hmeasT : ∀ f : U, AEStronglyMeasurable (fun w ↦ ‖T w f‖) μ)
    {E : ℝ} (hE : ∀ w : Θ, ‖T w‖ ^ 2 ≤ E) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ ∧
      (1 / D) * ‖f‖ ^ 2 ≤ (∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ) ∧
      (∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ) ≤ D * E * ‖f‖ ^ 2 := by
  have hint := integrable_norm_sq_of_adjoint_comp_eq hframe T hadj hv_meas hmeasT hE f
  exact ⟨hint,
    one_div_mul_norm_sq_le_of_isContinuousResolutionOfIdentity hframe T hres hint,
    integral_norm_sq_le_of_adjoint_comp_eq hframe T hres hadj hv_meas hmeasT hE f⟩

/-- **Theorem 7 (`RMOH.tex:292-308`, `sSup` form)**: specialization of
`resolution_bounds_of_adjoint_comp_eq` to `E = sSup (Set.range fun w ↦ ‖T w‖ ^ 2)` under
`BddAbove` (corresponding to `E < ∞`). -/
theorem resolution_bounds_of_adjoint_comp_eq_sSup
    {C D : ℝ} (hframe : IsContinuousGFusionFrameWithBounds e μ F χ v C D)
    (T : Θ → U →L[𝕜] U)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L T w)))
    (hadj : ∀ w : Θ,
      (T w).adjoint ∘L (χ w) ∘L (F w : Submodule 𝕜 U).starProjection = T w)
    (hv_meas : AEStronglyMeasurable v μ)
    (hmeasT : ∀ f : U, AEStronglyMeasurable (fun w ↦ ‖T w f‖) μ)
    (hbdd : BddAbove (Set.range fun w : Θ ↦ ‖T w‖ ^ 2)) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖T w f‖ ^ 2) μ ∧
      (1 / D) * ‖f‖ ^ 2 ≤ (∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ) ∧
      (∫ w, (v w) ^ 2 * ‖T w f‖ ^ 2 ∂μ) ≤
        D * (sSup (Set.range fun w : Θ ↦ ‖T w‖ ^ 2)) * ‖f‖ ^ 2 :=
  resolution_bounds_of_adjoint_comp_eq hframe T hres hadj hv_meas hmeasT
    (fun w ↦ le_csSup hbdd (Set.mem_range_self w)) f

end AdjointIntertwining

/-! ### Section 2D: Sufficient condition for continuous $g$-fusion frames -/

section SufficientCondition

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- **Sharp Repair of Theorem 8**: if `(F, χ, v)` is measurable, `(F, χ, 1)` satisfies the uniform
upper Bessel bound `∫ w, ‖χ_w π_{F(w)} f‖^2 ∂μ ≤ (1 / A) * ‖f‖^2` (`A > 0`),
`w ↦ v(w) • (π_{F(w)} ∘L χ_w^* ∘L χ_w ∘L π_{F(w)})` is a continuous resolution of the identity,
and `v^2 ≤ B` `μ`-a.e. (`B > 0`), then `(F, χ, v)` is a continuous $g$-fusion frame with bounds
`(A, max A (B / A))`. -/
theorem isContinuousGFusionFrameWithBounds_of_isContinuousResolutionOfIdentity
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hmeas : IsMeasurableGFusionFamily e μ F χ v)
    {A : ℝ} (hA : 0 < A)
    (hupper : ∀ f : U,
      Integrable (fun w ↦ ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
      (∫ w, ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤ (1 / A) * ‖f‖ ^ 2)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ (v w : 𝕜) •
        ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L
          (χ w) ∘L (F w : Submodule 𝕜 U).starProjection)))
    {B : ℝ} (hB : 0 < B) (hv : ∀ᵐ w ∂μ, (v w) ^ 2 ≤ B) :
    IsContinuousGFusionFrameWithBounds e μ F χ v A (max A (B / A)) := by
  rw [isContinuousGFusionFrameWithBounds_iff_integral]
  refine ⟨hmeas, hA, le_max_left A (B / A), fun f ↦ ?_⟩
  let g : ∀ w : Θ, U_w w := fun w ↦ χ w ((F w : Submodule 𝕜 U).starProjection f)
  have hmeas_v : AEStronglyMeasurable (fun w ↦ (v w) ^ 2 * ‖g w‖ ^ 2) μ := by
    have h1 := he.aestronglyMeasurable_norm_sq (hmeas.2 f)
    simpa only [norm_weightedProjFamily_apply_sq] using h1
  have hint_v : Integrable (fun w ↦ (v w) ^ 2 * ‖g w‖ ^ 2) μ := by
    refine ((hupper f).1.const_mul B).mono' hmeas_v (hv.mono fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  refine ⟨hint_v, ?_, ?_⟩
  · have hint_v_nonneg : 0 ≤ ∫ w, (v w) ^ 2 * ‖g w‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
      let u : ∀ w : Θ, U_w w := fun w ↦ (v w : 𝕜) • g w
      have hinner_pt : ∀ w : Θ,
          ⟪(v w : 𝕜) • (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (g w)), f⟫_𝕜 =
          ⟪u w, g w⟫_𝕜 := by
        intro w
        rw [inner_smul_left, RCLike.conj_ofReal,
          Submodule.inner_starProjection_left_eq_right, (χ w).adjoint_inner_left,
          inner_smul_left, RCLike.conj_ofReal]
      have hinner_f : ⟪f, f⟫_𝕜 = ∫ w, ⟪u w, g w⟫_𝕜 ∂μ := by
        rw [hres.inner_eq_integral f f]
        exact integral_congr_ae (Eventually.of_forall hinner_pt)
      have hint_ug_c : Integrable (fun w ↦ ⟪u w, g w⟫_𝕜) μ :=
        (hres.integrable_inner f f).congr (Eventually.of_forall hinner_pt)
      have hint_ug : Integrable (fun w ↦ RCLike.re ⟪u w, g w⟫_𝕜) μ :=
        RCLike.reCLM.integrable_comp hint_ug_c
      have hnorm_f_sq : ‖f‖ ^ 2 = ∫ w, RCLike.re ⟪u w, g w⟫_𝕜 ∂μ := by
        have hre : RCLike.re ⟪f, f⟫_𝕜 = ‖f‖ ^ 2 := by rw [inner_self_eq_norm_sq]
        rw [← hre, hinner_f]
        exact (RCLike.reCLM.integral_comp_comm hint_ug_c).symm
      have hu_sq : (fun w ↦ ‖u w‖ ^ 2) = fun w ↦ (v w) ^ 2 * ‖g w‖ ^ 2 := by
        ext w; simp [u, norm_smul, mul_pow, sq_abs]
      have hcs := integral_re_inner_sq_le hint_ug (hu_sq ▸ hint_v) (hupper f).1
      rw [← hnorm_f_sq, hu_sq] at hcs
      have hbound : (‖f‖ ^ 2) ^ 2 ≤
          (∫ w, (v w) ^ 2 * ‖g w‖ ^ 2 ∂μ) * ((1 / A) * ‖f‖ ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hupper f).2 hint_v_nonneg)
      have hmul : A * (‖f‖ ^ 2) ^ 2 ≤ (∫ w, (v w) ^ 2 * ‖g w‖ ^ 2 ∂μ) * ‖f‖ ^ 2 := by
        calc A * (‖f‖ ^ 2) ^ 2
            ≤ A * ((∫ w, (v w) ^ 2 * ‖g w‖ ^ 2 ∂μ) * ((1 / A) * ‖f‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hbound hA.le
          _ = (∫ w, (v w) ^ 2 * ‖g w‖ ^ 2 ∂μ) * ‖f‖ ^ 2 := by field_simp
      exact le_of_mul_le_mul_right (by linarith [sq (‖f‖ ^ 2)]) hf_pos
  · calc (∫ w, (v w) ^ 2 * ‖g w‖ ^ 2 ∂μ)
        ≤ ∫ w, B * ‖g w‖ ^ 2 ∂μ := by
          refine integral_mono_ae hint_v ((hupper f).1.const_mul B) (hv.mono fun w hw ↦ ?_)
          exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = B * ∫ w, ‖g w‖ ^ 2 ∂μ := integral_const_mul B _
      _ ≤ B * ((1 / A) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left (hupper f).2 hB.le
      _ = (B / A) * ‖f‖ ^ 2 := by ring
      _ ≤ max A (B / A) * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right A (B / A)) (sq_nonneg _)

/-- Existence-of-bounds form of the sharp repair of Theorem 8. -/
theorem isContinuousGFusionFrame_of_isContinuousResolutionOfIdentity
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hmeas : IsMeasurableGFusionFamily e μ F χ v)
    {A : ℝ} (hA : 0 < A)
    (hupper : ∀ f : U,
      Integrable (fun w ↦ ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
      (∫ w, ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤ (1 / A) * ‖f‖ ^ 2)
    (hres : IsContinuousResolutionOfIdentity μ
      (fun w ↦ (v w : 𝕜) •
        ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint ∘L
          (χ w) ∘L (F w : Submodule 𝕜 U).starProjection)))
    {B : ℝ} (hB : 0 < B) (hv : ∀ᵐ w ∂μ, (v w) ^ 2 ≤ B) :
    IsContinuousGFusionFrame e μ F χ v :=
  ⟨A, max A (B / A),
    isContinuousGFusionFrameWithBounds_of_isContinuousResolutionOfIdentity
      he hmeas hA hupper hres hB hv⟩

end SufficientCondition

/-! ### Counterexample to Theorem 8 without essential boundedness of `v` -/

section Counterexample

/-- The `n`-th coordinate subspace `ℂ ∙ e_n` of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[expose] noncomputable def counterexampleSubspace (n : ℕ) :
    ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  toSubmodule := Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)}
  isClosed' := Submodule.isClosed_of_finiteDimensional _

theorem counterexampleSubspace_def (n : ℕ) :
    counterexampleSubspace n =
      ⟨Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)},
        Submodule.isClosed_of_finiteDimensional _⟩ := rfl

@[simp, grind =]
theorem toSubmodule_counterexampleSubspace (n : ℕ) :
    (counterexampleSubspace n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) =
      Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)} := rfl

/-- The weight function `v(n) := n + 1` in the counterexample to Theorem 8. -/
@[expose] def counterexampleWeight (n : ℕ) : ℝ := (n : ℝ) + 1

theorem counterexampleWeight_def (n : ℕ) :
    counterexampleWeight n = (n : ℝ) + 1 := rfl

@[simp, grind =]
theorem counterexampleWeight_apply (n : ℕ) :
    counterexampleWeight n = (n : ℝ) + 1 := rfl

/-- The operator family `χ_n f := (n + 1)^(-1/2) • ⟪e_n, f⟫_ℂ` into `ℂ`. -/
@[expose] noncomputable def counterexampleOp (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
    innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))

theorem counterexampleOp_def (n : ℕ) :
    counterexampleOp n =
      (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := rfl

@[simp, grind =]
theorem counterexampleOp_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    counterexampleOp n f =
      (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), f⟫_ℂ := rfl

/-- Constant measurable fiber sequence `e_m(n) := 1` on `ℂ`. -/
@[expose] def counterexampleFiberSeq : ℕ → ℕ → ℂ := fun _ _ ↦ (1 : ℂ)

theorem counterexampleFiberSeq_def :
    counterexampleFiberSeq = fun (_ _ : ℕ) ↦ (1 : ℂ) := rfl

@[simp, grind =]
theorem counterexampleFiberSeq_apply (m n : ℕ) :
    counterexampleFiberSeq m n = (1 : ℂ) := rfl

private lemma inner_lp_single_one_left (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), f⟫_ℂ = f n := by
  simp [lp.inner_single_left]

private lemma starProjection_counterexampleSubspace (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (counterexampleSubspace n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection f =
      f n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [toSubmodule_counterexampleSubspace]
    exact Submodule.mem_span_singleton.mpr ⟨f n, rfl⟩
  · intro w hw
    rw [toSubmodule_counterexampleSubspace] at hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_right, ← inner_conj_symm, inner_lp_single_one_left]
    have hcoord : (f - f n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) n = 0 := by
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        lp.single_apply_self, smul_eq_mul, mul_one, sub_self]
    rw [hcoord, map_zero, mul_zero]

private lemma adjoint_counterexampleOp (n : ℕ) (z : ℂ) :
    (counterexampleOp n).adjoint z =
      ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * z) •
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [(counterexampleOp n).adjoint_inner_left, counterexampleOp_apply, inner_smul_left,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma summable_norm_lp_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine h.congr fun n ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two]

private lemma tsum_norm_lp_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' n : ℕ, ‖f n‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at h
  simp_rw [Real.rpow_two] at h
  exact h.symm

private lemma integral_count_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℕ → E} (hg : Integrable g Measure.count) :
    ∫ n, g n ∂Measure.count = ∑' n, g n := by
  rw [integral_countable hg]
  simp

/-- **Counterexample to Theorem 8 without essential boundedness of `v`**: on `U = ℓ²(ℕ)` over
`(ℕ, Measure.count)` with `F(n) = ℂ e_n`, `v(n) = n + 1`, and
`χ_n f = (n + 1)^(-1/2) ⟪e_n, f⟫`, both conditions (1) (with `A = 1`) and (2) of Theorem 8 hold,
yet `(F, χ, v)` is not even a continuous $g$-fusion Bessel family (hence not a continuous
$g$-fusion frame). -/
theorem exists_isContinuousResolutionOfIdentity_not_isContinuousGFusionFrame :
    let U := lp (fun _ : ℕ ↦ ℂ) 2
    let μ : Measure ℕ := Measure.count
    let e := counterexampleFiberSeq
    let F := counterexampleSubspace
    let χ := counterexampleOp
    let v := counterexampleWeight
    InnerProductSpace.IsMeasurableFiberSeq ℂ e ∧
      IsMeasurableGFusionFamily e μ F χ v ∧
      (∀ f : U,
        Integrable (fun n ↦ ‖χ n ((F n : Submodule ℂ U).starProjection f)‖ ^ 2) μ ∧
        (∫ n, ‖χ n ((F n : Submodule ℂ U).starProjection f)‖ ^ 2 ∂μ) ≤ (1 / 1) * ‖f‖ ^ 2) ∧
      IsContinuousResolutionOfIdentity μ
        (fun n ↦ (v n : ℂ) •
          ((F n : Submodule ℂ U).starProjection ∘L (χ n).adjoint ∘L
            (χ n) ∘L (F n : Submodule ℂ U).starProjection)) ∧
      ¬ IsContinuousGFusionBessel e μ F χ v ∧
      ¬ IsContinuousGFusionFrame e μ F χ v := by
  intro U μ e F χ v
  have he : InnerProductSpace.IsMeasurableFiberSeq ℂ e :=
    InnerProductSpace.isMeasurableFiberSeq_const_field
  have hmeas : IsMeasurableGFusionFamily e μ F χ v := by
    refine ⟨fun f ↦ ?_, fun _ _ ↦ ?_⟩
    · refine StronglyMeasurable.aestronglyMeasurable ?_
      exact StronglyMeasurable.of_discrete
    · exact StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hchi_proj : ∀ (n : ℕ) (f : U),
      χ n ((F n : Submodule ℂ U).starProjection f) =
        (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * f n := by
    intro n f
    dsimp only [χ, F]
    rw [starProjection_counterexampleSubspace, counterexampleOp_apply,
      inner_smul_right, inner_lp_single_one_left, lp.single_apply_self, mul_one]
  have hchi_norm_sq : ∀ (n : ℕ) (f : U),
      ‖χ n ((F n : Submodule ℂ U).starProjection f)‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ‖f n‖ ^ 2 := by
    intro n f
    rw [hchi_proj, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
  have hcond1 : ∀ f : U,
      Integrable (fun n ↦ ‖χ n ((F n : Submodule ℂ U).starProjection f)‖ ^ 2) μ ∧
      (∫ n, ‖χ n ((F n : Submodule ℂ U).starProjection f)‖ ^ 2 ∂μ) ≤ (1 / 1) * ‖f‖ ^ 2 := by
    intro f
    simp_rw [hchi_norm_sq]
    have hle : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ * ‖f n‖ ^ 2 ≤ ‖f n‖ ^ 2 := by
      intro n
      have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith [sq_nonneg ‖f n‖]
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖f n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (summable_norm_lp_sq f)
    have hint : Integrable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖f n‖ ^ 2) μ := by
      refine integrable_count_iff.mpr ?_
      refine hsum.congr fun n ↦ ?_
      exact (Real.norm_of_nonneg (by positivity)).symm
    refine ⟨hint, ?_⟩
    rw [integral_count_eq_tsum hint, one_div_one, one_mul, ← tsum_norm_lp_sq f]
    exact hsum.tsum_le_tsum hle (summable_norm_lp_sq f)
  have hres_pt : ∀ (n : ℕ) (f : U),
      ((v n : ℂ) •
        ((F n : Submodule ℂ U).starProjection ∘L (χ n).adjoint ∘L
          (χ n) ∘L (F n : Submodule ℂ U).starProjection)) f =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n) := by
    intro n f
    change (v n : ℂ) • (F n : Submodule ℂ U).starProjection
      ((χ n).adjoint (χ n ((F n : Submodule ℂ U).starProjection f))) = _
    rw [hchi_proj]
    dsimp only [F, χ]
    rw [adjoint_counterexampleOp, starProjection_counterexampleSubspace,
      lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one, smul_smul]
    have hscalar : (v n : ℂ) *
        ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * f n)) = f n := by
      have hreal : (v n : ℂ) *
          ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : counterexampleWeight n *
            ((Real.sqrt ((n : ℝ) + 1))⁻¹ * (Real.sqrt ((n : ℝ) + 1))⁻¹) = 1 := by
          rw [counterexampleWeight_apply, ← sq, inv_pow, Real.sq_sqrt hpos.le,
            mul_inv_cancel₀ hpos.ne']
        dsimp only [v]
        rw [h1, Complex.ofReal_one]
      calc (v n : ℂ) *
            ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * f n))
          = ((v n : ℂ) *
              ((((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ))) * f n := by ring
        _ = f n := by rw [hreal, one_mul]
    rw [hscalar]
    ext k
    by_cases hkn : k = n
    · subst hkn; simp [lp.single_apply]
    · simp [lp.single_apply, hkn]
  have hcond2 : IsContinuousResolutionOfIdentity μ
      (fun n ↦ (v n : ℂ) •
        ((F n : Submodule ℂ U).starProjection ∘L (χ n).adjoint ∘L
          (χ n) ∘L (F n : Submodule ℂ U).starProjection)) := by
    intro f
    rw [hasWeakIntegral_iff]
    intro g
    simp_rw [hres_pt]
    have hsum_vec : HasSum (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n)) f :=
      lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top f
    have hsum_right :
        HasSum (fun n : ℕ ↦ ⟪g, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n)⟫_ℂ) ⟪g, f⟫_ℂ :=
      (innerSL ℂ g).hasSum hsum_vec
    have hsum_inner :
        HasSum (fun n : ℕ ↦ ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n), g⟫_ℂ) ⟪f, g⟫_ℂ :=
      by simpa only [inner_conj_symm] using (RCLike.hasSum_conj' ℂ).mpr hsum_right
    have hint : Integrable (fun n : ℕ ↦ ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n), g⟫_ℂ) μ := by
      refine integrable_count_iff.mpr ?_
      have hterm : ∀ n : ℕ,
          ‖⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n), g⟫_ℂ‖ = ‖f n‖ * ‖g n‖ := by
        intro n
        have hsmul : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n) =
            f n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
          ext k; by_cases hkn : k = n <;> simp [lp.single_apply, hkn]
        rw [hsmul, inner_smul_left, inner_lp_single_one_left, norm_mul, RCLike.norm_conj]
      simp_rw [hterm]
      have hfg : ∀ n : ℕ, ‖f n‖ * ‖g n‖ ≤ (‖f n‖ ^ 2 + ‖g n‖ ^ 2) / 2 := fun n ↦ by
        nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hfg
        (((summable_norm_lp_sq f).add (summable_norm_lp_sq g)).div_const 2)
    exact ⟨hint, by rw [integral_count_eq_tsum hint, hsum_inner.tsum_eq]⟩
  have hnot_bessel : ¬ IsContinuousGFusionBessel e μ F χ v := by
    rintro ⟨B, hB⟩
    let k : ℕ := Nat.floor (max B 0) + 1
    let ek : U := lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)
    have hup := hB.integral_le ek
    have hint_ek := hB.integrable ek
    have hterm : ∀ n : ℕ,
        (v n) ^ 2 * ‖χ n ((F n : Submodule ℂ U).starProjection ek)‖ ^ 2 =
          if n = k then (k : ℝ) + 1 else 0 := by
      intro n
      dsimp only [v]
      rw [hchi_norm_sq, counterexampleWeight_apply]
      by_cases hnk : n = k
      · subst hnk; simp [ek, lp.single_apply, sq]
      · simp [ek, lp.single_apply, hnk]
    rw [integral_count_eq_tsum hint_ek] at hup
    simp_rw [hterm, tsum_ite_eq] at hup
    have hek_norm : ‖ek‖ = 1 :=
      (lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) k (1 : ℂ)).trans norm_one
    rw [hek_norm] at hup
    have hk_gt : B < (k : ℝ) + 1 := by
      have hfl : max B 0 < (k : ℝ) := by
        simpa [k] using Nat.lt_floor_add_one (max B 0)
      linarith [le_max_left B 0]
    linarith
  exact ⟨he, hmeas, hcond1, hcond2, hnot_bessel,
    fun hf ↦ hnot_bessel hf.isContinuousGFusionBessel⟩

end Counterexample

end Papers.arxiv_2306_03108
