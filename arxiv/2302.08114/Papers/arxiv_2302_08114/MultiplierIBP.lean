/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.Poincare

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Piecewise Lipschitz Multipliers and Whole-Line Integration by Parts

Defines the piecewise-smooth spatial cutoff `cutoffPhi`, the bounded multiplier `spatialMult`
(`= φ(x) x`), and proves whole-line integration-by-parts identities for `H¹(ℝ)` and `H²(ℝ)`
functions against `V(x) φ(x) x u_x` and `u'' φ(x) x u_x`.

## Main declarations

* `cutoffPhi`, `cutoffPhiDerivMulX`, `spatialMult`, `spatialMultBCF`, `spatialMultDerivL`.
* `integral_mul_h1ValueL_mul_spatialMultDerivL`, `inner_h1DerivL_spatialMultDerivL_eq`,
  `inner_h2SecondDerivL_spatialMultDerivL_eq`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 248–270):

* Section 2 (`φ(x)`, `φ(x) x`, whole-line IBP): `cutoffPhi`, `spatialMult`,
  `inner_h2SecondDerivL_spatialMultDerivL_eq`, `integral_mul_h1ValueL_mul_spatialMultDerivL`,
  `inner_h1DerivL_spatialMultDerivL_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_08114

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 4. Piecewise Lipschitz multipliers and whole-line IBP identities -/

/-- Piecewise-smooth spatial cutoff multiplier `φ(x) = ε₁` for `|x| ≤ L` and
`φ(x) = L * ε₁ / |x|` for `|x| > L`. -/
def cutoffPhi (L ε₁ x : ℝ) : ℝ :=
  if |x| ≤ L then ε₁ else L * ε₁ / |x|

theorem cutoffPhi_def (L ε₁ x : ℝ) :
    cutoffPhi L ε₁ x = if |x| ≤ L then ε₁ else L * ε₁ / |x| := (rfl)

/-- Radial derivative factor `x * φ'(x)` equal to `0` for `|x| ≤ L` and `-(L * ε₁ / |x|)` for
`|x| > L`. -/
def cutoffPhiDerivMulX (L ε₁ x : ℝ) : ℝ :=
  if |x| ≤ L then 0 else -(L * ε₁ / |x|)

theorem cutoffPhiDerivMulX_def (L ε₁ x : ℝ) :
    cutoffPhiDerivMulX L ε₁ x = if |x| ≤ L then 0 else -(L * ε₁ / |x|) := (rfl)

/-- Bounded spatial multiplier `x ↦ φ(x) * x`. -/
def spatialMult (L ε₁ x : ℝ) : ℝ :=
  cutoffPhi L ε₁ x * x

theorem spatialMult_def (L ε₁ x : ℝ) :
    spatialMult L ε₁ x = cutoffPhi L ε₁ x * x := (rfl)

/-- Clipped-linear representation `spatialMult L ε₁ x = ε₁ * max (-L) (min x L)` for `L > 0`. -/
theorem spatialMult_eq_clip {L ε₁ : ℝ} (hL : 0 < L) (x : ℝ) :
    spatialMult L ε₁ x = ε₁ * max (-L) (min x L) := by
  rw [spatialMult_def, cutoffPhi_def]
  split_ifs with hx
  · obtain ⟨h1, h2⟩ := abs_le.mp hx
    rw [min_eq_left h2, max_eq_right h1]
  · by_cases hx0 : x = 0
    · subst hx0; simp [hL.le] at hx
    · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · have hlt : L < |x| := lt_of_not_ge hx
        rw [abs_of_neg hxneg] at hlt ⊢
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        field_simp [hxneg.ne]
      · have hlt : L < |x| := lt_of_not_ge hx
        rw [abs_of_pos hxpos] at hlt ⊢
        rw [min_eq_right hlt.le, max_eq_right (by linarith)]
        field_simp [hxpos.ne']

/-- Quotient representation `cutoffPhi L ε₁ x = L * ε₁ / max L |x|` for `L > 0`. -/
theorem cutoffPhi_eq_div_max {L : ℝ} (ε₁ : ℝ) (hL : 0 < L) (x : ℝ) :
    cutoffPhi L ε₁ x = L * ε₁ / max L |x| := by
  rw [cutoffPhi_def]
  split_ifs with hx
  · rw [max_eq_left hx]; field_simp [hL.ne']
  · rw [max_eq_right (lt_of_not_ge hx).le]

theorem continuous_cutoffPhi {L : ℝ} (ε₁ : ℝ) (hL : 0 < L) : Continuous (cutoffPhi L ε₁) := by
  rw [show cutoffPhi L ε₁ = fun x : ℝ ↦ L * ε₁ / max L |x| from funext (cutoffPhi_eq_div_max ε₁ hL)]
  exact continuous_const.div (continuous_const.max continuous_abs) fun x ↦
    (hL.trans_le (le_max_left L |x|)).ne'

theorem continuous_spatialMult {L : ℝ} (ε₁ : ℝ) (hL : 0 < L) : Continuous (spatialMult L ε₁) :=
  (continuous_cutoffPhi ε₁ hL).mul continuous_id

theorem cutoffPhi_nonneg {L ε₁ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε₁) (x : ℝ) :
    0 ≤ cutoffPhi L ε₁ x := by
  rw [cutoffPhi_eq_div_max ε₁ hL]
  exact div_nonneg (mul_nonneg hL.le hε) (hL.le.trans (le_max_left L |x|))

theorem cutoffPhi_le {L ε₁ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε₁) (x : ℝ) :
    cutoffPhi L ε₁ x ≤ ε₁ := by
  rw [cutoffPhi_eq_div_max ε₁ hL]
  calc L * ε₁ / max L |x|
      ≤ L * ε₁ / L := div_le_div_of_nonneg_left (mul_nonneg hL.le hε) hL (le_max_left L |x|)
    _ = ε₁ := by field_simp [hL.ne']

private lemma abs_spatialMult_le_abs {L ε₁ : ℝ} (hL : 0 < L) (x : ℝ) :
    |spatialMult L ε₁ x| ≤ L * |ε₁| := by
  rw [spatialMult_eq_clip hL, abs_mul]
  have hclip : |max (-L) (min x L)| ≤ L :=
    abs_le.mpr ⟨le_max_left (-L) _, max_le (by linarith) (min_le_right x L)⟩
  calc |ε₁| * |max (-L) (min x L)| ≤ |ε₁| * L := mul_le_mul_of_nonneg_left hclip (abs_nonneg _)
    _ = L * |ε₁| := mul_comm |ε₁| L

theorem abs_spatialMult_le {L ε₁ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε₁) (x : ℝ) :
    |spatialMult L ε₁ x| ≤ L * ε₁ := by
  simpa [abs_of_nonneg hε] using abs_spatialMult_le_abs (ε₁ := ε₁) hL x

theorem cutoffPhi_add_derivMulX_eq (L ε₁ x : ℝ) :
    cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x = if |x| ≤ L then ε₁ else 0 := by
  rw [cutoffPhi_def, cutoffPhiDerivMulX_def]; split_ifs <;> ring

theorem cutoffPhi_add_derivMulX_nonneg {L ε₁ : ℝ} (hε : 0 ≤ ε₁) (x : ℝ) :
    0 ≤ cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x := by
  rw [cutoffPhi_add_derivMulX_eq]; split_ifs <;> linarith

theorem neg_cutoffPhiDerivMulX_nonneg {L ε₁ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε₁) (x : ℝ) :
    0 ≤ -cutoffPhiDerivMulX L ε₁ x := by
  rw [cutoffPhiDerivMulX_def]
  split_ifs with hx
  · simp
  · rw [neg_neg]; exact div_nonneg (mul_nonneg hL.le hε) (hL.le.trans (lt_of_not_ge hx).le)

/-- Bounded continuous function representative of `spatialMult L ε₁`. -/
def spatialMultBCF (L ε₁ : ℝ) (hL : 0 < L) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (spatialMult L ε₁)
    (continuous_spatialMult ε₁ hL) (L * |ε₁|) fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_spatialMult_le_abs hL x

theorem spatialMultBCF_def (L ε₁ : ℝ) (hL : 0 < L) :
    spatialMultBCF L ε₁ hL = BoundedContinuousFunction.ofNormedAddCommGroup (spatialMult L ε₁)
      (continuous_spatialMult ε₁ hL) (L * |ε₁|) (fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_spatialMult_le_abs hL x) := (rfl)

@[simp, grind =]
theorem coe_spatialMultBCF (L ε₁ : ℝ) (hL : 0 < L) (x : ℝ) :
    spatialMultBCF L ε₁ hL x = spatialMult L ε₁ x := (rfl)

theorem norm_spatialMultBCF_le {L ε₁ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε₁) :
    ‖spatialMultBCF L ε₁ hL‖ ≤ L * ε₁ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg hL.le hε)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, coe_spatialMultBCF]; exact abs_spatialMult_le hL hε x

/-- Continuous linear map `w ↦ spatialMult L ε₁ * w'` from `H¹(ℝ)` to `L²(ℝ)`. -/
def spatialMultDerivL (L ε₁ : ℝ) (hL : 0 < L) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (TauCeti.lpInftyMulL2
    (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))).comp
    TauCeti.h1DerivL

theorem spatialMultDerivL_def (L ε₁ : ℝ) (hL : 0 < L) :
    spatialMultDerivL L ε₁ hL = (TauCeti.lpInftyMulL2
      (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))).comp
      TauCeti.h1DerivL := (rfl)

theorem coeFn_spatialMultDerivL_ae (L ε₁ : ℝ) (hL : 0 < L)
    (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    (spatialMultDerivL L ε₁ hL w : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ spatialMult L ε₁ x * TauCeti.h1DerivL w x := by
  rw [spatialMultDerivL_def, comp_apply]
  filter_upwards [TauCeti.lpInftyMulL2_ae
      (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
      (TauCeti.h1DerivL w),
    BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
      (spatialMultBCF L ε₁ hL)] with x h1 h2
  rw [h1, h2, coe_spatialMultBCF]

theorem norm_spatialMultDerivL_le {L ε₁ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε₁)
    (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖spatialMultDerivL L ε₁ hL w‖ ≤ L * ε₁ * ‖TauCeti.h1DerivL w‖ := by
  rw [spatialMultDerivL_def, comp_apply]
  have h1 := TauCeti.norm_lpInftyMulL2_le
    (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
    (TauCeti.h1DerivL w)
  rw [BoundedContinuousFunction.norm_toLpTop] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (norm_spatialMultBCF_le hL hε) (norm_nonneg _))

private lemma lipschitzWith_spatialMult (L ε₁ : ℝ) (hL : 0 < L) :
    LipschitzWith ‖ε₁‖₊ (spatialMult L ε₁) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, spatialMult_eq_clip hL x, spatialMult_eq_clip hL y,
    ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hmin : ∀ a b : ℝ, min a L - min b L ≤ |a - b| := fun a b ↦ by
    rcases le_total b L with hb | hb <;> [rw [min_eq_left hb]; rw [min_eq_right hb]]
    · linarith [min_le_left a L, le_abs_self (a - b)]
    · linarith [min_le_right a L, abs_nonneg (a - b)]
  have hmax : ∀ a b : ℝ, max (-L) (min a L) - max (-L) (min b L) ≤ |a - b| := fun a b ↦ by
    refine sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left _ _))
      (by linarith [hmin a b, le_max_right (-L) (min b L)]))
  exact abs_le.mpr ⟨by linarith [hmax y x, abs_sub_comm x y], hmax x y⟩

private lemma ae_hasDerivAt_spatialMult (L ε₁ : ℝ) (hL : 0 < L) :
    ∀ᵐ x : ℝ, HasDerivAt (spatialMult L ε₁)
      (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) x := by
  filter_upwards [volume.ae_ne L, volume.ae_ne (-L)] with x hxL hxnL
  rw [cutoffPhi_add_derivMulX_eq]
  rcases lt_or_gt_of_ne hxL with hx_lt_L | hx_gt_L
  · rcases lt_or_gt_of_ne hxnL with hx_lt_nL | hx_gt_nL
    · have hnot : ¬(|x| ≤ L) := fun h ↦ absurd (abs_le.mp h).1 (not_le.mpr hx_lt_nL)
      simp only [hnot, ↓reduceIte]
      have hev : spatialMult L ε₁ =ᶠ[𝓝 x] fun _ ↦ -(L * ε₁) :=
        Eventually.mono (Iio_mem_nhds hx_lt_nL) fun t (ht : t < -L) ↦ by
          rw [spatialMult_eq_clip hL, min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      exact (hasDerivAt_const x (-(L * ε₁))).congr_of_eventuallyEq hev
    · have hmem : |x| ≤ L := abs_le.mpr ⟨hx_gt_nL.le, hx_lt_L.le⟩
      simp only [hmem, ↓reduceIte]
      have hev : spatialMult L ε₁ =ᶠ[𝓝 x] fun t ↦ ε₁ * t :=
        Eventually.mono (Ioo_mem_nhds hx_gt_nL hx_lt_L) fun t (ht : -L < t ∧ t < L) ↦ by
          rw [spatialMult_eq_clip hL, min_eq_left ht.2.le, max_eq_right ht.1.le]
      exact (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul ε₁ :
        HasDerivAt (fun t : ℝ ↦ ε₁ * t) ε₁ x).congr_of_eventuallyEq hev
  · have hnot : ¬(|x| ≤ L) := fun h ↦ absurd (abs_le.mp h).2 (not_le.mpr hx_gt_L)
    simp only [hnot, ↓reduceIte]
    have hev : spatialMult L ε₁ =ᶠ[𝓝 x] fun _ ↦ L * ε₁ :=
      Eventually.mono (Ioi_mem_nhds hx_gt_L) fun t (ht : L < t) ↦ by
        rw [spatialMult_eq_clip hL, min_eq_right ht.le, max_eq_right (by linarith)]; ring
    exact (hasDerivAt_const x (L * ε₁)).congr_of_eventuallyEq hev

/-- **Whole-line potential-multiplier IBP identity**: for `L > 0`, `ε₁ : ℝ`, `w ∈ H¹(ℝ)`, and
any bounded differentiable `V : ℝ → ℝ` with bounded derivative,
`∫ x, (V x * w x) * (spatialMult L ε₁ x * w' x)` equals
`-2⁻¹ * ∫ x, (V x * (φ x + x φ' x) + V' x * spatialMult L ε₁ x) * w(x)^2`. -/
theorem integral_mul_h1ValueL_mul_spatialMultDerivL (L ε₁ : ℝ) (hL : 0 < L)
    {V : ℝ → ℝ} (hV_diff : Differentiable ℝ V) (hV_cont : Continuous V)
    (hV_bdd : ∃ C, ∀ x, |V x| ≤ C) (hVd_bdd : ∃ C, ∀ x, |deriv V x| ≤ C)
    (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, (V x * TauCeti.h1ValueL w x) * (spatialMult L ε₁ x * TauCeti.h1DerivL w x) =
      -2⁻¹ * ∫ x : ℝ,
        (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
          deriv V x * spatialMult L ε₁ x) * (TauCeti.h1ValueL w x) ^ 2 := by
  obtain ⟨CV, hCV⟩ := hV_bdd
  obtain ⟨CVd, hCVd⟩ := hVd_bdd
  have hCV_nn : 0 ≤ CV := (abs_nonneg (V 0)).trans (hCV 0)
  have hCVd_nn : 0 ≤ CVd := (abs_nonneg (deriv V 0)).trans (hCVd 0)
  let u := h1ToBCF w
  let ψ : ℝ → ℝ := fun x ↦ V x * spatialMult L ε₁ x
  let ψ' : ℝ → ℝ := fun x ↦
    V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) + deriv V x * spatialMult L ε₁ x
  have hV_lip : LipschitzWith ⟨CVd, hCVd_nn⟩ V :=
    lipschitzWith_of_nnNorm_deriv_le hV_diff fun x ↦
      NNReal.coe_le_coe.mp (by rw [coe_nnNorm, Real.norm_eq_abs]; exact hCVd x)
  have hS_lip := lipschitzWith_spatialMult L ε₁ hL
  let Kψ : ℝ≥0 := ⟨CVd * (L * |ε₁|) + CV * |ε₁|, by positivity⟩
  have hψ_lip : LipschitzWith Kψ ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hV_dist : |V x - V y| ≤ CVd * |x - y| := by
      have h := hV_lip.dist_le_mul x y; rw [Real.dist_eq, Real.dist_eq] at h; exact h
    have hS_dist : |spatialMult L ε₁ x - spatialMult L ε₁ y| ≤ |ε₁| * |x - y| := by
      simpa [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs] using hS_lip.dist_le_mul x y
    have hsub : ψ x - ψ y =
        (V x - V y) * spatialMult L ε₁ x + V y * (spatialMult L ε₁ x - spatialMult L ε₁ y) := by
      dsimp [ψ]; ring
    calc |ψ x - ψ y|
        ≤ |V x - V y| * |spatialMult L ε₁ x| +
            |V y| * |spatialMult L ε₁ x - spatialMult L ε₁ y| := by
          rw [hsub, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (CVd * |x - y|) * (L * |ε₁|) + CV * (|ε₁| * |x - y|) :=
          add_le_add
            (mul_le_mul hV_dist (abs_spatialMult_le_abs hL x) (abs_nonneg _) (by positivity))
            (mul_le_mul (hCV y) hS_dist (abs_nonneg _) hCV_nn)
      _ = (Kψ : ℝ) * |x - y| := by
          change _ = (CVd * (L * |ε₁|) + CV * |ε₁|) * |x - y|; ring
  have hψ_bdd : ∀ x : ℝ, |ψ x| ≤ CV * (L * |ε₁|) := fun x ↦ by
    rw [show ψ x = V x * spatialMult L ε₁ x from rfl, abs_mul]
    exact mul_le_mul (hCV x) (abs_spatialMult_le_abs hL x) (abs_nonneg _) hCV_nn
  have hψ_deriv : ∀ᵐ x : ℝ, HasDerivAt ψ (ψ' x) x := by
    filter_upwards [ae_hasDerivAt_spatialMult L ε₁ hL] with x hx
    convert (hV_diff x).hasDerivAt.mul hx using 1; dsimp [ψ']; ring
  have hud_int : Integrable (fun x : ℝ ↦ u x * TauCeti.h1DerivL w x) volume :=
    ((Lp.memLp (TauCeti.h1ValueL w)).ae_eq (coeFn_h1ToBCF_ae w).symm).integrable_mul
      (Lp.memLp (TauCeti.h1DerivL w))
  have hLHS_int : Integrable (fun x : ℝ ↦ ψ x * (2 * u x * TauCeti.h1DerivL w x)) volume := by
    rw [show (fun x : ℝ ↦ ψ x * (2 * u x * TauCeti.h1DerivL w x)) =
        fun x ↦ (2 * ψ x) * (u x * TauCeti.h1DerivL w x) from funext fun _ ↦ by ring]
    refine hud_int.bdd_mul (c := 2 * (CV * (L * |ε₁|)))
      ((hV_cont.mul (continuous_spatialMult ε₁ hL)).const_mul 2 |>.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (hψ_bdd x) two_pos.le
  have hRHS_int : Integrable (fun x : ℝ ↦ ψ' x * (u x) ^ 2) volume := by
    have hm_sum : Measurable (fun x : ℝ ↦ cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) := by
      rw [show (fun x : ℝ ↦ cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) =
          fun x : ℝ ↦ if |x| ≤ L then ε₁ else 0 from funext (cutoffPhi_add_derivMulX_eq L ε₁)]
      exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const
    refine (integrable_sq_h1ToBCF w).bdd_mul (c := CV * |ε₁| + CVd * (L * |ε₁|))
      ((hV_cont.measurable.mul hm_sum).add
        ((measurable_deriv V).mul (continuous_spatialMult ε₁ hL).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hsum_abs : |cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x| ≤ |ε₁| := by
      rw [cutoffPhi_add_derivMulX_eq]; split_ifs <;> simp
    rw [Real.norm_eq_abs]
    calc |ψ' x|
        ≤ |V x| * |cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x| +
            |deriv V x| * |spatialMult L ε₁ x| := by
          simpa [ψ', abs_mul] using abs_add_le
            (V x * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x))
            (deriv V x * spatialMult L ε₁ x)
      _ ≤ CV * |ε₁| + CVd * (L * |ε₁|) := add_le_add
          (mul_le_mul (hCV x) hsum_abs (abs_nonneg _) hCV_nn)
          (mul_le_mul (hCVd x) (abs_spatialMult_le_abs hL x) (abs_nonneg _) hCVd_nn)
  have hseq (n : ℕ) : ∃ a b : ℝ, a ≤ -(n : ℝ) ∧ (n : ℝ) ≤ b ∧
      (u a) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ ∧ (u b) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨⟨b, hb1, hb2⟩, ⟨a, ha1, ha2⟩⟩ :=
      exists_abs_h1ToBCF_lt w (((n : ℝ) + 1)⁻¹) (n : ℝ) (by positivity)
    exact ⟨a, b, ha1, hb1, ha2, hb2⟩
  choose a b ha_le hb_ge ha_sq hb_sq using hseq
  have ha_bot : Tendsto a atTop atBot :=
    tendsto_atBot_mono ha_le (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hb_top : Tendsto b atTop atTop := tendsto_atTop_mono hb_ge tendsto_natCast_atTop_atTop
  have hibp (n : ℕ) : (∫ x in a n..b n, ψ x * (2 * u x * TauCeti.h1DerivL w x)) =
      ψ (b n) * (u (b n)) ^ 2 - ψ (a n) * (u (a n)) ^ 2 - ∫ x in a n..b n, ψ' x * (u x) ^ 2 := by
    have hAC_u := absolutelyContinuousOnInterval_h1ToBCF w (a n) (b n)
    have hAC_u2 : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ (u x) ^ 2) (a n) (b n) :=
      (hAC_u.fun_mul hAC_u).congr fun _ _ ↦ (sq _).symm
    have hdu2 : ∀ᵐ t, t ∈ uIoc (a n) (b n) →
        HasDerivAt (fun x : ℝ ↦ (u x) ^ 2) (2 * u t * TauCeti.h1DerivL w t) t := by
      filter_upwards [ae_hasDerivAt_h1ToBCF w] with t ht _; convert ht.pow 2 using 1; ring
    have hAC_ψ : AbsolutelyContinuousOnInterval ψ (a n) (b n) :=
      hψ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
    exact hAC_ψ.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC_u2
      (hψ_deriv.mono fun _ h _ ↦ h) hdu2
  have hlim_bd : Tendsto (fun n : ℕ ↦ ψ (b n) * (u (b n)) ^ 2 - ψ (a n) * (u (a n)) ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 2 * (CV * (L * |ε₁|)) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul
        (2 * (CV * (L * |ε₁|)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_))
    have hbd (z : ℝ) (hz : (u z) ^ 2 ≤ ((n : ℝ) + 1)⁻¹) :
        |ψ z * (u z) ^ 2| ≤ (CV * (L * |ε₁|)) * ((n : ℝ) + 1)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u z))]
      exact mul_le_mul (hψ_bdd z) hz (sq_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith only [hbd (b n) (hb_sq n), hbd (a n) (ha_sq n)])
  have hid : (∫ x : ℝ, ψ x * (2 * u x * TauCeti.h1DerivL w x)) = -∫ x : ℝ, ψ' x * (u x) ^ 2 := by
    have hlim_L' : Tendsto (fun n : ℕ ↦
        ψ (b n) * (u (b n)) ^ 2 - ψ (a n) * (u (a n)) ^ 2 - ∫ x in a n..b n, ψ' x * (u x) ^ 2)
        atTop (𝓝 (∫ x : ℝ, ψ x * (2 * u x * TauCeti.h1DerivL w x))) := by
      simpa only [hibp] using intervalIntegral_tendsto_integral hLHS_int ha_bot hb_top
    simpa only [zero_sub] using tendsto_nhds_unique hlim_L'
      (hlim_bd.sub (intervalIntegral_tendsto_integral hRHS_int ha_bot hb_top))
  have hLHS_congr : (∫ x : ℝ, ψ x * (2 * u x * TauCeti.h1DerivL w x)) =
      2 * ∫ x : ℝ, (V x * TauCeti.h1ValueL w x) * (spatialMult L ε₁ x * TauCeti.h1DerivL w x) := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae ((coeFn_h1ToBCF_ae w).mono fun x hx ↦ by
      dsimp only [ψ]; rw [hx]; ring)
  have hRHS_congr : (∫ x : ℝ, ψ' x * (u x) ^ 2) = ∫ x : ℝ, ψ' x * (TauCeti.h1ValueL w x) ^ 2 :=
    integral_congr_ae ((coeFn_h1ToBCF_ae w).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hLHS_congr, hRHS_congr] at hid
  linarith only [hid]

/-- **Whole-line `H¹` multiplier IBP identity**:
`⟪v', spatialMult L ε₁ * v⟫_{L²} = -2⁻¹ * ∫ x, (φ x + x φ' x) * v(x)^2`. -/
theorem inner_h1DerivL_spatialMultDerivL_eq (L ε₁ : ℝ) (hL : 0 < L)
    (v : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (TauCeti.h1DerivL v)
        (TauCeti.lpInftyMulL2
          (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
          (TauCeti.h1ValueL v)) =
      -2⁻¹ * ∫ x : ℝ,
        (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (TauCeti.h1ValueL v x) ^ 2 := by
  have h := integral_mul_h1ValueL_mul_spatialMultDerivL L ε₁ hL (V := fun _ : ℝ ↦ (1 : ℝ))
    (differentiable_const 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩ ⟨0, fun _ ↦ by simp⟩ v
  have hLHS : inner ℝ (TauCeti.h1DerivL v)
      (TauCeti.lpInftyMulL2
        (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
        (TauCeti.h1ValueL v)) =
      ∫ x : ℝ, ((1 : ℝ) * TauCeti.h1ValueL v x) *
        (spatialMult L ε₁ x * TauCeti.h1DerivL v x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.lpInftyMulL2_ae
        (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
        (TauCeti.h1ValueL v),
      BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
        (spatialMultBCF L ε₁ hL)] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, coe_spatialMultBCF, one_mul]; ring
  have hRHS : ∫ x : ℝ,
      ((1 : ℝ) * (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) +
        deriv (fun _ : ℝ ↦ (1 : ℝ)) x * spatialMult L ε₁ x) *
      (TauCeti.h1ValueL v x) ^ 2 =
      ∫ x : ℝ, (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (TauCeti.h1ValueL v x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
  rw [hLHS, h, hRHS]

/-- **Whole-line `H²` multiplier IBP identity**:
`⟪w'', spatialMult L ε₁ * w'⟫_{L²} = -2⁻¹ * ∫ x, (φ x + x φ' x) * (w' x)^2`. -/
theorem inner_h2SecondDerivL_spatialMultDerivL_eq (L ε₁ : ℝ) (hL : 0 < L)
    (w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2) :
    inner ℝ (TauCeti.h2SecondDerivL w) (spatialMultDerivL L ε₁ hL (TauCeti.h2ToH1L w)) =
      -2⁻¹ * ∫ x : ℝ,
        (cutoffPhi L ε₁ x + cutoffPhiDerivMulX L ε₁ x) * (TauCeti.h2DerivL w x) ^ 2 := by
  have h := inner_h1DerivL_spatialMultDerivL_eq L ε₁ hL (TauCeti.h2DerivToH1L w)
  rw [TauCeti.h1DerivL_h2DerivToH1L, TauCeti.h1ValueL_h2DerivToH1L] at h
  have h_eq : spatialMultDerivL L ε₁ hL (TauCeti.h2ToH1L w) =
      TauCeti.lpInftyMulL2
        (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (spatialMultBCF L ε₁ hL))
        (TauCeti.h2DerivL w) := by
    rw [spatialMultDerivL_def, comp_apply, TauCeti.h2DerivL_apply]
  rw [h_eq]; exact h


end Papers.arxiv_2302_08114
