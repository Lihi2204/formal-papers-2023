module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.Comparison
public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.Residue
public import Papers.arxiv_2311_04065.Transcendental
public import Papers.arxiv_2311_04065.UpperEnvelope
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Global Minorant and Partial Boundary-Layer Minorant Envelopes

Formalization of Section 5.1 of Halic (`arXiv:2311.04065`):

1. Normalized reciprocal slope factor `slopeFactorM` (`M(s) = √(1 - 5 s⁴ + (4 + Δ) s⁵)` using
   `deltaUpperBound`) and slope-matching parameter `qFactor` (`q(y, ε, C)`), its antitonicity
   `qFactor_anti_C`, and slope comparison equivalences `deformedSlope_ge_iff_q_le` and
   `deformedSlope_le_iff_q_ge`.
2. Global lower envelope `yTildeMinus` (Proposition 5.1), its large-`B`
   parameter condition `one_lt_lambdaMinus_of_one_le_B`, and a small-`B` boundary witness
   `exists_small_B_lambdaMinus_le_one`.
3. Partial boundary-layer lower envelope `yPartialMinus` on `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]`
   (Proposition 5.2), its large-`B` parameter condition
   `one_lt_lambdaPartialMinus_of_one_le_B`, and a `t > 2 / 3` witness
   `one_lt_epsPartialMinus_witness`.

## Source correspondence

* `heat-arxiv.tex`, Section 5.1:
  `\label{sssct:global-min}`,
  `\label{sssct:part-min}`.

## Formalization Notes

* Proposition 5.1 (`\label{prop:global-min}`, line 1143) is stated for all `b > 0, t ∈ (0, 1)`,
  whereas the hyperbolic lower parameter construction `cTildeMinus` requires
  `1 < (3 / 2) * √2 * bTildeMinus B t` (which holds whenever `1 ≤ B` by
  `one_lt_lambdaMinus_of_one_le_B`, and fails for small `B > 0` by
  `exists_small_B_lambdaMinus_le_one`).
* Proposition 5.2 (`\label{prop:partial-}`, lines 1182–1191) omits explicit parameter bounds on
  `B` and `t`: `epsPartialMinus t = epsTildePlus t` exceeds `1` when `t > 2 / 3` (witnessed by
  `one_lt_epsPartialMinus_witness`), and `cPartialMinus` requires
  `1 < (3 / 2) * √2 * bPartialMinus B t` (implied by `1 ≤ B` via
  `one_lt_lambdaPartialMinus_of_one_le_B`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Set Topology

private lemma residueFunc_expr (y q C ε : ℝ) :
    residueFunc y q C ε =
      (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * y ^ 4
        + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2)
        - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y
        - ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2)
        - ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ)
        + 5 * q ^ 2 * (1 + ε) ^ 2 / 4 := rfl

private lemma epsTildePlus_expr (s : ℝ) :
    epsTildePlus s = 1 - (4 / 5) * s ^ 3 + (8 - 3 * s) / 5 * s ^ 4 := rfl

/-! ### 1. Normalized Slope Factor `M(s)` and `q`-Parameter -/

/-- Normalized reciprocal-variable slope factor `M(s) = √(1 - 5 s⁴ + (4 + Δ) s⁵)` with
`Δ = deltaUpperBound B t`. -/
noncomputable def slopeFactorM (B t s : ℝ) : ℝ :=
  Real.sqrt (1 - 5 * s ^ 4 + (4 + deltaUpperBound B t) * s ^ 5)

/-- Unfolding identity for `slopeFactorM`. -/
theorem slopeFactorM_def (B t s : ℝ) :
    slopeFactorM B t s = Real.sqrt (1 - 5 * s ^ 4 + (4 + deltaUpperBound B t) * s ^ 5) := by
  unfold slopeFactorM; rfl

/-- Parameter function `q(y, ε, C)` equating normalized deformed and exact slopes with `Δ` at
`y`. -/
noncomputable def qFactor (B t y ε C : ℝ) : ℝ :=
  2 * (1 + (1 - ε) * C * y ^ (-(3 : ℝ) / 2) - ε * C ^ 2 * y ^ (-3 : ℝ)) /
    ((1 + ε) * slopeFactorM B t y⁻¹)

/-- Unfolding identity for `qFactor`. -/
theorem qFactor_def (B t y ε C : ℝ) :
    qFactor B t y ε C =
      2 * (1 + (1 - ε) * C * y ^ (-(3 : ℝ) / 2) - ε * C ^ 2 * y ^ (-3 : ℝ)) /
        ((1 + ε) * slopeFactorM B t y⁻¹) := by
  unfold qFactor; rfl

private lemma deltaUpperBound_pos {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < deltaUpperBound B t :=
  (heatDelta_pos hB ((one_lt_inv₀ ht0).mpr ht1)).trans_le (heatDelta_le_deltaUpperBound hB ht0 ht1)

private lemma slopeFactorM_radicand_pos {B t s : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hs : 0 ≤ s) :
    0 < 1 - 5 * s ^ 4 + (4 + deltaUpperBound B t) * s ^ 5 := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · norm_num
  · have hΔ : 0 < deltaUpperBound B t := deltaUpperBound_pos hB ht0 ht1
    have hfac : 1 - 5 * s ^ 4 + (4 + deltaUpperBound B t) * s ^ 5 =
        (1 - s) ^ 2 * (1 + 2 * s + 3 * s ^ 2 + 4 * s ^ 3) + deltaUpperBound B t * s ^ 5 := by
      ring
    rw [hfac]
    have h1 : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s + 3 * s ^ 2 + 4 * s ^ 3) := by positivity
    have h2 : 0 < deltaUpperBound B t * s ^ 5 := by positivity
    linarith only [h1, h2]

private lemma slopeFactorM_pos {B t s : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hs : 0 ≤ s) :
    0 < slopeFactorM B t s :=
  Real.sqrt_pos.mpr (slopeFactorM_radicand_pos hB ht0 ht1 hs)

private lemma sqrt_heatPoly_add_deltaUpperBound_eq {B t y : ℝ} (hB : 0 < B) (ht0 : 0 < t)
    (ht1 : t < 1) (hy : 0 < y) :
    Real.sqrt (heatPoly y + deltaUpperBound B t) = y ^ ((5 : ℝ) / 2) * slopeFactorM B t y⁻¹ := by
  have hy_ne : y ≠ 0 := hy.ne'
  have hrad_pos : 0 < 1 - 5 * (y⁻¹) ^ 4 + (4 + deltaUpperBound B t) * (y⁻¹) ^ 5 :=
    slopeFactorM_radicand_pos hB ht0 ht1 (inv_nonneg.mpr hy.le)
  have hy5 : (y ^ ((5 : ℝ) / 2)) ^ 2 = y ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have hsq : (y ^ ((5 : ℝ) / 2) * slopeFactorM B t y⁻¹) ^ 2 =
      heatPoly y + deltaUpperBound B t := by
    rw [mul_pow, hy5, slopeFactorM_def, Real.sq_sqrt hrad_pos.le, heatPoly_def]
    field_simp; ring
  rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hy.le _)
    (slopeFactorM_pos hB ht0 ht1 (inv_nonneg.mpr hy.le)).le)]

private lemma deformedSlope_eq_exact_mul_qFactor {B t y q C ε : ℝ} (hB : 0 < B) (ht0 : 0 < t)
    (ht1 : t < 1) (hy : 0 < y) (hq : q ≠ 0) (hε : 0 < ε) :
    deformedSlope (B / q) C ε y =
      B * Real.sqrt (heatPoly y + deltaUpperBound B t) * (qFactor B t y ε C / q) := by
  have hM_ne : slopeFactorM B t y⁻¹ ≠ 0 :=
    (slopeFactorM_pos hB ht0 ht1 (inv_nonneg.mpr hy.le)).ne'
  have h1ε : 1 + ε ≠ 0 := by linarith only [hε]
  have h1 : y ^ ((5 : ℝ) / 2) * y ^ (-((3 : ℝ) / 2)) = y := by
    rw [← Real.rpow_add hy]; norm_num
  have h2 : y ^ ((5 : ℝ) / 2) * y ^ (-3 : ℝ) = y ^ (-((1 : ℝ) / 2)) := by
    rw [← Real.rpow_add hy]; congr 1; norm_num
  rw [sqrt_heatPoly_add_deltaUpperBound_eq hB ht0 ht1 hy, deformedSlope_def, qFactor_def]
  field_simp [hq, h1ε, hM_ne]
  calc y ^ ((5 : ℝ) / 2) + (1 - ε) * C * y - ε * C ^ 2 * y ^ (-((1 : ℝ) / 2))
      = y ^ ((5 : ℝ) / 2) * 1 + (1 - ε) * C * (y ^ ((5 : ℝ) / 2) * y ^ (-((3 : ℝ) / 2)))
          - ε * C ^ 2 * (y ^ ((5 : ℝ) / 2) * y ^ (-3 : ℝ)) := by rw [h1, h2, mul_one]
    _ = y ^ ((5 : ℝ) / 2) *
          (1 + (1 - ε) * C * y ^ (-((3 : ℝ) / 2)) - ε * C ^ 2 * y ^ (-3 : ℝ)) := by ring

/-- Antitonicity of `qFactor B t y ε C` in `C` whenever `(1 - ε) y^{3/2} ≤ ε (C₁ + C₂)`. -/
theorem qFactor_anti_C {B t y ε C₁ C₂ : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y)
    (hε : 0 < ε) (hC : C₁ ≤ C₂) (hdom : (1 - ε) * y ^ ((3 : ℝ) / 2) ≤ ε * (C₁ + C₂)) :
    qFactor B t y ε C₂ ≤ qFactor B t y ε C₁ := by
  have hden : 0 < (1 + ε) * slopeFactorM B t y⁻¹ :=
    mul_pos (by linarith only [hε]) (slopeFactorM_pos hB ht0 ht1 (inv_nonneg.mpr hy.le))
  rw [qFactor_def, qFactor_def, div_le_div_iff_of_pos_right hden]
  have hy32_pos : 0 < y ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy _
  have hm32 : y ^ (-(3 : ℝ) / 2) = (y ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hy.le]
  have hm3 : y ^ (-3 : ℝ) = ((y ^ ((3 : ℝ) / 2))⁻¹) ^ 2 := by
    rw [Real.rpow_neg hy.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  set w := (y ^ ((3 : ℝ) / 2))⁻¹
  have hw_pos : 0 < w := inv_pos.mpr hy32_pos
  have hquad : 0 ≤ (C₂ - C₁) * (ε * (C₁ + C₂) * w ^ 2 - (1 - ε) * w) := by
    refine mul_nonneg (sub_nonneg.mpr hC) ?_
    have h1 := mul_le_mul_of_nonneg_right hdom (sq_nonneg w)
    have hcancel : y ^ ((3 : ℝ) / 2) * w ^ 2 = w := by
      dsimp [w]; field_simp [hy32_pos.ne']
    linarith only [h1, show (1 - ε) * y ^ ((3 : ℝ) / 2) * w ^ 2 = (1 - ε) * w by
      rw [mul_assoc, hcancel]]
  have hdiff : 2 * (1 + (1 - ε) * C₁ * y ^ (-(3 : ℝ) / 2) - ε * C₁ ^ 2 * y ^ (-3 : ℝ)) -
      2 * (1 + (1 - ε) * C₂ * y ^ (-(3 : ℝ) / 2) - ε * C₂ ^ 2 * y ^ (-3 : ℝ)) =
      2 * ((C₂ - C₁) * (ε * (C₁ + C₂) * w ^ 2 - (1 - ε) * w)) := by
    rw [hm32, hm3]; dsimp [w]; ring
  linarith only [hquad, hdiff]

/-- Slope lower-bound equivalence `B √(heatPoly y + Δ) ≤ deformedSlope (B / q) C ε y` iff
`q ≤ qFactor B t y ε C`. -/
theorem deformedSlope_ge_iff_q_le {B t y q C ε : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hy : 0 < y) (hq : 0 < q) (hε : 0 < ε) :
    B * Real.sqrt (heatPoly y + deltaUpperBound B t) ≤ deformedSlope (B / q) C ε y ↔
      q ≤ qFactor B t y ε C := by
  have hex : 0 < B * Real.sqrt (heatPoly y + deltaUpperBound B t) :=
    mul_pos hB (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
      (heatPoly_nonneg_of_neg_one_le (by linarith only [hy]))
      (deltaUpperBound_pos hB ht0 ht1)))
  rw [deformedSlope_eq_exact_mul_qFactor hB ht0 ht1 hy hq.ne' hε, le_mul_iff_one_le_right hex,
    one_le_div hq]

/-- Slope upper-bound equivalence `deformedSlope (B / q) C ε y ≤ B √(heatPoly y + Δ)` iff
`qFactor B t y ε C ≤ q`. -/
theorem deformedSlope_le_iff_q_ge {B t y q C ε : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hy : 0 < y) (hq : 0 < q) (hε : 0 < ε) :
    deformedSlope (B / q) C ε y ≤ B * Real.sqrt (heatPoly y + deltaUpperBound B t) ↔
      qFactor B t y ε C ≤ q := by
  have hex : 0 < B * Real.sqrt (heatPoly y + deltaUpperBound B t) :=
    mul_pos hB (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
      (heatPoly_nonneg_of_neg_one_le (by linarith only [hy]))
      (deltaUpperBound_pos hB ht0 ht1)))
  rw [deformedSlope_eq_exact_mul_qFactor hB ht0 ht1 hy hq.ne' hε, mul_le_iff_le_one_right hex,
    div_le_one hq]

private lemma deformedSlope_ge_heatDelta_of_q_le {B t y q C ε : ℝ} (hB : 0 < B) (ht0 : 0 < t)
    (ht1 : t < 1) (hy : 0 < y) (hq : 0 < q) (hε : 0 < ε) (hle : q ≤ qFactor B t y ε C) :
    B * Real.sqrt (heatPoly y + heatDelta B t⁻¹) ≤ deformedSlope (B / q) C ε y := by
  have h1 : B * Real.sqrt (heatPoly y + heatDelta B t⁻¹) ≤
      B * Real.sqrt (heatPoly y + deltaUpperBound B t) :=
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add_right (heatDelta_le_deltaUpperBound hB ht0 ht1) _)) hB.le
  exact h1.trans ((deformedSlope_ge_iff_q_le hB ht0 ht1 hy hq hε).mpr hle)

/-! ### 2. Global Minorant `yTildeMinus` (Proposition 5.1) -/

/-- Global minorant scale factor `q̃_- = min (11 / 10) (qFactor B t t⁻¹ (3 / 4) (4 / 3))`. -/
noncomputable def qTildeMinus (B t : ℝ) : ℝ :=
  min (11 / 10) (qFactor B t t⁻¹ (3 / 4) ((3 / 4 : ℝ)⁻¹))

/-- Unfolding identity for `qTildeMinus`. -/
theorem qTildeMinus_def (B t : ℝ) :
    qTildeMinus B t = min (11 / 10) (qFactor B t t⁻¹ (3 / 4) ((3 / 4 : ℝ)⁻¹)) := by
  unfold qTildeMinus; rfl

/-- Rescaled parameter `B̃_- = B / q̃_-` for the global minorant. -/
noncomputable def bTildeMinus (B t : ℝ) : ℝ := B / qTildeMinus B t

/-- Unfolding identity for `bTildeMinus`. -/
theorem bTildeMinus_def (B t : ℝ) : bTildeMinus B t = B / qTildeMinus B t := by
  unfold bTildeMinus; rfl

/-- Transcendental boundary parameter `C̃_-` for the global minorant at `ε̃_- = 3 / 4`. -/
noncomputable def cTildeMinus (B t : ℝ) : ℝ :=
  genTransLower 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ((3 / 2) * Real.sqrt 2 * bTildeMinus B t) (3 / 4) 1

/-- Unfolding identity for `cTildeMinus`. -/
theorem cTildeMinus_def (B t : ℝ) :
    cTildeMinus B t =
      genTransLower 1 (t⁻¹ ^ ((3 : ℝ) / 2))
        ((3 / 2) * Real.sqrt 2 * bTildeMinus B t) (3 / 4) 1 := by
  unfold cTildeMinus; rfl

/-- Global lower envelope `ỹ_-(x)` for `yHeat B t⁻¹`. -/
noncomputable def yTildeMinus (B t x : ℝ) : ℝ :=
  yDeformed (bTildeMinus B t) (cTildeMinus B t) (3 / 4) t⁻¹ x

/-- Unfolding identity for `yTildeMinus`. -/
theorem yTildeMinus_def (B t x : ℝ) :
    yTildeMinus B t x = yDeformed (bTildeMinus B t) (cTildeMinus B t) (3 / 4) t⁻¹ x := by
  unfold yTildeMinus; rfl

private lemma qTildeMinus_bounds {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < qTildeMinus B t ∧ qTildeMinus B t ≤ 11 / 10 := by
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  refine ⟨lt_min (by norm_num) ?_, min_le_left _ _⟩
  rw [qFactor_def]
  have hden : 0 < (1 + (3 : ℝ) / 4) * slopeFactorM B t (t⁻¹)⁻¹ :=
    mul_pos (by norm_num)
      (slopeFactorM_pos hB ht0 ht1 (inv_nonneg.mpr (zero_lt_one.trans hT).le))
  refine div_pos ?_ hden
  set u := t ^ ((3 : ℝ) / 2)
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht0 _
  have hu1 : u < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hp32 : (t⁻¹) ^ (-(3 : ℝ) / 2) = u := by
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; congr 1; norm_num
  have hp3 : (t⁻¹) ^ (-3 : ℝ) = u ^ 2 := by
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht0.le]; congr 1; norm_num
  rw [hp32, hp3]
  have hfac : 2 * (1 + (1 - 3 / 4) * ((3 / 4 : ℝ)⁻¹) * u -
      (3 / 4) * ((3 / 4 : ℝ)⁻¹) ^ 2 * u ^ 2) = (2 / 3) * (1 - u) * (3 + 4 * u) := by ring
  rw [hfac]; have h1u : 0 < 1 - u := sub_pos.mpr hu1; positivity

/-- For `1 ≤ B` and `0 < t < 1`, the global minorant transcendental parameter satisfies
`1 < (3 / 2) * √2 * bTildeMinus B t`. -/
theorem one_lt_lambdaMinus_of_one_le_B {B t : ℝ} (hB : 1 ≤ B) (ht0 : 0 < t) (ht1 : t < 1) :
    1 < (3 / 2) * Real.sqrt 2 * bTildeMinus B t := by
  obtain ⟨hq0, hq11⟩ := qTildeMinus_bounds (zero_lt_one.trans_le hB) ht0 ht1
  have hb_ge : 10 / 11 ≤ bTildeMinus B t := by
    rw [bTildeMinus_def, le_div_iff₀ hq0]; linarith only [hB, hq11]
  have hsqrt : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  nlinarith only [hb_ge, hsqrt]

/-- **Proposition 5.1 (`prop:global-min`)**: For `0 < B`, `0 < t < 1`, and
`1 < (3 / 2) * √2 * bTildeMinus B t`, `yTildeMinus B t` is a global lower envelope for `yHeat B t⁻¹`
on `[0, 1]`. -/
theorem yTildeMinus_le_yHeat {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hlam : 1 < (3 / 2) * Real.sqrt 2 * bTildeMinus B t) :
    ∀ x ∈ Icc (0 : ℝ) 1, yTildeMinus B t x ≤ yHeat B t⁻¹ x := by
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  obtain ⟨hq0, hq11⟩ := qTildeMinus_bounds hB ht0 ht1
  set q := qTildeMinus B t; set tB := bTildeMinus B t; set C := cTildeMinus B t
  have htB : 0 < tB := div_pos hB hq0
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT (by norm_num)
  have hL : 1 < 1 / (1 : ℝ) * ((3 / 2) * Real.sqrt 2 * tB) := by simpa using hlam
  obtain ⟨hC0, hC_ub, hC_exp⟩ := genTransLower_ineq zero_lt_one hZ1 (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 1) hL
  have hC0' : 0 < C := by simpa [C, cTildeMinus_def] using hC0
  have hC_ub' : C < 1 / (3 / 4) := by simpa [C, cTildeMinus_def] using hC_ub
  have hεC1 : (3 / 4 : ℝ) * C < 1 := by linarith only [hC_ub']
  have hεCT : (3 / 4 : ℝ) * C < t⁻¹ ^ ((3 : ℝ) / 2) := hεC1.trans hZ1
  have h0_le : yTildeMinus B t 0 ≤ 1 := by
    rw [yTildeMinus_def]
    change yDeformed tB C (3 / 4) t⁻¹ 0 ≤ 1
    rw [yDeformed_at_zero_le_one_iff htB (by norm_num) hC0' hT hεC1]
    have hC_eq : C = genTransLower 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ((3 / 2) * Real.sqrt 2 * tB) (3 / 4) 1 :=
      cTildeMinus_def B t
    have hmul : (3 : ℝ) * Real.sqrt 2 * tB * C = 2 * ((3 / 2) * Real.sqrt 2 * tB) * C := by ring
    rw [hC_eq] at hmul; rw [hC_eq]
    simpa only [one_mul, hmul] using hC_exp
  have h1_le : yTildeMinus B t 1 ≤ t⁻¹ := by
    rw [yTildeMinus_def]
    exact (yDeformed_at_one (by norm_num) hC0' (zero_lt_one.trans hT).le).le
  have hyT_fn : yTildeMinus B t = yDeformed tB C (3 / 4) t⁻¹ := by
    funext x; exact yTildeMinus_def B t x
  refine le_heatBVP_of_residue_nonneg hB hT (yHeat_isHeatBVP hB hT)
    (by rw [hyT_fn]
        exact (continuousOn_yDeformed htB (by norm_num) hC0' hεCT).mono Icc_subset_Iic_self)
    h0_le h1_le fun x hx hy1 ↦ ?_
  have hx1 : x ≤ 1 := hx.2.le
  refine ⟨by rw [hyT_fn]; exact (hasDerivAt_yDeformed htB (by norm_num) hC0' hεCT hx1).deriv ▸
      hasDerivAt_yDeformed htB (by norm_num) hC0' hεCT hx1,
    by rw [hyT_fn]; exact (hasDerivAt_deriv_yDeformed htB (by norm_num) hC0' hεCT hx1).deriv ▸
      hasDerivAt_deriv_yDeformed htB (by norm_num) hC0' hεCT hx1, ?_⟩
  rw [radResidue_def, hyT_fn]
  rw [deriv_deriv_yDeformed htB (by norm_num) hC0' hεCT hx1]
  have hy1' : 1 ≤ yDeformed (B / qTildeMinus B t) C (3 / 4) t⁻¹ x := by
    simpa [yTildeMinus_def, bTildeMinus_def] using hy1
  dsimp [tB]; rw [bTildeMinus_def,
    deformedAccel_sub_five_mul (by linarith only [hy1']) hq0.ne' (by norm_num)]
  have hres := residueFunc_global_min_nonneg hy1' hq0.le hq11 hC0'.le (by linarith only [hC_ub'])
  have hfac : 0 ≤ 4 * B ^ 2 / (q ^ 2 * (1 + (3 : ℝ) / 4) ^ 2) := by positivity
  exact mul_nonneg hfac (by rw [residueFunc_expr] at hres; exact hres)

/-- Boundary witness showing that for sufficiently small `B > 0` (`B = 1 / 10` at `t = 1 / 2`),
`(3 / 2) * √2 * bTildeMinus B (1 / 2) ≤ 1`. -/
theorem exists_small_B_lambdaMinus_le_one :
    ∃ B > (0 : ℝ), (3 / 2) * Real.sqrt 2 * bTildeMinus B (1 / 2) ≤ 1 := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  have hB : (0 : ℝ) < 1 / 10 := by norm_num
  have ht0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hT : (1 : ℝ) < (1 / 2 : ℝ)⁻¹ := by norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h12_32 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 2 / 4 := by
    have hsq : ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.sqrt 2 / 4) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hn1 : 0 ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    nlinarith only [hsq, hn1, hsqrt2_pos]
  have hart : Real.sqrt 2 / 4 ≤ Real.artanh ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [← h12_32]
    exact Real.self_le_artanh (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one (by norm_num) ht1 (by norm_num))
  have htB : (1 / 10 : ℝ) < tildeBPlus (1 / 10) (1 / 2) := lt_tildeBPlus hB ht0 ht1
  set u := Real.artanh ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) +
    (3 / 2) * Real.sqrt 2 * tildeBPlus (1 / 10) (1 / 2) * (1 - 1 / 4)
  have hu_gt_half : 1 / 2 < u := by
    have h1 : (29 / 80 : ℝ) * Real.sqrt 2 < u := by
      dsimp [u]; nlinarith only [hart, htB, hsqrt2_pos]
    have hsq : (1 / 2 : ℝ) ^ 2 < ((29 / 80) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith only [h1, hsq, hsqrt2_pos]
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have htanh_half : 5 / 11 ≤ Real.tanh (1 / 2) := by
    have h12 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h12_m : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hep : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hth : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
      rw [Real.tanh_eq]
      calc (Real.exp (1 / 2) - Real.exp (-(1 / 2))) / (Real.exp (1 / 2) + Real.exp (-(1 / 2)))
          = (Real.exp (1 / 2) * (Real.exp (1 / 2) - Real.exp (-(1 / 2)))) /
              (Real.exp (1 / 2) * (Real.exp (1 / 2) + Real.exp (-(1 / 2)))) := by
            field_simp [hep.ne']
        _ = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
            rw [mul_sub, mul_add, h12, h12_m]
    rw [hth, le_div_iff₀ (by linarith only [hexp1])]
    nlinarith only [hexp1]
  have htanh_gt : 5 / 11 < Real.tanh u :=
    htanh_half.trans_lt (Real.tanh_strictMono hu_gt_half)
  have hy_lt : yTildePlus (1 / 10) (1 / 2) (1 / 4) < 17 / 10 := by
    rw [yTildePlus_def]
    change (Real.tanh u) ^ (-(2 : ℝ) / 3) < 17 / 10
    have hth_pos : 0 < Real.tanh u := by linarith only [htanh_gt]
    have hpow_neg : (Real.tanh u) ^ (-(2 : ℝ) / 3) = ((Real.tanh u) ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hth_pos.le]
    have h511_neg : (5 / 11 : ℝ) ^ ((2 : ℝ) / 3) < (Real.tanh u) ^ ((2 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by norm_num) htanh_gt (by norm_num)
    have h115_eq : ((5 / 11 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (11 / 5 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.inv_rpow (by norm_num), inv_div]
    have hlt_pow : ((Real.tanh u) ^ ((2 : ℝ) / 3))⁻¹ < (11 / 5 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← h115_eq]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) h511_neg
    have hpow3 : ((11 / 5 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 < (17 / 10 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h115_lt : (11 / 5 : ℝ) ^ ((2 : ℝ) / 3) < 17 / 10 := by
      have hnn : 0 ≤ (11 / 5 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
      by_contra hge
      push Not at hge
      exact absurd (pow_le_pow_left₀ (by norm_num) hge 3) hpow3.not_ge
    rw [hpow_neg]
    exact hlt_pow.trans h115_lt
  have hy_gt1 : 1 < yTildePlus (1 / 10) (1 / 2) (1 / 4) := by
    rw [yTildePlus_def]
    change 1 < (Real.tanh u) ^ (-(2 : ℝ) / 3)
    have hth_pos : 0 < Real.tanh u := by linarith only [htanh_gt]
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hth_pos.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hth_pos _)]
    exact Real.rpow_lt_one hth_pos.le (Real.tanh_lt_one u) (by norm_num)
  have hΔ_lt : deltaUpperBound (1 / 10) (1 / 2) < 400 := by
    rw [deltaUpperBound_def]
    have hsub : 0 ≤ yTildePlus (1 / 10) (1 / 2) (1 / 4) - 1 := by linarith only [hy_gt1]
    have hdiv : (yTildePlus (1 / 10) (1 / 2) (1 / 4) - 1) / ((1 / 4) * Real.sqrt 2 * (1 / 10)) <
        28 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by positivity) hsqrt2_pos]
      nlinarith only [hy_lt, hsqrt2_pos]
    have hdiv_nn : 0 ≤ (yTildePlus (1 / 10) (1 / 2) (1 / 4) - 1) /
        ((1 / 4) * Real.sqrt 2 * (1 / 10)) := by positivity
    have hsq : ((yTildePlus (1 / 10) (1 / 2) (1 / 4) - 1) /
        ((1 / 4) * Real.sqrt 2 * (1 / 10))) ^ 2 < (28 / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hdiv hdiv_nn (by norm_num)
    have h28 : (28 / Real.sqrt 2) ^ 2 = 392 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    linarith only [hsq, h28]
  have hM_lt : slopeFactorM (1 / 10) (1 / 2) ((1 / 2 : ℝ)⁻¹)⁻¹ < 4 := by
    rw [slopeFactorM_def, Real.sqrt_lt' (by norm_num)]
    linarith only [hΔ_lt]
  have hq_gt : 5 / 21 ≤ qTildeMinus (1 / 10) (1 / 2 : ℝ) := by
    refine le_min (by norm_num) ?_
    rw [qFactor_def, le_div_iff₀ (mul_pos (by norm_num)
      (slopeFactorM_pos hB ht0 ht1 (inv_nonneg.mpr (zero_lt_one.trans hT).le)))]
    have hnum_gt : 5 / 3 ≤ 2 * (1 + (1 - 3 / 4) * ((3 / 4 : ℝ)⁻¹) * ((1 / 2 : ℝ)⁻¹) ^ (-(3 : ℝ) / 2)
        - (3 / 4) * ((3 / 4 : ℝ)⁻¹) ^ 2 * ((1 / 2 : ℝ)⁻¹) ^ (-3 : ℝ)) := by
      have hp1 : 0 ≤ ((1 / 2 : ℝ)⁻¹) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      have hp2 : ((1 / 2 : ℝ)⁻¹) ^ (-3 : ℝ) = 1 / 8 := by
        rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num, Real.rpow_neg (by norm_num)]; norm_num
      rw [hp2]; linarith only [hp1]
    nlinarith only [hnum_gt, hM_lt,
      slopeFactorM_pos hB ht0 ht1 (inv_nonneg.mpr (zero_lt_one.trans hT).le)]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [bTildeMinus_def, ← mul_div_assoc, div_le_one (by linarith only [hq_gt])]
  nlinarith only [hq_gt, hsqrt2_lt, hsqrt2_pos]

/-! ### 3. Partial Boundary-Layer Minorant `yPartialMinus` (Proposition 5.2) -/

/-- Partial minorant deformation parameter `ε_- = ε̃_+(t)`. -/
noncomputable def epsPartialMinus (t : ℝ) : ℝ := epsTildePlus t

/-- Unfolding identity for `epsPartialMinus`. -/
theorem epsPartialMinus_def (t : ℝ) : epsPartialMinus t = epsTildePlus t := by
  unfold epsPartialMinus; rfl

/-- Partial minorant scale factor `q_- = qFactor B t (√(t⁻¹)) (ε̃_+(t)) (ε̃_-(t)⁻¹)`. -/
noncomputable def qPartialMinus (B t : ℝ) : ℝ :=
  qFactor B t (Real.sqrt t⁻¹) (epsPartialMinus t) ((epsTildeMinus t)⁻¹)

/-- Unfolding identity for `qPartialMinus`. -/
theorem qPartialMinus_def (B t : ℝ) :
    qPartialMinus B t =
      qFactor B t (Real.sqrt t⁻¹) (epsPartialMinus t) ((epsTildeMinus t)⁻¹) := by
  unfold qPartialMinus; rfl

/-- Rescaled parameter `B_- = B / q_-` for the partial minorant. -/
noncomputable def bPartialMinus (B t : ℝ) : ℝ := B / qPartialMinus B t

/-- Unfolding identity for `bPartialMinus`. -/
theorem bPartialMinus_def (B t : ℝ) : bPartialMinus B t = B / qPartialMinus B t := by
  unfold bPartialMinus; rfl

/-- Transcendental boundary parameter `C_-` for the partial minorant. -/
noncomputable def cPartialMinus (B t : ℝ) : ℝ :=
  genTransLower 1 (t⁻¹ ^ ((3 : ℝ) / 2))
    ((3 / 2) * Real.sqrt 2 * bPartialMinus B t) (epsPartialMinus t) 1

/-- Unfolding identity for `cPartialMinus`. -/
theorem cPartialMinus_def (B t : ℝ) :
    cPartialMinus B t =
      genTransLower 1 (t⁻¹ ^ ((3 : ℝ) / 2))
        ((3 / 2) * Real.sqrt 2 * bPartialMinus B t) (epsPartialMinus t) 1 := by
  unfold cPartialMinus; rfl

/-- Partial lower envelope `y_-(x)` along the boundary layer `y ∈ [√(t⁻¹), t⁻¹]`. -/
noncomputable def yPartialMinus (B t x : ℝ) : ℝ :=
  yDeformed (bPartialMinus B t) (cPartialMinus B t) (epsPartialMinus t) t⁻¹ x

/-- Unfolding identity for `yPartialMinus`. -/
theorem yPartialMinus_def (B t x : ℝ) :
    yPartialMinus B t x =
      yDeformed (bPartialMinus B t) (cPartialMinus B t) (epsPartialMinus t) t⁻¹ x := by
  unfold yPartialMinus; rfl

private lemma partial_min_rpow_at_sqrt_inv {B t : ℝ} (ht0 : 0 < t) :
    (Real.sqrt t⁻¹) ^ (-(3 : ℝ) / 2) = t ^ ((3 : ℝ) / 4) ∧
      (Real.sqrt t⁻¹) ^ (-3 : ℝ) = t ^ ((3 : ℝ) / 2) ∧
      1 - 5 * ((Real.sqrt t⁻¹)⁻¹) ^ 4 + (4 + deltaUpperBound B t) * ((Real.sqrt t⁻¹)⁻¹) ^ 5 =
        1 - 5 * t ^ 2 + (4 + deltaUpperBound B t) * t ^ ((5 : ℝ) / 2) := by
  have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
  have h1 : (Real.sqrt t⁻¹) ^ (-(3 : ℝ) / 2) = t ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htinv_pos.le, Real.inv_rpow ht0.le,
      ← Real.rpow_neg ht0.le]; congr 1; norm_num
  have h2 : (Real.sqrt t⁻¹) ^ (-3 : ℝ) = t ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htinv_pos.le, Real.inv_rpow ht0.le,
      ← Real.rpow_neg ht0.le]; congr 1; norm_num
  have hw_sq : ((Real.sqrt t⁻¹)⁻¹) ^ 2 = t := by
    rw [inv_pow, Real.sq_sqrt htinv_pos.le, inv_inv]
  have h3 : ((Real.sqrt t⁻¹)⁻¹) ^ 4 = t ^ 2 := by
    calc ((Real.sqrt t⁻¹)⁻¹) ^ 4 = (((Real.sqrt t⁻¹)⁻¹) ^ 2) ^ 2 := by ring
      _ = t ^ 2 := by rw [hw_sq]
  have h4 : ((Real.sqrt t⁻¹)⁻¹) ^ 5 = t ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul htinv_pos.le, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
      ← Real.rpow_neg ht0.le]
    congr 1; norm_num
  exact ⟨h1, h2, by rw [h3, h4]⟩

private lemma qPartialMinus_bounds {B t : ℝ} (hB : 0 < B) (ht : t ∈ Ioo (0 : ℝ) (2 / 3)) :
    0 < qPartialMinus B t ∧ qPartialMinus B t < 3 / 2 ∧
      qPartialMinus B t * (1 + epsTildePlus t) / 2 ≤
        (1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4)
          - epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2)) /
          Real.sqrt (1 - 5 * t ^ 2 + 4 * t ^ ((5 : ℝ) / 2)) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := by linarith only [ht.2]
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  obtain ⟨hem_lo, hem_hi⟩ := epsTildeMinus_bounds ht
  obtain ⟨hep_gt, hep_lt⟩ := epsTildePlus_bounds ht
  have hem_pos : 0 < epsTildeMinus t := by linarith only [hem_lo]
  have hep_pos : 0 < epsTildePlus t := by linarith only [hem_lo, hep_gt]
  obtain ⟨hr1, hr2, hr3⟩ := partial_min_rpow_at_sqrt_inv (B := B) ht0
  have hnum_pos : 0 < 1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4) -
      epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2) := by
    have ht32_lt : t ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
    have hem_inv_lt : (epsTildeMinus t)⁻¹ < 5 / 4 := by
      rw [inv_lt_comm₀ hem_pos (by norm_num)]; linarith only [hem_lo]
    have ht32_sq : (t ^ ((3 : ℝ) / 2)) ^ 2 = t ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    have hprod_lt : epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2) < 1 := by
      have h1 : epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2) ≤
          1 * (5 / 4) ^ 2 * t ^ ((3 : ℝ) / 2) :=
        mul_le_mul (mul_le_mul hep_lt.le (pow_le_pow_left₀ (inv_nonneg.mpr hem_pos.le)
          hem_inv_lt.le 2) (sq_nonneg _) zero_le_one) le_rfl (Real.rpow_nonneg ht0.le _)
          (by positivity)
      have ht3_lt : t ^ 3 < (2 / 3) ^ 3 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num)
      nlinarith only [h1, ht32_sq, ht3_lt, Real.rpow_pos_of_pos ht0 ((3 : ℝ) / 2)]
    have hmid : 0 < (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4) :=
      mul_pos (mul_pos (sub_pos.mpr hep_lt) (inv_pos.mpr hem_pos)) (Real.rpow_pos_of_pos ht0 _)
    linarith only [hprod_lt, hmid]
  have hq_eq : qPartialMinus B t =
      2 * (1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4) -
        epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2)) /
      ((1 + epsTildePlus t) *
        Real.sqrt (1 - 5 * t ^ 2 + (4 + deltaUpperBound B t) * t ^ ((5 : ℝ) / 2))) := by
    rw [qPartialMinus_def, qFactor_def, epsPartialMinus_def, slopeFactorM_def, hr1, hr2, hr3]
  have hrad_ge : 1 - 5 * t ^ 2 + 4 * t ^ ((5 : ℝ) / 2) ≤
      1 - 5 * t ^ 2 + (4 + deltaUpperBound B t) * t ^ ((5 : ℝ) / 2) := by
    have hΔ : 0 < deltaUpperBound B t := deltaUpperBound_pos hB ht0 ht1
    have ht52 : 0 < t ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    nlinarith only [hΔ, ht52]
  have hrad0_pos : 0 < 1 - 5 * t ^ 2 + 4 * t ^ ((5 : ℝ) / 2) := by
    set w := Real.sqrt t
    have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
    have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
    have hw_lt : w < 1 := by nlinarith only [ht.2, ht_eq, hw_pos]
    have ht52 : t ^ ((5 : ℝ) / 2) = w ^ 5 := by
      rw [ht_eq, ← Real.rpow_two, ← Real.rpow_mul hw_pos.le]; norm_num
    rw [ht52, ht_eq]
    have hfac : 1 - 5 * (w ^ 2) ^ 2 + 4 * w ^ 5 =
        (1 - w) ^ 2 * (1 + 2 * w + 3 * w ^ 2 + 4 * w ^ 3) := by ring
    rw [hfac]; have h1w : 0 < 1 - w := sub_pos.mpr hw_lt; positivity
  have hq_pos : 0 < qPartialMinus B t := by
    rw [hq_eq]; exact div_pos (by positivity)
      (mul_pos (by linarith only [hep_pos])
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hrad0_pos hrad_ge)))
  have hq_ineq : qPartialMinus B t * (1 + epsTildePlus t) / 2 ≤
      (1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4) -
        epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2)) /
        Real.sqrt (1 - 5 * t ^ 2 + 4 * t ^ ((5 : ℝ) / 2)) := by
    rw [hq_eq]
    have h1ep : 1 + epsTildePlus t ≠ 0 := by linarith only [hep_pos]
    have hcancel : 2 * (1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4) -
        epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2)) /
        ((1 + epsTildePlus t) *
          Real.sqrt (1 - 5 * t ^ 2 + (4 + deltaUpperBound B t) * t ^ ((5 : ℝ) / 2))) *
        (1 + epsTildePlus t) / 2 =
        (1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4) -
          epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2)) /
        Real.sqrt (1 - 5 * t ^ 2 + (4 + deltaUpperBound B t) * t ^ ((5 : ℝ) / 2)) := by
      field_simp
    rw [hcancel]
    exact div_le_div_of_nonneg_left hnum_pos.le (Real.sqrt_pos.mpr hrad0_pos)
      (Real.sqrt_le_sqrt hrad_ge)
  have hq_lt : qPartialMinus B t < 3 / 2 := by
    have hrT : Real.sqrt t⁻¹ ≤ t⁻¹ :=
      (Real.sqrt_le_left (zero_lt_one.trans hT).le).mpr (by nlinarith only [hT])
    have hR0 := residueFunc_partial_min_nonneg ht ⟨le_rfl, hrT⟩
      le_rfl (inv_nonneg.mpr hep_pos.le) hq_pos hq_ineq
    have h0_eq : residueFunc (Real.sqrt t⁻¹) (qPartialMinus B t) 0 (epsTildePlus t) =
        (1 - (qPartialMinus B t * (1 + epsTildePlus t) / 2) ^ 2) * 5 * (Real.sqrt t⁻¹) ^ 4 +
          5 * (qPartialMinus B t * (1 + epsTildePlus t) / 2) ^ 2 := by
      rw [residueFunc_expr]; ring
    rw [h0_eq] at hR0
    have htinv_gt : 3 / 2 < t⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) ht0]; norm_num; exact ht.2
    have hy4_eq : (Real.sqrt t⁻¹) ^ 4 = (t⁻¹) ^ 2 := by
      calc (Real.sqrt t⁻¹) ^ 4 = (Real.sqrt t⁻¹ ^ 2) ^ 2 := by ring
        _ = (t⁻¹) ^ 2 := by rw [Real.sq_sqrt (inv_nonneg.mpr ht0.le)]
    set Y4 := (Real.sqrt t⁻¹) ^ 4
    have hy4_gt : 9 / 4 < Y4 := by
      rw [hy4_eq]; nlinarith only [htinv_gt]
    set Q := qPartialMinus B t * (1 + epsTildePlus t) / 2
    have hQ_lt : Q < 27 / 20 := by
      by_contra hge
      push Not at hge
      have hQ2 : (27 / 20 : ℝ) ^ 2 ≤ Q ^ 2 := by nlinarith only [hge]
      have h1 : (1 - Q ^ 2) * 5 * Y4 ≤ (1 - Q ^ 2) * 5 * (9 / 4) :=
        mul_le_mul_of_nonpos_left hy4_gt.le (by linarith only [hQ2])
      linarith only [hR0, h1, hQ2]
    have h1 : 4 / 5 < epsTildePlus t := by linarith only [hem_lo, hep_gt]
    dsimp [Q] at hQ_lt
    nlinarith only [hQ_lt, h1, hq_pos]
  exact ⟨hq_pos, hq_lt, hq_ineq⟩

/-- For `1 ≤ B` and `t ∈ (0, 2 / 3)`, `1 < (3 / 2) * √2 * bPartialMinus B t`. -/
theorem one_lt_lambdaPartialMinus_of_one_le_B {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ioo (0 : ℝ) (2 / 3)) :
    1 < (3 / 2) * Real.sqrt 2 * bPartialMinus B t := by
  obtain ⟨hq0, hq_lt, _⟩ := qPartialMinus_bounds (zero_lt_one.trans_le hB) ht
  have hb_ge : 2 / 3 ≤ bPartialMinus B t := by
    rw [bPartialMinus_def, le_div_iff₀ hq0]; linarith only [hB, hq_lt]
  have hsqrt : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  nlinarith only [hb_ge, hsqrt]

/-- **Proposition 5.2 (`prop:partial-`)**: For `0 < B`, `t ∈ (0, 2 / 3)`, and
`1 < (3 / 2) * √2 * bPartialMinus B t`, `yPartialMinus B t` satisfies the deformed ODE on `(-∞, 1]`
and bounds `yHeat B t⁻¹` from below whenever `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]`. -/
theorem yPartialMinus_le_yHeat {B t : ℝ} (hB : 0 < B) (ht : t ∈ Ioo (0 : ℝ) (2 / 3))
    (hlam : 1 < (3 / 2) * Real.sqrt 2 * bPartialMinus B t) :
    (∀ x ≤ 1, HasDerivAt (yPartialMinus B t)
      (Real.sqrt 2 * deformedSlope (bPartialMinus B t) (cPartialMinus B t)
        (epsPartialMinus t) (yPartialMinus B t x)) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, yHeat B t⁻¹ x ∈ Icc (Real.sqrt t⁻¹) t⁻¹ →
      yPartialMinus B t x ≤ yHeat B t⁻¹ x) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := by linarith only [ht.2]
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  obtain ⟨hem_lo, _⟩ := epsTildeMinus_bounds ht
  obtain ⟨hep_gt, hep_lt⟩ := epsTildePlus_bounds ht
  have hem_pos : 0 < epsTildeMinus t := by linarith only [hem_lo]
  have hep_pos : 0 < epsTildePlus t := by linarith only [hem_lo, hep_gt]
  obtain ⟨hq0, _, hq_ineq⟩ := qPartialMinus_bounds hB ht
  set q := qPartialMinus B t; set tB := bPartialMinus B t; set C := cPartialMinus B t
  set ep := epsPartialMinus t
  have htB : 0 < tB := by dsimp [tB]; rw [bPartialMinus_def]; exact div_pos hB hq0
  have hep_pos' : 0 < ep := by dsimp [ep]; rw [epsPartialMinus_def]; exact hep_pos
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT (by norm_num)
  have hL : 1 < 1 / (1 : ℝ) * ((3 / 2) * Real.sqrt 2 * tB) := by simpa using hlam
  obtain ⟨hC0, hC_ub, _⟩ := genTransLower_ineq zero_lt_one hZ1 hep_pos hep_lt.le hL
  have hC0' : 0 < C := by dsimp [C]; rw [cPartialMinus_def, epsPartialMinus_def]; exact hC0
  have hC_ub' : C < ep⁻¹ := by
    dsimp [C, ep]; rw [cPartialMinus_def, epsPartialMinus_def]
    rwa [one_div] at hC_ub
  have hεC1 : ep * C < 1 := by
    calc ep * C < ep * ep⁻¹ := mul_lt_mul_of_pos_left hC_ub' hep_pos'
      _ = 1 := mul_inv_cancel₀ hep_pos'.ne'
  have hεCT : ep * C < t⁻¹ ^ ((3 : ℝ) / 2) := hεC1.trans hZ1
  have hyP_fn : yPartialMinus B t = yDeformed tB C ep t⁻¹ := by
    funext x; exact yPartialMinus_def B t x
  refine ⟨fun x hx ↦ by
    rw [hyP_fn]; exact hasDerivAt_yDeformed htB hep_pos' hC0' hεCT hx, ?_⟩
  set r := Real.sqrt t⁻¹
  have hr_gt1 : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hT)
  have hrT : r ≤ t⁻¹ := by
    rw [Real.sqrt_le_left (zero_lt_one.trans hT).le]; nlinarith only [hT]
  set F := deformedSlope tB C ep
  set G : ℝ → ℝ := fun z ↦ B * Real.sqrt (heatPoly z + heatDelta B t⁻¹)
  have hF_cont : ContinuousOn F (Icc r t⁻¹) :=
    (continuousOn_deformedSlope tB C ep).mono fun z hz ↦
      Set.mem_Ioi.mpr (by linarith only [hz.1, hr_gt1])
  have hG_cont : ContinuousOn G (Icc r t⁻¹) :=
    continuousOn_const.mul ((continuous_heatPoly.add continuous_const).sqrt.continuousOn)
  have hF_pos : ∀ z ∈ Icc r t⁻¹, 0 < F z := fun z hz ↦ deformedSlope_pos htB hep_pos' hC0'
    (hεC1.trans (Real.one_lt_rpow (by linarith only [hz.1, hr_gt1]) (by norm_num)))
  have hG_pos : ∀ z ∈ Icc r t⁻¹, 0 < G z := fun z hz ↦ mul_pos hB (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith only [hz.1, hr_gt1]))
      (heatDelta_pos hB hT)))
  have hGF : ∀ z ∈ Icc r t⁻¹, G z ≤ F z := by
    have htB_eq : tB = B / q := by dsimp [tB, q]; rw [bPartialMinus_def]
    refine le_of_sq_deriv_le hrT hG_cont hF_cont
      (fun z hz ↦ (hG_pos z hz).le) (fun z hz ↦ (hF_pos z hz).le) ?_
      (d := fun z ↦ deformedAccel (B / q) C ep z - 5 * B ^ 2 * (z ^ 4 - 1)) ?_ ?_
    · dsimp [G, F]; rw [htB_eq]
      refine deformedSlope_ge_heatDelta_of_q_le hB ht0 ht1 (by linarith only [hr_gt1]) hq0
        hep_pos' ?_
      have hC_le_em : C ≤ (epsTildeMinus t)⁻¹ := by
        have h1 : C ≤ ep⁻¹ := hC_ub'.le
        rw [show ep = epsTildePlus t by dsimp [ep]; exact epsPartialMinus_def t] at h1
        exact h1.trans (inv_anti₀ hem_pos hep_gt.le)
      have hq_eq : q = qFactor B t r ep (epsTildeMinus t)⁻¹ := by
        dsimp [q, r, ep]; rw [qPartialMinus_def]
      rw [hq_eq]
      refine qFactor_anti_C hB ht0 ht1 (by linarith only [hr_gt1]) hep_pos' hC_le_em ?_
      have h1ep : (1 - ep) * r ^ ((3 : ℝ) / 2) ≤ 4 / 5 := by
        have h1 : 1 - ep = (2 - t) * (2 - 3 * t) / 5 * t ^ 3 := by
          dsimp [ep]; rw [epsPartialMinus_def, epsTildePlus_expr]; ring
        have h2 : r ^ ((3 : ℝ) / 2) = t ^ (-(3 : ℝ) / 4) := by
          dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (inv_nonneg.mpr ht0.le),
            Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; congr 1; norm_num
        have h3 : t ^ 3 * t ^ (-(3 : ℝ) / 4) = t ^ ((9 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; norm_num
        rw [h1, h2, mul_assoc, h3]
        have hfac_le : (2 - t) * (2 - 3 * t) / 5 ≤ 4 / 5 := by nlinarith only [ht.1, ht.2]
        have hpow_le : t ^ ((9 : ℝ) / 4) ≤ 1 :=
          Real.rpow_le_one ht0.le (by linarith only [ht.2]) (by norm_num)
        nlinarith only [hfac_le, hpow_le, Real.rpow_nonneg ht0.le ((9 : ℝ) / 4), ht.1, ht.2]
      have h2ep : 4 / 5 ≤ ep * (C + (epsTildeMinus t)⁻¹) := by
        have hep_gt45 : 4 / 5 < ep := by
          dsimp [ep]; rw [epsPartialMinus_def]; linarith only [hem_lo, hep_gt]
        have hem_inv1 : 1 < (epsTildeMinus t)⁻¹ :=
          (one_lt_inv₀ hem_pos).mpr (epsTildeMinus_bounds ht).2
        nlinarith only [hep_gt45, hC0', hem_inv1]
      linarith only [h1ep, h2ep]
    · intro z hz
      have hz_pos : 0 < z := by linarith only [hz.1, hr_gt1]
      have hp_pos : 0 < heatPoly z + heatDelta B t⁻¹ :=
        add_pos_of_nonneg_of_pos
          (heatPoly_nonneg_of_neg_one_le (by linarith only [hz.1, hr_gt1]))
          (heatDelta_pos hB hT)
      have hG2 : HasDerivAt (fun u ↦ G u ^ 2) (5 * B ^ 2 * (z ^ 4 - 1)) z := by
        have hev : (fun u ↦ G u ^ 2) =ᶠ[𝓝 z] fun u ↦ B ^ 2 * (heatPoly u + heatDelta B t⁻¹) := by
          filter_upwards [(continuous_heatPoly.add continuous_const).continuousAt.eventually
            (lt_mem_nhds hp_pos)] with u hu
          have hu' : 0 < heatPoly u + heatDelta B t⁻¹ := hu
          dsimp [G]; rw [mul_pow, Real.sq_sqrt hu'.le]
        refine (((hasDerivAt_heatPoly z).add_const _).const_mul (B ^ 2)).congr_of_eventuallyEq
          hev |>.congr_deriv (by ring)
      rw [← htB_eq]
      exact (hasDerivAt_deformedSlope_sq tB C ep hz_pos).sub hG2
    · intro z hz
      rw [deformedAccel_sub_five_mul (by linarith only [hz.1, hr_gt1]) hq0.ne'
        (by linarith only [hep_pos'])]
      have hC_ub'' : C ≤ (epsTildePlus t)⁻¹ := by
        rw [show epsTildePlus t = ep by dsimp [ep]; exact (epsPartialMinus_def t).symm]
        exact hC_ub'.le
      have hres := residueFunc_partial_min_nonneg ht (Ioo_subset_Icc_self hz) hC0'.le hC_ub''
        hq0 hq_ineq
      have hfac : 0 ≤ 4 * B ^ 2 / (q ^ 2 * (1 + ep) ^ 2) := by positivity
      exact mul_nonneg hfac
        (by rw [residueFunc_expr] at hres; simpa [ep, epsPartialMinus_def] using hres)
  rw [hyP_fn]
  exact firstOrderIVP_backward_comparison_ge hrT hF_cont hG_cont hF_pos hG_pos
    ((continuousOn_yDeformed htB hep_pos' hC0' hεCT).mono Icc_subset_Iic_self)
    (yHeat_isHeatBVP hB hT).1
    ((strictMonoOn_yDeformed htB hep_pos' hC0' hεCT).monotoneOn.mono Icc_subset_Iic_self)
    (yHeat_strictMonoOn hB hT).monotoneOn
    (yDeformed_at_one hep_pos' hC0' (zero_lt_one.trans hT).le) (yHeat_one hB hT)
    (fun x hx _ ↦ hasDerivAt_yDeformed htB hep_pos' hC0' hεCT hx.2.le)
    (fun x hx _ ↦ (yHeat_hasDerivAt hB hT hx).congr_deriv (by dsimp [G]; ring)) hGF

/-- Witness `1 < epsPartialMinus (4 / 5)` showing `t > 2 / 3` leaves the `ε < 1` partial-minorant
regime. -/
theorem one_lt_epsPartialMinus_witness : 1 < epsPartialMinus (4 / 5) := by
  rw [epsPartialMinus_def, epsTildePlus_expr]; norm_num

end Papers.arxiv_2311_04065
