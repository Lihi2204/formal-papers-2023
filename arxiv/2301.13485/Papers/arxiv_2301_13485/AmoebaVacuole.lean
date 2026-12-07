module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13485.AmoebaVacuoleBase

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fig. 2a Balanced Three-Site Trimer Amoeba Vacuole (`φ = -π / 6`)

This module proves boundedness of the complementary component of the complex amoeba of the
balanced three-site trimer at `φ = -π / 6` containing the interior-lattice-point witness
`![0, -Real.log 2]` (for `κ = 1`), and provides the scaling helper used in `GainLossModels.lean`.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Topology
open Complex
open Polynomial (X)

private noncomputable def smallA (v θ : ℝ) : ℂ :=
  -(sTrimer : ℂ) * (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

private noncomputable def smallB (v θ : ℝ) : ℂ :=
  ((1 - sTrimer : ℝ) : ℂ) -
    Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
      ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
    ((1 - sTrimer : ℝ) : ℂ) * ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2

private noncomputable def smallC (v θ : ℝ) : ℂ :=
  ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 3

private noncomputable def smallW (v θ : ℝ) : ℂ :=
  1 - 4 * smallA v θ * smallC v θ / smallB v θ ^ 2

private noncomputable def smallQ (v θ : ℝ) : ℂ :=
  (1 + (smallW v θ) ^ ((2 : ℂ)⁻¹)) / 2

private theorem smallB_spec {v : ℝ} (hv : 0 < v) (hv_le : v ≤ 1 / 100) :
    let c₀ : ℝ := 1 - sTrimer
    let c₁ : ℝ := Real.sqrt 2 * (1 + sTrimer) * v
    let c₂ : ℝ := (1 - sTrimer) * v ^ 2
    (∀ θ : ℝ, ‖smallB v θ‖ ^ 2 = (c₀ - c₂) ^ 2 + c₁ ^ 2 +
        2 * (c₀ + c₂) * c₁ * Real.sin θ + 4 * c₀ * c₂ * Real.sin θ ^ 2) ∧
      ‖smallB v (-Real.pi / 2)‖ = c₀ + c₂ - c₁ ∧
      ‖smallB v (Real.pi / 2)‖ = c₀ + c₂ + c₁ ∧
      ‖smallB v 0‖ ^ 2 = (c₀ - c₂) ^ 2 + c₁ ^ 2 ∧
      (∀ θ : ℝ, 0.39 < ‖smallB v θ‖ ∧ ‖smallB v θ‖ < 0.46) ∧
      (∀ θ : ℝ, ‖smallB v (-Real.pi / 2)‖ ≤ ‖smallB v θ‖) ∧
      (∀ θ : ℝ, ‖smallB v θ‖ ≤ ‖smallB v (Real.pi / 2)‖) ∧
      (‖smallB v (Real.pi / 2)‖ - ‖smallB v 0‖ ≥ 1.8 * v) ∧
      (‖smallB v 0‖ - ‖smallB v (-Real.pi / 2)‖ ≥ 1.8 * v) := by
  intro c₀ c₁ c₂
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv
  have hc₀_bounds : 0.42 < c₀ ∧ c₀ < 0.43 := by
    dsimp only [c₀]; constructor <;> linarith only [hs.1, hs.2]
  have hc₁_bounds : 2.21 * v < c₁ ∧ c₁ < 2.25 * v := by
    dsimp only [c₁]; constructor <;> nlinarith only [hc11.1, hc11.2, hv]
  have hc₂_bounds : 0 < c₂ ∧ c₂ < 0.43 * v ^ 2 := by
    dsimp only [c₂]
    exact ⟨mul_pos h1s_pos hv2_pos, by nlinarith only [hs.1, hv2_pos]⟩
  have hB_normSq : ∀ θ : ℝ, ‖smallB v θ‖ ^ 2 =
      (c₀ - c₂) ^ 2 + c₁ ^ 2 + 2 * (c₀ + c₂) * c₁ * Real.sin θ +
        4 * c₀ * c₂ * Real.sin θ ^ 2 := fun θ ↦ by
    have he1 : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hBe : smallB v θ * Complex.exp (-Complex.I * (θ : ℂ)) =
        (((c₀ - c₂) * Real.cos θ : ℝ) : ℂ) -
          Complex.I * (((c₀ + c₂) * Real.sin θ + c₁ : ℝ) : ℂ) := by
      dsimp only [c₀, c₁, c₂]
      have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [sq, mul_assoc, hexp1, mul_one]
      have hcos_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
          ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hcos_pos : Complex.exp (Complex.I * (θ : ℂ)) =
          ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      calc smallB v θ * Complex.exp (-Complex.I * (θ : ℂ))
          = ((1 - sTrimer : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) -
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) -
              ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 * Complex.exp (-Complex.I * (θ : ℂ))) := by
            rw [smallB]; ring
        _ = ((1 - sTrimer : ℝ) : ℂ) * (((Real.cos θ : ℝ) : ℂ) -
              ((Real.sin θ : ℝ) : ℂ) * Complex.I) -
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
              ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 *
                (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
            rw [hexp1, hexp2, hcos_neg, hcos_pos]; ring
        _ = (((1 - sTrimer - (1 - sTrimer) * v ^ 2) * Real.cos θ : ℝ) : ℂ) -
              Complex.I * ((((1 - sTrimer + (1 - sTrimer) * v ^ 2) * Real.sin θ +
                Real.sqrt 2 * (1 + sTrimer) * v : ℝ) : ℂ)) := by
            push_cast; ring
    have hns : ‖smallB v θ‖ ^ 2 = ‖smallB v θ * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 := by
      rw [norm_mul, he1, mul_one]
    rw [hns, hBe, Complex.sq_norm, Complex.normSq_apply]
    have hre : ((((c₀ - c₂) * Real.cos θ : ℝ) : ℂ) -
        Complex.I * (((c₀ + c₂) * Real.sin θ + c₁ : ℝ) : ℂ)).re =
        (c₀ - c₂) * Real.cos θ := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, sub_self]
    have him : ((((c₀ - c₂) * Real.cos θ : ℝ) : ℂ) -
        Complex.I * (((c₀ + c₂) * Real.sin θ + c₁ : ℝ) : ℂ)).im =
        -((c₀ + c₂) * Real.sin θ + c₁) := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, mul_zero, zero_add, zero_sub]
    rw [hre, him]
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq θ]
    calc ((c₀ - c₂) * Real.cos θ) * ((c₀ - c₂) * Real.cos θ) +
          -((c₀ + c₂) * Real.sin θ + c₁) * -((c₀ + c₂) * Real.sin θ + c₁)
        = (c₀ - c₂) ^ 2 * Real.cos θ ^ 2 + ((c₀ + c₂) * Real.sin θ + c₁) ^ 2 := by ring
      _ = _ := by rw [hcs]; ring
  have hB_neg_pi_2 : ‖smallB v (-Real.pi / 2)‖ = c₀ + c₂ - c₁ := by
    have hsin : Real.sin (-Real.pi / 2) = -1 := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hpos : 0 < c₀ + c₂ - c₁ := by
      linarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.2, hv_le]
    have hsq := hB_normSq (-Real.pi / 2)
    rw [hsin] at hsq
    have hsq2 : ‖smallB v (-Real.pi / 2)‖ ^ 2 = (c₀ + c₂ - c₁) ^ 2 := by
      linarith only [hsq]
    nlinarith only [hpos, hsq2, norm_nonneg (smallB v (-Real.pi / 2))]
  have hB_pi_2 : ‖smallB v (Real.pi / 2)‖ = c₀ + c₂ + c₁ := by
    have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hpos : 0 < c₀ + c₂ + c₁ := by
      linarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.1, hv]
    have hsq := hB_normSq (Real.pi / 2)
    rw [hsin] at hsq
    have hsq2 : ‖smallB v (Real.pi / 2)‖ ^ 2 = (c₀ + c₂ + c₁) ^ 2 := by
      linarith only [hsq]
    nlinarith only [hpos, hsq2, norm_nonneg (smallB v (Real.pi / 2))]
  have hB_0 : ‖smallB v 0‖ ^ 2 = (c₀ - c₂) ^ 2 + c₁ ^ 2 := by
    have hsq := hB_normSq 0
    simp only [Real.sin_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hsq
    exact hsq
  have hB_lo : ∀ θ : ℝ, ‖smallB v (-Real.pi / 2)‖ ≤ ‖smallB v θ‖ := fun θ ↦ by
    have hs1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have hs2 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hdiff : ‖smallB v θ‖ ^ 2 - ‖smallB v (-Real.pi / 2)‖ ^ 2 =
        (1 + Real.sin θ) * (2 * (c₀ + c₂) * c₁ - 4 * c₀ * c₂ * (1 - Real.sin θ)) := by
      rw [hB_normSq θ, hB_neg_pi_2]; ring
    have hfac : 0 ≤ 2 * (c₀ + c₂) * c₁ - 4 * c₀ * c₂ * (1 - Real.sin θ) := by
      have h1 : 1.85 * v ≤ 2 * (c₀ + c₂) * c₁ := by
        nlinarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.1, hv]
      have h2 : 4 * c₀ * c₂ * (1 - Real.sin θ) ≤ 4 * 0.43 * (0.43 * v ^ 2) * 2 := by
        have h4c : 4 * c₀ * c₂ ≤ 4 * 0.43 * (0.43 * v ^ 2) := by
          nlinarith only [hc₀_bounds.1, hc₀_bounds.2, hc₂_bounds.1, hc₂_bounds.2]
        nlinarith only [h4c, hs1, hs2]
      nlinarith only [h1, h2, hv, hv_le]
    have hnonneg : 0 ≤ ‖smallB v θ‖ ^ 2 - ‖smallB v (-Real.pi / 2)‖ ^ 2 := by
      rw [hdiff]; exact mul_nonneg (by linarith only [hs1]) hfac
    nlinarith only [hnonneg, norm_nonneg (smallB v θ), norm_nonneg (smallB v (-Real.pi / 2))]
  have hB_hi : ∀ θ : ℝ, ‖smallB v θ‖ ≤ ‖smallB v (Real.pi / 2)‖ := fun θ ↦ by
    have hs1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have hs2 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hdiff : ‖smallB v (Real.pi / 2)‖ ^ 2 - ‖smallB v θ‖ ^ 2 =
        (1 - Real.sin θ) * (2 * (c₀ + c₂) * c₁ + 4 * c₀ * c₂ * (1 + Real.sin θ)) := by
      rw [hB_normSq θ, hB_pi_2]; ring
    have hfac : 0 ≤ 2 * (c₀ + c₂) * c₁ + 4 * c₀ * c₂ * (1 + Real.sin θ) := by
      have h1 : 0 ≤ 2 * (c₀ + c₂) * c₁ := by
        nlinarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.1, hv]
      have h2 : 0 ≤ 4 * c₀ * c₂ * (1 + Real.sin θ) := by
        have h4c : 0 ≤ 4 * c₀ * c₂ := by
          nlinarith only [hc₀_bounds.1, hc₂_bounds.1]
        exact mul_nonneg h4c (by linarith only [hs1])
      linarith only [h1, h2]
    have hnonneg : 0 ≤ ‖smallB v (Real.pi / 2)‖ ^ 2 - ‖smallB v θ‖ ^ 2 := by
      rw [hdiff]; exact mul_nonneg (by linarith only [hs2]) hfac
    nlinarith only [hnonneg, norm_nonneg (smallB v θ), norm_nonneg (smallB v (Real.pi / 2))]
  have hB_bounds : ∀ θ : ℝ, 0.39 < ‖smallB v θ‖ ∧ ‖smallB v θ‖ < 0.46 := fun θ ↦ by
    have hlo : 0.39 < ‖smallB v (-Real.pi / 2)‖ := by
      rw [hB_neg_pi_2]; nlinarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.2, hv_le]
    have hhi : ‖smallB v (Real.pi / 2)‖ < 0.46 := by
      rw [hB_pi_2]; nlinarith only [hc₀_bounds.2, hc₂_bounds.2, hc₁_bounds.2, hv, hv_le]
    exact ⟨lt_of_lt_of_le hlo (hB_lo θ), lt_of_le_of_lt (hB_hi θ) hhi⟩
  have hB_gap1 : ‖smallB v (Real.pi / 2)‖ - ‖smallB v 0‖ ≥ 1.8 * v := by
    have hdiff : ‖smallB v (Real.pi / 2)‖ ^ 2 - ‖smallB v 0‖ ^ 2 =
        2 * (c₀ + c₂) * c₁ + 4 * c₀ * c₂ := by
      rw [hB_pi_2, hB_0]; ring
    have hsum : ‖smallB v (Real.pi / 2)‖ + ‖smallB v 0‖ < 0.92 := by
      linarith only [(hB_bounds (Real.pi / 2)).2, (hB_bounds 0).2]
    have hge : 1.85 * v ≤ ‖smallB v (Real.pi / 2)‖ ^ 2 - ‖smallB v 0‖ ^ 2 := by
      have h1 : 1.85 * v ≤ 2 * (c₀ + c₂) * c₁ := by
        nlinarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.1, hv]
      have h2 : 0 ≤ 4 * c₀ * c₂ := by nlinarith only [hc₀_bounds.1, hc₂_bounds.1]
      linarith only [hdiff, h1, h2]
    nlinarith only [hge, hsum, hv, norm_nonneg (smallB v (Real.pi / 2)), norm_nonneg (smallB v 0)]
  have hB_gap2 : ‖smallB v 0‖ - ‖smallB v (-Real.pi / 2)‖ ≥ 1.8 * v := by
    have hdiff : ‖smallB v 0‖ ^ 2 - ‖smallB v (-Real.pi / 2)‖ ^ 2 =
        2 * (c₀ + c₂) * c₁ - 4 * c₀ * c₂ := by
      rw [hB_0, hB_neg_pi_2]; ring
    have hsum : ‖smallB v 0‖ + ‖smallB v (-Real.pi / 2)‖ < 0.92 := by
      linarith only [(hB_bounds 0).2, (hB_bounds (-Real.pi / 2)).2]
    have hge : 1.8 * v ≤ ‖smallB v 0‖ ^ 2 - ‖smallB v (-Real.pi / 2)‖ ^ 2 := by
      have h1 : 1.85 * v ≤ 2 * (c₀ + c₂) * c₁ := by
        nlinarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.1, hv]
      have h2 : 4 * c₀ * c₂ ≤ 4 * 0.43 * (0.43 * v ^ 2) := by
        nlinarith only [hc₀_bounds.1, hc₀_bounds.2, hc₂_bounds.1, hc₂_bounds.2]
      nlinarith only [hdiff, h1, h2, hv, hv_le]
    nlinarith only [hge, hsum, hv, norm_nonneg (smallB v 0), norm_nonneg (smallB v (-Real.pi / 2))]
  exact ⟨hB_normSq, hB_neg_pi_2, hB_pi_2, hB_0, hB_bounds, hB_lo, hB_hi, hB_gap1, hB_gap2⟩

private theorem trimer_vacuole_small_roots {v : ℝ} (hv : 0 < v) (hv_le : v ≤ 1 / 100) :
    ∃ (α₁ α₂ : ℝ → ℂ),
      Continuous α₁ ∧ Continuous α₂ ∧
      (∀ θ : ℝ, trimerF1.eval ![α₁ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0) ∧
      (∀ θ : ℝ, trimerF1.eval ![α₂ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0) ∧
      (∀ θ : ℝ, α₁ θ ≠ 0) ∧ (∀ θ : ℝ, α₂ θ ≠ 0) ∧
      (∀ θ : ℝ, ‖α₁ θ‖ = v ^ 3 / (‖smallB v θ‖ * ‖smallQ v θ‖)) ∧
      (∀ θ : ℝ, ‖α₂ θ‖ = ‖smallB v θ‖ * ‖smallQ v θ‖ / (sTrimer * v)) ∧
      (∀ θ : ℝ, 1 - 8 * v ^ 4 ≤ ‖smallQ v θ‖ ∧ ‖smallQ v θ‖ ≤ 1 + 8 * v ^ 4) ∧
      ‖α₁ (Real.pi / 2)‖ ≤ ‖α₁ 0‖ ∧ ‖α₁ 0‖ ≤ ‖α₁ (-Real.pi / 2)‖ ∧
      ‖α₂ (-Real.pi / 2)‖ ≤ ‖α₂ 0‖ ∧ ‖α₂ 0‖ ≤ ‖α₂ (Real.pi / 2)‖ ∧
      ‖α₁ (-Real.pi / 2)‖ < ‖α₂ (-Real.pi / 2)‖ ∧
      trimerPα v = Polynomial.C (smallA v 0) * (X - Polynomial.C (α₁ 0)) *
        (X - Polynomial.C (α₂ 0)) := by
  have hs := sTrimer_bounds
  have hs_pos : 0 < sTrimer := by linarith only [hs.1]
  have ⟨_, _, _, _, hB_bounds, _, _, hB_gap1, hB_gap2⟩ := smallB_spec hv hv_le
  have hB_ne : ∀ θ : ℝ, smallB v θ ≠ 0 := fun θ h0 ↦ by
    have := (hB_bounds θ).1; rw [h0, norm_zero] at this; linarith only [this]
  have hA_ne : ∀ θ : ℝ, smallA v θ ≠ 0 := fun θ ↦ by
    simp [smallA, hs_pos.ne', hv.ne', Complex.exp_ne_zero]
  have hC_ne : ∀ θ : ℝ, smallC v θ ≠ 0 := fun θ ↦ by
    simp [smallC, hv.ne', Complex.exp_ne_zero]
  have hw_bound : ∀ θ : ℝ, ‖4 * smallA v θ * smallC v θ / smallB v θ ^ 2‖ ≤ 16 * v ^ 4 :=
      fun θ ↦ by
    have hA_n : ‖smallA v θ‖ = sTrimer * v := by
      rw [smallA, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hv.le, mul_comm Complex.I (θ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hC_n : ‖smallC v θ‖ = v ^ 3 := by
      rw [smallC, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hA_n, hC_n, norm_pow]
    have hBn := (hB_bounds θ).1
    have hB2 : (0.39 : ℝ) ^ 2 ≤ ‖smallB v θ‖ ^ 2 := by nlinarith only [hBn]
    have hv4 : 0 ≤ v ^ 4 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * (sTrimer * v) * v ^ 3 = 4 * sTrimer * v ^ 4 := by ring
    have h2 : 4 * sTrimer * v ^ 4 ≤ 16 * 0.39 ^ 2 * v ^ 4 := by
      have hsc : 4 * sTrimer ≤ 16 * (0.39 : ℝ) ^ 2 := by linarith only [hs.2]
      exact mul_le_mul_of_nonneg_right hsc hv4
    have h3 : 16 * (0.39 : ℝ) ^ 2 * v ^ 4 ≤ 16 * v ^ 4 * ‖smallB v θ‖ ^ 2 := by
      have : 16 * (0.39 : ℝ) ^ 2 * v ^ 4 = (16 * v ^ 4) * 0.39 ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hB2 (by positivity)
    linarith only [h1, h2, h3]
  have hw_re_pos : ∀ θ : ℝ, 0 < (smallW v θ).re := fun θ ↦ by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (4 * smallA v θ * smallC v θ /
      smallB v θ ^ 2)).trans (hw_bound θ))).2
    rw [smallW, Complex.sub_re, Complex.one_re]
    have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
    have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2]
    linarith only [hre, hv4]
  have hcontA : Continuous (fun θ ↦ smallA v θ) := by unfold smallA; fun_prop
  have hcontB : Continuous (fun θ ↦ smallB v θ) := by unfold smallB; fun_prop
  have hcontC : Continuous (fun θ ↦ smallC v θ) := by unfold smallC; fun_prop
  have hsqrtW_cont : Continuous (fun θ ↦ (smallW v θ) ^ ((2 : ℂ)⁻¹)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    change ContinuousAt (fun t ↦ (smallW v t) ^ ((2 : ℂ)⁻¹)) θ
    have hcontW : Continuous (fun t ↦ smallW v t) := by
      change Continuous (fun t ↦ 1 - 4 * smallA v t * smallC v t / smallB v t ^ 2)
      exact continuous_const.sub (((continuous_const.mul hcontA).mul hcontC).div
        (hcontB.pow 2) (fun t ↦ pow_ne_zero 2 (hB_ne t)))
    exact (_root_.continuousAt_cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hw_re_pos θ)))).comp hcontW.continuousAt
  have hq_re_half : ∀ θ : ℝ, 1 / 2 < (smallQ v θ).re := fun θ ↦ by
    rw [smallQ]
    have hre := cpow_half_re_pos (hw_re_pos θ)
    rw [show (1 + (smallW v θ) ^ ((2 : ℂ)⁻¹)) / 2 =
        (1 + (smallW v θ) ^ ((2 : ℂ)⁻¹)) * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, Complex.one_re]
    linarith only [hre]
  have hq_ne : ∀ θ : ℝ, smallQ v θ ≠ 0 := fun θ h0 ↦ by
    have := hq_re_half θ; rw [h0, Complex.zero_re] at this; linarith only [this]
  have hq_diff : ∀ θ : ℝ, ‖smallQ v θ - 1‖ ≤ 8 * v ^ 4 := fun θ ↦ by
    have hsq : ((smallW v θ) ^ ((2 : ℂ)⁻¹)) ^ 2 = smallW v θ :=
      Complex.cpow_nat_inv_pow _ (by decide)
    have hre1 : 1 < ((smallW v θ) ^ ((2 : ℂ)⁻¹) + 1).re := by
      rw [Complex.add_re, Complex.one_re]; linarith only [cpow_half_re_pos (hw_re_pos θ)]
    have hnorm1 : 1 < ‖(smallW v θ) ^ ((2 : ℂ)⁻¹) + 1‖ :=
      lt_of_lt_of_le hre1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hne1 : (smallW v θ) ^ ((2 : ℂ)⁻¹) + 1 ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm1; linarith only [hnorm1]
    have hid : smallQ v θ - 1 = (smallW v θ - 1) / (2 * ((smallW v θ) ^ ((2 : ℂ)⁻¹) + 1)) := by
      rw [smallQ]
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hne1)
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne1)]
      linear_combination hsq
    have hw1 : ‖smallW v θ - 1‖ ≤ 16 * v ^ 4 := by
      rw [show smallW v θ - 1 = -(4 * smallA v θ * smallC v θ / smallB v θ ^ 2) by
        rw [smallW]; ring, norm_neg]
      exact hw_bound θ
    rw [hid, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith only [hnorm1])]
    nlinarith only [hw1, hnorm1, show (0 : ℝ) ≤ v ^ 4 by positivity]
  have hq_quad : ∀ θ : ℝ, smallQ v θ ^ 2 - smallQ v θ +
      smallA v θ * smallC v θ / smallB v θ ^ 2 = 0 := fun θ ↦ by
    have hsq : ((smallW v θ) ^ ((2 : ℂ)⁻¹)) ^ 2 = smallW v θ :=
      Complex.cpow_nat_inv_pow _ (by decide)
    have : (2 * smallQ v θ - 1) ^ 2 = ((smallW v θ) ^ ((2 : ℂ)⁻¹)) ^ 2 := by
      rw [smallQ]; ring_nf
    rw [hsq, smallW] at this
    linear_combination (1 / 4 : ℂ) * this
  let α₁ : ℝ → ℂ := fun θ ↦ -smallC v θ / (smallB v θ * smallQ v θ)
  let α₂ : ℝ → ℂ := fun θ ↦ -(smallB v θ * smallQ v θ) / smallA v θ
  have hcontQ : Continuous (fun θ ↦ smallQ v θ) := by
    change Continuous (fun θ ↦ (1 + (smallW v θ) ^ ((2 : ℂ)⁻¹)) / 2)
    exact (continuous_const.add hsqrtW_cont).div_const 2
  have hα₁_cont : Continuous α₁ :=
    Continuous.div hcontC.neg (hcontB.mul hcontQ) (fun θ ↦ mul_ne_zero (hB_ne θ) (hq_ne θ))
  have hα₂_cont : Continuous α₂ :=
    Continuous.div (hcontB.mul hcontQ).neg hcontA hA_ne
  have hF_quad : ∀ (θ : ℝ) (z : ℂ),
      trimerF1.eval ![z, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] =
        smallA v θ * z ^ 2 + smallB v θ * z + smallC v θ := fun θ z ↦ by
    rw [trimerF1_def]
    simp only [smallA, smallB, smallC, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hα₁_root : ∀ θ : ℝ,
      trimerF1.eval ![α₁ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0 := fun θ ↦ by
    rw [hF_quad]
    dsimp only [α₁]
    have hsub : smallA v θ * (-smallC v θ / (smallB v θ * smallQ v θ)) ^ 2 +
        smallB v θ * (-smallC v θ / (smallB v θ * smallQ v θ)) + smallC v θ =
        smallC v θ / smallQ v θ ^ 2 *
          (smallQ v θ ^ 2 - smallQ v θ + smallA v θ * smallC v θ / smallB v θ ^ 2) := by
      field_simp [hB_ne θ, hq_ne θ]; ring
    rw [hsub, hq_quad θ, mul_zero]
  have hα₂_root : ∀ θ : ℝ,
      trimerF1.eval ![α₂ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0 := fun θ ↦ by
    rw [hF_quad]
    dsimp only [α₂]
    have hsub : smallA v θ * (-(smallB v θ * smallQ v θ) / smallA v θ) ^ 2 +
        smallB v θ * (-(smallB v θ * smallQ v θ) / smallA v θ) + smallC v θ =
        smallB v θ ^ 2 / smallA v θ *
          (smallQ v θ ^ 2 - smallQ v θ + smallA v θ * smallC v θ / smallB v θ ^ 2) := by
      field_simp [hA_ne θ, hB_ne θ]; ring
    rw [hsub, hq_quad θ, mul_zero]
  have hα₁_ne : ∀ θ : ℝ, α₁ θ ≠ 0 := fun θ ↦
    div_ne_zero (neg_ne_zero.mpr (hC_ne θ)) (mul_ne_zero (hB_ne θ) (hq_ne θ))
  have hα₂_ne : ∀ θ : ℝ, α₂ θ ≠ 0 := fun θ ↦
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hB_ne θ) (hq_ne θ))) (hA_ne θ)
  have hα₁_norm : ∀ θ : ℝ, ‖α₁ θ‖ = v ^ 3 / (‖smallB v θ‖ * ‖smallQ v θ‖) := fun θ ↦ by
    dsimp only [α₁]
    rw [norm_div, norm_neg, norm_mul, show ‖smallC v θ‖ = v ^ 3 by
      rw [smallC, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]]
  have hα₂_norm : ∀ θ : ℝ, ‖α₂ θ‖ = ‖smallB v θ‖ * ‖smallQ v θ‖ / (sTrimer * v) := fun θ ↦ by
    dsimp only [α₂]
    rw [norm_div, norm_neg, norm_mul, show ‖smallA v θ‖ = sTrimer * v by
      rw [smallA, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hv.le, mul_comm Complex.I (θ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one]]
  have hq_norm_bounds : ∀ θ : ℝ, 1 - 8 * v ^ 4 ≤ ‖smallQ v θ‖ ∧ ‖smallQ v θ‖ ≤ 1 + 8 * v ^ 4 :=
      fun θ ↦ by
    have h := abs_le.mp ((abs_norm_sub_norm_le (smallQ v θ) 1).trans (hq_diff θ))
    rw [norm_one] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hv4_small : 8 * v ^ 4 ≤ 0.01 * v := by
    have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
    have hv3 : v ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := by nlinarith only [hv, hv_le, hv2]
    nlinarith only [hv, hv3]
  have hprod1 : ‖smallB v 0‖ * ‖smallQ v 0‖ ≤
      ‖smallB v (Real.pi / 2)‖ * ‖smallQ v (Real.pi / 2)‖ := by
    have hq1 := (hq_norm_bounds (Real.pi / 2)).1
    have hq0 := (hq_norm_bounds 0).2
    have hb0 := (hB_bounds 0).2
    have hgap : ‖smallB v 0‖ + 1.8 * v ≤ ‖smallB v (Real.pi / 2)‖ := by linarith only [hB_gap1]
    have h00 : ‖smallB v 0‖ * ‖smallQ v 0‖ ≤ ‖smallB v 0‖ * (1 + 8 * v ^ 4) :=
      mul_le_mul_of_nonneg_left hq0 (norm_nonneg _)
    have hpi1 : (‖smallB v 0‖ + 1.8 * v) * (1 - 8 * v ^ 4) ≤
        ‖smallB v (Real.pi / 2)‖ * ‖smallQ v (Real.pi / 2)‖ := by
      have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
      have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2]
      exact mul_le_mul hgap hq1 (by linarith only [hv4]) (by positivity)
    have h_t1 : 2 * ‖smallB v 0‖ * (8 * v ^ 4) ≤ 0.92 * (0.01 * v) := by
      have h2b : 0 ≤ 2 * ‖smallB v 0‖ := by positivity
      nlinarith only [h2b, hb0, hv4_small, hv]
    have h_t2 : 1.8 * v * (8 * v ^ 4) ≤ 1.8 * (1 / 100) * (0.01 * v) := by
      nlinarith only [hv, hv_le, hv4_small]
    linarith only [h00, hpi1, h_t1, h_t2, hv]
  have hprod2 : ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ ≤
      ‖smallB v 0‖ * ‖smallQ v 0‖ := by
    have hq0 := (hq_norm_bounds 0).1
    have hq2 := (hq_norm_bounds (-Real.pi / 2)).2
    have hb2 := (hB_bounds (-Real.pi / 2)).2
    have hgap : ‖smallB v (-Real.pi / 2)‖ + 1.8 * v ≤ ‖smallB v 0‖ := by linarith only [hB_gap2]
    have h00 : ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ ≤
        ‖smallB v (-Real.pi / 2)‖ * (1 + 8 * v ^ 4) :=
      mul_le_mul_of_nonneg_left hq2 (norm_nonneg _)
    have hpi1 : (‖smallB v (-Real.pi / 2)‖ + 1.8 * v) * (1 - 8 * v ^ 4) ≤
        ‖smallB v 0‖ * ‖smallQ v 0‖ := by
      have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
      have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2]
      exact mul_le_mul hgap hq0 (by linarith only [hv4]) (by positivity)
    have h_t1 : 2 * ‖smallB v (-Real.pi / 2)‖ * (8 * v ^ 4) ≤ 0.92 * (0.01 * v) := by
      have h2b : 0 ≤ 2 * ‖smallB v (-Real.pi / 2)‖ := by positivity
      nlinarith only [h2b, hb2, hv4_small, hv]
    have h_t2 : 1.8 * v * (8 * v ^ 4) ≤ 1.8 * (1 / 100) * (0.01 * v) := by
      nlinarith only [hv, hv_le, hv4_small]
    linarith only [h00, hpi1, h_t1, h_t2, hv]
  have hq_pos : ∀ θ : ℝ, 0 < ‖smallQ v θ‖ := fun θ ↦ by
    have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
    have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2]
    linarith only [(hq_norm_bounds θ).1, hv4]
  have hα₁_ord : ‖α₁ (Real.pi / 2)‖ ≤ ‖α₁ 0‖ ∧ ‖α₁ 0‖ ≤ ‖α₁ (-Real.pi / 2)‖ := by
    rw [hα₁_norm, hα₁_norm, hα₁_norm]
    exact ⟨div_le_div_of_nonneg_left (by positivity)
        (mul_pos (lt_trans (by norm_num) (hB_bounds 0).1) (hq_pos 0)) hprod1,
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (lt_trans (by norm_num) (hB_bounds (-Real.pi / 2)).1) (hq_pos (-Real.pi / 2)))
        hprod2⟩
  have hα₂_ord : ‖α₂ (-Real.pi / 2)‖ ≤ ‖α₂ 0‖ ∧ ‖α₂ 0‖ ≤ ‖α₂ (Real.pi / 2)‖ := by
    rw [hα₂_norm, hα₂_norm, hα₂_norm]
    exact ⟨div_le_div_of_nonneg_right hprod2 (by positivity),
      div_le_div_of_nonneg_right hprod1 (by positivity)⟩
  have hα₁_lt_α₂ : ‖α₁ (-Real.pi / 2)‖ < ‖α₂ (-Real.pi / 2)‖ := by
    rw [hα₁_norm, hα₂_norm]
    have hb1 := (hB_bounds (-Real.pi / 2)).1
    have hq1 := (hq_norm_bounds (-Real.pi / 2)).1
    have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
    have hv3 : v ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := by nlinarith only [hv, hv_le, hv2]
    have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2]
    have hnum1 : v ^ 3 / (‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖) < 1 := by
      rw [div_lt_one (mul_pos (by linarith only [hb1]) (hq_pos (-Real.pi / 2)))]
      nlinarith only [hb1, hq1, hv3, hv4]
    have hnum2 : 1 < ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ / (sTrimer * v) := by
      rw [one_lt_div (by positivity)]
      have hbq : 0.3 ≤ ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ := by
        nlinarith only [hb1, hq1, hv4]
      nlinarith only [hbq, hs.2, hs_pos, hv, hv_le]
    linarith only [hnum1, hnum2]
  have hP_fac : trimerPα v = Polynomial.C (smallA v 0) * (X - Polynomial.C (α₁ 0)) *
      (X - Polynomial.C (α₂ 0)) := by
    have hsum : smallA v 0 * (α₁ 0 + α₂ 0) = -smallB v 0 := by
      dsimp only [α₁, α₂]
      have hq := hq_quad 0
      have hid : smallA v 0 * (-smallC v 0 / (smallB v 0 * smallQ v 0) +
          -(smallB v 0 * smallQ v 0) / smallA v 0) + smallB v 0 =
          -(smallB v 0 / smallQ v 0) *
            (smallQ v 0 ^ 2 - smallQ v 0 + smallA v 0 * smallC v 0 / smallB v 0 ^ 2) := by
        field_simp [hA_ne 0, hB_ne 0, hq_ne 0]; ring
      rw [hq, mul_zero] at hid
      exact eq_neg_of_add_eq_zero_left hid
    have hprod : smallA v 0 * (α₁ 0 * α₂ 0) = smallC v 0 := by
      dsimp only [α₁, α₂]; field_simp [hA_ne 0, hB_ne 0, hq_ne 0]
    have hA0 : smallA v 0 = -(sTrimer : ℂ) * (v : ℂ) := by simp [smallA]
    have hB0 : smallB v 0 = ((1 - sTrimer : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
        ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 := by simp [smallB]
    have hC0 : smallC v 0 = (v : ℂ) ^ 3 := by simp [smallC]
    calc trimerPα v = Polynomial.C (smallA v 0) * X ^ 2 +
            Polynomial.C (smallB v 0) * X + Polynomial.C (smallC v 0) := by
          rw [trimerPα_def, hA0, hB0, hC0]
      _ = Polynomial.C (smallA v 0) * X ^ 2 -
            Polynomial.C (smallA v 0 * (α₁ 0 + α₂ 0)) * X +
            Polynomial.C (smallA v 0 * (α₁ 0 * α₂ 0)) := by
          rw [hsum, hprod, map_neg, neg_mul, sub_neg_eq_add]
      _ = Polynomial.C (smallA v 0) * (X - Polynomial.C (α₁ 0)) *
            (X - Polynomial.C (α₂ 0)) := by
          simp only [map_add, map_mul]; ring
  exact ⟨α₁, α₂, hα₁_cont, hα₂_cont, hα₁_root, hα₂_root, hα₁_ne, hα₂_ne, hα₁_norm, hα₂_norm,
    hq_norm_bounds, hα₁_ord.1, hα₁_ord.2, hα₂_ord.1, hα₂_ord.2, hα₁_lt_α₂, hP_fac⟩

private theorem trimer_vacuole_no_small_v_homotopy {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hv_le : v ≤ 1 / 100) (hu_10 : u < 10 * v ^ 3)
    (h1_gt : v ^ 3 / (‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖) < u)
    (hn2 : countRootsInDisk (trimerPLam u) v = 1) : False := by
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hs_pos : 0 < sTrimer := by linarith only [hs.1]
  have ⟨hB_normSq, hB_neg_pi_2, _, _, hB_bounds, _, _, _, _⟩ := smallB_spec hv hv_le
  have ⟨_, _, _, _, _, _, _, _, _, _, hq_norm_bounds, _, _, _, _, _, _⟩ :=
    trimer_vacuole_small_roots hv hv_le
  let c₀ : ℝ := 1 - sTrimer
  let c₁ : ℝ := Real.sqrt 2 * (1 + sTrimer) * v
  let c₂ : ℝ := (1 - sTrimer) * v ^ 2
  have hc₀_bounds : 0.42 < c₀ ∧ c₀ < 0.43 := by
    dsimp only [c₀]; constructor <;> linarith only [hs.1, hs.2]
  have hc₁_bounds : 2.21 * v < c₁ ∧ c₁ < 2.25 * v := by
    dsimp only [c₁]; constructor <;> nlinarith only [hc11.1, hc11.2, hv]
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv
  have hc₂_bounds : 0 < c₂ ∧ c₂ < 0.43 * v ^ 2 := by
    dsimp only [c₂]; exact ⟨mul_pos h1s_pos hv2_pos, by nlinarith only [hs.1, hv2_pos]⟩
  have hv2_le : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
  have hv3_le : v ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := by nlinarith only [hv, hv_le, hv2_le]
  have hv4_le : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2_le]
  let P₀ : ℂ[X] := Polynomial.C (-((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)) * X ^ 2 +
    Polynomial.C (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
      Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * X +
    Polynomial.C (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ))
  have hP₀_cnt : countRootsInDisk P₀ v = 0 := by
    let C₀ : ℂ[X] := Polynomial.C (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ))
    have hC₀_cnt : countRootsInDisk C₀ v = 0 := countRootsInDisk_C _ _
    have hrouche : ∀ w : ℂ, ‖w‖ = v → ‖(P₀ - C₀).eval w‖ < ‖C₀.eval w‖ := by
      intro w hw
      have hdiff_eq : (P₀ - C₀).eval w = -((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) * w ^ 2 +
          (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * w := by
        simp only [P₀, C₀, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
      have hdiff_le : ‖(P₀ - C₀).eval w‖ ≤
          (1 - sTrimer) * u * v ^ 2 + (sTrimer * u ^ 2 + 2.25 * u) * v := by
        rw [hdiff_eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hu.le, norm_pow, hw]
        · rw [norm_mul, hw]
          refine mul_le_mul_of_nonneg_right ?_ hv.le
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
              norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
          · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (by linarith only [hc11.1]), Complex.norm_real,
              Real.norm_of_nonneg hu.le]
            exact mul_le_mul_of_nonneg_right hc11.2.le hu.le
      have hC_eq : ‖C₀.eval w‖ = (1 - sTrimer) * u := by
        simp only [C₀, Polynomial.eval_C, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1s_pos.le, Real.norm_of_nonneg hu.le]
      rw [hC_eq]
      have hu_bnd : u ≤ 1e-5 := by nlinarith only [hu_10, hv3_le]
      have h_t1 : (1 - sTrimer) * u * v ^ 2 ≤ 0.43 * (1 / 100) ^ 2 * u := by
        have h1 : (1 - sTrimer) * v ^ 2 ≤ 0.43 * (1 / 100) ^ 2 := by
          nlinarith only [hs.1, hv2_pos, hv2_le]
        have h2 := mul_le_mul_of_nonneg_right h1 hu.le
        linarith only [h2]
      have h_t2 : (sTrimer * u ^ 2 + 2.25 * u) * v ≤ (0.58 * 1e-5 + 2.25) * (1 / 100) * u := by
        have h1 : sTrimer * u ^ 2 + 2.25 * u ≤ (0.58 * 1e-5 + 2.25) * u := by
          nlinarith only [hs.2, hu, hu_bnd]
        have h2 : (sTrimer * u ^ 2 + 2.25 * u) * v ≤ ((0.58 * 1e-5 + 2.25) * u) * (1 / 100) := by
          nlinarith only [h1, hv, hv_le, hu]
        linarith only [h2]
      have h_c0 : 0.42 * u < (1 - sTrimer) * u := by nlinarith only [hs.2, hu]
      linarith only [hdiff_le, h_t1, h_t2, h_c0, hu]
    exact (countRootsInDisk_eq_of_norm_sub_lt hv hrouche).symm.trans hC₀_cnt
  have hP_sub : trimerPLam u = P₀ + X ^ 3 := by
    rw [trimerPLam_def]; dsimp only [P₀]; ring
  have hhom : countRootsInDisk P₀ v = countRootsInDisk (trimerPLam u) v := by
    refine countRootsInDisk_homotopy (D := 3) (by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by
        rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      (by
        rw [hP_sub]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by
          rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      hv fun t ht w hw ↦ ?_
    have hpoly : (Polynomial.C ((1 - t : ℝ) : ℂ) * P₀ +
        Polynomial.C (t : ℂ) * trimerPLam u).eval w = P₀.eval w + (t : ℂ) * w ^ 3 := by
      rw [hP_sub]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      push_cast; ring
    rw [hpoly]
    let θ : ℝ := Complex.arg w
    have hw_exp : w = (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      have harg := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, mul_comm ((Complex.arg w : ℝ) : ℂ) Complex.I] at harg
      exact harg.symm
    have hP0_eq : P₀.eval w = smallB v θ * (u : ℂ) - (sTrimer : ℂ) * (u : ℂ) ^ 2 * w := by
      rw [hw_exp]
      dsimp only [P₀]; rw [smallB]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    intro hzero
    by_cases hsin : -0.95 ≤ Real.sin θ
    · have hB_gap : ‖smallB v θ‖ - ‖smallB v (-Real.pi / 2)‖ ≥ 0.09 * v := by
        have hdiff : ‖smallB v θ‖ ^ 2 - ‖smallB v (-Real.pi / 2)‖ ^ 2 =
            (1 + Real.sin θ) * (2 * (c₀ + c₂) * c₁ - 4 * c₀ * c₂ * (1 - Real.sin θ)) := by
          rw [hB_normSq θ, hB_neg_pi_2]; ring
        have hsin1 : 0.05 ≤ 1 + Real.sin θ := by linarith only [hsin]
        have hsin2 : 1 - Real.sin θ ≤ 2 := by linarith only [Real.neg_one_le_sin θ]
        have hfac : 1.8 * v ≤ 2 * (c₀ + c₂) * c₁ - 4 * c₀ * c₂ * (1 - Real.sin θ) := by
          have h1 : 1.85 * v ≤ 2 * (c₀ + c₂) * c₁ := by
            nlinarith only [hc₀_bounds.1, hc₂_bounds.1, hc₁_bounds.1, hv]
          have h2 : 4 * c₀ * c₂ * (1 - Real.sin θ) ≤ 4 * 0.43 * (0.43 * v ^ 2) * 2 := by
            have h4c : 4 * c₀ * c₂ ≤ 4 * 0.43 * (0.43 * v ^ 2) := by
              nlinarith only [hc₀_bounds.1, hc₀_bounds.2, hc₂_bounds.1, hc₂_bounds.2]
            nlinarith only [h4c, hsin2, Real.sin_le_one θ]
          nlinarith only [h1, h2, hv, hv_le]
        have hge : 0.09 * v ≤ ‖smallB v θ‖ ^ 2 - ‖smallB v (-Real.pi / 2)‖ ^ 2 := by
          rw [hdiff]; nlinarith only [hsin1, hfac, hv]
        have hsum : ‖smallB v θ‖ + ‖smallB v (-Real.pi / 2)‖ < 0.92 := by
          linarith only [(hB_bounds θ).2, (hB_bounds (-Real.pi / 2)).2]
        nlinarith only [hge, hsum, hv, norm_nonneg (smallB v θ),
          norm_nonneg (smallB v (-Real.pi / 2))]
      have hv3_u : v ^ 3 < ‖smallB v (-Real.pi / 2)‖ * (1 + 8 * v ^ 4) * u := by
        have hq_pos : 0 < ‖smallQ v (-Real.pi / 2)‖ := by
          linarith only [(hq_norm_bounds (-Real.pi / 2)).1, hv4_le]
        have h2 : v ^ 3 < u * (‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖) :=
          (div_lt_iff₀ (mul_pos (lt_trans (by norm_num) (hB_bounds (-Real.pi / 2)).1)
            hq_pos)).mp h1_gt
        have hb0 := (hB_bounds (-Real.pi / 2)).1
        have hq2 := (hq_norm_bounds (-Real.pi / 2)).2
        have hprod : ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ ≤
            ‖smallB v (-Real.pi / 2)‖ * (1 + 8 * v ^ 4) :=
          mul_le_mul_of_nonneg_left hq2 (norm_nonneg _)
        nlinarith only [h2, hprod, hu]
      have hB_u : v ^ 3 * (1 + 0.17 * v) < ‖smallB v θ‖ * u := by
        have hBm := (hB_bounds (-Real.pi / 2)).2
        have hposB : 0 < ‖smallB v (-Real.pi / 2)‖ :=
          lt_trans (by norm_num) (hB_bounds (-Real.pi / 2)).1
        have h8 : ‖smallB v (-Real.pi / 2)‖ * (1 + 0.19 * v) ≤
            ‖smallB v (-Real.pi / 2)‖ + 0.09 * v := by nlinarith only [hBm, hv]
        have hlow : ‖smallB v (-Real.pi / 2)‖ * (1 + 0.19 * v) ≤ ‖smallB v θ‖ := by
          linarith only [h8, hB_gap]
        have hprod : ‖smallB v (-Real.pi / 2)‖ * (1 + 0.19 * v) * u ≤ ‖smallB v θ‖ * u :=
          mul_le_mul_of_nonneg_right hlow hu.le
        have hv4_v : v ^ 4 ≤ (1 / 100 : ℝ) ^ 3 * v := by
          nlinarith only [hv, hv_le, hv3_le]
        have hv5_v : v * v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 * v := by
          nlinarith only [hv, hv_le, hv4_le]
        have hcomb : (1 + 0.17 * v) * (1 + 8 * v ^ 4) ≤ 1 + 0.19 * v := by
          have hcomb_eq : (1 + 0.17 * v) * (1 + 8 * v ^ 4) =
              1 + 0.17 * v + 8 * v ^ 4 + 1.36 * (v * v ^ 4) := by ring
          rw [hcomb_eq]; linarith only [hv, hv4_v, hv5_v]
        have hstep1 : v ^ 3 * (1 + 0.17 * v) <
            ‖smallB v (-Real.pi / 2)‖ * (1 + 8 * v ^ 4) * u * (1 + 0.17 * v) :=
          mul_lt_mul_of_pos_right hv3_u (by positivity)
        have hstep2 : ‖smallB v (-Real.pi / 2)‖ * (1 + 8 * v ^ 4) * u * (1 + 0.17 * v) ≤
            ‖smallB v (-Real.pi / 2)‖ * (1 + 0.19 * v) * u := by
          have : ‖smallB v (-Real.pi / 2)‖ * (1 + 8 * v ^ 4) * u * (1 + 0.17 * v) =
              (‖smallB v (-Real.pi / 2)‖ * u) * ((1 + 0.17 * v) * (1 + 8 * v ^ 4)) := by ring
          rw [this]
          have hpu : 0 ≤ ‖smallB v (-Real.pi / 2)‖ * u := mul_nonneg hposB.le hu.le
          exact (mul_le_mul_of_nonneg_left hcomb hpu).trans_eq (by ring)
        linarith only [hstep1, hstep2, hprod]
      have hP0_gt : v ^ 3 < ‖P₀.eval w‖ := by
        rw [hP0_eq]
        have htri : ‖smallB v θ * (u : ℂ)‖ - ‖(sTrimer : ℂ) * (u : ℂ) ^ 2 * w‖ ≤
            ‖smallB v θ * (u : ℂ) - (sTrimer : ℂ) * (u : ℂ) ^ 2 * w‖ :=
          (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
        have hsu2w : ‖(sTrimer : ℂ) * (u : ℂ) ^ 2 * w‖ = sTrimer * u ^ 2 * v := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, hw]
        have hBu : ‖smallB v θ * (u : ℂ)‖ = ‖smallB v θ‖ * u := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
        have hu2_le : u ^ 2 ≤ 100 * v ^ 6 := by nlinarith only [hu, hu_10]
        have hsu2v_le : sTrimer * u ^ 2 * v ≤ 58 * v ^ 7 := by
          have : sTrimer * u ^ 2 * v ≤ 0.58 * (100 * v ^ 6) * v := by
            have h1 : sTrimer * u ^ 2 ≤ 0.58 * (100 * v ^ 6) := by
              nlinarith only [hs.2, hu2_le, hs_pos]
            nlinarith only [h1, hv]
          linarith only [this]
        have hv7 : 58 * v ^ 7 ≤ 0.17 * v ^ 4 := by
          have hv7_eq : v ^ 7 = v ^ 3 * v ^ 4 := by ring
          have hv4_pos : 0 < v ^ 4 := by positivity
          nlinarith only [hv7_eq, hv3_le, hv4_pos]
        have hv4_eq : v ^ 3 * (1 + 0.17 * v) = v ^ 3 + 0.17 * v ^ 4 := by ring
        linarith only [htri, hsu2w, hBu, hB_u, hsu2v_le, hv7, hv4_eq]
      have htw3 : ‖(t : ℂ) * w ^ 3‖ ≤ v ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1, hw]
        exact mul_le_of_le_one_left (by positivity) ht.2
      have heq_norm : ‖P₀.eval w‖ = ‖(t : ℂ) * w ^ 3‖ := by
        rw [eq_neg_of_add_eq_zero_left hzero, norm_neg]
      linarith only [hP0_gt, htw3, heq_norm]
    · push Not at hsin
      have hP0_re : ‖P₀.eval w - ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)‖ ≤
          (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) * u := by
        have hd : P₀.eval w - ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) =
            -((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) * w ^ 2 +
              (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
                Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * w := by
          dsimp only [P₀]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]; ring
        rw [hd]
        have ht1 : ‖-((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) * w ^ 2‖ ≤ 0.43 * v ^ 2 * u := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hu.le, norm_pow, hw]
          have h1 : (1 - sTrimer) * u ≤ 0.43 * u := by nlinarith only [hs.1, hu]
          have h2 := mul_le_mul_of_nonneg_right h1 hv2_pos.le
          linarith only [h2]
        have ht2 : ‖(-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * w‖ ≤
            (5.8 * v ^ 4 + 2.25 * v) * u := by
          rw [norm_mul, hw]
          have hsub : ‖-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)‖ ≤
              (5.8 * v ^ 3 + 2.25) * u := by
            have ht2a : ‖-(sTrimer : ℂ) * (u : ℂ) ^ 2‖ ≤ 5.8 * v ^ 3 * u := by
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
                norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
              have : sTrimer * u ≤ 5.8 * v ^ 3 := by nlinarith only [hs.2, hu_10, hu]
              nlinarith only [this, hu]
            have ht2b : ‖Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)‖ ≤
                2.25 * u := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (by linarith only [hc11.1]), Complex.norm_real,
                Real.norm_of_nonneg hu.le]
              exact mul_le_mul_of_nonneg_right hc11.2.le hu.le
            exact (norm_sub_le _ _).trans ((add_le_add ht2a ht2b).trans_eq (by ring))
          have hmul := mul_le_mul_of_nonneg_right hsub hv.le
          exact hmul.trans_eq (by ring)
        exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
      have hP0_im_le : |(P₀.eval w).im| ≤ 23 * v ^ 4 := by
        have him_c : (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)).im = 0 := by norm_cast
        have h1 : |(P₀.eval w).im| = |(P₀.eval w - ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)).im| := by
          rw [Complex.sub_im, him_c, sub_zero]
        rw [h1]
        have hvb : (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) * u ≤ 23 * v ^ 4 := by
          have h1 : 2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4 ≤ 2.3 * v := by
            nlinarith only [hv, hv_le, hv2_le, hv4_le]
          have h2 : (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) * u ≤ 2.3 * v * (10 * v ^ 3) := by
            have h23u : (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) * u ≤ (2.3 * v) * u :=
              mul_le_mul_of_nonneg_right h1 hu.le
            have h23v : 2.3 * v * u ≤ 2.3 * v * (10 * v ^ 3) :=
              mul_le_mul_of_nonneg_left hu_10.le (by positivity)
            linarith only [h23u, h23v]
          linarith only [h2]
        exact (Complex.abs_im_le_norm _).trans (hP0_re.trans hvb)
      have hw3_im : 0.57 * v ^ 3 < (w ^ 3).im := by
        have hv3c : (v : ℂ) ^ 3 = ((v ^ 3 : ℝ) : ℂ) := by push_cast; rfl
        rw [hw_exp, mul_pow, ← Complex.exp_nat_mul,
          show (3 : ℕ) * (Complex.I * (θ : ℂ)) = ((3 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hv3c]
        have him_e : ((((v ^ 3 : ℝ) : ℂ) * (((Real.cos (3 * θ) : ℝ) : ℂ) +
            ((Real.sin (3 * θ) : ℝ) : ℂ) * Complex.I))).im = v ^ 3 * Real.sin (3 * θ) := by
          simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, zero_add]
        rw [him_e, Real.sin_three_mul]
        have hsin1 : Real.sin θ < -0.95 := hsin
        have hsin2 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
        have h34 : 0.61 < -(3 - 4 * Real.sin θ ^ 2) := by nlinarith only [hsin1, hsin2]
        have h3theta : 0.57 < 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
          nlinarith only [h34, hsin1, hsin2]
        nlinarith only [h3theta, show (0 : ℝ) < v ^ 3 by positivity]
      have him_zero : (P₀.eval w).im + t * (w ^ 3).im = 0 := by
        have := congrArg Complex.im hzero
        simpa [Complex.add_im, Complex.mul_im] using this
      have ht_small : t ≤ 41 * v := by
        have h23 : t * (0.57 * v ^ 3) ≤ 23 * v ^ 4 := by
          have hlo : |(P₀.eval w).im| ≥ -(P₀.eval w).im := neg_le_abs _
          have hpos : t * (0.57 * v ^ 3) ≤ t * (w ^ 3).im :=
            mul_le_mul_of_nonneg_left hw3_im.le ht.1
          linarith only [hlo, hP0_im_le, him_zero, hpos]
        have hv3_pos : 0 < v ^ 3 := by positivity
        have hv4_pos : 0 < v ^ 4 := by positivity
        have hmul : (t - 41 * v) * (0.57 * v ^ 3) ≤ 0 := by
          have : 41 * v * (0.57 * v ^ 3) = 23.37 * v ^ 4 := by ring
          nlinarith only [h23, this, hv4_pos]
        nlinarith only [hmul, hv3_pos]
      have hu_gt : 2.3 * v ^ 3 < u := by
        have hq_pos : 0 < ‖smallQ v (-Real.pi / 2)‖ := by
          linarith only [(hq_norm_bounds (-Real.pi / 2)).1, hv4_le]
        have h2 : v ^ 3 < u * (‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖) :=
          (div_lt_iff₀ (mul_pos (lt_trans (by norm_num) (hB_bounds (-Real.pi / 2)).1)
            hq_pos)).mp h1_gt
        have hprod_lt : ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ < 0.434 := by
          rw [hB_neg_pi_2]
          have hB_lt : c₀ + c₂ - c₁ < 0.43 := by
            nlinarith only [hc₀_bounds.2, hc₁_bounds.1, hc₂_bounds.2, hv, hv_le]
          have hB_nn : 0 ≤ c₀ + c₂ - c₁ := by
            linarith only [hc₀_bounds.1, hc₁_bounds.2, hc₂_bounds.1, hv_le]
          nlinarith only [hB_lt, hB_nn, (hq_norm_bounds (-Real.pi / 2)).2, hv4_le]
        nlinarith only [h2, hprod_lt, hu]
      have hre_P0 : 0.91 * v ^ 3 < (P₀.eval w).re := by
        have hre_c : (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)).re = (1 - sTrimer) * u := by norm_cast
        have habs := (abs_le.mp ((Complex.abs_re_le_norm _).trans hP0_re)).1
        rw [Complex.sub_re, hre_c] at habs
        have hcoeff : 0.42 - (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) ≤
            (1 - sTrimer) - (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) := by
          linarith only [hs.2]
        have hmin : 0.396 ≤ 0.42 - (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4) := by
          linarith only [hv, hv_le, hv2_le, hv4_le]
        have hv3_pos : 0 < v ^ 3 := by positivity
        have hprod : 0.396 * (2.3 * v ^ 3) <
            ((1 - sTrimer) - (2.25 * v + 0.43 * v ^ 2 + 5.8 * v ^ 4)) * u := by
          nlinarith only [hcoeff, hmin, hu_gt, hv3_pos]
        linarith only [habs, hprod, hv3_pos]
      have hre_tw3 : -(0.41 * v ^ 3) ≤ ((t : ℂ) * w ^ 3).re := by
        have hnorm : ‖(t : ℂ) * w ^ 3‖ ≤ 0.41 * v ^ 3 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1, hw]
          have : t * v ^ 3 ≤ 41 * v * v ^ 3 :=
            mul_le_mul_of_nonneg_right ht_small (by positivity)
          have h41 : 41 * v * v ^ 3 ≤ 0.41 * v ^ 3 := by
            have : 41 * v ≤ 0.41 := by linarith only [hv_le]
            exact mul_le_mul_of_nonneg_right this (by positivity)
          linarith only [this, h41]
        exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
      have hre_zero : (P₀.eval w).re + ((t : ℂ) * w ^ 3).re = 0 := by
        have := congrArg Complex.re hzero
        simpa [Complex.add_re] using this
      linarith only [hre_P0, hre_tw3, hre_zero, show (0 : ℝ) < v ^ 3 by positivity]
  rw [← hhom, hP₀_cnt] at hn2
  omega

private theorem trimer_vacuole_no_small_v {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hv_le : v ≤ 1 / 100)
    (hnot : ![Real.log u, Real.log v] ∉ Complex.amoeba trimerF1.polyZeroLocus)
    (hn1 : countRootsInDisk (trimerPα v) u = 1)
    (hn2 : countRootsInDisk (trimerPLam u) v = 1) : False := by
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hs_pos : 0 < sTrimer := by linarith only [hs.1]
  have hA_ne0 : smallA v 0 ≠ 0 := by simp [smallA, hs_pos.ne', hv.ne']
  have ⟨α₁, α₂, hα₁_cont, hα₂_cont, hα₁_root, hα₂_root, hα₁_ne, hα₂_ne,
      hα₁_norm, hα₂_norm, _, hα₁_ord1, hα₁_ord2, hα₂_ord1, hα₂_ord2, hα₁_lt_α₂, hP_fac⟩ :=
    trimer_vacuole_small_roots hv hv_le
  by_cases hband1 : ‖α₁ (Real.pi / 2)‖ ≤ u ∧ u ≤ ‖α₁ (-Real.pi / 2)‖
  · exact hnot (exists_amoeba_of_continuous_root hu hv hα₁_cont hα₁_root hα₁_ne hband1.1 hband1.2)
  by_cases hband2 : ‖α₂ (-Real.pi / 2)‖ ≤ u ∧ u ≤ ‖α₂ (Real.pi / 2)‖
  · exact hnot (exists_amoeba_of_continuous_root hu hv hα₂_cont hα₂_root hα₂_ne hband2.1 hband2.2)
  by_cases h_lo : u < ‖α₁ (Real.pi / 2)‖
  · have hcnt := countRootsInDisk_quad_of_factor hA_ne0 hP_fac u
    have h1 : ¬ ‖α₁ 0‖ < u := by linarith only [h_lo, hα₁_ord1]
    have h2 : ¬ ‖α₂ 0‖ < u := by linarith only [h_lo, hα₁_ord1, hα₁_ord2, hα₁_lt_α₂, hα₂_ord1]
    simp only [h1, ↓reduceIte, h2, add_zero] at hcnt
    omega
  by_cases h_hi : ‖α₂ (Real.pi / 2)‖ < u
  · have hcnt := countRootsInDisk_quad_of_factor hA_ne0 hP_fac u
    have h1 : ‖α₁ 0‖ < u := by linarith only [h_hi, hα₁_ord2, hα₁_lt_α₂, hα₂_ord1, hα₂_ord2]
    have h2 : ‖α₂ 0‖ < u := by linarith only [h_hi, hα₂_ord2]
    simp only [h1, ↓reduceIte, h2] at hcnt
    omega
  have hu_mid : ‖α₁ (-Real.pi / 2)‖ < u ∧ u < ‖α₂ (-Real.pi / 2)‖ := by
    constructor <;> by_contra hle <;> push Not at hle
    · exact hband1 ⟨by linarith only [h_lo], hle⟩
    · exact hband2 ⟨hle, by linarith only [h_hi]⟩
  by_cases hu_big : 50 < u
  · let L : ℂ[X] := Polynomial.C (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * X +
      Polynomial.C (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ))
    have hc₀_pos : 0.42 < 1 - sTrimer := by linarith only [hs.2]
    have hsu_v : sTrimer * u * v < 1 - sTrimer - 2.1 * v := by
      have ⟨_, hB_neg_pi_2, _, _, hB_bounds, _, _, _, _⟩ := smallB_spec hv hv_le
      have ⟨_, _, _, _, _, _, _, _, _, _, hq_norm_bounds, _, _, _, _, _, _⟩ :=
        trimer_vacuole_small_roots hv hv_le
      have h1 : u < ((1 - sTrimer) + (1 - sTrimer) * v ^ 2 -
          Real.sqrt 2 * (1 + sTrimer) * v) * (1 + 8 * v ^ 4) / (sTrimer * v) := by
        calc u < ‖α₂ (-Real.pi / 2)‖ := hu_mid.2
          _ = ‖smallB v (-Real.pi / 2)‖ * ‖smallQ v (-Real.pi / 2)‖ / (sTrimer * v) :=
              hα₂_norm (-Real.pi / 2)
          _ ≤ ((1 - sTrimer) + (1 - sTrimer) * v ^ 2 -
              Real.sqrt 2 * (1 + sTrimer) * v) * (1 + 8 * v ^ 4) / (sTrimer * v) := by
            rw [hB_neg_pi_2]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hq_norm_bounds (-Real.pi / 2)).2 (by
                have hc1 : Real.sqrt 2 * (1 + sTrimer) * v ≤ 2.25 * v :=
                  mul_le_mul_of_nonneg_right hc11.2.le hv.le
                nlinarith only [hc₀_pos, hc1, hv_le])) (by positivity)
      have h2 : sTrimer * u * v < ((1 - sTrimer) + (1 - sTrimer) * v ^ 2 -
          Real.sqrt 2 * (1 + sTrimer) * v) * (1 + 8 * v ^ 4) := by
        rw [lt_div_iff₀ (by positivity)] at h1
        linarith only [h1]
      have hsub : (1 - sTrimer) + (1 - sTrimer) * v ^ 2 - Real.sqrt 2 * (1 + sTrimer) * v ≤
          (1 - sTrimer) + 0.43 * v ^ 2 - 2.21 * v := by
        have h1 : Real.sqrt 2 * (1 + sTrimer) * v ≥ 2.21 * v :=
          mul_le_mul_of_nonneg_right hc11.1.le hv.le
        have h2 : (1 - sTrimer) * v ^ 2 ≤ 0.43 * v ^ 2 := by
          nlinarith only [hs.1, show (0 : ℝ) < v ^ 2 by positivity]
        linarith only [h1, h2]
      have hv2_le : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
      have hv4_le : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by nlinarith only [hv2_le]
      have hv2_v : v ^ 2 ≤ (1 / 100 : ℝ) * v := by nlinarith only [hv, hv_le]
      have hv4_v : v ^ 4 ≤ (1 / 100 : ℝ) ^ 3 * v := by
        have : v ^ 4 ≤ (1 / 100 : ℝ) ^ 2 * v ^ 2 := by
          nlinarith only [hv2_le, show (0 : ℝ) ≤ v ^ 2 by positivity]
        nlinarith only [this, hv2_v]
      have hA_le : (1 - sTrimer) + 0.43 * v ^ 2 - 2.21 * v ≤ (1 - sTrimer) - 2.2 * v := by
        linarith only [hv2_v, hv]
      have hA_bnd : (1 - sTrimer) - 2.2 * v ≤ 0.43 := by linarith only [hs.1, hv]
      have hA_nn : 0 ≤ (1 - sTrimer) - 2.2 * v := by linarith only [hc₀_pos, hv_le]
      have hprod_le : ((1 - sTrimer) + 0.43 * v ^ 2 - 2.21 * v) * (1 + 8 * v ^ 4) <
          1 - sTrimer - 2.1 * v := by
        have h1 : ((1 - sTrimer) + 0.43 * v ^ 2 - 2.21 * v) * (1 + 8 * v ^ 4) ≤
            ((1 - sTrimer) - 2.2 * v) * (1 + 8 * v ^ 4) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
        have h2 : ((1 - sTrimer) - 2.2 * v) * (8 * v ^ 4) ≤
            0.43 * (8 * ((1 / 100 : ℝ) ^ 3 * v)) := by
          nlinarith only [hA_bnd, hA_nn, hv4_v, show (0 : ℝ) ≤ v ^ 4 by positivity]
        linarith only [h1, h2, hv]
      have h3 : ((1 - sTrimer) + (1 - sTrimer) * v ^ 2 - Real.sqrt 2 * (1 + sTrimer) * v) *
          (1 + 8 * v ^ 4) ≤ ((1 - sTrimer) + 0.43 * v ^ 2 - 2.21 * v) * (1 + 8 * v ^ 4) :=
        mul_le_mul_of_nonneg_right hsub (by positivity)
      linarith only [h2, h3, hprod_le]
    have hcoeff_bnd : v * ‖(sTrimer : ℂ) * (u : ℂ) +
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)‖ < 1 - sTrimer - 1.5 * v := by
      have hnsq : ‖(sTrimer : ℂ) * (u : ℂ) +
          Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)‖ =
          Real.sqrt ((sTrimer * u) ^ 2 + (Real.sqrt 2 * (1 + sTrimer)) ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : ((sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)).re = sTrimer * u := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
        have him : ((sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)).im =
            Real.sqrt 2 * (1 + sTrimer) := by
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, one_mul]
        rw [hre, him, ← sq, ← sq]
      have hrhs_pos : 0 < 1 - sTrimer - 1.5 * v := by linarith only [hc₀_pos, hv_le]
      rw [hnsq]
      nth_rw 1 [← Real.sqrt_sq hv.le]
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_lt' hrhs_pos]
      have hmul : v ^ 2 * ((sTrimer * u) ^ 2 + (Real.sqrt 2 * (1 + sTrimer)) ^ 2) =
          (sTrimer * u * v) ^ 2 + (Real.sqrt 2 * (1 + sTrimer) * v) ^ 2 := by ring
      rw [hmul]
      have h1 : (sTrimer * u * v) ^ 2 ≤ (1 - sTrimer - 2.1 * v) ^ 2 := by
        have hnn : 0 ≤ sTrimer * u * v := by positivity
        nlinarith only [hsu_v, hnn]
      have h2 : (Real.sqrt 2 * (1 + sTrimer) * v) ^ 2 ≤ (2.25 * v) ^ 2 := by
        have h11 : Real.sqrt 2 * (1 + sTrimer) * v ≤ 2.25 * v :=
          mul_le_mul_of_nonneg_right hc11.2.le hv.le
        have h0 : 0 ≤ Real.sqrt 2 * (1 + sTrimer) * v := by positivity
        nlinarith only [h11, h0, hv]
      have h3 : (1 - sTrimer - 2.1 * v) ^ 2 + (2.25 * v) ^ 2 < (1 - sTrimer - 1.5 * v) ^ 2 := by
        nlinarith only [hc₀_pos, hv, hv_le]
      linarith only [h1, h2, h3]
    have hL_cnt : countRootsInDisk L v = 0 := by
      let aL : ℂ := -(sTrimer : ℂ) * (u : ℂ) ^ 2 -
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)
      let bL : ℂ := ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)
      have haL : aL ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [aL, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_im, neg_zero, Complex.I_re,
          zero_mul, Complex.I_im, Complex.zero_re] at hre
        rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
        nlinarith only [hre, hs_pos, show (0 : ℝ) < u ^ 2 by positivity]
      have hL_eq : L = Polynomial.C aL * (X - Polynomial.C (-bL / aL)) := by
        rw [mul_sub, ← map_mul, show aL * (-bL / aL) = -bL by field_simp [haL], map_neg,
          sub_neg_eq_add]
      have hr_not : ¬ ‖-bL / aL‖ < v := by
        have ha_eq : aL = -((u : ℂ) * ((sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ))) := by dsimp only [aL]; ring
        have hnorm_a : ‖aL‖ = u * ‖(sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)‖ := by
          rw [ha_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
        have hnorm_b : ‖bL‖ = (1 - sTrimer) * u := by
          dsimp only [bL]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hu.le]
        have hpos_a : 0 < ‖aL‖ := norm_pos_iff.mpr haL
        rw [norm_div, norm_neg, not_lt, le_div_iff₀ hpos_a, hnorm_b, hnorm_a]
        have h2 : v * ‖(sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)‖ < 1 - sTrimer := by
          linarith only [hcoeff_bnd, hv]
        have := mul_le_mul_of_nonneg_right h2.le hu.le
        linarith only [this]
      rw [hL_eq, countRootsInDisk_C_mul_sub haL]
      simp only [hr_not, ↓reduceIte]
    have hrouche : ∀ w : ℂ, ‖w‖ = v → ‖(trimerPLam u - L).eval w‖ < ‖L.eval w‖ := by
      intro w hw
      have hdiff_eq : (trimerPLam u - L).eval w =
          w ^ 3 - ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) * w ^ 2 := by
        rw [trimerPLam_def]
        simp only [L, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
      have hdiff_le : ‖(trimerPLam u - L).eval w‖ ≤ v ^ 3 + 0.43 * u * v ^ 2 := by
        rw [hdiff_eq]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_pow, hw]
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hu.le, norm_pow, hw]
          have h1s : 1 - sTrimer ≤ 0.43 := by linarith only [hs.1]
          have huv2 : 0 ≤ u * v ^ 2 := by positivity
          exact (mul_le_mul_of_nonneg_right h1s huv2).trans_eq' (by ring) |>.trans_eq (by ring)
      have hL_ge : 1.5 * u * v ≤ ‖L.eval w‖ := by
        have hev : L.eval w = (u : ℂ) * ((((1 - sTrimer : ℝ) : ℂ) -
            ((sTrimer : ℂ) * (u : ℂ) +
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)) * w)) := by
          simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_C]; ring
        rw [hev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
        have htri : ‖((1 - sTrimer : ℝ) : ℂ)‖ - ‖((sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)) * w‖ ≤
            ‖((1 - sTrimer : ℝ) : ℂ) - ((sTrimer : ℂ) * (u : ℂ) +
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)) * w‖ :=
          (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
        rw [Complex.norm_real, Real.norm_of_nonneg h1s_pos.le, norm_mul, hw] at htri
        have h1 : 1.5 * v ≤ ‖((1 - sTrimer : ℝ) : ℂ) - ((sTrimer : ℂ) * (u : ℂ) +
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)) * w‖ := by
          linarith only [htri, hcoeff_bnd, mul_comm v
            ‖(sTrimer : ℂ) * (u : ℂ) + Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)‖]
        have := mul_le_mul_of_nonneg_left h1 hu.le
        linarith only [this]
      have hv3 : v ^ 3 ≤ 1 / 10000 * v := by
        have hv2_le : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
        exact mul_le_mul_of_nonneg_right hv2_le hv.le |>.trans_eq' (by ring) |>.trans_eq (by ring)
      have hu_v2 : 0.43 * u * v ^ 2 ≤ 0.0043 * u * v := by
        have : 0.43 * v ^ 2 ≤ 0.0043 * v := by nlinarith only [hv, hv_le]
        nlinarith only [this, hu]
      have huv_big : 1 / 10000 * v + 0.0043 * u * v < 1.5 * u * v := by
        nlinarith only [hu_big, hv]
      linarith only [hdiff_le, hL_ge, hv3, hu_v2, huv_big]
    have heq0 := countRootsInDisk_eq_of_norm_sub_lt hv hrouche
    rw [hL_cnt] at heq0
    omega
  push Not at hu_big
  by_cases hu_10 : 10 * v ^ 3 ≤ u
  · let C₀ : ℂ[X] := Polynomial.C (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ))
    have hC₀_cnt : countRootsInDisk C₀ v = 0 := countRootsInDisk_C _ _
    have hrouche : ∀ w : ℂ, ‖w‖ = v → ‖(trimerPLam u - C₀).eval w‖ < ‖C₀.eval w‖ := by
      intro w hw
      have hdiff_eq : (trimerPLam u - C₀).eval w = w ^ 3 -
          ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) * w ^ 2 +
          (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * w := by
        rw [trimerPLam_def]
        simp only [C₀, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
      have hdiff_le : ‖(trimerPLam u - C₀).eval w‖ ≤
          v ^ 3 + (1 - sTrimer) * u * v ^ 2 + (sTrimer * u ^ 2 + 2.25 * u) * v := by
        rw [hdiff_eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_pow, hw]
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
              Complex.norm_real, Real.norm_of_nonneg hu.le, norm_pow, hw]
        · rw [norm_mul, hw]
          refine mul_le_mul_of_nonneg_right ?_ hv.le
          have := norm_sub_le (-(sTrimer : ℂ) * (u : ℂ) ^ 2)
            (Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ))
          refine this.trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
              norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
          · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (by linarith only [hc11.1]), Complex.norm_real,
              Real.norm_of_nonneg hu.le]
            exact mul_le_mul_of_nonneg_right hc11.2.le hu.le
      have hC_eq : ‖C₀.eval w‖ = (1 - sTrimer) * u := by
        simp only [C₀, Polynomial.eval_C, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1s_pos.le, Real.norm_of_nonneg hu.le]
      rw [hC_eq]
      have h_t1 : v ^ 3 ≤ 0.1 * u := by linarith only [hu_10]
      have h_t2 : (1 - sTrimer) * u * v ^ 2 ≤ 0.0001 * (1 - sTrimer) * u := by
        have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv, hv_le]
        have h1 : (1 - sTrimer) * v ^ 2 ≤ 0.0001 * (1 - sTrimer) :=
          (mul_le_mul_of_nonneg_left hv2 h1s_pos.le).trans_eq (by ring)
        nlinarith only [h1, hu]
      have h_t3 : (sTrimer * u ^ 2 + 2.25 * u) * v ≤ (0.58 * 50 + 2.25) * u * (1 / 100) := by
        have h1 : sTrimer * u ^ 2 ≤ 0.58 * 50 * u := by nlinarith only [hs.2, hu, hu_big]
        have h2 : sTrimer * u ^ 2 + 2.25 * u ≤ (0.58 * 50 + 2.25) * u := by linarith only [h1]
        nlinarith only [h2, hv, hv_le, hu]
      have h_c0 : 0.42 * u < (1 - sTrimer) * u := by nlinarith only [hs.2, hu]
      have h_sum : 0.1 * u + 0.0001 * (1 - sTrimer) * u + (0.58 * 50 + 2.25) * u * (1 / 100) <
          0.42 * u := by
        nlinarith only [hs.1, hu]
      linarith only [hdiff_le, h_t1, h_t2, h_t3, h_c0, h_sum]
    have heq0 := countRootsInDisk_eq_of_norm_sub_lt hv hrouche
    rw [hC₀_cnt] at heq0
    omega
  push Not at hu_10
  exact trimer_vacuole_no_small_v_homotopy hu hv hv_le hu_10
    (by rw [← hα₁_norm (-Real.pi / 2)]; exact hu_mid.1) hn2

private theorem trimer_vacuole_no_mid_v {u v : ℝ} (hu : 0 < u)
    (hv_lo : 1 / 100 ≤ v) (hv_hi : v ≤ 400)
    (hu_out : u ≤ 1e-12 ∨ 1e8 ≤ u)
    (hn1 : countRootsInDisk (trimerPα v) u = 1) : False := by
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hs_pos : 0 < sTrimer := by linarith only [hs.1]
  have hv_pos : 0 < v := by linarith only [hv_lo]
  have hB_bnd : ‖((1 - sTrimer : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
      ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2‖ ≤ 70000 := by
    have h1 : ‖((1 - sTrimer : ℝ) : ℂ)‖ ≤ 0.43 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h1s_pos.le]; linarith only [hs.1]
    have h2 : ‖Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ)‖ ≤ 900 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hc11.1]), Complex.norm_real,
        Real.norm_of_nonneg hv_pos.le]
      nlinarith only [hc11.2, hv_pos, hv_hi]
    have h3 : ‖((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2‖ ≤ 68800 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      have hv2 : v ^ 2 ≤ 400 ^ 2 := by nlinarith only [hv_pos, hv_hi]
      nlinarith only [hs.1, hv2]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
      |>.trans (by norm_num)
  rcases hu_out with hu_lo | hu_hi
  · have hP₀ : countRootsInDisk (Polynomial.C ((v : ℂ) ^ 3)) u = 0 := countRootsInDisk_C _ _
    have hlt : ∀ z : ℂ, ‖z‖ = u → ‖(trimerPα v - Polynomial.C ((v : ℂ) ^ 3)).eval z‖ <
        ‖(Polynomial.C ((v : ℂ) ^ 3)).eval z‖ := fun z hz ↦ by
      have heq : (trimerPα v - Polynomial.C ((v : ℂ) ^ 3)).eval z =
          -(sTrimer : ℂ) * (v : ℂ) * z ^ 2 +
            (((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
              (v : ℂ) - ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z := by
        rw [trimerPα_def]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [heq, Polynomial.eval_C, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      have hsub_le : ‖-(sTrimer : ℂ) * (v : ℂ) * z ^ 2 +
          (((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
            (v : ℂ) - ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z‖ ≤
          sTrimer * v * u ^ 2 + 70000 * u := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hv_pos.le, norm_pow, hz]
        · rw [norm_mul, hz]; exact mul_le_mul_of_nonneg_right hB_bnd hu.le
      have hv2 : (1e-4 : ℝ) ≤ v ^ 2 := by nlinarith only [hv_lo]
      have hv3 : (1e-6 : ℝ) ≤ v ^ 3 := by nlinarith only [hv_lo, hv2]
      have hu2 : u ^ 2 ≤ 1e-24 := by nlinarith only [hu, hu_lo]
      have hsvu2 : sTrimer * v * u ^ 2 ≤ 0.58 * 400 * 1e-24 := by
        have h1 : sTrimer * v ≤ 0.58 * 400 := by nlinarith only [hs.2, hs_pos, hv_pos, hv_hi]
        nlinarith only [h1, hu2, hs_pos, hv_pos]
      have h70 : 70000 * u ≤ 70000 * 1e-12 := by linarith only [hu_lo]
      linarith only [hsub_le, hv3, hsvu2, h70]
    have heq0 := countRootsInDisk_eq_of_norm_sub_lt hu hlt
    rw [hP₀] at heq0; omega
  · have hc2 : -(sTrimer : ℂ) * (v : ℂ) ≠ 0 := by
      simp [hs_pos.ne', hv_pos.ne']
    have hP₀ : countRootsInDisk (Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2) u = 2 := by
      rw [countRootsInDisk_C_mul_X_pow hc2]
      simp [hu]
    have hlt : ∀ z : ℂ, ‖z‖ = u →
        ‖(trimerPα v - Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2).eval z‖ <
        ‖(Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2).eval z‖ := fun z hz ↦ by
      have heq : (trimerPα v - Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2).eval z =
          (((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
            (v : ℂ) - ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z + (v : ℂ) ^ 3 := by
        rw [trimerPα_def]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [heq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hv_pos.le, norm_pow, hz]
      have hsub_le : ‖(((1 - sTrimer : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
          ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z + (v : ℂ) ^ 3‖ ≤
          70000 * u + v ^ 3 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hz]; exact mul_le_mul_of_nonneg_right hB_bnd hu.le
        · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      have hv3 : v ^ 3 ≤ 400 ^ 3 := pow_le_pow_left₀ hv_pos.le hv_hi 3
      have hsv : 0.0057 ≤ sTrimer * v := by nlinarith only [hs.1, hv_lo]
      have h1 : 0.0057 * u ≤ sTrimer * v * u := mul_le_mul_of_nonneg_right hsv hu.le
      have h2 : 0.0057 * u ^ 2 ≤ sTrimer * v * u ^ 2 := by nlinarith only [h1, hu]
      have h3 : 70000 * u + 400 ^ 3 < 0.0057 * u ^ 2 := by nlinarith only [hu_hi]
      linarith only [hsub_le, hv3, h2, h3]
    have heq2 := countRootsInDisk_eq_of_norm_sub_lt hu hlt
    rw [hP₀] at heq2; omega

/-- The complementary component of `Complex.amoeba trimerF1.polyZeroLocus` containing the
basepoint `![0, -Real.log 2]` is nonempty, open, connected, bounded (a genuine amoeba vacuole),
and disjoint from the amoeba. -/
theorem trimerF1_vacuole_bounded :
    let C := connectedComponentIn (Complex.amoeba trimerF1.polyZeroLocus)ᶜ ![0, -Real.log 2]
    ![0, -Real.log 2] ∈ C ∧ IsOpen C ∧ IsConnected C ∧ Bornology.IsBounded C ∧
      C ⊆ (Complex.amoeba trimerF1.polyZeroLocus)ᶜ := by
  intro C
  have hmem0 : ![0, -Real.log 2] ∈ C := mem_connectedComponentIn trimer_basepoint_spec.1
  have hopen_comp : IsOpen (Complex.amoeba trimerF1.polyZeroLocus)ᶜ :=
    (isClosed_amoeba_polyZeroLocus trimerF1).isOpen_compl
  have hopen : IsOpen C := hopen_comp.connectedComponentIn
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr trimer_basepoint_spec.1
  have hsub : C ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 40 := by
    intro x hx
    have hspec := trimer_countRoots_const_on_vacuole hx
    have hx_eq : x = ![Real.log (Real.exp (x 0)), Real.log (Real.exp (x 1))] := by
      ext i; fin_cases i <;> simp [Real.log_exp]
    set u : ℝ := Real.exp (x 0)
    set v : ℝ := Real.exp (x 1)
    have hnot : ![Real.log u, Real.log v] ∉ Complex.amoeba trimerF1.polyZeroLocus := by
      rw [← hx_eq]; exact hspec.1
    have hn1 : countRootsInDisk (trimerPα v) u = 1 := hspec.2.1
    have hn2 : countRootsInDisk (trimerPLam u) v = 1 := hspec.2.2
    have hu_pos : 0 < u := Real.exp_pos (x 0)
    have hv_pos : 0 < v := Real.exp_pos (x 1)
    have hv_hi : v < 400 := by
      by_contra h; push Not at h
      exact trimer_vacuole_no_large_v hu_pos h hnot hn1 hn2
    have hv_lo : 1 / 100 < v := by
      by_contra h; push Not at h
      exact trimer_vacuole_no_small_v hu_pos hv_pos h hnot hn1 hn2
    have hu_lo : 1e-12 < u := by
      by_contra h; push Not at h
      exact trimer_vacuole_no_mid_v hu_pos hv_lo.le hv_hi.le (Or.inl h) hn1
    have hu_hi : u < 1e8 := by
      by_contra h; push Not at h
      exact trimer_vacuole_no_mid_v hu_pos hv_lo.le hv_hi.le (Or.inr h) hn1
    have hexp2_40 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
      rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)]) 40
    have hx0_lo : -40 ≤ x 0 := by
      have hlog : Real.log (Real.exp (-40)) ≤ x 0 := by
        rw [← Real.log_exp (x 0)]
        exact Real.log_le_log (Real.exp_pos _) (by
          have h1 : Real.exp (-40) ≤ (1e-12 : ℝ) := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            norm_num at hexp2_40 ⊢; linarith only [hexp2_40]
          linarith only [h1, hu_lo])
      simpa [Real.log_exp] using hlog
    have hx0_hi : x 0 ≤ 40 := by
      have hlog : x 0 ≤ Real.log (Real.exp 40) := by
        rw [← Real.log_exp (x 0)]
        exact Real.log_le_log hu_pos (by
          have h1 : (1e8 : ℝ) ≤ Real.exp 40 := by norm_num at hexp2_40 ⊢; linarith only [hexp2_40]
          linarith only [h1, hu_hi])
      simpa [Real.log_exp] using hlog
    have hx1_lo : -40 ≤ x 1 := by
      have hlog : Real.log (Real.exp (-40)) ≤ x 1 := by
        rw [← Real.log_exp (x 1)]
        exact Real.log_le_log (Real.exp_pos _) (by
          have h1 : Real.exp (-40) ≤ (1 / 100 : ℝ) := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            norm_num at hexp2_40 ⊢; linarith only [hexp2_40]
          linarith only [h1, hv_lo])
      simpa [Real.log_exp] using hlog
    have hx1_hi : x 1 ≤ 40 := by
      have hlog : x 1 ≤ Real.log (Real.exp 40) := by
        rw [← Real.log_exp (x 1)]
        exact Real.log_le_log hv_pos (by
          have h1 : (400 : ℝ) ≤ Real.exp 40 := by norm_num at hexp2_40 ⊢; linarith only [hexp2_40]
          linarith only [h1, hv_hi])
      simpa [Real.log_exp] using hlog
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    · exact abs_le.mpr ⟨hx0_lo, hx0_hi⟩
    · exact abs_le.mpr ⟨hx1_lo, hx1_hi⟩
  exact ⟨hmem0, hopen, hconn, Metric.isBounded_closedBall.subset hsub,
    connectedComponentIn_subset _ _⟩

end Papers.arxiv_2301_13485

