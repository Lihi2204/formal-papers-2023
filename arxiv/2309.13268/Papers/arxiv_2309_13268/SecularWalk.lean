module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.SpectralWalk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secular-Equation Amplitude Lower Bound for Quantum Walks

This module proves the exact rank-1 secular-equation spectral walk lower bound used by both
Layer 4 (`lem:layer_4_success`, `main.tex:660-688`) and the odd-`t₁` repair of Layer 1
(`lem:layer_1_success`, `main.tex:837-869`) in Guanzhong Li and Lvzhou Li, *Derandomization of
quantum algorithm for triangle finding* (`arXiv:2309.13268`).

## Main results

- `secular_walk_lower_bound`: For a unitary `R` with orthonormal eigenbasis `ψ₀` (eigenvalue `1`),
  conjugate pairs `uP k, uM k` (eigenvalues `e^{±i α_k}`), and a `(-1)`-eigenvector `vPi`, if a
  unit target `t` has symmetric pair weights `‖cP k‖² = ‖cM k‖² = w k / 2`, overlap `⟨ψ₀, t⟩ = √ε`,
  gap `1 - cos(α_k) ≥ 1/5`, and phase concentration `∑ w k (1 + cos α_k) ≤ δ` with `ε ≤ δ ≤ 1/200`,
  then there exists an eigenangle `θ ∈ [2√ε(1 - 21δ), 2√ε(1 + 4δ)]` of `R (I - 2|t⟩⟨t|)` such that
  `|⟨t | (R C)^{t₂} | ψ₀⟩| ≥ |sin((t₂ + 1/2) θ)| - 468 δ` for all `t₂ : ℕ`.
- `secular_walk_rounded_bound`: Corollary giving `|⟨t | (R C)^{t₂} | ψ₀⟩| ≥ 1 - 510 δ` whenever
  `t₂` rounds `π / (4 √ε)` within `4 √ε + 10 δ`.
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

private noncomputable def secSum {m : ℕ} (w α : Fin m → ℝ) (wPi θ : ℝ) : ℝ :=
  ∑ k : Fin m, w k / (Real.cos θ - Real.cos (α k)) + wPi / (1 + Real.cos θ)

private noncomputable def secFun {m : ℕ} (ε : ℝ) (w α : Fin m → ℝ) (wPi θ : ℝ) : ℝ :=
  ε - (1 - Real.cos θ) * secSum w α wPi θ

/-! ### Complex Trigonometric Identities for the Rank-1 Secular Equation -/

private theorem cexp_two_div_one_sub {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (2 : ℂ) / (1 - Complex.exp (Complex.I * (θ : ℂ))) - 1 =
      Complex.I * (((1 + Real.cos θ) / Real.sin θ : ℝ) : ℂ) := by
  have he := cexp_I_mul θ
  have h1ne : (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0
    rw [he] at him
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.zero_im, zero_mul, one_mul,
      zero_add, zero_sub, neg_eq_zero] at him
    exact hsin him
  have hsne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have htr : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [h1ne, hsne]
  rw [he]
  linear_combination (Complex.I) * htr + (Real.sin θ : ℂ) * (1 + (Real.cos θ : ℂ)) * Complex.I_sq

private theorem cexp_pair_sum {α θ : ℝ} (hcos : Real.cos θ ≠ Real.cos α) :
    Complex.exp (Complex.I * (α : ℂ)) /
        (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) +
      Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) - 1 =
      -Complex.I * ((Real.sin θ / (Real.cos θ - Real.cos α) : ℝ) : ℂ) := by
  set ea := Complex.exp (Complex.I * (α : ℂ))
  set ema := Complex.exp (Complex.I * ((-α : ℝ) : ℂ))
  set et := Complex.exp (Complex.I * (θ : ℂ))
  set emt := Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))
  have haa : ea * ema = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have htt : et * emt = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have hca : ea + ema = 2 * (Real.cos α : ℂ) := cexp_add_neg_eq_two_cos α
  have hct : et + emt = 2 * (Real.cos θ : ℂ) := cexp_add_neg_eq_two_cos θ
  have hst : et - emt = 2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [show et = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) from cexp_I_mul θ,
      show emt = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) from cexp_I_mul_neg θ]; ring
  have hprod : (ea - et) * (ema - et) =
      (2 : ℂ) * et * ((Real.cos θ : ℂ) - (Real.cos α : ℂ)) := by
    have h2 : (ea - et) * (ema - et) = et * ((et + emt) - (ea + ema)) := by
      linear_combination haa - htt
    rw [h2, hca, hct]; ring
  have hcne : (Real.cos θ : ℂ) - (Real.cos α : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hcos
  have hprod_ne : (ea - et) * (ema - et) ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hcne
  have hne1 : ea - et ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hne2 : ema - et ≠ 0 := right_ne_zero_of_mul hprod_ne
  rw [Complex.ofReal_div, Complex.ofReal_sub]
  field_simp [hne1, hne2, hcne]
  have hnum : (ea * (ema - et) + ema * (ea - et) - (ea - et) * (ema - et)) =
      -Complex.I * (Real.sin θ : ℂ) * (2 * et) := by
    have h0 : ea * (ema - et) + ema * (ea - et) - (ea - et) * (ema - et) = -et * (et - emt) := by
      linear_combination haa - htt
    rw [h0, hst]; ring
  linear_combination ((Real.cos θ : ℂ) - (Real.cos α : ℂ)) * hnum +
    Complex.I * (Real.sin θ : ℂ) * hprod

private theorem cexp_two_div_one_add {θ : ℝ} (hcos : 1 + Real.cos θ ≠ 0) :
    (2 : ℂ) / (1 + Complex.exp (Complex.I * (θ : ℂ))) - 1 =
      -Complex.I * ((Real.sin θ / (1 + Real.cos θ) : ℝ) : ℂ) := by
  have he := cexp_I_mul θ
  have hcne : (1 : ℂ) + (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h1ne : (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    rw [he] at hre
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero]
      at hre
    exact hcos hre
  have htr : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [h1ne, hcne]
  rw [he]
  linear_combination -htr + (Real.sin θ : ℂ) ^ 2 * Complex.I_sq

private theorem norm_sq_cexp_sub (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ^ 2 =
      2 * (1 - Real.cos (a - b)) := by
  rw [cexp_I_mul a, cexp_I_mul b, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
    zero_mul, sub_zero, mul_zero, one_mul, add_zero, zero_add]
  rw [Real.cos_sub]
  linear_combination Real.cos_sq_add_sin_sq a + Real.cos_sq_add_sin_sq b

private theorem norm_sq_pair_inv {α θ : ℝ} (hcos : Real.cos θ ≠ Real.cos α) :
    (2 * (1 - Real.cos (α - θ)))⁻¹ + (2 * (1 - Real.cos (-α - θ)))⁻¹ =
      (1 - Real.cos α * Real.cos θ) / (Real.cos θ - Real.cos α) ^ 2 := by
  have h1 : 1 - Real.cos (α - θ) = 1 - Real.cos α * Real.cos θ - Real.sin α * Real.sin θ := by
    rw [Real.cos_sub]; ring
  have h2 : 1 - Real.cos (-α - θ) = 1 - Real.cos α * Real.cos θ + Real.sin α * Real.sin θ := by
    rw [show -α - θ = -(α + θ) by ring, Real.cos_neg, Real.cos_add]; ring
  have hprod : (1 - Real.cos (α - θ)) * (1 - Real.cos (-α - θ)) =
      (Real.cos θ - Real.cos α) ^ 2 := by
    rw [h1, h2]
    linear_combination (Real.cos α ^ 2 - 1) * Real.cos_sq_add_sin_sq θ -
      Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq α
  have hne : (Real.cos θ - Real.cos α) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hcos)
  have hne1 : 1 - Real.cos (α - θ) ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hne)
  have hne2 : 1 - Real.cos (-α - θ) ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hne)
  field_simp [hne1, hne2, hne]
  rw [mul_assoc 2, hprod, h1, h2]; ring

private theorem cexp_iter_main_sum (t₂ : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    Complex.exp (Complex.I * (((t₂ : ℝ) * θ : ℝ) : ℂ)) /
        (1 - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) +
      Complex.exp (Complex.I * ((-((t₂ : ℝ) * θ) : ℝ) : ℂ)) /
        (1 - Complex.exp (Complex.I * (θ : ℂ))) =
      ((Real.sin (((t₂ : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) : ℝ) : ℂ) := by
  have hhalf_sub : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [cexp_I_mul, cexp_I_mul_neg]; ring
  have hhalf_prod : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have he_pos : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
      -2 * Complex.I * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
    have hsq : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -hhalf_prod - hsq - Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * hhalf_sub
  have he_neg : 1 - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
      2 * Complex.I * Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
    have hsq : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -hhalf_prod - hsq +
      Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) * hhalf_sub
  have hsne : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsub : Complex.exp (Complex.I * ((((t₂ : ℝ) + 1 / 2) * θ : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((-(((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (((t₂ : ℝ) + 1 / 2) * θ) : ℂ) := by
    rw [cexp_I_mul, cexp_I_mul_neg]; ring
  have hdiv1 : Complex.exp (Complex.I * (((t₂ : ℝ) * θ : ℝ) : ℂ)) /
      (2 * Complex.I * Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ)) =
      Complex.exp (Complex.I * ((((t₂ : ℝ) + 1 / 2) * θ : ℝ) : ℂ)) /
        (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    have hmul : Complex.exp (Complex.I * (((t₂ : ℝ) * θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((((t₂ : ℝ) + 1 / 2) * θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul]; field_simp [h2I, hsne, Complex.exp_ne_zero]
  have hdiv2 : Complex.exp (Complex.I * ((-((t₂ : ℝ) * θ) : ℝ) : ℂ)) /
      (-2 * Complex.I * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ)) =
      -Complex.exp (Complex.I * ((-(((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ)) /
        (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    have hmul : Complex.exp (Complex.I * ((-((t₂ : ℝ) * θ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-(((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul]; field_simp [h2I, hsne, Complex.exp_ne_zero]
  rw [he_pos, he_neg, hdiv1, hdiv2, ← add_div, ← sub_eq_add_neg, hsub, Complex.ofReal_div]
  field_simp [h2I, hsne]

/-! ### Secular Root Existence and Bracket -/

private theorem secSum_bounds {m : ℕ} {ε wPi δ : ℝ} {w α : Fin m → ℝ}
    (hε : 0 ≤ ε) (hw : ∀ k, 0 ≤ w k) (hwPi : 0 ≤ wPi) (hsum : ε + ∑ k, w k + wPi = 1)
    (hgap : ∀ k, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k))
    (hσ : ∑ k, w k * (1 + Real.cos (α k)) ≤ δ)
    (θ : ℝ) (h1c : 1 - Real.cos θ ≤ 1 / 10) :
    (∀ k, (1 : ℝ) / 10 ≤ Real.cos θ - Real.cos (α k)) ∧
    (1 - ε) / 2 ≤ secSum w α wPi θ ∧
    secSum w α wPi θ ≤ (1 - ε) / 2 + 5 * ((1 - Real.cos θ) + δ) := by
  have hdk : ∀ k, (1 : ℝ) / 10 ≤ Real.cos θ - Real.cos (α k) := fun k ↦ by linarith [hgap k]
  have h1c_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h1cp : (1 : ℝ) < 1 + Real.cos θ := by linarith
  have hw_sum : ∑ k, w k + wPi = 1 - ε := by linarith
  have hterm_ge : ∀ k, w k / 2 ≤ w k / (Real.cos θ - Real.cos (α k)) := fun k ↦
    div_le_div_of_nonneg_left (hw k) (by linarith [hdk k])
      (by linarith [Real.cos_le_one θ, Real.neg_one_le_cos (α k)])
  have hterm_le : ∀ k,
      w k / (Real.cos θ - Real.cos (α k)) - w k / 2 ≤
        5 * (w k * (1 - Real.cos θ) + w k * (1 + Real.cos (α k))) := fun k ↦ by
    have hpos : 0 < Real.cos θ - Real.cos (α k) := by linarith [hdk k]
    have hid : w k / (Real.cos θ - Real.cos (α k)) - w k / 2 =
        (w k * (1 - Real.cos θ) + w k * (1 + Real.cos (α k))) /
          (2 * (Real.cos θ - Real.cos (α k))) := by field_simp [hpos.ne']; ring
    rw [hid, div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ 1 + Real.cos (α k) := by linarith [Real.neg_one_le_cos (α k)]
    have hnum : 0 ≤ w k * (1 - Real.cos θ) + w k * (1 + Real.cos (α k)) := by
      nlinarith only [hw k, h1c_nn, h2]
    nlinarith only [hdk k, hnum]
  have hpi_ge : wPi / 2 ≤ wPi / (1 + Real.cos θ) :=
    div_le_div_of_nonneg_left hwPi (by linarith) (by linarith [Real.cos_le_one θ])
  have hpi_le : wPi / (1 + Real.cos θ) - wPi / 2 ≤ 5 * (wPi * (1 - Real.cos θ)) := by
    have hid : wPi / (1 + Real.cos θ) - wPi / 2 =
        wPi * (1 - Real.cos θ) / (2 * (1 + Real.cos θ)) := by
      field_simp [(by linarith : 1 + Real.cos θ ≠ 0)]; ring
    rw [hid, div_le_iff₀ (by linarith)]
    have hnum : 0 ≤ wPi * (1 - Real.cos θ) := mul_nonneg hwPi h1c_nn
    nlinarith only [hnum, h1cp]
  refine ⟨hdk, ?_, ?_⟩
  · unfold secSum
    have h1 : (∑ k, w k) / 2 ≤ ∑ k, w k / (Real.cos θ - Real.cos (α k)) := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ ↦ hterm_ge k
    linarith
  · unfold secSum
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_le k
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul] at h1
    have h2 : (∑ k, w k) * (1 - Real.cos θ) + wPi * (1 - Real.cos θ) ≤ 1 - Real.cos θ := by
      have : ∑ k, w k + wPi ≤ 1 := by linarith only [hsum, hε]
      nlinarith only [h1c_nn, this]
    linarith [h1, hpi_le, hσ, hw_sum, h2]

private theorem secular_angle_bracket {ε δ θ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 200)
    (hεδ : ε ≤ δ) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hlo : 2 * ε / (1 + 40 * δ) ≤ 1 - Real.cos θ)
    (hhi : 1 - Real.cos θ ≤ 2 * ε / (1 - ε)) :
    2 * Real.sqrt ε * (1 - 21 * δ) ≤ θ ∧ θ ≤ 2 * Real.sqrt ε * (1 + 4 * δ) := by
  have h1c_eq := one_sub_cos_eq_two_sin_sq θ
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_pos])
      (by linarith only [hθ_lt, Real.pi_pos])
  have hsin_le_half : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith only [hθ_pos])
  have hsin_ge : θ / 2 - (θ / 2) ^ 3 / 6 ≤ Real.sin (θ / 2) :=
    (Real.sin_gt_sub_cube (by linarith only [hθ_pos] : (0 : ℝ) < θ / 2)).le
  have hu_hi_le : 2 * ε / (1 - ε) ≤ 2 * ε * (1 + 2 * δ) := by
    rw [div_le_iff₀ (by linarith only [hεδ, hδ])]
    have h1 : 1 ≤ (1 + 2 * δ) * (1 - ε) := by nlinarith only [hε, hεδ, hδ]
    nlinarith only [h1, hε]
  constructor
  · have hsq1 : 2 * ε / (1 + 40 * δ) ≤ θ ^ 2 / 2 := by
      nlinarith only [hlo, h1c_eq, hsin_le_half, hsin_pos]
    have h_ineq : 2 * ε * (1 - 21 * δ) ^ 2 ≤ 2 * ε / (1 + 40 * δ) := by
      rw [le_div_iff₀ (by linarith only [hδ0])]
      have hδ2 : δ ^ 2 ≤ δ / 200 := by nlinarith only [hδ0, hδ]
      have hpoly : (1 - 21 * δ) ^ 2 * (1 + 40 * δ) ≤ 1 := by
        have hfac : (1 - 21 * δ) ^ 2 * (1 + 40 * δ) - 1 =
            -δ * (2 + 1239 * δ - 17640 * δ ^ 2) := by ring
        nlinarith only [hfac, hδ0, hδ, hδ2]
      nlinarith only [hε, hpoly]
    have hsq2 : (2 * Real.sqrt ε * (1 - 21 * δ)) ^ 2 ≤ θ ^ 2 := by
      have h_lhs : (2 * Real.sqrt ε * (1 - 21 * δ)) ^ 2 = 4 * ε * (1 - 21 * δ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; ring
      linarith only [h_lhs, h_ineq, hsq1]
    nlinarith only [hsq2, hθ_pos, Real.sqrt_nonneg ε, hδ]
  · have hsin2 : 2 * Real.sin (θ / 2) ^ 2 ≤ 2 * ε * (1 + 2 * δ) := by
      linarith only [hhi, h1c_eq, hu_hi_le]
    have hθ_crude : θ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1 : Real.cos θ ≤ Real.cos 1 :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
          (by linarith only [hθ_lt, Real.pi_pos]) hgt.le
      have hsin1 : (1 : ℝ) / 2 - (1 / 2) ^ 3 / 6 ≤ Real.sin (1 / 2) :=
        (Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)).le
      have hsin1_sq : (23 / 48 : ℝ) ^ 2 ≤ Real.sin (1 / 2) ^ 2 := by nlinarith only [hsin1]
      have hcos1 := one_sub_cos_eq_two_sin_sq 1
      nlinarith only [h1, hsin1_sq, hcos1, hhi, hu_hi_le, hε, hδ0, hεδ, hδ]
    have hsin_ge' : (1 - θ ^ 2 / 24) * (θ / 2) ≤ Real.sin (θ / 2) := by
      nlinarith only [hsin_ge, hθ_pos]
    have hθ_crude2 : θ ^ 2 ≤ 16 * ε := by
      have hfac : (23 / 24 : ℝ) * (θ / 2) ≤ Real.sin (θ / 2) := by
        nlinarith only [hsin_ge', hθ_crude, hθ_pos]
      have hsq : ((23 / 24 : ℝ) * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
        nlinarith only [hfac, hθ_pos]
      nlinarith only [hsin2, hsq, hδ, hε]
    have hfac2 : (1 - 2 * ε / 3) * (θ / 2) ≤ Real.sin (θ / 2) := by
      nlinarith only [hsin_ge', hθ_crude2, hθ_pos]
    have hsq_hi : θ ^ 2 ≤ (2 * Real.sqrt ε * (1 + 4 * δ)) ^ 2 := by
      have h_rhs : (2 * Real.sqrt ε * (1 + 4 * δ)) ^ 2 = 4 * ε * (1 + 4 * δ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; ring
      have h1 : (1 - 2 * ε / 3) ^ 2 * θ ^ 2 ≤ 4 * ε * (1 + 2 * δ) := by
        have hsq : ((1 - 2 * ε / 3) * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
          pow_le_pow_left₀ (by nlinarith only [hθ_pos, hεδ, hδ]) hfac2 2
        nlinarith only [hsin2, hsq]
      have h2 : 1 + 2 * δ ≤ (1 - 2 * ε / 3) ^ 2 * (1 + 4 * δ) ^ 2 := by
        have hlin : 1 + 2 * δ ≤ (1 - 2 * ε / 3) * (1 + 4 * δ) := by
          nlinarith only [hε, hεδ, hδ]
        have hsq : (1 + 2 * δ) ^ 2 ≤ ((1 - 2 * ε / 3) * (1 + 4 * δ)) ^ 2 := by
          nlinarith only [hlin, hδ0]
        nlinarith only [hsq, hδ0]
      have h3 : 0 < (1 - 2 * ε / 3) ^ 2 := by nlinarith only [hεδ, hδ]
      nlinarith only [h_rhs, h1, h2, h3, hε]
    have hnn : 0 ≤ 2 * Real.sqrt ε * (1 + 4 * δ) := by positivity
    nlinarith only [hsq_hi, hθ_pos, hnn]

private theorem secular_root_exists {m : ℕ} {ε wPi δ : ℝ} {w α : Fin m → ℝ}
    (hε : 0 < ε) (hw : ∀ k, 0 ≤ w k) (hwPi : 0 ≤ wPi)
    (hsum : ε + ∑ k, w k + wPi = 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 200) (hεδ : ε ≤ δ)
    (hgap : ∀ k, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k))
    (hσ : ∑ k, w k * (1 + Real.cos (α k)) ≤ δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧
      (∀ k, (1 : ℝ) / 10 ≤ Real.cos θ - Real.cos (α k)) ∧
      secFun ε w α wPi θ = 0 ∧
      2 * Real.sqrt ε * (1 - 21 * δ) ≤ θ ∧
      θ ≤ 2 * Real.sqrt ε * (1 + 4 * δ) ∧
      1 - Real.cos θ ≤ 3 * ε := by
  set u_hi : ℝ := 2 * ε / (1 - ε)
  set u_lo : ℝ := 2 * ε / (1 + 40 * δ)
  have hu_lo_pos : 0 < u_lo := div_pos (by linarith only [hε]) (by linarith only [hδ0])
  have hu_hi_le : u_hi ≤ 3 * ε := by
    rw [div_le_iff₀ (by linarith only [hεδ, hδ])]; nlinarith only [hε, hεδ, hδ]
  have hu_lo_le : u_lo ≤ u_hi :=
    div_le_div_of_nonneg_left (by linarith only [hε]) (by linarith only [hεδ, hδ])
      (by linarith only [hε, hδ0])
  have hu_hi_small : u_hi ≤ 1 / 10 := by linarith only [hu_hi_le, hεδ, hδ]
  set θ_lo : ℝ := Real.arccos (1 - u_lo)
  set θ_hi : ℝ := Real.arccos (1 - u_hi)
  have hcos_lo : Real.cos θ_lo = 1 - u_lo :=
    Real.cos_arccos (by linarith only [hu_lo_le, hu_hi_small]) (by linarith only [hu_lo_pos])
  have hcos_hi : Real.cos θ_hi = 1 - u_hi :=
    Real.cos_arccos (by linarith only [hu_hi_small]) (by linarith only [hu_lo_pos, hu_lo_le])
  have hθ_lo_pos : 0 < θ_lo := by
    have h0 := Real.arccos_nonneg (1 - u_lo)
    by_contra hle; push Not at hle
    have h0' : θ_lo = 0 := le_antisymm hle h0
    rw [h0', Real.cos_zero] at hcos_lo; linarith only [hcos_lo, hu_lo_pos]
  have hθ_le : θ_lo ≤ θ_hi := Real.arccos_le_arccos (by linarith only [hu_lo_le])
  have hθ_hi_lt : θ_hi < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith only [hu_hi_small])
      (by linarith only [hu_lo_pos, hu_lo_le])
  have hf_lo : 0 ≤ secFun ε w α wPi θ_lo := by
    have hb := secSum_bounds hε.le hw hwPi hsum hgap hσ θ_lo
      (by linarith only [hcos_lo, hu_lo_le, hu_hi_small])
    unfold secFun
    have h1 : secSum w α wPi θ_lo ≤ (1 + 40 * δ) / 2 := by
      linarith only [hb.2.2, hcos_lo, hu_lo_le, hu_hi_le, hε, hεδ]
    have h2 : (1 - Real.cos θ_lo) * secSum w α wPi θ_lo ≤ u_lo * ((1 + 40 * δ) / 2) := by
      rw [hcos_lo]; nlinarith only [h1, hu_lo_pos]
    have h3 : u_lo * ((1 + 40 * δ) / 2) = ε := by
      simp only [u_lo]; field_simp [(by linarith only [hδ0] : (1 : ℝ) + 40 * δ ≠ 0)]
    linarith only [h2, h3]
  have hf_hi : secFun ε w α wPi θ_hi ≤ 0 := by
    have hb := secSum_bounds hε.le hw hwPi hsum hgap hσ θ_hi
      (by linarith only [hcos_hi, hu_hi_small])
    unfold secFun
    have h1 : u_hi * ((1 - ε) / 2) ≤ (1 - Real.cos θ_hi) * secSum w α wPi θ_hi := by
      rw [hcos_hi]; nlinarith only [hb.2.1, hu_lo_pos, hu_lo_le]
    have h2 : u_hi * ((1 - ε) / 2) = ε := by
      simp only [u_hi]; field_simp [(by linarith only [hεδ, hδ] : (1 : ℝ) - ε ≠ 0)]
    linarith only [h1, h2]
  have hf_cont : ContinuousOn (secFun ε w α wPi) (Set.Icc θ_lo θ_hi) := by
    have hcos_mono : ∀ x ∈ Set.Icc θ_lo θ_hi, 1 - Real.cos x ≤ 1 / 10 := fun x hx ↦ by
      have hge : Real.cos θ_hi ≤ Real.cos x :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_trans hθ_lo_pos.le hx.1)
          (le_trans hθ_hi_lt.le (by linarith only [Real.pi_pos])) hx.2
      linarith only [hge, hcos_hi, hu_hi_small]
    have hsum_cont : ContinuousOn (secSum w α wPi) (Set.Icc θ_lo θ_hi) := by
      unfold secSum
      apply ContinuousOn.add
      · have hterm_c : ∀ k : Fin m, ContinuousOn (fun x ↦ w k / (Real.cos x - Real.cos (α k)))
            (Set.Icc θ_lo θ_hi) := fun k ↦
          continuousOn_const.div (Real.continuous_cos.continuousOn.sub continuousOn_const)
            (fun x hx ↦ by linarith only [hgap k, hcos_mono x hx])
        refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
        · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc θ_lo θ_hi))
        · intro a s ha ih
          exact ((hterm_c a).add ih).congr fun x _ ↦ by
            simp only [Finset.sum_insert ha, Pi.add_apply]
      · exact continuousOn_const.div (continuousOn_const.add Real.continuous_cos.continuousOn)
          (fun x hx ↦ by linarith only [hcos_mono x hx])
    unfold secFun
    exact continuousOn_const.sub
      ((continuousOn_const.sub Real.continuous_cos.continuousOn).mul hsum_cont)
  obtain ⟨θ, hθ_mem, hθ_zero⟩ := intermediate_value_Icc' hθ_le hf_cont ⟨hf_hi, hf_lo⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθ_lo_pos hθ_mem.1
  have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_lt hθ_mem.2 hθ_hi_lt
  have hcos_ge : 1 - u_hi ≤ Real.cos θ := by
    rw [← hcos_hi]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le
      (le_trans hθ_hi_lt.le (by linarith only [Real.pi_pos])) hθ_mem.2
  have hcos_le : Real.cos θ ≤ 1 - u_lo := by
    rw [← hcos_lo]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_lo_pos.le
      (le_trans hθ_lt.le (by linarith only [Real.pi_pos])) hθ_mem.1
  have h1c_le : 1 - Real.cos θ ≤ 3 * ε := by linarith only [hcos_ge, hu_hi_le]
  have hdk : ∀ k, (1 : ℝ) / 10 ≤ Real.cos θ - Real.cos (α k) :=
    (secSum_bounds hε.le hw hwPi hsum hgap hσ θ (by linarith only [h1c_le, hεδ, hδ])).1
  have hbr := secular_angle_bracket hε hδ0 hδ hεδ hθ_pos hθ_lt
    (by linarith only [hcos_le]) (by linarith only [hcos_ge])
  exact ⟨θ, hθ_pos, hθ_lt, hdk, hθ_zero, hbr.1, hbr.2, h1c_le⟩

/-! ### Factored Secular Eigenvector and Norm Bounds -/

private structure SecularBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℕ) where
  R : E ≃ₗᵢ[ℂ] E
  ψ₀ : E
  t : E
  uP : Fin m → E
  uM : Fin m → E
  vPi : E
  ε : ℝ
  w : Fin m → ℝ
  α : Fin m → ℝ
  cP : Fin m → ℂ
  cM : Fin m → ℂ
  hψ₀ : ‖ψ₀‖ = 1
  ht : ‖t‖ = 1
  hRψ : R ψ₀ = ψ₀
  hRuP : ∀ k, R (uP k) = Complex.exp (Complex.I * (α k : ℂ)) • uP k
  hRuM : ∀ k, R (uM k) = Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) • uM k
  hRvPi : R vPi = -vPi
  huP_norm : ∀ k, ‖uP k‖ = 1
  huM_norm : ∀ k, ‖uM k‖ = 1
  hψ_uP : ∀ k, ⟪ψ₀, uP k⟫_ℂ = 0
  hψ_uM : ∀ k, ⟪ψ₀, uM k⟫_ℂ = 0
  hψ_vPi : ⟪ψ₀, vPi⟫_ℂ = 0
  huP_uP : ∀ j k, j ≠ k → ⟪uP j, uP k⟫_ℂ = 0
  huM_uM : ∀ j k, j ≠ k → ⟪uM j, uM k⟫_ℂ = 0
  huP_uM : ∀ j k, ⟪uP j, uM k⟫_ℂ = 0
  huP_vPi : ∀ k, ⟪uP k, vPi⟫_ℂ = 0
  huM_vPi : ∀ k, ⟪uM k, vPi⟫_ℂ = 0
  ht_decomp : t = (Real.sqrt ε : ℂ) • ψ₀ + ∑ k, (cP k • uP k + cM k • uM k) + vPi
  hcP : ∀ k, ‖cP k‖ ^ 2 = w k / 2
  hcM : ∀ k, ‖cM k‖ ^ 2 = w k / 2
  hε : 0 < ε

private noncomputable def SecularBasis.secVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (B : SecularBasis (E := E) m) (φ : ℝ) : E :=
  ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ)) • B.ψ₀ +
  ∑ k,
    (((Complex.exp (Complex.I * (B.α k : ℂ)) /
        (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))) * B.cP k) •
        B.uP k +
     ((Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))) *
        B.cM k) • B.uM k) +
  ((1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹) • B.vPi

private theorem SecularBasis.inner_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (B : SecularBasis (E := E) m)
    (a₀ b₀ : ℂ) (aP aM bP bM : Fin m → ℂ) (av bv : ℂ) :
    ⟪a₀ • B.ψ₀ + ∑ k, (aP k • B.uP k + aM k • B.uM k) + av • B.vPi,
     b₀ • B.ψ₀ + ∑ k, (bP k • B.uP k + bM k • B.uM k) + bv • B.vPi⟫_ℂ =
    starRingEnd ℂ a₀ * b₀ + ∑ k, (starRingEnd ℂ (aP k) * bP k + starRingEnd ℂ (aM k) * bM k) +
      starRingEnd ℂ av * bv * ((‖B.vPi‖ ^ 2 : ℝ) : ℂ) := by
  have huP_ψ : ∀ k, ⟪B.uP k, B.ψ₀⟫_ℂ = 0 := fun k ↦ by rw [← inner_conj_symm, B.hψ_uP k, map_zero]
  have huM_ψ : ∀ k, ⟪B.uM k, B.ψ₀⟫_ℂ = 0 := fun k ↦ by rw [← inner_conj_symm, B.hψ_uM k, map_zero]
  have hvPi_ψ : ⟪B.vPi, B.ψ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, B.hψ_vPi, map_zero]
  have huM_uP : ∀ j k, ⟪B.uM j, B.uP k⟫_ℂ = 0 := fun j k ↦ by
    rw [← inner_conj_symm, B.huP_uM k j, map_zero]
  have hvPi_uP : ∀ k, ⟪B.vPi, B.uP k⟫_ℂ = 0 := fun k ↦ by
    rw [← inner_conj_symm, B.huP_vPi k, map_zero]
  have hvPi_uM : ∀ k, ⟪B.vPi, B.uM k⟫_ℂ = 0 := fun k ↦ by
    rw [← inner_conj_symm, B.huM_vPi k, map_zero]
  have hPP : ∑ k : Fin m, bP k * ∑ j : Fin m, starRingEnd ℂ (aP j) * ⟪B.uP j, B.uP k⟫_ℂ =
      ∑ k : Fin m, starRingEnd ℂ (aP k) * bP k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, B.huP_norm k]; simp [mul_comm]
    · intro j _ hjk; rw [B.huP_uP j k hjk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hMM : ∑ k : Fin m, bM k * ∑ j : Fin m, starRingEnd ℂ (aM j) * ⟪B.uM j, B.uM k⟫_ℂ =
      ∑ k : Fin m, starRingEnd ℂ (aM k) * bM k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, B.huM_norm k]; simp [mul_comm]
    · intro j _ hjk; rw [B.huM_uM j k hjk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, B.hψ_uP, B.hψ_uM, B.hψ_vPi, huP_ψ, huM_ψ, hvPi_ψ, B.huP_uM, huM_uP,
    B.huP_vPi, B.huM_vPi, hvPi_uP, hvPi_uM, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, inner_self_eq_norm_sq_to_K, B.hψ₀, Complex.ofReal_pow]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hPP, hMM,
    show (RCLike.ofReal (K := ℂ) (1 : ℝ)) = 1 from map_one _, one_pow, mul_one,
    show (RCLike.ofReal (K := ℂ) ‖B.vPi‖) = (‖B.vPi‖ : ℂ) from rfl]
  ring

private theorem SecularBasis.sum_w {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (B : SecularBasis (E := E) m) :
    B.ε + ∑ k, B.w k + ‖B.vPi‖ ^ 2 = 1 := by
  have h1 := B.inner_basis (Real.sqrt B.ε : ℂ) (Real.sqrt B.ε : ℂ) B.cP B.cM B.cP B.cM 1 1
  simp only [one_smul, ← B.ht_decomp, inner_self_eq_norm_sq_to_K, B.ht, one_pow,
    map_one, one_mul] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.one_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re] at hre
  have hc0 : (starRingEnd ℂ (Real.sqrt B.ε : ℂ) * (Real.sqrt B.ε : ℂ)).re = B.ε := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt B.hε.le]
  have hck : ∀ k, (starRingEnd ℂ (B.cP k) * B.cP k).re + (starRingEnd ℂ (B.cM k) * B.cM k).re =
      B.w k := fun k ↦ by
    rw [Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re, B.hcP k, B.hcM k]; ring
  rw [hc0, Finset.sum_congr rfl fun k _ ↦ hck k] at hre
  linarith only [hre]

private theorem SecularBasis.secVec_two_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (B : SecularBasis (E := E) m) {θ φ : ℝ}
    (hcosφ : Real.cos φ = Real.cos θ) (hsinφ : Real.sin φ ≠ 0)
    (hcosφ_ne : ∀ k, Real.cos φ ≠ Real.cos (B.α k)) (h1cpφ : 1 + Real.cos φ ≠ 0)
    (hsec0 : secFun B.ε B.w B.α (‖B.vPi‖ ^ 2) θ = 0) :
    2 * ⟪B.t, B.secVec φ⟫_ℂ = 1 := by
  have hi := B.inner_basis (Real.sqrt B.ε : ℂ)
    ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ)) B.cP B.cM
    (fun k ↦ Complex.exp (Complex.I * (B.α k : ℂ)) /
      (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k)
    (fun k ↦ Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
      (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cM k)
    1 ((1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹)
  simp only [one_smul, ← B.ht_decomp, map_one, one_mul] at hi
  have hsumC : (B.ε : ℂ) + ∑ k, (B.w k : ℂ) + ((‖B.vPi‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast B.sum_w
  have hc0 : starRingEnd ℂ (Real.sqrt B.ε : ℂ) * ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ *
      (Real.sqrt B.ε : ℂ)) = (B.ε : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ := by
    rw [Complex.conj_ofReal]
    have hsq : (Real.sqrt B.ε : ℂ) * (Real.sqrt B.ε : ℂ) = (B.ε : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt B.hε.le
    linear_combination (1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * hsq
  have hck : ∀ k, starRingEnd ℂ (B.cP k) * (Complex.exp (Complex.I * (B.α k : ℂ)) /
        (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k) +
      starRingEnd ℂ (B.cM k) * (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
          B.cM k) =
      (B.w k : ℂ) / 2 *
        (Complex.exp (Complex.I * (B.α k : ℂ)) /
          (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) +
         Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))) := by
    intro k
    have hp : starRingEnd ℂ (B.cP k) * B.cP k = (B.w k : ℂ) / 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, B.hcP k, Complex.ofReal_div,
        Complex.ofReal_ofNat]
    have hm : starRingEnd ℂ (B.cM k) * B.cM k = (B.w k : ℂ) / 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, B.hcM k, Complex.ofReal_div,
        Complex.ofReal_ofNat]
    linear_combination
      (Complex.exp (Complex.I * (B.α k : ℂ)) /
        (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))) * hp +
      (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))) * hm
  have hsub1 : 2 * ⟪B.t, B.secVec φ⟫_ℂ - 1 =
      (B.ε : ℂ) * (2 / (1 - Complex.exp (Complex.I * (φ : ℂ))) - 1) +
      ∑ k, (B.w k : ℂ) *
        (Complex.exp (Complex.I * (B.α k : ℂ)) /
          (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) +
         Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) - 1) +
      ((‖B.vPi‖ ^ 2 : ℝ) : ℂ) * (2 / (1 + Complex.exp (Complex.I * (φ : ℂ))) - 1) := by
    unfold SecularBasis.secVec
    rw [hi, hc0]; simp_rw [hck, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hd1 : (2 : ℂ) / (1 - Complex.exp (Complex.I * (φ : ℂ))) =
        2 * (1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ := div_eq_mul_inv _ _
    have hd2 : (2 : ℂ) / (1 + Complex.exp (Complex.I * (φ : ℂ))) =
        2 * (1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹ := div_eq_mul_inv _ _
    have h2sum : ∑ k : Fin m, (2 : ℂ) * ((B.w k : ℂ) / 2 *
        (Complex.exp (Complex.I * (B.α k : ℂ)) /
          (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) +
         Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))))) =
      ∑ k : Fin m, (B.w k : ℂ) *
        (Complex.exp (Complex.I * (B.α k : ℂ)) /
          (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) +
         Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hd1, hd2, mul_add, mul_add, Finset.mul_sum, h2sum]
    linear_combination hsumC
  rw [cexp_two_div_one_sub hsinφ, cexp_two_div_one_add h1cpφ] at hsub1
  simp_rw [cexp_pair_sum (hcosφ_ne _)] at hsub1
  have hF0 : B.ε * ((1 + Real.cos φ) / Real.sin φ) -
      (∑ k, B.w k * (Real.sin φ / (Real.cos φ - Real.cos (B.α k))) +
        ‖B.vPi‖ ^ 2 * (Real.sin φ / (1 + Real.cos φ))) = 0 := by
    have hsin2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
      linear_combination Real.sin_sq_add_cos_sq φ
    have hsum_eq : ∑ k, B.w k * (Real.sin φ / (Real.cos φ - Real.cos (B.α k))) +
        ‖B.vPi‖ ^ 2 * (Real.sin φ / (1 + Real.cos φ)) =
        Real.sin φ * secSum B.w B.α (‖B.vPi‖ ^ 2) θ := by
      unfold secSum; rw [mul_add, Finset.mul_sum, hcosφ]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
      · ring
    rw [hsum_eq, hcosφ]
    have hsec' : B.ε = (1 - Real.cos θ) * secSum B.w B.α (‖B.vPi‖ ^ 2) θ := by
      unfold secFun at hsec0; linarith only [hsec0]
    rw [hsec']; field_simp [hsinφ]; rw [hsin2, hcosφ]; ring
  have hzero : 2 * ⟪B.t, B.secVec φ⟫_ℂ - 1 = 0 := by
    rw [hsub1]
    have hC : Complex.I * ((B.ε * ((1 + Real.cos φ) / Real.sin φ) -
        (∑ k, B.w k * (Real.sin φ / (Real.cos φ - Real.cos (B.α k))) +
          ‖B.vPi‖ ^ 2 * (Real.sin φ / (1 + Real.cos φ))) : ℝ) : ℂ) = 0 := by
      rw [hF0, Complex.ofReal_zero, mul_zero]
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_mul] at hC
    simp_rw [Complex.ofReal_mul] at hC
    have hsum_neg : ∑ k : Fin m, (B.w k : ℂ) * (-Complex.I *
        ((Real.sin φ / (Real.cos φ - Real.cos (B.α k)) : ℝ) : ℂ)) =
        -(Complex.I * ∑ k : Fin m, (B.w k : ℂ) *
          ((Real.sin φ / (Real.cos φ - Real.cos (B.α k)) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_neg]
    linear_combination hC
  exact sub_eq_zero.mp hzero

private theorem SecularBasis.secVec_eig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} (B : SecularBasis (E := E) m) {φ : ℝ}
    (hsinφ : Real.sin φ ≠ 0) (hcosφ_ne : ∀ k, Real.cos φ ≠ Real.cos (B.α k))
    (h1cpφ : 1 + Real.cos φ ≠ 0) (h2inner : 2 * ⟪B.t, B.secVec φ⟫_ℂ = 1) :
    ((phaseShift (ℂ ∙ B.t) Real.pi).trans B.R) (B.secVec φ) =
      Complex.exp (Complex.I * (φ : ℂ)) • B.secVec φ := by
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  change B.R (phaseShift (ℂ ∙ B.t) Real.pi (B.secVec φ)) = _
  rw [phaseShift_span_singleton B.ht, hexp_pi]
  have hC : B.secVec φ + ((-1 - 1 : ℂ) * ⟪B.t, B.secVec φ⟫_ℂ) • B.t = B.secVec φ - B.t := by
    have : (-1 - 1 : ℂ) * ⟪B.t, B.secVec φ⟫_ℂ = -1 := by linear_combination -h2inner
    rw [this, neg_one_smul, sub_eq_add_neg]
  rw [hC, map_sub]
  have hne0 : (1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0
    rw [cexp_I_mul] at him
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.zero_im, zero_mul, one_mul,
      zero_add, zero_sub, neg_eq_zero] at him
    exact hsinφ him
  have hnePi : (1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    rw [cexp_I_mul] at hre
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero]
      at hre
    exact h1cpφ hre
  have hneP : ∀ k, Complex.exp (Complex.I * (B.α k : ℂ)) -
      Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [cexp_I_mul, cexp_I_mul] at hre
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero,
      sub_eq_zero] at hre
    exact hcosφ_ne k hre.symm
  have hneM : ∀ k, Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) -
      Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [cexp_I_mul_neg, cexp_I_mul] at hre
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_re, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero,
      sub_eq_zero] at hre
    exact hcosφ_ne k hre.symm
  have hRsub : B.R (B.secVec φ) - Complex.exp (Complex.I * (φ : ℂ)) • B.secVec φ = B.R B.t := by
    simp only [SecularBasis.secVec, B.ht_decomp, map_add, map_sum, map_smul, B.hRψ, B.hRuP,
      B.hRuM, B.hRvPi, smul_add, Finset.smul_sum, smul_smul, smul_neg]
    have h0 : ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ)) • B.ψ₀ -
        (Complex.exp (Complex.I * (φ : ℂ)) *
          ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ))) • B.ψ₀ =
        (Real.sqrt B.ε : ℂ) • B.ψ₀ := by rw [← sub_smul]; congr 1; field_simp [hne0]
    have hPi : -((1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹ • B.vPi) -
        (Complex.exp (Complex.I * (φ : ℂ)) *
          (1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹) • B.vPi = -B.vPi := by
      rw [← neg_smul, ← sub_smul, ← neg_one_smul ℂ B.vPi]; congr 1; field_simp [hnePi]; ring
    have hS : ∀ k,
        (((Complex.exp (Complex.I * (B.α k : ℂ)) /
            (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k) *
            Complex.exp (Complex.I * (B.α k : ℂ))) • B.uP k +
          ((Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
              B.cM k) * Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ))) • B.uM k) -
        ((Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * (B.α k : ℂ)) /
            (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k)) •
            B.uP k +
         (Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
              B.cM k)) • B.uM k) =
        (B.cP k * Complex.exp (Complex.I * (B.α k : ℂ))) • B.uP k +
          (B.cM k * Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ))) • B.uM k := by
      intro k
      have hP : (Complex.exp (Complex.I * (B.α k : ℂ)) /
          (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k) *
          Complex.exp (Complex.I * (B.α k : ℂ)) -
        Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * (B.α k : ℂ)) /
            (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k) =
        B.cP k * Complex.exp (Complex.I * (B.α k : ℂ)) := by field_simp [hneP k]
      have hM : (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
            B.cM k) * Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
              B.cM k) =
        B.cM k * Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) := by
        set a := Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ))
        set b := Complex.exp (Complex.I * (φ : ℂ))
        have hne : a - b ≠ 0 := hneM k
        calc (a / (a - b) * B.cM k) * a - b * (a / (a - b) * B.cM k)
            = ((a - b) / (a - b)) * (B.cM k * a) := by ring
          _ = B.cM k * a := by rw [div_self hne, one_mul]
      rw [← hP, ← hM, sub_smul, sub_smul]; abel
    have hsum_sub :
        (∑ k, (((Complex.exp (Complex.I * (B.α k : ℂ)) /
            (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k) *
            Complex.exp (Complex.I * (B.α k : ℂ))) • B.uP k +
          ((Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
              B.cM k) * Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ))) • B.uM k)) -
        (∑ k, ((Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * (B.α k : ℂ)) /
            (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k)) •
            B.uP k +
         (Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
              B.cM k)) • B.uM k)) =
        ∑ k, ((B.cP k * Complex.exp (Complex.I * (B.α k : ℂ))) • B.uP k +
          (B.cM k * Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ))) • B.uM k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hS k
    rw [← h0, ← hPi, ← hsum_sub]; abel
  rw [← hRsub]; abel

private theorem SecularBasis.secVec_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (B : SecularBasis (E := E) m) {θ φ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hcosφ : Real.cos φ = Real.cos θ)
    (hcos_ne : ∀ k, Real.cos θ ≠ Real.cos (B.α k))
    (hsec0 : secFun B.ε B.w B.α (‖B.vPi‖ ^ 2) θ = 0) :
    ‖B.secVec φ‖ ^ 2 =
      (1 + Real.cos θ) / 2 *
        (∑ k, B.w k * (1 - Real.cos (B.α k)) / (Real.cos θ - Real.cos (B.α k)) ^ 2) +
      ‖B.vPi‖ ^ 2 / (1 + Real.cos θ) := by
  have h1cp_pos : 0 < 1 + Real.cos θ := by
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ_pos, Real.pi_pos], hθ_lt⟩
    linarith only [this]
  have hi := B.inner_basis
    ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ))
    ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ))
    (fun k ↦ Complex.exp (Complex.I * (B.α k : ℂ)) /
      (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k)
    (fun k ↦ Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
      (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cM k)
    (fun k ↦ Complex.exp (Complex.I * (B.α k : ℂ)) /
      (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cP k)
    (fun k ↦ Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
      (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * B.cM k)
    ((1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹) ((1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹)
  have hre := congrArg Complex.re hi
  change (⟪B.secVec φ, B.secVec φ⟫_ℂ).re = _ at hre
  rw [inner_self_eq_norm_sq_to_K, ← map_pow,
    show ((RCLike.ofReal (K := ℂ) (‖B.secVec φ‖ ^ 2)).re) = ‖B.secVec φ‖ ^ 2 from rfl] at hre
  have hst_sq : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hst_sq] at hre
  have h0 : ‖(1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt B.ε : ℂ)‖ ^ 2 =
      B.ε / (2 * (1 - Real.cos θ)) := by
    rw [norm_mul, mul_pow, norm_inv, inv_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt B.hε.le]
    have hdiff : ‖1 - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 2 * (1 - Real.cos θ) := by
      have h := norm_sq_cexp_sub 0 φ
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, Real.cos_neg,
        hcosφ] at h
      exact h
    rw [hdiff, div_eq_inv_mul]
  have hPi : ‖(1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹‖ ^ 2 * ‖B.vPi‖ ^ 2 =
      ‖B.vPi‖ ^ 2 / (2 * (1 + Real.cos θ)) := by
    rw [norm_inv, inv_pow]
    have hdiff : ‖1 + Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 2 * (1 + Real.cos θ) := by
      have h := norm_sq_cexp_sub Real.pi φ
      have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      rw [hpi, Real.cos_pi_sub, hcosφ] at h
      have heq : ‖(-1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ))‖ =
          ‖(1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [heq] at h; linarith only [h]
    rw [hdiff, div_eq_inv_mul]
  have hk_term : ∀ k,
      ‖Complex.exp (Complex.I * (B.α k : ℂ)) /
          (Complex.exp (Complex.I * (B.α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
            B.cP k‖ ^ 2 +
      ‖Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((-B.α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
            B.cM k‖ ^ 2 =
      B.w k / 2 * ((1 - Real.cos (B.α k) * Real.cos θ) / (Real.cos θ - Real.cos (B.α k)) ^ 2) := by
    intro k
    have hnorm_e : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
    rw [norm_mul, mul_pow, norm_div, div_pow, hnorm_e, one_pow, norm_sq_cexp_sub, B.hcP k,
      norm_mul, mul_pow, norm_div, div_pow, hnorm_e, one_pow, norm_sq_cexp_sub, B.hcM k]
    have hpair := norm_sq_pair_inv (hcosφ.symm ▸ hcos_ne k)
    rw [hcosφ] at hpair
    simp only [one_div]; linear_combination (B.w k / 2) * hpair
  rw [h0, hPi] at hre
  simp_rw [hk_term] at hre
  have h1c_pos : 0 < 1 - Real.cos θ := by
    rw [one_sub_cos_eq_two_sin_sq]
    have : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_pos])
        (by linarith only [hθ_lt, Real.pi_pos])
    positivity
  have hsec_eq : B.ε / (2 * (1 - Real.cos θ)) = secSum B.w B.α (‖B.vPi‖ ^ 2) θ / 2 := by
    unfold secFun at hsec0; field_simp [h1c_pos.ne']; linarith only [hsec0]
  rw [hsec_eq] at hre; unfold secSum at hre
  rw [hre, add_div, Finset.sum_div, Finset.mul_sum]
  have hcombine : ∑ k, (B.w k / (Real.cos θ - Real.cos (B.α k)) / 2 +
      B.w k / 2 * ((1 - Real.cos (B.α k) * Real.cos θ) / (Real.cos θ - Real.cos (B.α k)) ^ 2)) =
      ∑ k, (1 + Real.cos θ) / 2 *
        (B.w k * (1 - Real.cos (B.α k)) / (Real.cos θ - Real.cos (B.α k)) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : Real.cos θ - Real.cos (B.α k) ≠ 0 := sub_ne_zero.mpr (hcos_ne k)
    field_simp [hne]; ring
  rw [Finset.sum_add_distrib] at hcombine
  have hpi_comb : ‖B.vPi‖ ^ 2 / (1 + Real.cos θ) / 2 + ‖B.vPi‖ ^ 2 / (2 * (1 + Real.cos θ)) =
      ‖B.vPi‖ ^ 2 / (1 + Real.cos θ) := by field_simp [h1cp_pos.ne']; ring
  linear_combination hcombine + hpi_comb

private theorem secular_norm_sq_bounds {m : ℕ} {ε wPi δ θ Nsq : ℝ} {w α : Fin m → ℝ}
    (hε : 0 < ε) (hw : ∀ k, 0 ≤ w k) (hwPi : 0 ≤ wPi)
    (hsum : ε + ∑ k, w k + wPi = 1) (hδ : δ ≤ 1 / 200) (hεδ : ε ≤ δ)
    (hdk : ∀ k, (1 : ℝ) / 10 ≤ Real.cos θ - Real.cos (α k))
    (h1c_le : 1 - Real.cos θ ≤ 3 * ε)
    (h1cp_pos : 0 < 1 + Real.cos θ)
    (hσ : ∑ k, w k * (1 + Real.cos (α k)) ≤ δ)
    (hNsq : Nsq = (1 + Real.cos θ) / 2 *
      (∑ k, w k * (1 - Real.cos (α k)) / (Real.cos θ - Real.cos (α k)) ^ 2) +
      wPi / (1 + Real.cos θ)) :
    (1 - ε) / 2 ≤ Nsq ∧ 2 * Nsq ≤ 1 + 233 * δ := by
  have h1c_nn : 0 ≤ 1 - Real.cos θ := by linarith only [Real.cos_le_one θ]
  constructor
  · rw [hNsq]
    have hterm : ∀ k, w k / 2 ≤ (1 + Real.cos θ) / 2 *
        (w k * (1 - Real.cos (α k)) / (Real.cos θ - Real.cos (α k)) ^ 2) := fun k ↦ by
      have hpos : 0 < Real.cos θ - Real.cos (α k) := by linarith only [hdk k]
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hpos 2)]
      set a := 1 - Real.cos θ; set b := 1 + Real.cos (α k)
      have hb0 : 0 ≤ b := by linarith only [Real.neg_one_le_cos (α k)]
      have hb2 : b ≤ 2 := by linarith only [Real.cos_le_one (α k)]
      have hd : Real.cos θ - Real.cos (α k) = 2 - a - b := by simp only [a, b]; ring
      have hdiff : (1 + Real.cos θ) * (1 - Real.cos (α k)) -
          (Real.cos θ - Real.cos (α k)) ^ 2 = a * (2 - a - b) + b * (2 - b) := by
        simp only [a, b]; ring
      have hge0 : 0 ≤ (1 + Real.cos θ) * (1 - Real.cos (α k)) -
          (Real.cos θ - Real.cos (α k)) ^ 2 := by
        rw [hdiff]; nlinarith only [h1c_nn, hb0, hb2, hd, hpos]
      nlinarith only [hw k, hge0]
    have hsum_ge : (∑ k, w k) / 2 ≤ (1 + Real.cos θ) / 2 *
        ∑ k, w k * (1 - Real.cos (α k)) / (Real.cos θ - Real.cos (α k)) ^ 2 := by
      rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    have hpi_ge : wPi / 2 ≤ wPi / (1 + Real.cos θ) :=
      div_le_div_of_nonneg_left hwPi h1cp_pos (by linarith only [Real.cos_le_one θ])
    linarith only [hsum_ge, hpi_ge, hsum]
  · rw [hNsq]
    have hterm : ∀ k, (1 + Real.cos θ) *
        (w k * (1 - Real.cos (α k)) / (Real.cos θ - Real.cos (α k)) ^ 2) - w k ≤
        10 * w k * (1 - Real.cos θ) + 200 * (w k * (1 + Real.cos (α k))) := fun k ↦ by
      have hpos : 0 < Real.cos θ - Real.cos (α k) := by linarith only [hdk k]
      set d := Real.cos θ - Real.cos (α k); set a := 1 - Real.cos θ; set b := 1 + Real.cos (α k)
      have hb0 : 0 ≤ b := by linarith only [Real.neg_one_le_cos (α k)]
      have hb2 : b ≤ 2 := by linarith only [Real.cos_le_one (α k)]
      have hid : (1 + Real.cos θ) * (w k * (1 - Real.cos (α k)) / d ^ 2) - w k =
          w k * (a * d + b * (2 - b)) / d ^ 2 := by
        field_simp [hpos.ne']; simp only [d, a, b]; ring
      rw [hid, div_le_iff₀ (pow_pos hpos 2)]
      have h10 : 1 ≤ 10 * d := by linarith only [hdk k]
      have h100 : 1 ≤ 100 * d ^ 2 := by nlinarith only [h10]
      have h1 : w k * (a * d) ≤ 10 * w k * a * d ^ 2 := by
        have had : 0 ≤ a * d := mul_nonneg h1c_nn hpos.le
        have : a * d ≤ 10 * a * d ^ 2 := by nlinarith only [h10, had]
        nlinarith only [hw k, this]
      have h2 : w k * (b * (2 - b)) ≤ 200 * (w k * b) * d ^ 2 := by
        have hwb : 0 ≤ w k * b := mul_nonneg (hw k) hb0
        have : b * (2 - b) ≤ 2 * b := by nlinarith only [hb0]
        nlinarith only [hw k, hwb, h100, this]
      linarith only [h1, h2]
    have hsum_le : (1 + Real.cos θ) *
        (∑ k, w k * (1 - Real.cos (α k)) / (Real.cos θ - Real.cos (α k)) ^ 2) - ∑ k, w k ≤
        10 * (∑ k, w k) * (1 - Real.cos θ) + 200 * δ := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have h2 : ∑ k, 10 * w k * (1 - Real.cos θ) = 10 * (∑ k, w k) * (1 - Real.cos θ) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      linarith only [h1, h2, hσ]
    have hpi_le : 2 * (wPi / (1 + Real.cos θ)) - wPi ≤ wPi * (1 - Real.cos θ) := by
      have hid : 2 * (wPi / (1 + Real.cos θ)) - wPi =
          wPi * (1 - Real.cos θ) / (1 + Real.cos θ) := by
        field_simp [h1cp_pos.ne']; ring
      rw [hid, div_le_iff₀ h1cp_pos]
      have h1 : 0 ≤ wPi * (1 - Real.cos θ) := mul_nonneg hwPi h1c_nn
      have h1cp_ge1 : 1 ≤ 1 + Real.cos θ := by linarith only [h1c_le, hεδ, hδ]
      nlinarith only [h1, h1cp_ge1]
    have hsum_nn : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ ↦ hw k
    have hw_le1 : ∑ k, w k ≤ 1 := by linarith only [hsum, hε, hwPi]
    have hpi_le1 : wPi ≤ 1 := by linarith only [hsum, hε, hsum_nn]
    have h1c_le_3δ : 1 - Real.cos θ ≤ 3 * δ := by linarith only [h1c_le, hεδ]
    nlinarith only [hsum, hsum_le, hpi_le, hw_le1, hpi_le1, h1c_le_3δ, h1c_nn, hsum_nn, hwPi, hε]

/-- **Master Secular-Equation Spectral Walk Theorem**:
Given a unitary `R` with orthonormal eigenbasis `ψ₀` (eigenvalue `1`), `uP k, uM k` (eigenvalues
`e^{±i α_k}`), and a `(-1)`-eigenvector `vPi` orthogonal to all of them, suppose the unit target
vector `t` has symmetric pair weights `‖cP k‖² = ‖cM k‖² = w k / 2` and positive overlap
`⟨ψ₀, t⟩ = √ε` with `ε ≤ δ ≤ 1/200`, spectral gap `1 - cos(α_k) ≥ 1/5`, and phase concentration
`∑ k, w k (1 + cos(α_k)) ≤ δ`. Then for `C = I - 2|t⟩⟨t|` (`phaseShift (ℂ ∙ t) π`), there exists
an eigenangle `θ ∈ [2√ε(1 - 21δ), 2√ε(1 + 4δ)]` of `R C` such that for every `t₂ : ℕ`,
`|⟨t | (R C)^{t₂} | ψ₀⟩| ≥ |sin((t₂ + 1/2) θ)| - 468 δ`. -/
theorem secular_walk_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} (R : E ≃ₗᵢ[ℂ] E) (ψ₀ t : E)
    (uP uM : Fin m → E) (vPi : E) (ε δ : ℝ) (w α : Fin m → ℝ) (cP cM : Fin m → ℂ)
    (hψ₀ : ‖ψ₀‖ = 1) (ht : ‖t‖ = 1)
    (hRψ : R ψ₀ = ψ₀)
    (hRuP : ∀ k, R (uP k) = Complex.exp (Complex.I * (α k : ℂ)) • uP k)
    (hRuM : ∀ k, R (uM k) = Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) • uM k)
    (hRvPi : R vPi = -vPi)
    (huP_norm : ∀ k, ‖uP k‖ = 1) (huM_norm : ∀ k, ‖uM k‖ = 1)
    (hψ_uP : ∀ k, ⟪ψ₀, uP k⟫_ℂ = 0) (hψ_uM : ∀ k, ⟪ψ₀, uM k⟫_ℂ = 0)
    (hψ_vPi : ⟪ψ₀, vPi⟫_ℂ = 0)
    (huP_uP : ∀ j k, j ≠ k → ⟪uP j, uP k⟫_ℂ = 0)
    (huM_uM : ∀ j k, j ≠ k → ⟪uM j, uM k⟫_ℂ = 0)
    (huP_uM : ∀ j k, ⟪uP j, uM k⟫_ℂ = 0)
    (huP_vPi : ∀ k, ⟪uP k, vPi⟫_ℂ = 0) (huM_vPi : ∀ k, ⟪uM k, vPi⟫_ℂ = 0)
    (ht_decomp : t = (Real.sqrt ε : ℂ) • ψ₀ + ∑ k, (cP k • uP k + cM k • uM k) + vPi)
    (hcP : ∀ k, ‖cP k‖ ^ 2 = w k / 2) (hcM : ∀ k, ‖cM k‖ ^ 2 = w k / 2)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 200) (hεδ : ε ≤ δ)
    (hgap : ∀ k, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k))
    (hσ : ∑ k, w k * (1 + Real.cos (α k)) ≤ δ) :
    ∃ θ : ℝ, 2 * Real.sqrt ε * (1 - 21 * δ) ≤ θ ∧ θ ≤ 2 * Real.sqrt ε * (1 + 4 * δ) ∧
      ∀ t₂ : ℕ, |Real.sin (((t₂ : ℝ) + 1 / 2) * θ)| - 468 * δ ≤
        ‖⟪t, ((phaseShift (ℂ ∙ t) Real.pi).trans R)^[t₂] ψ₀⟫_ℂ‖ := by
  let B : SecularBasis (E := E) m :=
    ⟨R, ψ₀, t, uP, uM, vPi, ε, w, α, cP, cM, hψ₀, ht, hRψ, hRuP, hRuM, hRvPi, huP_norm, huM_norm,
      hψ_uP, hψ_uM, hψ_vPi, huP_uP, huM_uM, huP_uM, huP_vPi, huM_vPi, ht_decomp, hcP, hcM, hε⟩
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by linarith only [hcP k, sq_nonneg ‖cP k‖]
  have hsum_w : ε + ∑ k, w k + ‖vPi‖ ^ 2 = 1 := B.sum_w
  obtain ⟨θ, hθ_pos, hθ_lt, hdk, hsec0, hθ_lo, hθ_hi, h1c_le⟩ :=
    secular_root_exists hε hw_nn (sq_nonneg _) hsum_w hδ0 hδ hεδ hgap hσ
  refine ⟨θ, hθ_lo, hθ_hi, ?_⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith only [hθ_lt, Real.pi_pos])
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_pos])
      (by linarith only [hθ_lt, Real.pi_pos])
  have h1cp_pos : 0 < 1 + Real.cos θ := by linarith only [h1c_le, hεδ, hδ]
  have hcos_ne : ∀ k, Real.cos θ ≠ Real.cos (α k) := fun k ↦ by linarith only [hdk k]
  have h2P : 2 * ⟪t, B.secVec θ⟫_ℂ = 1 :=
    B.secVec_two_inner rfl hsin_pos.ne' hcos_ne h1cp_pos.ne' hsec0
  have h2M : 2 * ⟪t, B.secVec (-θ)⟫_ℂ = 1 :=
    B.secVec_two_inner (Real.cos_neg θ) (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin_pos.ne')
      (fun k ↦ by rw [Real.cos_neg]; exact hcos_ne k)
      (by rw [Real.cos_neg]; exact h1cp_pos.ne') hsec0
  have heigP := B.secVec_eig hsin_pos.ne' hcos_ne h1cp_pos.ne' h2P
  have heigM := B.secVec_eig (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin_pos.ne')
    (fun k ↦ by rw [Real.cos_neg]; exact hcos_ne k)
    (by rw [Real.cos_neg]; exact h1cp_pos.ne') h2M
  have hnormP := B.secVec_norm_sq hθ_pos hθ_lt rfl hcos_ne hsec0
  have hnormM := B.secVec_norm_sq hθ_pos hθ_lt (Real.cos_neg θ) hcos_ne hsec0
  set N : ℝ := ‖B.secVec θ‖
  have hNM : ‖B.secVec (-θ)‖ = N :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnormM.trans hnormP.symm)
  have hNbounds := secular_norm_sq_bounds hε hw_nn (sq_nonneg _) hsum_w hδ hεδ hdk h1c_le h1cp_pos
    hσ hnormP
  have hN_pos : 0 < N := by
    have : 0 < N ^ 2 := by linarith only [hNbounds.1, hεδ, hδ]
    exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp this).symm
  have h2N2_le : 2 * N ^ 2 ≤ 1 + 233 * δ := hNbounds.2
  set U : E ≃ₗᵢ[ℂ] E := (phaseShift (ℂ ∙ t) Real.pi).trans R
  set eP : E := ((N : ℂ)⁻¹) • B.secVec θ
  set eM : E := ((N : ℂ)⁻¹) • B.secVec (-θ)
  have heP_norm : ‖eP‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
      inv_mul_cancel₀ hN_pos.ne']
  have heM_norm : ‖eM‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le, hNM,
      inv_mul_cancel₀ hN_pos.ne']
  have heP_eig : U eP = Complex.exp (Complex.I * (θ : ℂ)) • eP := by
    simp only [eP, map_smul]; change ((N : ℂ)⁻¹) • U (B.secVec θ) = _
    rw [heigP, smul_comm]
  have heM_eig : U eM = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • eM := by
    simp only [eM, map_smul]; change ((N : ℂ)⁻¹) • U (B.secVec (-θ)) = _
    rw [heigM, smul_comm]
  have heP_eM : ⟪eP, eM⟫_ℂ = 0 := by
    have h1 : ⟪U eP, U eM⟫_ℂ = ⟪eP, eM⟫_ℂ := LinearIsometryEquiv.inner_map_map U eP eM
    rw [heP_eig, heM_eig, inner_smul_left, inner_smul_right] at h1
    have hstar : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
    rw [hstar, ← mul_assoc, ← Complex.exp_add] at h1
    have hne : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * ((-θ : ℝ) : ℂ)) - 1 ≠ 0 := by
      intro h0; have heq := sub_eq_zero.mp h0
      rw [show Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) =
        Complex.I * (((-(2 * θ)) : ℝ) : ℂ) by push_cast; ring, cexp_I_mul_neg] at heq
      have him := congrArg Complex.im heq
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.one_im, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero]
        at him
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_pos] : 0 < 2 * θ)
        (by linarith only [hθ_lt] : 2 * θ < Real.pi)).ne' him
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne
  have heM_eP : ⟪eM, eP⟫_ℂ = 0 := by rw [← inner_conj_symm, heP_eM, map_zero]
  have hinner_t_eP : ⟪t, eP⟫_ℂ = (2 * (N : ℂ))⁻¹ := by
    rw [inner_smul_right]
    have h1 : ⟪t, B.secVec θ⟫_ℂ = (2 : ℂ)⁻¹ := by linear_combination h2P / 2
    rw [h1]; field_simp [Complex.ofReal_ne_zero.mpr hN_pos.ne']
  have hinner_t_eM : ⟪t, eM⟫_ℂ = (2 * (N : ℂ))⁻¹ := by
    rw [inner_smul_right]
    have h1 : ⟪t, B.secVec (-θ)⟫_ℂ = (2 : ℂ)⁻¹ := by linear_combination h2M / 2
    rw [h1]; field_simp [Complex.ofReal_ne_zero.mpr hN_pos.ne']
  have hinner_ψ_vec : ∀ φ : ℝ, ⟪ψ₀, B.secVec φ⟫_ℂ =
      (1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt ε : ℂ) := fun φ ↦ by
    have h0 := B.inner_basis 1 ((1 - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ * (Real.sqrt ε : ℂ))
      0 0 (fun k ↦ Complex.exp (Complex.I * (α k : ℂ)) /
        (Complex.exp (Complex.I * (α k : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * cP k)
      (fun k ↦ Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) * cM k)
      0 ((1 + Complex.exp (Complex.I * (φ : ℂ)))⁻¹)
    simpa [SecularBasis.secVec, B] using h0
  have hinner_eP_ψ : ⟪eP, ψ₀⟫_ℂ =
      (N : ℂ)⁻¹ * (Real.sqrt ε : ℂ) / (1 - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) := by
    rw [← inner_conj_symm, inner_smul_right, hinner_ψ_vec θ, map_mul, map_mul, map_inv₀, map_inv₀,
      map_sub, map_one, ← Complex.exp_conj]
    simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
    rw [show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]; ring
  have hinner_eM_ψ : ⟪eM, ψ₀⟫_ℂ =
      (N : ℂ)⁻¹ * (Real.sqrt ε : ℂ) / (1 - Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← inner_conj_symm, inner_smul_right, hinner_ψ_vec (-θ), map_mul, map_mul, map_inv₀,
      map_inv₀, map_sub, map_one, ← Complex.exp_conj]
    simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
    rw [show -Complex.I * ((-θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) by push_cast; ring]; ring
  set ψ_perp : E := ψ₀ - ⟪eP, ψ₀⟫_ℂ • eP - ⟪eM, ψ₀⟫_ℂ • eM
  set t_perp : E := t - ⟪eP, t⟫_ℂ • eP - ⟪eM, t⟫_ℂ • eM
  have hψp_eP : ⟪eP, ψ_perp⟫_ℂ = 0 := by
    simp only [ψ_perp, inner_sub_right, inner_smul_right, heP_eM, inner_self_eq_norm_sq_to_K,
      heP_norm]; simp
  have hψp_eM : ⟪eM, ψ_perp⟫_ℂ = 0 := by
    simp only [ψ_perp, inner_sub_right, inner_smul_right, heM_eP, inner_self_eq_norm_sq_to_K,
      heM_norm]; simp
  have htp_eP : ⟪t_perp, eP⟫_ℂ = 0 := by
    simp only [t_perp, inner_sub_left, inner_smul_left, heM_eP, inner_self_eq_norm_sq_to_K,
      heP_norm, ← inner_conj_symm t eP]; simp
  have htp_eM : ⟪t_perp, eM⟫_ℂ = 0 := by
    simp only [t_perp, inner_sub_left, inner_smul_left, heP_eM, inner_self_eq_norm_sq_to_K,
      heM_norm, ← inner_conj_symm t eM]; simp
  have hnorm_tperp : ‖t_perp‖ ^ 2 = 1 - 1 / (2 * N ^ 2) := by
    have horth : ⟪⟪eP, t⟫_ℂ • eP + ⟪eM, t⟫_ℂ • eM, t_perp⟫_ℂ = 0 := by
      rw [inner_add_left, inner_smul_left eP t_perp, inner_smul_left eM t_perp,
        ← inner_conj_symm eP t_perp, ← inner_conj_symm eM t_perp, htp_eP, htp_eM]; simp
    have hsum_t : (⟪eP, t⟫_ℂ • eP + ⟪eM, t⟫_ℂ • eM) + t_perp = t := by simp only [t_perp]; abel
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsum_t] at h1
    have horth2 : ⟪⟪eP, t⟫_ℂ • eP, ⟪eM, t⟫_ℂ • eM⟫_ℂ = 0 := by
      rw [inner_smul_left eP (⟪eM, t⟫_ℂ • eM), inner_smul_right eP eM, heP_eM]; simp
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
    rw [h2, norm_smul (⟪eP, t⟫_ℂ) eP, norm_smul (⟪eM, t⟫_ℂ) eM, heP_norm, heM_norm, ht] at h1
    have hp : ‖⟪eP, t⟫_ℂ‖ = (2 * N)⁻¹ := by
      rw [← inner_conj_symm, RCLike.norm_conj, hinner_t_eP, norm_inv, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hN_pos.le]; norm_num
    have hm : ‖⟪eM, t⟫_ℂ‖ = (2 * N)⁻¹ := by
      rw [← inner_conj_symm, RCLike.norm_conj, hinner_t_eM, norm_inv, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hN_pos.le]; norm_num
    rw [hp, hm] at h1; simp only [sq] at ⊢
    field_simp [hN_pos.ne'] at h1 ⊢; linarith only [h1]
  have hnorm_ψperp : ‖ψ_perp‖ ^ 2 = 1 - ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2) := by
    have horth : ⟪⟪eP, ψ₀⟫_ℂ • eP + ⟪eM, ψ₀⟫_ℂ • eM, ψ_perp⟫_ℂ = 0 := by
      rw [inner_add_left, inner_smul_left eP ψ_perp, inner_smul_left eM ψ_perp,
        hψp_eP, hψp_eM]; simp
    have hsum_ψ : (⟪eP, ψ₀⟫_ℂ • eP + ⟪eM, ψ₀⟫_ℂ • eM) + ψ_perp = ψ₀ := by simp only [ψ_perp]; abel
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsum_ψ] at h1
    have horth2 : ⟪⟪eP, ψ₀⟫_ℂ • eP, ⟪eM, ψ₀⟫_ℂ • eM⟫_ℂ = 0 := by
      rw [inner_smul_left eP (⟪eM, ψ₀⟫_ℂ • eM), inner_smul_right eP eM, heP_eM]; simp
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
    rw [h2, norm_smul (⟪eP, ψ₀⟫_ℂ) eP, norm_smul (⟪eM, ψ₀⟫_ℂ) eM, heP_norm, heM_norm, hψ₀] at h1
    have hden_sq : ∀ φ : ℝ, Real.cos φ = Real.cos θ →
        ‖1 - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := fun φ hc ↦ by
      have h := norm_sq_cexp_sub 0 φ
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, Real.cos_neg, hc] at h
      rw [h, one_sub_cos_eq_two_sin_sq]; ring
    have hp : ‖⟪eP, ψ₀⟫_ℂ‖ ^ 2 = ε / (4 * N ^ 2 * Real.sin (θ / 2) ^ 2) := by
      rw [hinner_eP_ψ, norm_div, div_pow, norm_mul, mul_pow, norm_inv, inv_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hε.le,
        hden_sq (-θ) (Real.cos_neg θ)]
      field_simp [hN_pos.ne', hsin_half_pos.ne']
    have hm : ‖⟪eM, ψ₀⟫_ℂ‖ ^ 2 = ε / (4 * N ^ 2 * Real.sin (θ / 2) ^ 2) := by
      rw [hinner_eM_ψ, norm_div, div_pow, norm_mul, mul_pow, norm_inv, inv_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hε.le, hden_sq θ rfl]
      field_simp [hN_pos.ne', hsin_half_pos.ne']
    have hhalf : ε / (4 * N ^ 2 * Real.sin (θ / 2) ^ 2) +
        ε / (4 * N ^ 2 * Real.sin (θ / 2) ^ 2) =
        ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2) := by ring
    simp only [sq] at hp hm hhalf ⊢; linarith only [h1, hp, hm, hhalf]
  have hS_ge : (1 - ε) / 2 ≤ secSum w α (‖vPi‖ ^ 2) θ :=
    (secSum_bounds hε.le hw_nn (sq_nonneg _) hsum_w hgap hσ θ
      (by linarith only [h1c_le, hεδ, hδ])).2.1
  have hε_over_sin2 : 1 - ε ≤ ε / Real.sin (θ / 2) ^ 2 := by
    unfold secFun at hsec0
    rw [le_div_iff₀ (pow_pos hsin_half_pos 2)]
    have hmul : (1 - ε) * Real.sin (θ / 2) ^ 2 ≤
        (1 - Real.cos θ) * secSum w α (‖vPi‖ ^ 2) θ := by
      rw [one_sub_cos_eq_two_sin_sq θ]
      nlinarith only [hS_ge, sq_nonneg (Real.sin (θ / 2))]
    linarith only [hmul, hsec0]
  have hAt_err : 1 - 1 / (2 * N ^ 2) ≤ 233 * δ := by
    have h2Npos : 0 < 2 * N ^ 2 := by positivity
    have h1 : 1 - 233 * δ ≤ 1 / (2 * N ^ 2) := by
      rw [le_div_iff₀ h2Npos]
      by_cases hsign : 1 - 233 * δ ≤ 0
      · nlinarith only [hsign, h2Npos]
      · nlinarith only [hsign, h2N2_le, hδ0]
    linarith only [h1]
  have hAψ_err : 1 - ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2) ≤ 234 * δ := by
    have h2Npos : 0 < 2 * N ^ 2 := by positivity
    have h1 : (1 - δ) / (1 + 233 * δ) ≤ ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2) := by
      rw [show ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2) =
          (ε / Real.sin (θ / 2) ^ 2) / (2 * N ^ 2) by ring,
        div_le_div_iff₀ (by linarith only [hδ0]) h2Npos]
      nlinarith only [hε_over_sin2, h2N2_le, hεδ, hδ, hδ0]
    have h2 : 1 - (1 - δ) / (1 + 233 * δ) ≤ 234 * δ := by
      have : 1 - 234 * δ ≤ (1 - δ) / (1 + 233 * δ) := by
        rw [le_div_iff₀ (by linarith only [hδ0])]; nlinarith only [hδ0, hδ]
      linarith only [this]
    linarith only [h1, h2]
  have hcoeff_ge : 1 - 234 * δ ≤ Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2)) := by
    set A := Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2))
    have hA_nn : 0 ≤ A := by positivity
    by_cases hsign : 1 - 234 * δ ≤ 0
    · linarith only [hsign, hA_nn]
    · push Not at hsign
      have hA_sq : A ^ 2 = (1 / (2 * N ^ 2)) * (ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2)) := by
        simp only [A]; rw [div_pow, Real.sq_sqrt hε.le]; ring
      have hmin_sq : (1 - 234 * δ) ^ 2 ≤ A ^ 2 := by
        rw [hA_sq]; nlinarith only [hAt_err, hAψ_err, hsign, hδ0]
      nlinarith only [hA_nn, hmin_sq, hsign]
  have hperp_prod : ‖t_perp‖ * ‖ψ_perp‖ ≤ 234 * δ := by
    have hsq : (‖t_perp‖ * ‖ψ_perp‖) ^ 2 ≤ (234 * δ) ^ 2 := by
      rw [mul_pow, hnorm_tperp, hnorm_ψperp]
      have ht_nn : 0 ≤ 1 - 1 / (2 * N ^ 2) := by rw [← hnorm_tperp]; positivity
      have hψ_nn : 0 ≤ 1 - ε / (2 * N ^ 2 * Real.sin (θ / 2) ^ 2) := by
        rw [← hnorm_ψperp]; positivity
      nlinarith only [hAt_err, hAψ_err, ht_nn, hψ_nn, hδ0]
    nlinarith only [hsq, norm_nonneg t_perp, norm_nonneg ψ_perp, hδ0]
  have hU_eP : ∀ k : ℕ, U^[k] eP = Complex.exp (Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) • eP := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, heP_eig, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hU_eM : ∀ k : ℕ, U^[k] eM = Complex.exp (Complex.I * ((-((k : ℝ) * θ) : ℝ) : ℂ)) • eM := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, heM_eig, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hpres : ∀ (k : ℕ) (v w : E), ⟪U^[k] v, U^[k] w⟫_ℂ = ⟪v, w⟫_ℂ := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro v w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        LinearIsometryEquiv.inner_map_map, ih]
  have hU_norm : ∀ (k : ℕ) (x : E), ‖U^[k] x‖ = ‖x‖ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]
  have hU_add : ∀ (k : ℕ) (x y : E), U^[k] (x + y) = U^[k] x + U^[k] y := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  have hU_smul : ∀ (k : ℕ) (c : ℂ) (x : E), U^[k] (c • x) = c • U^[k] x := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro c x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
  intro t₂
  have hU_ψp_orth : ⟪eP, U^[t₂] ψ_perp⟫_ℂ = 0 ∧ ⟪eM, U^[t₂] ψ_perp⟫_ℂ = 0 := by
    constructor
    · have h1 := hpres t₂ eP ψ_perp; rw [hU_eP t₂, inner_smul_left, hψp_eP] at h1
      exact (mul_eq_zero.mp h1).resolve_left (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr
        (Complex.exp_ne_zero _))
    · have h1 := hpres t₂ eM ψ_perp; rw [hU_eM t₂, inner_smul_left, hψp_eM] at h1
      exact (mul_eq_zero.mp h1).resolve_left (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr
        (Complex.exp_ne_zero _))
  have hdecomp_ψ : ψ₀ = ⟪eP, ψ₀⟫_ℂ • eP + ⟪eM, ψ₀⟫_ℂ • eM + ψ_perp := by simp only [ψ_perp]; abel
  have hdecomp_t : t = ⟪eP, t⟫_ℂ • eP + ⟪eM, t⟫_ℂ • eM + t_perp := by simp only [t_perp]; abel
  have hmain_eq :
      ⟪t, U^[t₂] ψ₀⟫_ℂ =
        (((Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2))) *
            Real.sin (((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ) +
          ⟪t_perp, U^[t₂] ψ_perp⟫_ℂ := by
    conv_lhs => rw [hdecomp_ψ]
    rw [hU_add t₂, hU_add t₂, hU_smul t₂ (⟪eP, ψ₀⟫_ℂ) eP, hU_smul t₂ (⟪eM, ψ₀⟫_ℂ) eM, hU_eP t₂,
      hU_eM t₂, smul_smul ⟪eP, ψ₀⟫_ℂ _ eP, smul_smul ⟪eM, ψ₀⟫_ℂ _ eM, inner_add_right,
      inner_add_right, inner_smul_right t eP _, inner_smul_right t eM _, hinner_t_eP, hinner_t_eM]
    have hrem : ⟪t, U^[t₂] ψ_perp⟫_ℂ = ⟪t_perp, U^[t₂] ψ_perp⟫_ℂ := by
      conv_lhs => rw [hdecomp_t]
      rw [inner_add_left, inner_add_left, inner_smul_left eP (U^[t₂] ψ_perp),
        inner_smul_left eM (U^[t₂] ψ_perp), hU_ψp_orth.1, hU_ψp_orth.2]; simp
    rw [hrem]; congr 1
    have hfac :
        ⟪eP, ψ₀⟫_ℂ * Complex.exp (Complex.I * (((t₂ : ℝ) * θ : ℝ) : ℂ)) * (2 * (N : ℂ))⁻¹ +
        ⟪eM, ψ₀⟫_ℂ * Complex.exp (Complex.I * ((-((t₂ : ℝ) * θ) : ℝ) : ℂ)) * (2 * (N : ℂ))⁻¹ =
        (Real.sqrt ε : ℂ) / (2 * (N : ℂ) ^ 2) *
          (Complex.exp (Complex.I * (((t₂ : ℝ) * θ : ℝ) : ℂ)) /
              (1 - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) +
            Complex.exp (Complex.I * ((-((t₂ : ℝ) * θ) : ℝ) : ℂ)) /
              (1 - Complex.exp (Complex.I * (θ : ℂ)))) := by
      rw [hinner_eP_ψ, hinner_eM_ψ]; ring
    rw [hfac, cexp_iter_main_sum t₂ hsin_half_pos.ne']
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have htri : ‖(((Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2))) *
        Real.sin (((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ)‖ - ‖⟪t_perp, U^[t₂] ψ_perp⟫_ℂ‖ ≤
      ‖⟪t, U^[t₂] ψ₀⟫_ℂ‖ := by
    rw [hmain_eq]
    have h := norm_sub_le ((((Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2))) *
        Real.sin (((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ) + ⟪t_perp, U^[t₂] ψ_perp⟫_ℂ)
      ⟪t_perp, U^[t₂] ψ_perp⟫_ℂ
    simp only [add_sub_cancel_right] at h; linarith only [h]
  have hcs : ‖⟪t_perp, U^[t₂] ψ_perp⟫_ℂ‖ ≤ 234 * δ := by
    calc ‖⟪t_perp, U^[t₂] ψ_perp⟫_ℂ‖ ≤ ‖t_perp‖ * ‖U^[t₂] ψ_perp‖ := norm_inner_le_norm _ _
      _ = ‖t_perp‖ * ‖ψ_perp‖ := by rw [hU_norm t₂]
      _ ≤ 234 * δ := hperp_prod
  have hmain_norm :
      ‖(((Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2))) *
          Real.sin (((t₂ : ℝ) + 1 / 2) * θ) : ℝ) : ℂ)‖ =
        (Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2))) * |Real.sin (((t₂ : ℝ) + 1 / 2) * θ)| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt ε / (2 * N ^ 2 * Real.sin (θ / 2)))]
  rw [hmain_norm] at htri
  have hsin_le1 : |Real.sin (((t₂ : ℝ) + 1 / 2) * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hsin_nn : 0 ≤ |Real.sin (((t₂ : ℝ) + 1 / 2) * θ)| := abs_nonneg _
  nlinarith only [htri, hcs, hcoeff_ge, hsin_le1, hsin_nn, hδ0]

/-- Rounded-step corollary of `secular_walk_lower_bound`: if
`|(t₂ + 1/2) * (2√ε) - π/2| ≤ 4√ε + 10δ`, then `‖⟪t, (R C)^[t₂] ψ₀⟫_ℂ‖ ≥ 1 - 510 δ`. -/
theorem secular_walk_rounded_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} (R : E ≃ₗᵢ[ℂ] E) (ψ₀ t : E)
    (uP uM : Fin m → E) (vPi : E) (ε δ : ℝ) (w α : Fin m → ℝ) (cP cM : Fin m → ℂ)
    (hψ₀ : ‖ψ₀‖ = 1) (ht : ‖t‖ = 1)
    (hRψ : R ψ₀ = ψ₀)
    (hRuP : ∀ k, R (uP k) = Complex.exp (Complex.I * (α k : ℂ)) • uP k)
    (hRuM : ∀ k, R (uM k) = Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) • uM k)
    (hRvPi : R vPi = -vPi)
    (huP_norm : ∀ k, ‖uP k‖ = 1) (huM_norm : ∀ k, ‖uM k‖ = 1)
    (hψ_uP : ∀ k, ⟪ψ₀, uP k⟫_ℂ = 0) (hψ_uM : ∀ k, ⟪ψ₀, uM k⟫_ℂ = 0)
    (hψ_vPi : ⟪ψ₀, vPi⟫_ℂ = 0)
    (huP_uP : ∀ j k, j ≠ k → ⟪uP j, uP k⟫_ℂ = 0)
    (huM_uM : ∀ j k, j ≠ k → ⟪uM j, uM k⟫_ℂ = 0)
    (huP_uM : ∀ j k, ⟪uP j, uM k⟫_ℂ = 0)
    (huP_vPi : ∀ k, ⟪uP k, vPi⟫_ℂ = 0) (huM_vPi : ∀ k, ⟪uM k, vPi⟫_ℂ = 0)
    (ht_decomp : t = (Real.sqrt ε : ℂ) • ψ₀ + ∑ k, (cP k • uP k + cM k • uM k) + vPi)
    (hcP : ∀ k, ‖cP k‖ ^ 2 = w k / 2) (hcM : ∀ k, ‖cM k‖ ^ 2 = w k / 2)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 200) (hεδ : ε ≤ δ)
    (hgap : ∀ k, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k))
    (hσ : ∑ k, w k * (1 + Real.cos (α k)) ≤ δ)
    {t₂ : ℕ} (ht₂ : |((t₂ : ℝ) + 1 / 2) * (2 * Real.sqrt ε) - Real.pi / 2| ≤
      4 * Real.sqrt ε + 10 * δ) :
    1 - 510 * δ ≤ ‖⟪t, ((phaseShift (ℂ ∙ t) Real.pi).trans R)^[t₂] ψ₀⟫_ℂ‖ := by
  obtain ⟨θ, hθ_lo, hθ_hi, hbound⟩ := secular_walk_lower_bound R ψ₀ t uP uM vPi ε δ w α cP cM
    hψ₀ ht hRψ hRuP hRuM hRvPi huP_norm huM_norm hψ_uP hψ_uM hψ_vPi huP_uP huM_uM huP_uM
    huP_vPi huM_vPi ht_decomp hcP hcM hε hδ0 hδ hεδ hgap hσ
  have h1 := hbound t₂
  set η : ℝ := ((t₂ : ℝ) + 1 / 2) * θ - Real.pi / 2
  have hsin_eq : Real.sin (((t₂ : ℝ) + 1 / 2) * θ) = Real.cos η := by
    rw [show ((t₂ : ℝ) + 1 / 2) * θ = η + Real.pi / 2 by simp only [η]; ring,
      Real.sin_add_pi_div_two]
  have hcos_ge : 1 - η ^ 2 / 2 ≤ Real.cos η := by
    have h2 := one_sub_cos_eq_two_sin_sq η
    have habs : |Real.sin (η / 2)| ≤ |η / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (η / 2) ^ 2 ≤ (η / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (η / 2)), ← sq_abs (η / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith only [h2, hsq]
  have hsqrt_le : Real.sqrt ε ≤ 1 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hεδ, hδ]
  have hX_le : ((t₂ : ℝ) + 1 / 2) * (2 * Real.sqrt ε) ≤ 2.5 := by
    have h := (abs_le.mp ht₂).2
    linarith only [h, Real.pi_lt_four, hsqrt_le, hδ]
  have hθ_diff : |θ - 2 * Real.sqrt ε| ≤ 21 * δ * (2 * Real.sqrt ε) := by
    rw [abs_le]; constructor <;> nlinarith only [hθ_lo, hθ_hi, Real.sqrt_nonneg ε, hδ0]
  have hη_abs : |η| ≤ 4 * Real.sqrt ε + 63 * δ := by
    have hsplit : η = (((t₂ : ℝ) + 1 / 2) * (2 * Real.sqrt ε) - Real.pi / 2) +
        ((t₂ : ℝ) + 1 / 2) * (θ - 2 * Real.sqrt ε) := by simp only [η]; ring
    rw [hsplit]
    have htri := abs_add_le (((t₂ : ℝ) + 1 / 2) * (2 * Real.sqrt ε) - Real.pi / 2)
      (((t₂ : ℝ) + 1 / 2) * (θ - 2 * Real.sqrt ε))
    have h2 : |((t₂ : ℝ) + 1 / 2) * (θ - 2 * Real.sqrt ε)| ≤ 53 * δ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t₂ : ℝ) + 1 / 2)]
      have h3 : ((t₂ : ℝ) + 1 / 2) * |θ - 2 * Real.sqrt ε| ≤
          ((t₂ : ℝ) + 1 / 2) * (21 * δ * (2 * Real.sqrt ε)) :=
        mul_le_mul_of_nonneg_left hθ_diff (by positivity)
      nlinarith only [h3, hX_le, hδ0]
    linarith only [htri, ht₂, h2]
  have hη_sq : η ^ 2 / 2 ≤ 40 * δ := by
    have hsq : η ^ 2 ≤ (4 * Real.sqrt ε + 63 * δ) ^ 2 := by
      rw [← sq_abs η]; exact pow_le_pow_left₀ (abs_nonneg _) hη_abs 2
    have hsq_exp : (4 * Real.sqrt ε + 63 * δ) ^ 2 ≤ 2 * ((4 * Real.sqrt ε) ^ 2 + (63 * δ) ^ 2) := by
      nlinarith only [sq_nonneg (4 * Real.sqrt ε - 63 * δ)]
    have h16 : (4 * Real.sqrt ε) ^ 2 = 16 * ε := by rw [mul_pow, Real.sq_sqrt hε.le]; ring
    rw [h16] at hsq_exp
    nlinarith only [hsq, hsq_exp, hδ, hεδ, hδ0]
  have habs_ge : 1 - 40 * δ ≤ |Real.sin (((t₂ : ℝ) + 1 / 2) * θ)| := by
    rw [hsin_eq]; exact le_trans (by linarith only [hcos_ge, hη_sq]) (le_abs_self (Real.cos η))
  linarith only [h1, habs_ge, hδ0]

end Papers.arxiv_2309_13268
