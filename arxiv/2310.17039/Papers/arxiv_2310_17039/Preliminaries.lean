module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Chico Vazquez, Andrew J. Horning,
   "The limiting distribution of a random variable transformed by Chebyshev Polynomials",
   arXiv:2310.17039, https://arxiv.org/abs/2310.17039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Preliminaries on Chebyshev Polynomials and Trigonometric Sums

This module formalizes the preliminary identities on Chebyshev polynomials of the first kind
$T_k$ and finite trigonometric sums from Section 2 (`\label{sec:prelim}`) and Section 6 of
Javier Chico Vázquez and Andrew J. Horning,
*The limiting distribution of a random variable transformed by Chebyshev Polynomials*
(`arXiv:2310.17039`).

## Main declarations

- `Papers.«arxiv-2310.17039».chebyshevT_eq_cos_arccos`: trigonometric representation
  $T_k(x) = \cos(k \arccos x)$ on $[-1, 1]$ (`\label{eq:cheb_poly}`).
- `Papers.«arxiv-2310.17039».chebyshevT_orthogonal`: orthogonality of $T_k$ and $T_l$ on $[-1, 1]$
  with respect to $(1 - x^2)^{-1/2}$ for $k \neq l$.
- `Papers.«arxiv-2310.17039».integral_chebyshevT_Icc`: closed-form evaluation of
  $\int_{-1}^1 T_k(x)\,dx$ (`\label{eq:cheby_integral}`).
- `Papers.«arxiv-2310.17039».sum_cos_eq` and `Papers.«arxiv-2310.17039».sum_sin_eq`: finite cosine
  and sine summation identities (`\label{eq:sum_sines}`).
- `Papers.«arxiv-2310.17039».chebyshevT_three_term_recurrence`: three-term recurrence
  $T_{k+1}(x) = 2 x T_k(x) - T_{k-1}(x)$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:prelim}`), Eqs.
  `\label{eq:cheb_poly}`, `\label{eq:cheby_integral}`, `\label{eq:sum_sines}`, and Section 6.
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory Polynomial.Chebyshev Real Set Finset

public section

/-- Trigonometric representation of Chebyshev polynomials of the first kind on `[-1, 1]`:
`T_k(x) = cos(k * arccos x)` (`\label{eq:cheb_poly}`). -/
theorem chebyshevT_eq_cos_arccos (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (T ℝ k).eval x = Real.cos ((k : ℝ) * Real.arccos x) := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  calc
    (T ℝ k).eval x = (T ℝ (k : ℤ)).eval (Real.cos (Real.arccos x)) := by rw [hcos]
    _ = Real.cos (((k : ℤ) : ℝ) * Real.arccos x) :=
      Polynomial.Chebyshev.T_real_cos (Real.arccos x) (k : ℤ)
    _ = Real.cos ((k : ℝ) * Real.arccos x) := by norm_cast

/-- Orthogonality of Chebyshev polynomials of the first kind on `[-1, 1]` with respect to the
weight `(1 - x^2)⁻¹/²` for distinct degrees `k ≠ l`. -/
theorem chebyshevT_orthogonal {k l : ℕ} (hkl : k ≠ l) :
    ∫ x in (-1 : ℝ)..1, (T ℝ k).eval x * (T ℝ l).eval x * √(1 - x ^ 2)⁻¹ = 0 := by
  rw [← integral_measureT (fun x ↦ (T ℝ k).eval x * (T ℝ l).eval x)]
  exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkl

private lemma integral_cos_mul_sin_zero_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.sin θ =
      if k = 1 then 0 else ((-1 : ℝ) ^ k + 1) / (1 - (k : ℝ) ^ 2) := by
  by_cases hk : k = 1
  · subst hk
    simp only [Nat.cast_one, one_mul, ↓reduceIte]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * (Real.cos t * Real.cos t))
          (Real.cos θ * Real.sin θ) θ := by
      intro θ _
      have h1 := ((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)).const_mul (-(1 / 2 : ℝ))
      convert h1 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable 0 Real.pi)]
    simp [Real.cos_pi, Real.cos_zero]
  · simp only [hk, ↓reduceIte]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (1 : ℝ) - (k : ℝ) ≠ 0 := by
      intro h
      have : (k : ℝ) = (1 : ℕ) := by push_cast; linarith
      exact hk (Nat.cast_injective this)
    let F : ℝ → ℝ := fun θ ↦
      -(1 / (2 * ((k : ℝ) + 1))) * Real.cos (((k : ℝ) + 1) * θ) -
        (1 / (2 * (1 - (k : ℝ)))) * Real.cos ((1 - (k : ℝ)) * θ)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Real.cos ((k : ℝ) * θ) * Real.sin θ) θ := by
      intro θ _
      have d1 : HasDerivAt (fun t ↦ -(1 / (2 * ((k : ℝ) + 1))) * Real.cos (((k : ℝ) + 1) * t))
          ((1 / 2 : ℝ) * Real.sin (((k : ℝ) + 1) * θ)) θ := by
        have h := ((Real.hasDerivAt_cos (((k : ℝ) + 1) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul ((k : ℝ) + 1))).const_mul (-(1 / (2 * ((k : ℝ) + 1))))
        refine h.congr_deriv ?_
        field_simp
      have d2 : HasDerivAt (fun t ↦ (1 / (2 * (1 - (k : ℝ)))) * Real.cos ((1 - (k : ℝ)) * t))
          (-(1 / 2 : ℝ) * Real.sin ((1 - (k : ℝ)) * θ)) θ := by
        have h := ((Real.hasDerivAt_cos ((1 - (k : ℝ)) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul (1 - (k : ℝ)))).const_mul (1 / (2 * (1 - (k : ℝ))))
        refine h.congr_deriv ?_
        field_simp
      refine (d1.sub d2).congr_deriv ?_
      have h1 : Real.sin (((k : ℝ) + 1) * θ) =
          Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
        have : ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ := by ring
        rw [this, Real.sin_add]
      have h2 : Real.sin ((1 - (k : ℝ)) * θ) =
          Real.sin θ * Real.cos ((k : ℝ) * θ) - Real.cos θ * Real.sin ((k : ℝ) * θ) := by
        have : (1 - (k : ℝ)) * θ = θ - (k : ℝ) * θ := by ring
        rw [this, Real.sin_sub]
      linarith
    have hint : IntervalIntegrable (fun θ ↦ Real.cos ((k : ℝ) * θ) * Real.sin θ) volume 0 Real.pi :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        Real.continuous_sin).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcos_plus : Real.cos (((k : ℝ) + 1) * Real.pi) = (-1 : ℝ) ^ (k + 1) := by
      have : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.cos_nat_mul_pi]
    have hcos_minus : Real.cos ((1 - (k : ℝ)) * Real.pi) = (-1 : ℝ) ^ (k + 1) := by
      have harg : (1 - (k : ℝ)) * Real.pi = -(((k : ℝ) - 1) * Real.pi) := by ring
      rw [harg, Real.cos_neg]
      cases k with
      | zero => simp
      | succ n =>
        have harg2 : (((n + 1 : ℕ) : ℝ) - 1) * Real.pi = (n : ℝ) * Real.pi := by push_cast; ring
        rw [harg2, Real.cos_nat_mul_pi]
        ring
    dsimp only [F]
    rw [hcos_plus, hcos_minus]
    simp only [mul_zero, Real.cos_zero]
    have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
    rw [hpow]
    have hsq : 1 - (k : ℝ) ^ 2 = ((k : ℝ) + 1) * (1 - (k : ℝ)) := by ring
    rw [hsq]
    field_simp
    ring

/-- Integral of the `k`-th Chebyshev polynomial over `[-1, 1]` (`\label{eq:cheby_integral}`). -/
theorem integral_chebyshevT_Icc (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ k).eval x =
      if k = 1 then 0 else ((-1 : ℝ) ^ k + 1) / (1 - (k : ℝ) ^ 2) := by
  have h1 : ∫ x in (-1 : ℝ)..1, (T ℝ k).eval x =
      ∫ x in (-1 : ℝ)..1, ((T ℝ k).eval x * √(1 - x ^ 2)) * √(1 - x ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    have hne2 : ∀ᵐ x ∂volume, x ≠ (-1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne1, hne2] with x hx1 hx2 hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, lt_of_le_of_ne hx.2 hx1]
    rw [Real.sqrt_inv, mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), mul_one]
  rw [h1, ← integral_measureT (fun x ↦ (T ℝ k).eval x * √(1 - x ^ 2)),
    integral_measureT_eq_integral_cos]
  have h2 : ∫ θ in (0 : ℝ)..Real.pi,
      (T ℝ k).eval (Real.cos θ) * √(1 - Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.sin θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have ht : (T ℝ k).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ) := by
      simp [Polynomial.Chebyshev.T_real_cos]
    have hsqrt : √(1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
    rw [ht, hsqrt]
  rw [h2, integral_cos_mul_sin_zero_pi]

private lemma not_exists_mul_two_pi_of_sin_half_ne_zero {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    ∀ k : ℤ, x ≠ k * (2 * Real.pi) := by
  intro k hxk
  apply hx
  rw [hxk]
  have : (k : ℝ) * (2 * Real.pi) / 2 = (k : ℝ) * Real.pi := by ring
  rw [this, Real.sin_int_mul_pi]

/-- Finite cosine summation identity (`\label{eq:sum_sines}`):
`∑_{j=1}^n cos(j x) = sin(n x / 2) * cos((n + 1) x / 2) / sin(x / 2)` when `sin(x / 2) ≠ 0`. -/
theorem sum_cos_eq (n : ℕ) {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * x) =
      Real.sin ((n : ℝ) * x / 2) * Real.cos (((n : ℝ) + 1) * x / 2) / Real.sin (x / 2) := by
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc (1 : ℕ) n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hshift : ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * x) =
      ∑ i ∈ Finset.range n, Real.cos (x * (i : ℝ) + x) := by
    have hr : ∑ i ∈ Finset.range n, Real.cos (x * (i : ℝ) + x) =
        ∑ i ∈ Finset.Ico 0 n, Real.cos (x * ((i + 1 : ℕ) : ℝ)) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [hr, Finset.sum_Ico_add' (fun j : ℕ ↦ Real.cos (x * (j : ℝ))) 0 n 1,
      zero_add, hico]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hshift, Real.sum_cos n (not_exists_mul_two_pi_of_sin_half_ne_zero hx) x]
  congr 1
  ring

/-- Finite sine summation identity (`\label{eq:sum_sines}`):
`∑_{j=1}^n sin(j x) = sin(n x / 2) * sin((n + 1) x / 2) / sin(x / 2)` when `sin(x / 2) ≠ 0`. -/
theorem sum_sin_eq (n : ℕ) {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.sin ((j : ℝ) * x) =
      Real.sin ((n : ℝ) * x / 2) * Real.sin (((n : ℝ) + 1) * x / 2) / Real.sin (x / 2) := by
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc (1 : ℕ) n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hshift : ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.sin ((j : ℝ) * x) =
      ∑ i ∈ Finset.range n, Real.sin (x * (i : ℝ) + x) := by
    have hr : ∑ i ∈ Finset.range n, Real.sin (x * (i : ℝ) + x) =
        ∑ i ∈ Finset.Ico 0 n, Real.sin (x * ((i + 1 : ℕ) : ℝ)) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [hr, Finset.sum_Ico_add' (fun j : ℕ ↦ Real.sin (x * (j : ℝ))) 0 n 1,
      zero_add, hico]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hshift, Real.sum_sin n (not_exists_mul_two_pi_of_sin_half_ne_zero hx) x]
  congr 1
  ring

/-- Three-term recurrence relation for Chebyshev polynomials of the first kind:
`T_{k+1}(x) = 2 * x * T_k(x) - T_{k-1}(x)`. -/
theorem chebyshevT_three_term_recurrence (k : ℕ) (x : ℝ) :
    (T ℝ (k + 1)).eval x =
      2 * x * (T ℝ k).eval x - (T ℝ ((k : ℤ) - 1)).eval x := by
  rw [T_add_one (R := ℝ) (n := (k : ℤ))]
  simp

end

end Papers.arxiv_2310_17039
