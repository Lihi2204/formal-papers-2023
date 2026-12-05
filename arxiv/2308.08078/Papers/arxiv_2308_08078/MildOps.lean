module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08078.SpaceTime

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mild Formulation, Weighted Operators, and Analytic Helpers

This module defines the exact Fourier-side nonlinear and Duhamel operators for the
Kuramoto-Sivashinsky equation on $\mathbb{T}^n = \prod_{i=1}^n [0, L_i]$ (keeping the exact
physical scaling factors $(2\pi/L_i)^2$), the mild solution predicate `IsMildKSSolution`
(covering all modes $k \in \mathbb{Z}^n$ including the spatial mean $k = 0$), the lift from
zero-mean solutions to full solutions, the exponential unweighting bridge from weighted to
unweighted solutions, and shared Tonelli/exponential-integral bounds used across Sections 3--5.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Exact Physical Nonlinear Convolution and Weighted Duhamel Operators -/

/-- Rescaled physical frequency inner product
`∑ i, (2π / L i)^2 * (k i - j i) * j i` appearing in \eqref{bilinearTransform}. -/
def ksInner {n : ℕ} (L : Fin n → ℝ) (k j : Fin n → ℤ) : ℝ :=
  ∑ i : Fin n, (2 * π / L i) ^ 2 * ((k i - j i : ℤ) : ℝ) * (j i : ℝ)

/-- Definitional unfolding of `ksInner`. -/
theorem ksInner_def {n : ℕ} (L : Fin n → ℝ) (k j : Fin n → ℤ) :
    ksInner L k j = ∑ i : Fin n, (2 * π / L i) ^ 2 * ((k i - j i : ℤ) : ℝ) * (j i : ℝ) := by
  rfl

@[simp] theorem ksInner_zero_right {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksInner L k 0 = 0 := by
  simp [ksInner_def]

@[simp] theorem ksInner_self {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksInner L k k = 0 := by
  simp [ksInner_def]

@[simp] theorem ksInner_zero_left {n : ℕ} (L : Fin n → ℝ) (j : Fin n → ℤ) :
    ksInner L 0 j = -ksFreqSq L j := by
  simp only [ksInner_def, ksFreqSq_def, Pi.zero_apply, zero_sub, Int.cast_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem ksInner_swap {n : ℕ} (L : Fin n → ℝ) (k j : Fin n → ℤ) :
    ksInner L k (k - j) = ksInner L k j := by
  simp only [ksInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, sub_sub_cancel]
  ring

theorem abs_ksInner_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (k j : Fin n → ℤ) :
    |ksInner L k j| ≤ ksScaleMax L * ‖intVec (k - j)‖ * ‖intVec j‖ := by
  have h := norm_sum_scaled_inner_le hL k j
  have heq : (∑ i : Fin n, ((2 * π / L i) ^ 2 : ℂ) * (((k i - j i : ℤ) : ℂ) * (j i : ℂ))) =
      ((ksInner L k j : ℝ) : ℂ) := by
    rw [ksInner_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Single convolution summand `-ksInner L k j * f̂(k - j) * ĝ(j)` in `F[∇f · ∇g](k)`. -/
def ksNonlinTerm {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) : ℂ :=
  -((ksInner L k j : ℝ) : ℂ) * fourierCoeffDist f (k - j) * fourierCoeffDist g j

/-- Definitional unfolding of `ksNonlinTerm`. -/
theorem ksNonlinTerm_def {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) :
    ksNonlinTerm L f g k j =
      -((ksInner L k j : ℝ) : ℂ) * fourierCoeffDist f (k - j) * fourierCoeffDist g j := by
  rfl

@[simp] theorem ksNonlinTerm_zero_right {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ)
    (k : Fin n → ℤ) : ksNonlinTerm L f g k 0 = 0 := by
  simp [ksNonlinTerm_def]

@[simp] theorem ksNonlinTerm_self {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ)
    (k : Fin n → ℤ) : ksNonlinTerm L f g k k = 0 := by
  simp [ksNonlinTerm_def]

theorem ksNonlinTerm_meanZeroProj {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) :
    ksNonlinTerm L (meanZeroProj f) (meanZeroProj g) k j = ksNonlinTerm L f g k j := by
  by_cases hj : j = 0
  · subst hj; simp
  by_cases hkj : k - j = 0
  · have : j = k := (sub_eq_zero.1 hkj).symm
    subst this; simp
  simp [ksNonlinTerm_def, hj, hkj]

theorem ksNonlinTerm_add_left {n : ℕ} (L : Fin n → ℝ) (f₁ f₂ g : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) :
    ksNonlinTerm L (f₁ + f₂) g k j = ksNonlinTerm L f₁ g k j + ksNonlinTerm L f₂ g k j := by
  simp only [ksNonlinTerm_def, fourierCoeffDist_add]; ring

theorem ksNonlinTerm_add_right {n : ℕ} (L : Fin n → ℝ) (f g₁ g₂ : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) :
    ksNonlinTerm L f (g₁ + g₂) k j = ksNonlinTerm L f g₁ k j + ksNonlinTerm L f g₂ k j := by
  simp only [ksNonlinTerm_def, fourierCoeffDist_add]; ring

theorem ksNonlinTerm_smul_left {n : ℕ} (L : Fin n → ℝ) (c : ℂ) (f g : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) :
    ksNonlinTerm L (c • f) g k j = c * ksNonlinTerm L f g k j := by
  simp only [ksNonlinTerm_def, fourierCoeffDist_smul, smul_eq_mul]; ring

theorem ksNonlinTerm_smul_right {n : ℕ} (L : Fin n → ℝ) (c : ℂ) (f g : PeriodicDist n ℂ)
    (k j : Fin n → ℤ) :
    ksNonlinTerm L f (c • g) k j = c * ksNonlinTerm L f g k j := by
  simp only [ksNonlinTerm_def, fourierCoeffDist_smul, smul_eq_mul]; ring

theorem norm_ksNonlinTerm_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ‖ksNonlinTerm L f g k j‖ ≤
      ksScaleMax L * (‖intVec (k - j)‖ * ‖fourierCoeffDist f (k - j)‖) *
        (‖intVec j‖ * ‖fourierCoeffDist g j‖) := by
  rw [ksNonlinTerm_def, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_ksInner_le hL k j
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg (fourierCoeffDist f (k - j))))
    (norm_nonneg (fourierCoeffDist g j))
  linarith

/-- The `k`-th Fourier coefficient of `∇f · ∇g`: `∑' j, ksNonlinTerm L f g k j`. -/
def ksNonlinCoeff {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ) (k : Fin n → ℤ) : ℂ :=
  ∑' j : Fin n → ℤ, ksNonlinTerm L f g k j

/-- Definitional unfolding of `ksNonlinCoeff`. -/
theorem ksNonlinCoeff_def {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    ksNonlinCoeff L f g k = ∑' j : Fin n → ℤ, ksNonlinTerm L f g k j := by rfl

theorem ksNonlinCoeff_meanZeroProj {n : ℕ} (L : Fin n → ℝ) (f g : PeriodicDist n ℂ)
    (k : Fin n → ℤ) :
    ksNonlinCoeff L (meanZeroProj f) (meanZeroProj g) k = ksNonlinCoeff L f g k := by
  simp only [ksNonlinCoeff_def, ksNonlinTerm_meanZeroProj]

/-- Weighted convolution summand `exp(w(s, k) - w(s, k - j) - w(s, j)) * ksNonlinTerm L f g k j`
appearing in \eqref{FouriercalBconvenient}. -/
def ksWeightedNonlinTerm {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) : ℂ :=
  ((Real.exp (W.w s k - W.w s (k - j) - W.w s j) : ℝ) : ℂ) * ksNonlinTerm L f g k j

/-- Definitional unfolding of `ksWeightedNonlinTerm`. -/
theorem ksWeightedNonlinTerm_def {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ksWeightedNonlinTerm W s f g k j =
      ((Real.exp (W.w s k - W.w s (k - j) - W.w s j) : ℝ) : ℂ) * ksNonlinTerm L f g k j := by
  rfl

@[simp] theorem ksWeightedNonlinTerm_zero_right {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (s : NNReal) (f g : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    ksWeightedNonlinTerm W s f g k 0 = 0 := by
  simp [ksWeightedNonlinTerm_def]

@[simp] theorem ksWeightedNonlinTerm_self {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (s : NNReal) (f g : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    ksWeightedNonlinTerm W s f g k k = 0 := by
  simp [ksWeightedNonlinTerm_def]

theorem ksWeightedNonlinTerm_add_left {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (f₁ f₂ g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ksWeightedNonlinTerm W s (f₁ + f₂) g k j =
      ksWeightedNonlinTerm W s f₁ g k j + ksWeightedNonlinTerm W s f₂ g k j := by
  simp only [ksWeightedNonlinTerm_def, ksNonlinTerm_add_left, mul_add]

theorem ksWeightedNonlinTerm_add_right {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (f g₁ g₂ : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ksWeightedNonlinTerm W s f (g₁ + g₂) k j =
      ksWeightedNonlinTerm W s f g₁ k j + ksWeightedNonlinTerm W s f g₂ k j := by
  simp only [ksWeightedNonlinTerm_def, ksNonlinTerm_add_right, mul_add]

theorem ksWeightedNonlinTerm_smul_left {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (c : ℂ) (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ksWeightedNonlinTerm W s (c • f) g k j = c * ksWeightedNonlinTerm W s f g k j := by
  simp only [ksWeightedNonlinTerm_def, ksNonlinTerm_smul_left]; ring

theorem ksWeightedNonlinTerm_smul_right {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (c : ℂ) (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ksWeightedNonlinTerm W s f (c • g) k j = c * ksWeightedNonlinTerm W s f g k j := by
  simp only [ksWeightedNonlinTerm_def, ksNonlinTerm_smul_right]; ring

theorem norm_ksWeightedNonlinTerm_le_norm_nonlin {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (s : NNReal) (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ‖ksWeightedNonlinTerm W s f g k j‖ ≤ ‖ksNonlinTerm L f g k j‖ := by
  rw [ksWeightedNonlinTerm_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (W.w s k - W.w s (k - j) - W.w s j) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [W.w_subadd s k j]
  exact mul_le_of_le_one_left (norm_nonneg _) hexp

theorem norm_ksWeightedNonlinTerm_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) (s : NNReal) (f g : PeriodicDist n ℂ) (k j : Fin n → ℤ) :
    ‖ksWeightedNonlinTerm W s f g k j‖ ≤
      ksScaleMax L * (‖intVec (k - j)‖ * ‖fourierCoeffDist f (k - j)‖) *
        (‖intVec j‖ * ‖fourierCoeffDist g j‖) :=
  (norm_ksWeightedNonlinTerm_le_norm_nonlin W s f g k j).trans (norm_ksNonlinTerm_le hL f g k j)

/-- Weighted Fourier nonlinear coefficient `∑' j, ksWeightedNonlinTerm W s f g k j`. -/
def ksWeightedNonlinCoeff {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (f g : PeriodicDist n ℂ) (k : Fin n → ℤ) : ℂ :=
  ∑' j : Fin n → ℤ, ksWeightedNonlinTerm W s f g k j

/-- Definitional unfolding of `ksWeightedNonlinCoeff`. -/
theorem ksWeightedNonlinCoeff_def {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (s : NNReal) (f g : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    ksWeightedNonlinCoeff W s f g k = ∑' j : Fin n → ℤ, ksWeightedNonlinTerm W s f g k j := by
  rfl

/-- Weighted Duhamel integrand for `B_W(F, G)` at mode `k`, time `t`, and variable `s`. -/
def ksWeightedDuhamelIntegrand {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : NNReal → PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) (s : ℝ) : ℂ :=
  ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
    ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k

/-- Definitional unfolding of `ksWeightedDuhamelIntegrand`. -/
theorem ksWeightedDuhamelIntegrand_def {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : NNReal → PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) (s : ℝ) :
    ksWeightedDuhamelIntegrand W F G t k s =
      ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k := by
  rfl

/-- Mode `(t, k)` of the weighted linear semigroup `L_W ψ₀` (zero for `k = 0` or `t > T`). -/
def ksWeightedLinCoeff {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (ψ₀ : PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) : ℂ :=
  if k = 0 ∨ T < (t : ℝ≥0∞) then 0
  else ((Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k

/-- Definitional unfolding of `ksWeightedLinCoeff`. -/
theorem ksWeightedLinCoeff_def {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (ψ₀ : PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) :
    ksWeightedLinCoeff W ψ₀ t k =
      if k = 0 ∨ T < (t : ℝ≥0∞) then 0
      else ((Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k := by
  rfl

@[simp] theorem ksWeightedLinCoeff_zero_mode {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (ψ₀ : PeriodicDist n ℂ) (t : NNReal) :
    ksWeightedLinCoeff W ψ₀ t 0 = 0 := by
  simp [ksWeightedLinCoeff_def]

theorem ksWeightedLinCoeff_eq_of_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (ψ₀ : PeriodicDist n ℂ) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ≠ 0) :
    ksWeightedLinCoeff W ψ₀ t k =
      ((Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k := by
  simp [ksWeightedLinCoeff_def, hk, not_lt.2 ht]

/-- Mode `(t, k)` of the weighted bilinear operator `B_W(F, G)` (zero for `k = 0` or `t > T`). -/
def ksWeightedBilinCoeff {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : NNReal → PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) : ℂ :=
  if k = 0 ∨ T < (t : ℝ≥0∞) then 0
  else ∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W F G t k s

/-- Definitional unfolding of `ksWeightedBilinCoeff`. -/
theorem ksWeightedBilinCoeff_def {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : NNReal → PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) :
    ksWeightedBilinCoeff W F G t k =
      if k = 0 ∨ T < (t : ℝ≥0∞) then 0
      else ∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W F G t k s := by
  rfl

@[simp] theorem ksWeightedBilinCoeff_zero_mode {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (F G : NNReal → PeriodicDist n ℂ) (t : NNReal) :
    ksWeightedBilinCoeff W F G t 0 = 0 := by
  simp [ksWeightedBilinCoeff_def]

theorem ksWeightedBilinCoeff_eq_of_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : NNReal → PeriodicDist n ℂ) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T)
    {k : Fin n → ℤ} (hk : k ≠ 0) :
    ksWeightedBilinCoeff W F G t k =
      ∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W F G t k s := by
  simp [ksWeightedBilinCoeff_def, hk, not_lt.2 ht]

/-! ### 2. Exact Mild Solution Predicate and Lifting Zero-Mean Solutions -/

/-- Exact Fourier-side mild solution to the Kuramoto-Sivashinsky initial value problem
\eqref{KSEquationOriginal}, \eqref{data} on `∏ i, [0, L i]` over `[0, T]` (all modes `k ∈ ℤ^n`,
including the spatial mean `k = 0`): for every `t ≤ T` and `k ∈ ℤ^n`, the quadratic Fourier
convolution converges absolutely for a.e. `s ∈ (0, t)`, the Duhamel integrand is integrable on
`(0, t)`, and
`φ̂(t, k) = e^{-t σ(Δ²+Δ)(k)} φ̂₀(k) - (1/2) ∫_0^t e^{-(t-s) σ(Δ²+Δ)(k)} F[|∇φ(s)|²](k) ds`. -/
def IsMildKSSolution {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) (φ : NNReal → PeriodicDist n ℂ) : Prop :=
  ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ,
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (φ s.toNNReal) (φ s.toNNReal) k j) ∧
    IntegrableOn (fun s : ℝ ↦
      ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
        ksNonlinCoeff L (φ s.toNNReal) (φ s.toNNReal) k) (Ioo 0 (t : ℝ)) volume ∧
    fourierCoeffDist (φ t) k =
      ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist φ₀ k -
        (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ),
          ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
            ksNonlinCoeff L (φ s.toNNReal) (φ s.toNNReal) k

/-- Definitional unfolding of `IsMildKSSolution`. -/
theorem isMildKSSolution_def {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) (φ : NNReal → PeriodicDist n ℂ) :
    IsMildKSSolution L T φ₀ φ ↔
      ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ,
        (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
          Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (φ s.toNNReal) (φ s.toNNReal) k j) ∧
        IntegrableOn (fun s : ℝ ↦
          ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
            ksNonlinCoeff L (φ s.toNNReal) (φ s.toNNReal) k) (Ioo 0 (t : ℝ)) volume ∧
        fourierCoeffDist (φ t) k =
          ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist φ₀ k -
            (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ),
              ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
                ksNonlinCoeff L (φ s.toNNReal) (φ s.toNNReal) k := by
  rfl

/-- Any mild solution satisfies the initial condition `φ(0) = φ₀` \eqref{data}. -/
theorem IsMildKSSolution.eval_zero {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    {φ₀ : PeriodicDist n ℂ} {φ : NNReal → PeriodicDist n ℂ}
    (h : IsMildKSSolution L T φ₀ φ) : φ 0 = φ₀ := by
  apply PeriodicDist.ext_fourierCoeff
  intro k
  have h0 := (h 0 bot_le k).2.2
  simpa using h0

/-- Constant periodic distribution with value `c` at mode `0` and `0` at all nonzero modes. -/
def constPeriodicDist (n : ℕ) (c : ℂ) : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs (fun k ↦ if k = 0 then c else 0)
    (isTemperateFourier_of_rpow_norm_le (a := 0) (M := 0) fun k hk ↦ by simp [hk])

@[simp] theorem fourierCoeffDist_constPeriodicDist (n : ℕ) (c : ℂ) (k : Fin n → ℤ) :
    fourierCoeffDist (constPeriodicDist n c) k = if k = 0 then c else 0 := by
  simp [constPeriodicDist]

/-- Lift a zero-mean trajectory `ψ` to a full trajectory `φ` with initial mean `φ̂₀(0)` and
exact mean evolution `φ̂(t, 0) = φ̂₀(0) - (1/2) ∫_0^t F[|∇ψ(s)|²](0) ds`. -/
def liftZeroMeanTraj {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) (ψ : NNReal → PeriodicDist n ℂ) (t : NNReal) : PeriodicDist n ℂ :=
  ψ t + constPeriodicDist n
    (if T < (t : ℝ≥0∞) then 0
     else fourierCoeffDist φ₀ 0 -
       (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ), ksNonlinCoeff L (ψ s.toNNReal) (ψ s.toNNReal) 0)

theorem meanZeroProj_liftZeroMeanTraj {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) {ψ : NNReal → PeriodicDist n ℂ}
    (hψ0 : ∀ t, fourierCoeffDist (ψ t) 0 = 0) (t : NNReal) :
    meanZeroProj (liftZeroMeanTraj L T φ₀ ψ t) = ψ t := by
  apply PeriodicDist.ext_fourierCoeff
  intro k
  by_cases hk : k = 0
  · subst hk; simp [hψ0 t]
  · simp [liftZeroMeanTraj, fourierCoeffDist_add, hk]

theorem fourierCoeffDist_liftZeroMeanTraj_ne_zero {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) (ψ : NNReal → PeriodicDist n ℂ) (t : NNReal)
    {k : Fin n → ℤ} (hk : k ≠ 0) :
    fourierCoeffDist (liftZeroMeanTraj L T φ₀ ψ t) k = fourierCoeffDist (ψ t) k := by
  simp [liftZeroMeanTraj, fourierCoeffDist_add, hk]

theorem fourierCoeffDist_liftZeroMeanTraj_zero {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) {ψ : NNReal → PeriodicDist n ℂ}
    (hψ0 : ∀ t, fourierCoeffDist (ψ t) 0 = 0) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) :
    fourierCoeffDist (liftZeroMeanTraj L T φ₀ ψ t) 0 =
      fourierCoeffDist φ₀ 0 -
        (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ),
          ksNonlinCoeff L (ψ s.toNNReal) (ψ s.toNNReal) 0 := by
  simp [liftZeroMeanTraj, fourierCoeffDist_add, hψ0 t, not_lt.2 ht]

/-- If `ψ` is a zero-mean mild solution on all nonzero modes `k ≠ 0` and its `k = 0` nonlinear
term is a.e. summable and integrable on `(0, t)` for `t ≤ T`, then `liftZeroMeanTraj L T φ₀ ψ`
is a full mild solution to \eqref{KSEquationOriginal}, \eqref{data}. -/
theorem isMildKSSolution_liftZeroMeanTraj {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (φ₀ : PeriodicDist n ℂ) {ψ : NNReal → PeriodicDist n ℂ}
    (hψ0 : ∀ t, fourierCoeffDist (ψ t) 0 = 0)
    (hnonzero : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ, k ≠ 0 →
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
        Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (ψ s.toNNReal) (ψ s.toNNReal) k j) ∧
      IntegrableOn (fun s : ℝ ↦
        ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
          ksNonlinCoeff L (ψ s.toNNReal) (ψ s.toNNReal) k) (Ioo 0 (t : ℝ)) volume ∧
      fourierCoeffDist (ψ t) k =
        ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist φ₀ k -
          (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ),
            ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
              ksNonlinCoeff L (ψ s.toNNReal) (ψ s.toNNReal) k)
    (hzero : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T →
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
        Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (ψ s.toNNReal) (ψ s.toNNReal) 0 j) ∧
      IntegrableOn (fun s : ℝ ↦
        ksNonlinCoeff L (ψ s.toNNReal) (ψ s.toNNReal) 0) (Ioo 0 (t : ℝ)) volume) :
    IsMildKSSolution L T φ₀ (liftZeroMeanTraj L T φ₀ ψ) := by
  intro t ht k
  have hterm : ∀ s : NNReal, ∀ j : Fin n → ℤ,
      ksNonlinTerm L (liftZeroMeanTraj L T φ₀ ψ s) (liftZeroMeanTraj L T φ₀ ψ s) k j =
        ksNonlinTerm L (ψ s) (ψ s) k j := fun s j ↦ by
    rw [← ksNonlinTerm_meanZeroProj, meanZeroProj_liftZeroMeanTraj L T φ₀ hψ0 s]
  have hcoeff : ∀ s : NNReal,
      ksNonlinCoeff L (liftZeroMeanTraj L T φ₀ ψ s) (liftZeroMeanTraj L T φ₀ ψ s) k =
        ksNonlinCoeff L (ψ s) (ψ s) k := fun s ↦ by
    simp only [ksNonlinCoeff_def, hterm]
  by_cases hk : k = 0
  · subst hk
    obtain ⟨hsum0, hint0⟩ := hzero t ht
    refine ⟨?_, ?_, ?_⟩
    · exact hsum0.mono fun s hs ↦ by simpa only [hterm] using hs
    · simpa [ksSymbol_zero, hcoeff] using hint0
    · rw [fourierCoeffDist_liftZeroMeanTraj_zero L T φ₀ hψ0 ht]
      simp [ksSymbol_zero, hcoeff]
  · obtain ⟨hsum, hint, heq⟩ := hnonzero t ht k hk
    refine ⟨?_, ?_, ?_⟩
    · exact hsum.mono fun s hs ↦ by simpa only [hterm] using hs
    · simpa only [hcoeff] using hint
    · rw [fourierCoeffDist_liftZeroMeanTraj_ne_zero L T φ₀ ψ t hk]
      simpa only [hcoeff] using heq

/-! ### 3. Exponential Unweighting Bridge (Weighted → Unweighted Mild Solutions) -/

/-- Unweight a periodic distribution `u` by multiplying each mode `k` by `exp(-W.w t k)`. -/
def unweightDist {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (t : NNReal) (u : PeriodicDist n ℂ) : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs
    (fun k ↦ ((Real.exp (-W.w t k) : ℝ) : ℂ) * fourierCoeffDist u k)
    (by
      obtain ⟨C, N, hC, hbound⟩ := isTemperateFourier_def.1 (isTemperateFourier_fourierCoeffDist u)
      refine isTemperateFourier_def.2 ⟨C, N, hC, fun k ↦ ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-W.w t k) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith [W.w_nonneg t k]
      exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (hbound k))

@[simp] theorem fourierCoeffDist_unweightDist {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (t : NNReal) (u : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    fourierCoeffDist (unweightDist W t u) k =
      ((Real.exp (-W.w t k) : ℝ) : ℂ) * fourierCoeffDist u k := by
  simp [unweightDist]

theorem norm_fourierCoeffDist_unweightDist_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (t : NNReal) (u : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    ‖fourierCoeffDist (unweightDist W t u) k‖ ≤ ‖fourierCoeffDist u k‖ := by
  rw [fourierCoeffDist_unweightDist, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-W.w t k) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [W.w_nonneg t k]
  exact mul_le_of_le_one_left (norm_nonneg _) hexp

/-- Unweight an element of `SpaceTimeYX n T m₁ m₂` without increasing its norm. -/
def unweightYX {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m₁ m₂ : ℝ} (W : KSWeight L T)
    (V : SpaceTimeYX n T m₁ m₂) : SpaceTimeYX n T m₁ m₂ where
  toFun t := unweightDist W t (V t)
  mean_zero t := by
    rw [fourierCoeffDist_unweightDist, ← SpaceTimeYX.toFun_eq_coe, V.mean_zero t, mul_zero]
  support_le t ht := by
    apply PeriodicDist.ext_fourierCoeff; intro k
    have hV : V.toFun t = 0 := V.support_le t ht
    rw [fourierCoeffDist_unweightDist, ← SpaceTimeYX.toFun_eq_coe, hV]
    simp
  meas k := by
    have h1 : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.exp (-W.w t.toNNReal k) : ℝ) : ℂ))
        (volume.restrict (timeIoo T)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).comp continuous_neg).measurable.comp
        (W.w_measurable k) |>.aestronglyMeasurable
    exact (h1.mul (V.meas k)).congr (Eventually.of_forall fun t ↦ by
      simp [SpaceTimeYX.toFun_eq_coe])
  mem_Y := by
    have hVY := (memY_def m₁ V.toFun).1 V.mem_Y
    refine (memY_def m₁ _).2 ⟨fun k ↦ ?_, ?_⟩
    · obtain ⟨M, hM⟩ := hVY.1 k
      refine ⟨M, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (norm_fourierCoeffDist_unweightDist_le W t (V t) k).trans (hM ⟨t, rfl⟩)
    · refine hVY.2.of_nonneg_of_le
        (fun k ↦ mul_nonneg (freqWeight_nonneg m₁ k) (modeSup_nonneg _ k)) fun k ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m₁ k)
      exact modeSup_le fun t ↦
        (norm_fourierCoeffDist_unweightDist_le W t (V t) k).trans
          (norm_fourierCoeff_le_modeSup (hVY.1 k) t)
  mem_X := by
    have hVX := (memX_def T m₂ V.toFun).1 V.mem_X
    have hmeas_norm : ∀ k, AEStronglyMeasurable
        (fun t : ℝ ↦ ‖fourierCoeffDist (unweightDist W t.toNNReal (V t.toNNReal)) k‖)
        (volume.restrict (timeIoo T)) := fun k ↦ by
      have h1 : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.exp (-W.w t.toNNReal k) : ℝ) : ℂ))
          (volume.restrict (timeIoo T)) :=
        ((Complex.continuous_ofReal.comp Real.continuous_exp).comp continuous_neg).measurable.comp
          (W.w_measurable k) |>.aestronglyMeasurable
      exact ((h1.mul (V.meas k)).congr (Eventually.of_forall fun t ↦ by
        simp [SpaceTimeYX.toFun_eq_coe])).norm
    have hint : ∀ k, IntegrableOn
        (fun t : ℝ ↦ ‖fourierCoeffDist (unweightDist W t.toNNReal (V t.toNNReal)) k‖)
        (timeIoo T) volume := fun k ↦
      (hVX.1 k).mono' (hmeas_norm k) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), SpaceTimeYX.toFun_eq_coe]
        exact norm_fourierCoeffDist_unweightDist_le W t.toNNReal (V t.toNNReal) k)
    refine (memX_def T m₂ _).2 ⟨hint, hVX.2.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      fun k ↦ mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m₂ k)⟩
    exact integral_mono (hint k) (hVX.1 k) fun t ↦ by
      rw [SpaceTimeYX.toFun_eq_coe]
      exact norm_fourierCoeffDist_unweightDist_le W t.toNNReal (V t.toNNReal) k

@[simp] theorem fourierCoeffDist_unweightYX {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (W : KSWeight L T) (V : SpaceTimeYX n T m₁ m₂) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (unweightYX W V t) k =
      ((Real.exp (-W.w t k) : ℝ) : ℂ) * fourierCoeffDist (V t) k := by
  simp [← SpaceTimeYX.toFun_eq_coe, unweightYX]

theorem norm_unweightYX_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (W : KSWeight L T) (V : SpaceTimeYX n T m₁ m₂) :
    ‖unweightYX W V‖ ≤ ‖V‖ := by
  have hVY := (memY_def m₁ V.toFun).1 V.mem_Y
  have hVX := (memX_def T m₂ V.toFun).1 V.mem_X
  have hUY := (memY_def m₁ (unweightYX W V).toFun).1 (unweightYX W V).mem_Y
  have hUX := (memX_def T m₂ (unweightYX W V).toFun).1 (unweightYX W V).mem_X
  rw [SpaceTimeYX.norm_def, SpaceTimeYX.norm_def]
  refine add_le_add ?_ ?_
  · rw [normY_def, normY_def]
    refine hUY.2.tsum_le_tsum (fun k ↦ ?_) hVY.2
    refine mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m₁ k)
    exact modeSup_le fun t ↦ by
      simpa [← SpaceTimeYX.toFun_eq_coe, unweightYX] using
        (norm_fourierCoeffDist_unweightDist_le W t (V t) k).trans
          (norm_fourierCoeff_le_modeSup (hVY.1 k) t)
  · rw [normX_def, normX_def]
    refine hUX.2.tsum_le_tsum (fun k ↦ ?_) hVX.2
    refine mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m₂ k)
    exact integral_mono (hUX.1 k) (hVX.1 k) fun t ↦ by
      simpa [← SpaceTimeYX.toFun_eq_coe, unweightYX] using
        norm_fourierCoeffDist_unweightDist_le W t.toNNReal (V t.toNNReal) k

/-- Unweight an element of `SpaceTimePMX n T m₁ m₂` without increasing its norm. -/
def unweightPMX {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m₁ m₂ : ℝ} (W : KSWeight L T)
    (V : SpaceTimePMX n T m₁ m₂) : SpaceTimePMX n T m₁ m₂ where
  toFun t := unweightDist W t (V t)
  mean_zero t := by
    rw [fourierCoeffDist_unweightDist, ← SpaceTimePMX.toFun_eq_coe, V.mean_zero t, mul_zero]
  support_le t ht := by
    apply PeriodicDist.ext_fourierCoeff; intro k
    have hV : V.toFun t = 0 := V.support_le t ht
    rw [fourierCoeffDist_unweightDist, ← SpaceTimePMX.toFun_eq_coe, hV]
    simp
  meas k := by
    have h1 : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.exp (-W.w t.toNNReal k) : ℝ) : ℂ))
        (volume.restrict (timeIoo T)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).comp continuous_neg).measurable.comp
        (W.w_measurable k) |>.aestronglyMeasurable
    exact (h1.mul (V.meas k)).congr (Eventually.of_forall fun t ↦ by
      simp [SpaceTimePMX.toFun_eq_coe])
  mem_PM := by
    refine (memPM_def m₁ _).2 ⟨normPM m₁ V.toFun, ?_⟩
    rintro _ ⟨⟨k, t⟩, rfl⟩
    by_cases hk : k = 0
    · simp [hk, normPM_nonneg]
    · simp only [hk, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (norm_fourierCoeffDist_unweightDist_le W t (V t) k)
        (Real.rpow_nonneg (norm_nonneg (intVec k)) m₁)).trans
        (SpaceTimePMX.rpow_mul_norm_le_normPM V t hk)
  mem_X := by
    have hVX := (memX_def T m₂ V.toFun).1 V.mem_X
    have hmeas_norm : ∀ k, AEStronglyMeasurable
        (fun t : ℝ ↦ ‖fourierCoeffDist (unweightDist W t.toNNReal (V t.toNNReal)) k‖)
        (volume.restrict (timeIoo T)) := fun k ↦ by
      have h1 : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.exp (-W.w t.toNNReal k) : ℝ) : ℂ))
          (volume.restrict (timeIoo T)) :=
        ((Complex.continuous_ofReal.comp Real.continuous_exp).comp continuous_neg).measurable.comp
          (W.w_measurable k) |>.aestronglyMeasurable
      exact ((h1.mul (V.meas k)).congr (Eventually.of_forall fun t ↦ by
        simp [SpaceTimePMX.toFun_eq_coe])).norm
    have hint : ∀ k, IntegrableOn
        (fun t : ℝ ↦ ‖fourierCoeffDist (unweightDist W t.toNNReal (V t.toNNReal)) k‖)
        (timeIoo T) volume := fun k ↦
      (hVX.1 k).mono' (hmeas_norm k) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), SpaceTimePMX.toFun_eq_coe]
        exact norm_fourierCoeffDist_unweightDist_le W t.toNNReal (V t.toNNReal) k)
    refine (memX_def T m₂ _).2 ⟨hint, hVX.2.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      fun k ↦ mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m₂ k)⟩
    exact integral_mono (hint k) (hVX.1 k) fun t ↦ by
      rw [SpaceTimePMX.toFun_eq_coe]
      exact norm_fourierCoeffDist_unweightDist_le W t.toNNReal (V t.toNNReal) k

@[simp] theorem fourierCoeffDist_unweightPMX {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (W : KSWeight L T) (V : SpaceTimePMX n T m₁ m₂) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (unweightPMX W V t) k =
      ((Real.exp (-W.w t k) : ℝ) : ℂ) * fourierCoeffDist (V t) k := by
  simp [← SpaceTimePMX.toFun_eq_coe, unweightPMX]

theorem norm_unweightPMX_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (W : KSWeight L T) (V : SpaceTimePMX n T m₁ m₂) :
    ‖unweightPMX W V‖ ≤ ‖V‖ := by
  have hVX := (memX_def T m₂ V.toFun).1 V.mem_X
  have hUX := (memX_def T m₂ (unweightPMX W V).toFun).1 (unweightPMX W V).mem_X
  rw [SpaceTimePMX.norm_def, SpaceTimePMX.norm_def]
  refine add_le_add ?_ ?_
  · refine normPM_le (normPM_nonneg m₁ V.toFun) fun t k hk ↦ ?_
    simpa [← SpaceTimePMX.toFun_eq_coe, unweightPMX] using
      (mul_le_mul_of_nonneg_left (norm_fourierCoeffDist_unweightDist_le W t (V t) k)
        (Real.rpow_nonneg (norm_nonneg (intVec k)) m₁)).trans
        (SpaceTimePMX.rpow_mul_norm_le_normPM V t hk)
  · rw [normX_def, normX_def]
    refine hUX.2.tsum_le_tsum (fun k ↦ ?_) hVX.2
    refine mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m₂ k)
    exact integral_mono (hUX.1 k) (hVX.1 k) fun t ↦ by
      simpa [← SpaceTimePMX.toFun_eq_coe, unweightPMX] using
        norm_fourierCoeffDist_unweightDist_le W t.toNNReal (V t.toNNReal) k

/-- Core algebraic identity: if `V` solves the weighted mild equation for `W` at `(t, k)` (`k ≠ 0`,
`t ≤ T`), then `ψ t = unweightDist W t (V t)` solves the unweighted mild equation at `(t, k)`. -/
theorem unweight_mild_eq {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (φ₀ : PeriodicDist n ℂ) (V : NNReal → PeriodicDist n ℂ)
    {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ≠ 0)
    (hsum : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      Summable fun j : Fin n → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (V s.toNNReal) (V s.toNNReal) k j)
    (hint : IntegrableOn (ksWeightedDuhamelIntegrand W V V t k) (Ioo 0 (t : ℝ)) volume)
    (heq : fourierCoeffDist (V t) k =
      ksWeightedLinCoeff W φ₀ t k - (2 : ℂ)⁻¹ * ksWeightedBilinCoeff W V V t k) :
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      Summable fun j : Fin n → ℤ ↦
        ksNonlinTerm L (unweightDist W s.toNNReal (V s.toNNReal))
          (unweightDist W s.toNNReal (V s.toNNReal)) k j) ∧
    IntegrableOn (fun s : ℝ ↦
      ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
        ksNonlinCoeff L (unweightDist W s.toNNReal (V s.toNNReal))
          (unweightDist W s.toNNReal (V s.toNNReal)) k) (Ioo 0 (t : ℝ)) volume ∧
    fourierCoeffDist (unweightDist W t (V t)) k =
      ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist φ₀ k -
        (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ),
          ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
            ksNonlinCoeff L (unweightDist W s.toNNReal (V s.toNNReal))
              (unweightDist W s.toNNReal (V s.toNNReal)) k := by
  have hterm_eq : ∀ (s : NNReal) (j : Fin n → ℤ),
      ksNonlinTerm L (unweightDist W s (V s)) (unweightDist W s (V s)) k j =
        ((Real.exp (-W.w s k) : ℝ) : ℂ) * ksWeightedNonlinTerm W s (V s) (V s) k j := by
    intro s j
    simp only [ksNonlinTerm_def, ksWeightedNonlinTerm_def, fourierCoeffDist_unweightDist]
    have h1 : Real.exp (-W.w s (k - j)) * Real.exp (-W.w s j) =
        Real.exp (-W.w s k) * Real.exp (W.w s k - W.w s (k - j) - W.w s j) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1c : ((Real.exp (-W.w s (k - j)) : ℝ) : ℂ) * ((Real.exp (-W.w s j) : ℝ) : ℂ) =
        ((Real.exp (-W.w s k) : ℝ) : ℂ) *
          ((Real.exp (W.w s k - W.w s (k - j) - W.w s j) : ℝ) : ℂ) := by
      exact_mod_cast h1
    calc
      -((ksInner L k j : ℝ) : ℂ) *
            (((Real.exp (-W.w s (k - j)) : ℝ) : ℂ) * fourierCoeffDist (V s) (k - j)) *
            (((Real.exp (-W.w s j) : ℝ) : ℂ) * fourierCoeffDist (V s) j)
        = (((Real.exp (-W.w s (k - j)) : ℝ) : ℂ) * ((Real.exp (-W.w s j) : ℝ) : ℂ)) *
            (-((ksInner L k j : ℝ) : ℂ) * fourierCoeffDist (V s) (k - j) *
              fourierCoeffDist (V s) j) := by ring
      _ = (((Real.exp (-W.w s k) : ℝ) : ℂ) *
            ((Real.exp (W.w s k - W.w s (k - j) - W.w s j) : ℝ) : ℂ)) *
            (-((ksInner L k j : ℝ) : ℂ) * fourierCoeffDist (V s) (k - j) *
              fourierCoeffDist (V s) j) := by rw [h1c]
      _ = _ := by ring
  have hcoeff_eq : ∀ s : NNReal,
      ksNonlinCoeff L (unweightDist W s (V s)) (unweightDist W s (V s)) k =
        ((Real.exp (-W.w s k) : ℝ) : ℂ) * ksWeightedNonlinCoeff W s (V s) (V s) k := by
    intro s
    simp only [ksNonlinCoeff_def, ksWeightedNonlinCoeff_def, hterm_eq, tsum_mul_left]
  have hint_eq : ∀ s : ℝ,
      ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
          ksNonlinCoeff L (unweightDist W s.toNNReal (V s.toNNReal))
            (unweightDist W s.toNNReal (V s.toNNReal)) k =
        ((Real.exp (-W.w t k) : ℝ) : ℂ) * ksWeightedDuhamelIntegrand W V V t k s := by
    intro s
    rw [hcoeff_eq s.toNNReal, ksWeightedDuhamelIntegrand_def]
    have h2 : Real.exp (-((t : ℝ) - s) * ksSymbol L k) * Real.exp (-W.w s.toNNReal k) =
        Real.exp (-W.w t k) *
          Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2c : ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
        ((Real.exp (-W.w s.toNNReal k) : ℝ) : ℂ) =
        ((Real.exp (-W.w t k) : ℝ) : ℂ) *
          ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) := by
      exact_mod_cast h2
    calc
      ((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
            (((Real.exp (-W.w s.toNNReal k) : ℝ) : ℂ) *
              ksWeightedNonlinCoeff W s.toNNReal (V s.toNNReal) (V s.toNNReal) k)
        = (((Real.exp (-((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ) *
            ((Real.exp (-W.w s.toNNReal k) : ℝ) : ℂ)) *
            ksWeightedNonlinCoeff W s.toNNReal (V s.toNNReal) (V s.toNNReal) k := by ring
      _ = (((Real.exp (-W.w t k) : ℝ) : ℂ) *
            ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ)) *
            ksWeightedNonlinCoeff W s.toNNReal (V s.toNNReal) (V s.toNNReal) k := by rw [h2c]
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact hsum.mono fun s hs ↦ by
      simp_rw [hterm_eq]
      exact hs.mul_left _
  · simp_rw [hint_eq]
    exact hint.const_mul _
  · rw [fourierCoeffDist_unweightDist, heq, ksWeightedLinCoeff_eq_of_le W φ₀ ht hk,
      ksWeightedBilinCoeff_eq_of_le W V V ht hk]
    simp_rw [hint_eq]
    rw [integral_const_mul]
    have h3 : Real.exp (-W.w t k) * Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) =
        Real.exp (-(t : ℝ) * ksSymbol L k) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3c : ((Real.exp (-W.w t k) : ℝ) : ℂ) *
        ((Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) : ℝ) : ℂ) =
        ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) := by
      exact_mod_cast h3
    calc
      ((Real.exp (-W.w t k) : ℝ) : ℂ) *
            (((Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist φ₀ k -
              (2 : ℂ)⁻¹ * ∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W V V t k s)
        = (((Real.exp (-W.w t k) : ℝ) : ℂ) *
            ((Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) : ℝ) : ℂ)) * fourierCoeffDist φ₀ k -
            (2 : ℂ)⁻¹ * (((Real.exp (-W.w t k) : ℝ) : ℂ) *
              ∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W V V t k s) := by ring
      _ = _ := by rw [h3c]

/-! ### 4. Shared Exponential-Integral, Case A/B, and Tonelli Helpers -/

/-- Under `IsCaseA L ∨ T < ⊤`, the presence of any unstable mode `k ∈ Ω_F` forces `T < ⊤`. -/
theorem lt_top_of_mem_omegaF {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞}
    (hCase : IsCaseA L ∨ T < ⊤) {k : Fin n → ℤ} (hk : k ∈ omegaF L) : T < ⊤ := by
  rw [mem_omegaF] at hk
  rcases hCase with hA | hfin
  · exfalso
    have hpos := ksSymbol_pos_of_isCaseA hL hA hk.1
    linarith [hk.2]
  · exact hfin

private theorem integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi 0) volume := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0

private theorem integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = 1 / c := by
  have h := integral_exp_mul_Ioi (by linarith : -c < 0) 0
  have h0 : (-c) * (0 : ℝ) = 0 := mul_zero _
  rw [h0, Real.exp_zero, neg_div_neg_eq] at h
  simpa [neg_mul] using h

/-- For `c > 0` and any horizon `T : ℝ≥0∞`, `exp(-c * t)` is integrable on `timeIoo T`. -/
theorem integrableOn_exp_neg_mul_timeIoo (T : ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (timeIoo T) volume :=
  (integrableOn_exp_neg_mul_Ioi hc).mono_set (timeIoo_subset_Ioi T)

theorem integral_exp_neg_mul_timeIoo_le (T : ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (∫ t in timeIoo T, Real.exp (-c * t)) ≤ 1 / c := by
  rw [← integral_exp_neg_mul_Ioi hc]
  exact setIntegral_mono_set (integrableOn_exp_neg_mul_Ioi hc)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall (timeIoo_subset_Ioi T))

private theorem integrableOn_exp_neg_mul_sub_Ioi {c : ℝ} (hc : 0 < c) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * (t - s))) (Ioi s) volume := by
  have h : (fun t : ℝ ↦ Real.exp (-c * (t - s))) =
      fun t : ℝ ↦ Real.exp (c * s) * Real.exp ((-c) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  rw [h]
  exact (integrableOn_exp_mul_Ioi (by linarith : -c < 0) s).const_mul _

private theorem integral_exp_neg_mul_sub_Ioi {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ t in Ioi s, Real.exp (-c * (t - s)) = 1 / c := by
  have h : (fun t : ℝ ↦ Real.exp (-c * (t - s))) =
      fun t : ℝ ↦ Real.exp (c * s) * Real.exp ((-c) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  rw [h, integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) s]
  have h1 : Real.exp (c * s) * Real.exp (-c * s) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    Real.exp (c * s) * (-Real.exp (-c * s) / -c)
      = (Real.exp (c * s) * Real.exp (-c * s)) / c := by ring
    _ = 1 / c := by rw [h1]

theorem lintegral_exp_neg_mul_sub_le (T : ℝ≥0∞) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (∫⁻ t in timeIoo T ∩ Ioi s, ENNReal.ofReal (Real.exp (-c * (t - s)))) ≤
      ENNReal.ofReal (1 / c) := by
  have hsub : timeIoo T ∩ Ioi s ⊆ Ioi s := inter_subset_right
  calc
    (∫⁻ t in timeIoo T ∩ Ioi s, ENNReal.ofReal (Real.exp (-c * (t - s))))
      ≤ ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-c * (t - s))) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ t in Ioi s, Real.exp (-c * (t - s))) :=
        (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_sub_Ioi hc s)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (1 / c) := by rw [integral_exp_neg_mul_sub_Ioi hc s]

/-- Volume bound on `timeIoo T ∩ Ioi s` when `T < ⊤`. -/
theorem volume_timeIoo_inter_Ioi_le {T : ℝ≥0∞} (hT : T < ⊤) (s : ℝ) :
    volume (timeIoo T ∩ Ioi s) ≤ ENNReal.ofReal T.toReal := by
  rcases eq_or_ne T 0 with rfl | hT0
  · have h : timeIoo 0 = ∅ := by ext t; simp
    simp [h]
  · have hpos : 0 < T := pos_iff_ne_zero.2 hT0
    rw [timeIoo_eq_Ioo_toReal hpos hT]
    calc
      volume (Ioo 0 T.toReal ∩ Ioi s) ≤ volume (Ioo 0 T.toReal) :=
        measure_mono inter_subset_left
      _ = ENNReal.ofReal T.toReal := by simp [Real.volume_Ioo]

/-- Bound on `∫⁻ t in timeIoo T ∩ Ioi s, exp(W.w t k - W.w s k - (t - s) σ(k))` for `k ∈ Ω_F`. -/
theorem lintegral_weight_kernel_omegaF_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) (hCase : IsCaseA L ∨ T < ⊤)
    {k : Fin n → ℤ} (hk : k ∈ omegaF L) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ t in timeIoo T ∩ Ioi s,
      ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
        (t - s) * ksSymbol L k))) ≤ ENNReal.ofReal (W.C₁ * T.toReal) := by
  have hTfin : T < ⊤ := lt_top_of_mem_omegaF hL hCase hk
  have hkne : k ≠ 0 := (mem_omegaF.1 hk).1
  have hle : ∀ t ∈ timeIoo T ∩ Ioi s,
      ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
        (t - s) * ksSymbol L k)) ≤ ENNReal.ofReal W.C₁ := by
    intro t ht
    have ht1 := mem_timeIoo.1 ht.1
    have hst : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal ht.2.le
    have htT : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
    have hts : ((t.toNNReal : ℝ) - (s.toNNReal : ℝ)) = t - s := by
      rw [Real.coe_toNNReal t ht1.1.le, Real.coe_toNNReal s hs]
    have hb := W.exp_bound hst htT k hkne
    rw [hts] at hb
    exact ENNReal.ofReal_le_ofReal hb
  calc
    (∫⁻ t in timeIoo T ∩ Ioi s,
        ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
          (t - s) * ksSymbol L k)))
      ≤ ∫⁻ _ in timeIoo T ∩ Ioi s, ENNReal.ofReal W.C₁ :=
        setLIntegral_mono_ae' ((measurableSet_timeIoo T).inter measurableSet_Ioi)
          (Eventually.of_forall hle)
    _ = ENNReal.ofReal W.C₁ * volume (timeIoo T ∩ Ioi s) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal W.C₁ * ENNReal.ofReal T.toReal := by
        gcongr; exact volume_timeIoo_inter_Ioi_le hTfin s
    _ = ENNReal.ofReal (W.C₁ * T.toReal) :=
        (ENNReal.ofReal_mul W.C₁_pos.le).symm

/-- Bound on `∫⁻ t in timeIoo T ∩ Ioi s, exp(W.w t k - W.w s k - (t - s) σ(k))` for `k ∈ Ω_I`. -/
theorem lintegral_weight_kernel_omegaI_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) {k : Fin n → ℤ} (hk : k ∈ omegaI L) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ t in timeIoo T ∩ Ioi s,
      ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
        (t - s) * ksSymbol L k))) ≤
      ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) := by
  have hkne : k ≠ 0 := (mem_omegaI.1 hk).1
  have hc : 0 < W.δ * ‖intVec k‖ ^ 4 :=
    mul_pos W.δ_pos (pow_pos (norm_intVec_pos_of_ne_zero hkne) 4)
  have hle : ∀ t ∈ timeIoo T ∩ Ioi s,
      ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
        (t - s) * ksSymbol L k)) ≤
      ENNReal.ofReal (Real.exp W.C₂) *
        ENNReal.ofReal (Real.exp (-(W.δ * ‖intVec k‖ ^ 4) * (t - s))) := by
    intro t ht
    have ht1 := mem_timeIoo.1 ht.1
    have hst : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal ht.2.le
    have htT : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
    have hts : ((t.toNNReal : ℝ) - (s.toNNReal : ℝ)) = t - s := by
      rw [Real.coe_toNNReal t ht1.1.le, Real.coe_toNNReal s hs]
    have hb := W.exp_decay_omegaI hst htT hk
    rw [hts] at hb
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (hb.trans_eq ?_)
    congr 2
    ring
  calc
    (∫⁻ t in timeIoo T ∩ Ioi s,
        ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
          (t - s) * ksSymbol L k)))
      ≤ ∫⁻ t in timeIoo T ∩ Ioi s,
          ENNReal.ofReal (Real.exp W.C₂) *
            ENNReal.ofReal (Real.exp (-(W.δ * ‖intVec k‖ ^ 4) * (t - s))) :=
        setLIntegral_mono_ae' ((measurableSet_timeIoo T).inter measurableSet_Ioi)
          (Eventually.of_forall hle)
    _ = ENNReal.ofReal (Real.exp W.C₂) *
          ∫⁻ t in timeIoo T ∩ Ioi s,
            ENNReal.ofReal (Real.exp (-(W.δ * ‖intVec k‖ ^ 4) * (t - s))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp W.C₂) * ENNReal.ofReal (1 / (W.δ * ‖intVec k‖ ^ 4)) := by
        gcongr; exact lintegral_exp_neg_mul_sub_le T hc s
    _ = ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_one_div]

/-- Tonelli swap on the triangle `0 < s < t < T` in `ℝ≥0∞`. -/
theorem lintegral_triangle_swap (T : ℝ≥0∞) {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, g t s) =
      ∫⁻ s in timeIoo T, ∫⁻ t in timeIoo T ∩ Ioi s, g t s := by
  let A : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hlhs : (∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, g t s) =
      ∫⁻ t in timeIoo T, ∫⁻ s in timeIoo T, A.indicator (Function.uncurry g) (t, s) := by
    refine setLIntegral_congr_fun (measurableSet_timeIoo T) fun t ht ↦ ?_
    have ht1 := mem_timeIoo.1 ht
    rw [← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator (measurableSet_timeIoo T)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · have hsT : s ∈ timeIoo T := mem_timeIoo.2 ⟨hs.1, by
        have h1 : ENNReal.ofReal s < ENNReal.ofReal t :=
          (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans hs.2)).2 hs.2
        exact h1.trans ht1.2⟩
      simp [hs, hsT, A, hs.2]
    · by_cases hsT : s ∈ timeIoo T
      · have hsT1 := mem_timeIoo.1 hsT
        have hnot : ¬ (s < t) := fun hlt ↦ hs ⟨hsT1.1, hlt⟩
        simp [hs, hsT, A, hnot]
      · simp [hs, hsT]
  have hrhs : (∫⁻ s in timeIoo T, ∫⁻ t in timeIoo T ∩ Ioi s, g t s) =
      ∫⁻ s in timeIoo T, ∫⁻ t in timeIoo T, A.indicator (Function.uncurry g) (t, s) := by
    refine setLIntegral_congr_fun (measurableSet_timeIoo T) fun s _ ↦ ?_
    rw [← lintegral_indicator ((measurableSet_timeIoo T).inter measurableSet_Ioi),
      ← lintegral_indicator (measurableSet_timeIoo T)]
    refine lintegral_congr fun t ↦ ?_
    by_cases htT : t ∈ timeIoo T
    · by_cases hst : s < t
      · simp [htT, hst, A]
      · simp [htT, hst, A]
    · simp [htT]
  rw [hlhs, hrhs]
  exact lintegral_lintegral_swap (hg.indicator hA).aemeasurable

/-- Measurability of `s ↦ ksWeightedNonlinCoeff W s (F s) (G s) k` on `timeIoo T` when `F, G`
have measurable modes and the series is a.e. summable on `timeIoo T`. -/
theorem aestronglyMeasurable_ksWeightedNonlinCoeff {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) {F G : NNReal → PeriodicDist n ℂ}
    (hF : ∀ k, AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hG : ∀ k, AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (G s.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (k : Fin n → ℤ)
    (hsum : ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j) :
    AEStronglyMeasurable (fun s : ℝ ↦
      ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (volume.restrict (timeIoo T)) := by
  have hterm : ∀ j : Fin n → ℤ, AEStronglyMeasurable (fun s : ℝ ↦
      ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j)
      (volume.restrict (timeIoo T)) := fun j ↦ by
    have hw : AEStronglyMeasurable (fun s : ℝ ↦
        ((Real.exp (W.w s.toNNReal k - W.w s.toNNReal (k - j) - W.w s.toNNReal j) : ℝ) : ℂ))
        (volume.restrict (timeIoo T)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
        (((W.w_measurable k).sub (W.w_measurable (k - j))).sub
          (W.w_measurable j))).aestronglyMeasurable
    have hprod : AEStronglyMeasurable
        (fun s : ℝ ↦ ksNonlinTerm L (F s.toNNReal) (G s.toNNReal) k j)
        (volume.restrict (timeIoo T)) :=
      ((aestronglyMeasurable_const.mul (hF (k - j))).mul (hG j)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    exact (hw.mul hprod).congr (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℤ)
  let sFin : ℕ → Finset (Fin n → ℤ) := fun N ↦ (Finset.range N).image e
  have hs_tendsto : Tendsto sFin atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro A
    have hex : ∀ j ∈ A, ∃ m : ℕ, e m = j := fun j _ ↦ he j
    choose idx hidx using hex
    refine ⟨(A.attach.sup fun x ↦ idx x.1 x.2) + 1, fun N hN j hj ↦ ?_⟩
    rw [Finset.mem_image]
    refine ⟨idx j hj, Finset.mem_range.2 ?_, hidx j hj⟩
    have hle : idx j hj ≤ A.attach.sup fun x ↦ idx x.1 x.2 :=
      Finset.le_sup (f := fun x : {x // x ∈ A} ↦ idx x.1 x.2) (Finset.mem_attach A ⟨j, hj⟩)
    omega
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N s ↦ ∑ j ∈ sFin N,
      ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hterm j) ?_
  filter_upwards [hsum] with s hs
  exact hs.hasSum.comp hs_tendsto

/-- Measurability of the weighted Duhamel output `t ↦ ksWeightedBilinCoeff W F G t k` on
`timeIoo T`, via factorization of `exp(W.w t k - t σ(k))` and continuity of the primitive. -/
theorem aestronglyMeasurable_ksWeightedBilinCoeff {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) {F G : NNReal → PeriodicDist n ℂ}
    (k : Fin n → ℤ)
    (hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hint : ∀ t : ℝ, t ∈ timeIoo T →
      IntegrableOn (fun s : ℝ ↦
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k) (Ioo 0 t) volume) :
    AEStronglyMeasurable (fun t : ℝ ↦ ksWeightedBilinCoeff W F G t.toNNReal k)
      (volume.restrict (timeIoo T)) := by
  by_cases hk : k = 0
  · subst hk
    simpa using (aestronglyMeasurable_const (b := (0 : ℂ)))
  let g : ℝ → ℂ := fun s ↦
    ((Real.exp (s * ksSymbol L k - W.w s.toNNReal k) : ℝ) : ℂ) *
      ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k
  have hg_int : ∀ t ∈ timeIoo T, IntegrableOn g (Ioo 0 t) volume := by
    intro t ht
    have ht1 := mem_timeIoo.1 ht
    have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by
      have hle : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
      simpa [Real.coe_toNNReal t ht1.1.le] using Ioo_subset_timeIoo hle
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) := by
      have hw : AEStronglyMeasurable (fun s : ℝ ↦
          ((Real.exp (s * ksSymbol L k - W.w s.toNNReal k) : ℝ) : ℂ))
          (volume.restrict (Ioo 0 t)) :=
        ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
          ((measurable_id.mul_const (ksSymbol L k)).sub (W.w_measurable k))).aestronglyMeasurable
      exact hw.mul (hmeas.mono_set hsub)
    have hM : ∃ M : ℝ, ∀ s ∈ Ioo (0 : ℝ) t,
        ‖((Real.exp (s * ksSymbol L k - W.w s.toNNReal k) : ℝ) : ℂ)‖ ≤ M := by
      refine ⟨Real.exp (max (t * ksSymbol L k) 0), fun s hs ↦ ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.2
      have hwn : 0 ≤ W.w s.toNNReal k := W.w_nonneg s.toNNReal k
      rcases le_or_gt (ksSymbol L k) 0 with hσ | hσ
      · have h1 : s * ksSymbol L k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1.le hσ
        linarith [le_max_right (t * ksSymbol L k) 0]
      · have h1 : s * ksSymbol L k ≤ t * ksSymbol L k :=
          mul_le_mul_of_nonneg_right hs.2.le hσ.le
        linarith [le_max_left (t * ksSymbol L k) 0]
    obtain ⟨M, hM⟩ := hM
    refine ((hint t ht).norm.const_mul M).mono' hmeas_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _)
  let P : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hP_cont : ContinuousOn P (timeIoo T) := by
    intro t₀ ht₀
    have ht₀1 := mem_timeIoo.1 ht₀
    have hopen : IsOpen (timeIoo T) := by
      rcases eq_or_ne T ⊤ with rfl | hTfin
      · rw [timeIoo_top]; exact isOpen_Ioi
      · have hpos : 0 < T := by
          by_contra h
          have hT0 : T = 0 := le_antisymm (not_lt.1 h) bot_le
          have := ht₀1.2; simp [hT0] at this
        rw [timeIoo_eq_Ioo_toReal hpos (lt_top_iff_ne_top.2 hTfin)]
        exact isOpen_Ioo
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t₀ ht₀
    have ht₁_eq : t₀ < t₀ + δ / 2 := by linarith
    have ht₁_nonneg : 0 ≤ t₀ + δ / 2 := by linarith [ht₀1.1]
    have ht₁ : t₀ + δ / 2 ∈ timeIoo T := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : (t₀ + δ / 2) - t₀ = δ / 2 := by ring
      rw [this, abs_of_pos (half_pos hδ)]; linarith)
    have hIint : IntervalIntegrable g volume 0 (t₀ + δ / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁_nonneg]
      exact hg_int (t₀ + δ / 2) ht₁
    have hcont_uIcc : ContinuousOn P (uIcc 0 (t₀ + δ / 2)) :=
      intervalIntegral.continuousOn_primitive_interval' hIint (by simp)
    have hnhds : uIcc 0 (t₀ + δ / 2) ∈ 𝓝 t₀ := by
      rw [uIcc_of_le ht₁_nonneg]
      exact Icc_mem_nhds ht₀1.1 ht₁_eq
    exact (hcont_uIcc.continuousAt hnhds).continuousWithinAt
  have hP_meas : AEStronglyMeasurable P (volume.restrict (timeIoo T)) :=
    hP_cont.aestronglyMeasurable (measurableSet_timeIoo T)
  have hpre : AEStronglyMeasurable
      (fun t : ℝ ↦ ((Real.exp (W.w t.toNNReal k - t * ksSymbol L k) : ℝ) : ℂ))
      (volume.restrict (timeIoo T)) :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      ((W.w_measurable k).sub (measurable_id.mul_const (ksSymbol L k)))).aestronglyMeasurable
  refine (hpre.mul hP_meas).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_timeIoo T)] with t ht
  have ht1 := mem_timeIoo.1 ht
  have ht_le : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
  rw [ksWeightedBilinCoeff_eq_of_le W F G ht_le hk, Real.coe_toNNReal t ht1.1.le]
  have hP_eq : P t = ∫ s in Ioo (0 : ℝ) t, g s := by
    rw [show P t = ∫ s in (0 : ℝ)..t, g s from rfl,
      intervalIntegral.integral_of_le ht1.1.le, integral_Ioc_eq_integral_Ioo]
  change ((Real.exp (W.w t.toNNReal k - t * ksSymbol L k) : ℝ) : ℂ) * P t = _
  rw [hP_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [ksWeightedDuhamelIntegrand_def, Real.coe_toNNReal t ht1.1.le]
  have hexp : Real.exp (W.w t.toNNReal k - t * ksSymbol L k) *
      Real.exp (s * ksSymbol L k - W.w s.toNNReal k) =
      Real.exp (W.w t.toNNReal k - W.w s.toNNReal k - (t - s) * ksSymbol L k) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpc : ((Real.exp (W.w t.toNNReal k - t * ksSymbol L k) : ℝ) : ℂ) *
      ((Real.exp (s * ksSymbol L k - W.w s.toNNReal k) : ℝ) : ℂ) =
      ((Real.exp (W.w t.toNNReal k - W.w s.toNNReal k - (t - s) * ksSymbol L k) : ℝ) : ℂ) := by
    exact_mod_cast hexp
  dsimp only [g]
  calc
    ((Real.exp (W.w t.toNNReal k - t * ksSymbol L k) : ℝ) : ℂ) *
          (((Real.exp (s * ksSymbol L k - W.w s.toNNReal k) : ℝ) : ℂ) *
            ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      = (((Real.exp (W.w t.toNNReal k - t * ksSymbol L k) : ℝ) : ℂ) *
          ((Real.exp (s * ksSymbol L k - W.w s.toNNReal k) : ℝ) : ℂ)) *
          ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k := by ring
    _ = _ := by rw [hexpc]

/-- Measurability of the weighted linear semigroup output `t ↦ ksWeightedLinCoeff W ψ₀ t k`
on `timeIoo T`. -/
theorem aestronglyMeasurable_ksWeightedLinCoeff {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) (ψ₀ : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ksWeightedLinCoeff W ψ₀ t.toNNReal k)
      (volume.restrict (timeIoo T)) := by
  by_cases hk : k = 0
  · subst hk; simpa using (aestronglyMeasurable_const (b := (0 : ℂ)))
  have h1 : AEStronglyMeasurable
      (fun t : ℝ ↦ ((Real.exp (W.w t.toNNReal k - t * ksSymbol L k) : ℝ) : ℂ) *
        fourierCoeffDist ψ₀ k)
      (volume.restrict (timeIoo T)) :=
    (((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      ((W.w_measurable k).sub (measurable_id.mul_const (ksSymbol L k)))).aestronglyMeasurable).mul
      aestronglyMeasurable_const
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_timeIoo T)] with t ht
  have ht1 := mem_timeIoo.1 ht
  have ht_le : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
  rw [ksWeightedLinCoeff_eq_of_le W ψ₀ ht_le hk, Real.coe_toNNReal t ht1.1.le]

end Papers.arxiv_2308_08078
