module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivangi Mittal, Yogesh M. Joshi, Sachin
   Shanbhag, "The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear",
   arXiv:2301.11131, https://arxiv.org/abs/2301.11131v1, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11131.GiesekusModel
public import Papers.arxiv_2301_11131.FourierHarmonicBalance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Harmonic Balance System for the Single-Mode Giesekus Model

Formalizes the parity-restricted harmonic balance (HB) discretization of the single-mode Giesekus
constitutive model under simple oscillatory shear $\gamma(t) = \gamma_0 \sin(\omega t)$ ($\eta_s
= 0$), the $(6H - 2)$-dimensional unknown and residual packing, the exact Fourier-projection and
discrete-convolution derivation from the Giesekus ODEs, Hermitian conjugate-symmetry closure and
dynamic rheological moduli, dimensionless Fourier waveform derivatives, and the exact
upper-convected Maxwell ($\alpha = 0$) root for $H \ge 2$.

## Main declarations

- **Even/odd truncated stress series**: `giesekusEvenSeries`, `giesekusOddSeries`,
  `giesekusEvenSeries_eq_trigPolyEval`, `giesekusOddSeries_eq_trigPolyEval`,
  `hasDerivAt_giesekusEvenSeries`, `hasDerivAt_giesekusOddSeries`,
  `giesekusEvenSeries_half_period_eq`, `giesekusOddSeries_half_period_neg`.
- **$(6H - 2)$-dimensional HB vector packing**: `hbStateDim_eq`, `packHBVec`, `unpackA11`,
  `unpackB22`, `unpackC12`, `packHBVec_unpack`, `unpackA11_packHBVec`, `unpackB22_packHBVec`,
  `unpackC12_packHBVec`, `giesekusHBResidualVec`, `giesekusHBResidualVec_eq_zero_iff`.
- **Giesekus HB algebraic residuals & Fourier projection**: `giesekusHBRes11`, `giesekusHBRes22`,
  `giesekusHBRes12`, `complexGiesekusRes11`, `complexGiesekusRes22`, `complexGiesekusRes12`,
  `complexGiesekusRes_re_of_im_eq_zero`, `fourierCoeffOn_complexGiesekusRes11_even`,
  `fourierCoeffOn_complexGiesekusRes11_odd`, `fourierCoeffOn_complexGiesekusRes22_even`,
  `fourierCoeffOn_complexGiesekusRes22_odd`, `fourierCoeffOn_complexGiesekusRes12_odd`,
  `fourierCoeffOn_complexGiesekusRes12_even`.
- **Conjugate symmetry, dynamic moduli & dimensionless series**:
  `isConjugateSymmetric_giesekusHBRes11`, `isConjugateSymmetric_giesekusHBRes22`,
  `giesekusHBRes12_neg_sub_one_of_isConjugateSymmetric`, `giesekusEvenSeries_eq_real_sincos`,
  `giesekusOddSeries_eq_real_sincos`, `hbShearModulus'`, `hbShearModulus''`,
  `hbFirstNormalModulus'`, `hbFirstNormalModulus''`, `hbSecondNormalModulus'`,
  `hbSecondNormalModulus''`, `hbFirstNormalModulus'_eq_sub`, `hbFirstNormalModulus''_eq_sub`,
  `giesekusOddSeries_eq_hbShearModulus`, `giesekusEvenSeries_eq_hbSecondNormalModulus`,
  `giesekusEvenSeries_sub_eq_hbFirstNormalModulus`, `nondimFourierSigma11`,
  `nondimFourierSigma22`, `nondimFourierSigma12`, `nondimFourierSigma11_eq_giesekusEvenSeries`,
  `nondimFourierSigma22_eq_giesekusEvenSeries`, `nondimFourierSigma12_eq_giesekusOddSeries`,
  `nondimFourierDSigma11`, `nondimFourierDSigma22`, `nondimFourierDSigma12`,
  `hasDerivAt_nondimFourierSigma11`, `hasDerivAt_nondimFourierSigma22`,
  `hasDerivAt_nondimFourierSigma12`.
- **Exact UCM ($\alpha = 0$) HB root**: `ucmCoeff11`, `ucmCoeff22`, `ucmCoeff12`,
  `isConjugateSymmetric_ucmCoeff11`, `isConjugateSymmetric_ucmCoeff22`,
  `isConjugateSymmetric_ucmCoeff12`, `giesekusHBRes11_ucm`, `giesekusHBRes22_ucm`,
  `giesekusHBRes12_ucm`, `giesekusHBResidualVec_ucm`, `giesekusEvenSeries_ucm_re`,
  `giesekusOddSeries_ucm_re`, `hbShearModulus_ucm`, `hbFirstNormalModulus_ucm`,
  `hbModuliPrinted_counterexample`.

## Source correspondence

Corresponds to `giesekus.latex` (`arXiv:2301.11131v1`) and
`Supplementary_material.pdf`: Section 2.2 (ll. 480–546, `eq:stress_fourier_series`–`eq:vectorR`),
Supplementary Material Section 2 (Eqs. (4)–(22)), and Sections 2.4–2.5 (ll. 618–655,
`eq:sigma`–`eq:dSigma`).

## Formalization notes

- `Supplementary_material.pdf` (Sec. 2, pp. S6, S8) writes dummy index $q$ in $C_{2p+1}
  C_{2(k-q)-1}$ (Eqs. (14), (21)) and $|2k| > 2H$, $|2k+1| > 2H+1$; `giesekus.latex`
  (ll. 510–520) gives the exact index $m$ and bounds $|j| > 2H - 2$, $|j| > 2H - 1$.
- `giesekus.latex` (ll. 543–545) omits the $1/\gamma_0$ (shear) and $1/\gamma_0^2$ (normal)
  normalizations from `eq:shear`–`eq:secondNormal` and `eq:sigma`, and doubles the $n = 0$ mode in
  $F_n'', S_n''$; `hbShearModulus*`, `hbFirstNormalModulus*`, `hbSecondNormalModulus*` are repaired
  accordingly (`*Printed` variants witness literal formulas in `hbModuliPrinted_counterexample`).
-/

public section

open Complex MeasureTheory
open scoped BigOperators Real

namespace Papers.arxiv_2301_11131

/-! ### 1. Even and Odd Truncated Stress Fourier Series -/

/-- Even-harmonic series $\sum_{k=-(H-1)}^{H-1} A_{2k} e^{i 2k \omega t}$
(`eq:stress_fourier_series`, Supp. Eq. (4)). -/
noncomputable def giesekusEvenSeries (H : ℕ) (A : ℤ → ℂ) (ω t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
    A (2 * k) * Complex.exp (Complex.I * (2 * k : ℤ) * ω * t)
theorem giesekusEvenSeries_def (H : ℕ) (A : ℤ → ℂ) (ω t : ℝ) :
    giesekusEvenSeries H A ω t = ∑ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
      A (2 * k) * Complex.exp (Complex.I * (2 * k : ℤ) * ω * t) := by rfl

@[simp] theorem giesekusEvenSeries_zero (H : ℕ) (ω t : ℝ) : giesekusEvenSeries H 0 ω t = 0 := by
  simp [giesekusEvenSeries_def]

@[continuity, fun_prop] theorem continuous_giesekusEvenSeries (H : ℕ) (A : ℤ → ℂ) (ω : ℝ) :
    Continuous (giesekusEvenSeries H A ω) := by unfold giesekusEvenSeries; fun_prop

/-- Odd-harmonic series $\sum_{k=-H}^{H-1} C_{2k+1} e^{i (2k+1) \omega t}$
(`eq:stress_fourier_series`, Supp. Eq. (4)). -/
noncomputable def giesekusOddSeries (H : ℕ) (C : ℤ → ℂ) (ω t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
    C (2 * k + 1) * Complex.exp (Complex.I * (2 * k + 1 : ℤ) * ω * t)
theorem giesekusOddSeries_def (H : ℕ) (C : ℤ → ℂ) (ω t : ℝ) :
    giesekusOddSeries H C ω t = ∑ k ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
      C (2 * k + 1) * Complex.exp (Complex.I * (2 * k + 1 : ℤ) * ω * t) := by rfl

@[simp] theorem giesekusOddSeries_zero (H : ℕ) (ω t : ℝ) : giesekusOddSeries H 0 ω t = 0 := by
  simp [giesekusOddSeries_def]

@[continuity, fun_prop] theorem continuous_giesekusOddSeries (H : ℕ) (C : ℤ → ℂ) (ω : ℝ) :
    Continuous (giesekusOddSeries H C ω) := by unfold giesekusOddSeries; fun_prop

/-- Equivalence of `giesekusEvenSeries H A` with `trigPolyEval (2 * H - 2) A` for $H \ge 1$. -/
theorem giesekusEvenSeries_eq_trigPolyEval {H : ℕ} (hH : 1 ≤ H) {A : ℤ → ℂ}
    (hA : ∀ n : ℤ, Odd n → A n = 0) (ω t : ℝ) :
    giesekusEvenSeries H A ω t = trigPolyEval (2 * H - 2) A ω t := by
  rw [giesekusEvenSeries_def, trigPolyEval_two_mul_sub_two_eq_sum_even hH hA]

/-- Equivalence of `giesekusOddSeries H C` with `trigPolyEval (2 * H - 1) C` for $H \ge 1$. -/
theorem giesekusOddSeries_eq_trigPolyEval {H : ℕ} (hH : 1 ≤ H) {C : ℤ → ℂ}
    (hC : ∀ n : ℤ, Even n → C n = 0) (ω t : ℝ) :
    giesekusOddSeries H C ω t = trigPolyEval (2 * H - 1) C ω t := by
  rw [giesekusOddSeries_def, trigPolyEval_two_mul_sub_one_eq_sum_odd hH hC]

private theorem hasDerivAt_cexp_mode (n : ℤ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * n * ω * s))
      (Complex.I * n * ω * Complex.exp (Complex.I * n * ω * t)) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ z * (Complex.I * n * ω)) (Complex.I * n * ω) (t : ℂ) :=
    hasDerivAt_mul_const (Complex.I * (n : ℂ) * (ω : ℂ))
  convert (hlin.cexp).comp_ofReal using 1
  · ext1 s; congr 1; ring
  · rw [mul_comm (Complex.exp _)]; congr 2; ring

/-- Termwise time derivative of `giesekusEvenSeries` (Supplementary Material Eq. (10)). -/
theorem hasDerivAt_giesekusEvenSeries (H : ℕ) (A : ℤ → ℂ) (ω t : ℝ) :
    HasDerivAt (fun s ↦ giesekusEvenSeries H A ω s)
      (giesekusEvenSeries H (fun n ↦ Complex.I * n * ω * A n) ω t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1))
    fun k _ ↦ (hasDerivAt_cexp_mode (2 * k) ω t).const_mul (A (2 * k))
  simpa only [giesekusEvenSeries_def, mul_left_comm, mul_assoc] using hsum

/-- Termwise time derivative of `giesekusOddSeries` (Supplementary Material Eq. (15)). -/
theorem hasDerivAt_giesekusOddSeries (H : ℕ) (C : ℤ → ℂ) (ω t : ℝ) :
    HasDerivAt (fun s ↦ giesekusOddSeries H C ω s)
      (giesekusOddSeries H (fun n ↦ Complex.I * n * ω * C n) ω t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1))
    fun k _ ↦ (hasDerivAt_cexp_mode (2 * k + 1) ω t).const_mul (C (2 * k + 1))
  simpa only [giesekusOddSeries_def, mul_left_comm, mul_assoc] using hsum

/-- Half-period invariance $t \mapsto t + \pi / \omega$ of `giesekusEvenSeries`. -/
theorem giesekusEvenSeries_half_period_eq (H : ℕ) (A : ℤ → ℂ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    giesekusEvenSeries H A ω (t + Real.pi / ω) = giesekusEvenSeries H A ω t := by
  rw [giesekusEvenSeries_def, giesekusEvenSeries_def]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.I * ((2 * k : ℤ) : ℂ) * (ω : ℂ) * ((t + Real.pi / ω : ℝ) : ℂ) =
      Complex.I * ((2 * k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; rw [mul_assoc _ (ω : ℂ), mul_add (ω : ℂ), mul_div_cancel₀ _ hωc]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Half-period anti-periodicity $t \mapsto t + \pi / \omega$ of `giesekusOddSeries`. -/
theorem giesekusOddSeries_half_period_neg (H : ℕ) (C : ℤ → ℂ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    giesekusOddSeries H C ω (t + Real.pi / ω) = -giesekusOddSeries H C ω t := by
  rw [giesekusOddSeries_def, giesekusOddSeries_def, ← Finset.sum_neg_distrib]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.I * ((2 * k + 1 : ℤ) : ℂ) * (ω : ℂ) * ((t + Real.pi / ω : ℝ) : ℂ) =
      Complex.I * ((2 * k + 1 : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) +
        ((k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
    push_cast; rw [mul_assoc _ (ω : ℂ), mul_add (ω : ℂ), mul_div_cancel₀ _ hωc]; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]; ring

/-! ### 2. $(6H - 2)$-Dimensional Unknown and Residual Vector Packing -/

/-- Total dimension $(2H - 1) + (2H - 1) + 2H = 6H - 2$ for $H \ge 1$ (`eq:vectorM`). -/
theorem hbStateDim_eq (H : ℕ) (hH : 1 ≤ H) : (2 * H - 1) + (2 * H - 1) + 2 * H = 6 * H - 2 := by
  omega

/-- Packs $\{A_{2k}\}$, $\{B_{2k}\}$, $\{C_{2k+1}\}$ into a $(6H - 2)$-vector (`eq:vectorM`). -/
def packHBVec (H : ℕ) (A B C : ℤ → ℂ) (j : Fin (6 * H - 2)) : ℂ :=
  if j.1 < 2 * H - 1 then A (2 * ((j.1 : ℤ) - ((H : ℤ) - 1)))
  else if j.1 < 4 * H - 2 then B (2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1)))
  else C (2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1)
theorem packHBVec_def (H : ℕ) (A B C : ℤ → ℂ) (j : Fin (6 * H - 2)) :
    packHBVec H A B C j = if j.1 < 2 * H - 1 then A (2 * ((j.1 : ℤ) - ((H : ℤ) - 1)))
      else if j.1 < 4 * H - 2 then B (2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1)))
      else C (2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1) := by rfl

/-- Unpacks the $\sigma_{11}$ coefficients $A_n$ from a $(6H - 2)$-dimensional HB vector. -/
def unpackA11 (H : ℕ) (M : Fin (6 * H - 2) → ℂ) (n : ℤ) : ℂ :=
  if h : Even n ∧ -(2 * (H : ℤ) - 2) ≤ n ∧ n ≤ 2 * (H : ℤ) - 2 then
    M ⟨((n / 2) + ((H : ℤ) - 1)).toNat, by rcases h with ⟨⟨k, rfl⟩, _, _⟩; omega⟩ else 0
theorem unpackA11_def (H : ℕ) (M : Fin (6 * H - 2) → ℂ) (n : ℤ) :
    unpackA11 H M n = if h : Even n ∧ -(2 * (H : ℤ) - 2) ≤ n ∧ n ≤ 2 * (H : ℤ) - 2 then
      M ⟨((n / 2) + ((H : ℤ) - 1)).toNat, by rcases h with ⟨⟨k, rfl⟩, _, _⟩; omega⟩ else 0 := by rfl

/-- Unpacks the $\sigma_{22}$ coefficients $B_n$ from a $(6H - 2)$-dimensional HB vector. -/
def unpackB22 (H : ℕ) (M : Fin (6 * H - 2) → ℂ) (n : ℤ) : ℂ :=
  if h : Even n ∧ -(2 * (H : ℤ) - 2) ≤ n ∧ n ≤ 2 * (H : ℤ) - 2 then
    M ⟨(2 * H - 1) + ((n / 2) + ((H : ℤ) - 1)).toNat, by rcases h with ⟨⟨k, rfl⟩, _, _⟩; omega⟩
  else 0
theorem unpackB22_def (H : ℕ) (M : Fin (6 * H - 2) → ℂ) (n : ℤ) :
    unpackB22 H M n = if h : Even n ∧ -(2 * (H : ℤ) - 2) ≤ n ∧ n ≤ 2 * (H : ℤ) - 2 then
      M ⟨(2 * H - 1) + ((n / 2) + ((H : ℤ) - 1)).toNat, by rcases h with ⟨⟨k, rfl⟩, _, _⟩; omega⟩
    else 0 := by rfl

/-- Unpacks the $\sigma_{12}$ coefficients $C_n$ from a $(6H - 2)$-dimensional HB vector. -/
def unpackC12 (H : ℕ) (M : Fin (6 * H - 2) → ℂ) (n : ℤ) : ℂ :=
  if h : Odd n ∧ -(2 * (H : ℤ) - 1) ≤ n ∧ n ≤ 2 * (H : ℤ) - 1 then
    M ⟨(4 * H - 2) + (((n - 1) / 2) + (H : ℤ)).toNat, by rcases h with ⟨⟨k, rfl⟩, _, _⟩; omega⟩
  else 0
theorem unpackC12_def (H : ℕ) (M : Fin (6 * H - 2) → ℂ) (n : ℤ) :
    unpackC12 H M n = if h : Odd n ∧ -(2 * (H : ℤ) - 1) ≤ n ∧ n ≤ 2 * (H : ℤ) - 1 then
      M ⟨(4 * H - 2) + (((n - 1) / 2) + (H : ℤ)).toNat, by rcases h with ⟨⟨k, rfl⟩, _, _⟩; omega⟩
    else 0 := by rfl

theorem unpackA11_eq_zero_of_odd (H : ℕ) (M : Fin (6 * H - 2) → ℂ) {n : ℤ} (hn : Odd n) :
    unpackA11 H M n = 0 := by rw [unpackA11_def]; simp [Int.not_even_iff_odd.mpr hn]

theorem unpackA11_eq_zero_of_lt (H : ℕ) (M : Fin (6 * H - 2) → ℂ) {n : ℤ}
    (hn : 2 * (H : ℤ) - 2 < |n|) : unpackA11 H M n = 0 := by
  rw [lt_abs] at hn; rw [unpackA11_def]
  simp only [show ¬(Even n ∧ -(2 * (H : ℤ) - 2) ≤ n ∧ n ≤ 2 * (H : ℤ) - 2) by omega, ↓reduceDIte]

theorem unpackB22_eq_zero_of_odd (H : ℕ) (M : Fin (6 * H - 2) → ℂ) {n : ℤ} (hn : Odd n) :
    unpackB22 H M n = 0 := by rw [unpackB22_def]; simp [Int.not_even_iff_odd.mpr hn]

theorem unpackB22_eq_zero_of_lt (H : ℕ) (M : Fin (6 * H - 2) → ℂ) {n : ℤ}
    (hn : 2 * (H : ℤ) - 2 < |n|) : unpackB22 H M n = 0 := by
  rw [lt_abs] at hn; rw [unpackB22_def]
  simp only [show ¬(Even n ∧ -(2 * (H : ℤ) - 2) ≤ n ∧ n ≤ 2 * (H : ℤ) - 2) by omega, ↓reduceDIte]

theorem unpackC12_eq_zero_of_even (H : ℕ) (M : Fin (6 * H - 2) → ℂ) {n : ℤ} (hn : Even n) :
    unpackC12 H M n = 0 := by rw [unpackC12_def]; simp [Int.not_odd_iff_even.mpr hn]

theorem unpackC12_eq_zero_of_lt (H : ℕ) (M : Fin (6 * H - 2) → ℂ) {n : ℤ}
    (hn : 2 * (H : ℤ) - 1 < |n|) : unpackC12 H M n = 0 := by
  have : (0 : ℤ) ≤ H := Nat.cast_nonneg H; rw [lt_abs] at hn; rw [unpackC12_def]
  simp only [show ¬(Odd n ∧ -(2 * (H : ℤ) - 1) ≤ n ∧ n ≤ 2 * (H : ℤ) - 1) by omega, ↓reduceDIte]

/-- Packing `(unpackA11 H M, unpackB22 H M, unpackC12 H M)` recovers `M` identically. -/
theorem packHBVec_unpack (H : ℕ) (M : Fin (6 * H - 2) → ℂ) :
    packHBVec H (unpackA11 H M) (unpackB22 H M) (unpackC12 H M) = M := by
  ext j; have hj := j.2; rw [packHBVec_def]; split_ifs with h1 h2
  · have hn : Even (2 * ((j.1 : ℤ) - ((H : ℤ) - 1))) ∧
        -(2 * (H : ℤ) - 2) ≤ 2 * ((j.1 : ℤ) - ((H : ℤ) - 1)) ∧
        2 * ((j.1 : ℤ) - ((H : ℤ) - 1)) ≤ 2 * (H : ℤ) - 2 :=
      ⟨⟨(j.1 : ℤ) - ((H : ℤ) - 1), by ring⟩, by omega, by omega⟩
    rw [unpackA11_def]; simp only [hn]; exact congrArg M (Fin.ext (by dsimp only; omega))
  · have hn : Even (2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1))) ∧
        -(2 * (H : ℤ) - 2) ≤ 2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1)) ∧
        2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1)) ≤ 2 * (H : ℤ) - 2 :=
      ⟨⟨(j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1), by ring⟩, by omega, by omega⟩
    rw [unpackB22_def]; simp only [hn]; exact congrArg M (Fin.ext (by dsimp only; omega))
  · have hn : Odd (2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1) ∧
        -(2 * (H : ℤ) - 1) ≤ 2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1 ∧
        2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1 ≤ 2 * (H : ℤ) - 1 :=
      ⟨⟨(j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ), rfl⟩, by omega, by omega⟩
    rw [unpackC12_def]; simp only [hn]; exact congrArg M (Fin.ext (by dsimp only; omega))

/-- Unpacking `A` from `packHBVec H A B C` recovers `A` on even sequences in $[-(2H-2), 2H-2]$. -/
theorem unpackA11_packHBVec (H : ℕ) {A B C : ℤ → ℂ} (hA_odd : ∀ n : ℤ, Odd n → A n = 0)
    (hA_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → A n = 0) : unpackA11 H (packHBVec H A B C) = A := by
  ext n; rw [unpackA11_def]; split_ifs with hn
  · rcases hn with ⟨⟨k, rfl⟩, h1, h2⟩
    have hH1 : 1 ≤ H := by cases H with | zero => simp at h1 h2; omega | succ _ => omega
    have hk2 : (k + k) / 2 = k := by rw [← two_mul]; exact Int.mul_ediv_cancel_left k (by decide)
    rw [packHBVec_def]; split_ifs
    · congr 1; dsimp only; rw [hk2]; omega
    all_goals (exfalso; dsimp only at *; rw [hk2] at *; omega)
  · by_cases hodd : Odd n
    · exact (hA_odd n hodd).symm
    · rcases Int.not_odd_iff_even.mp hodd with ⟨k, rfl⟩
      refine (hA_supp _ ?_).symm
      rw [lt_abs]; by_contra hle; exact hn ⟨⟨k, rfl⟩, by omega, by omega⟩

/-- Unpacking `B` from `packHBVec H A B C` recovers `B` on even sequences in $[-(2H-2), 2H-2]$. -/
theorem unpackB22_packHBVec (H : ℕ) {A B C : ℤ → ℂ} (hB_odd : ∀ n : ℤ, Odd n → B n = 0)
    (hB_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → B n = 0) : unpackB22 H (packHBVec H A B C) = B := by
  ext n; rw [unpackB22_def]; split_ifs with hn
  · rcases hn with ⟨⟨k, rfl⟩, h1, h2⟩
    have hH1 : 1 ≤ H := by cases H with | zero => simp at h1 h2; omega | succ _ => omega
    have hk2 : (k + k) / 2 = k := by rw [← two_mul]; exact Int.mul_ediv_cancel_left k (by decide)
    rw [packHBVec_def]; split_ifs
    · exfalso; dsimp only at *; rw [hk2] at *; omega
    · congr 1; dsimp only; rw [hk2]; omega
    · exfalso; dsimp only at *; rw [hk2] at *; omega
  · by_cases hodd : Odd n
    · exact (hB_odd n hodd).symm
    · rcases Int.not_odd_iff_even.mp hodd with ⟨k, rfl⟩
      refine (hB_supp _ ?_).symm
      rw [lt_abs]; by_contra hle; exact hn ⟨⟨k, rfl⟩, by omega, by omega⟩

/-- Unpacking `C` from `packHBVec H A B C` recovers `C` on odd sequences in $[-(2H-1), 2H-1]$. -/
theorem unpackC12_packHBVec (H : ℕ) {A B C : ℤ → ℂ} (hC_even : ∀ n : ℤ, Even n → C n = 0)
    (hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → C n = 0) : unpackC12 H (packHBVec H A B C) = C := by
  have hH0 : (0 : ℤ) ≤ H := Nat.cast_nonneg H
  ext n; rw [unpackC12_def]; split_ifs with hn
  · rcases hn with ⟨⟨k, rfl⟩, h1, h2⟩
    have hH1 : 1 ≤ H := by cases H with | zero => simp at h1 h2; omega | succ _ => omega
    have hk : (2 * k + 1 - 1) / 2 = k := by
      rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel_left k (by decide)
    rw [packHBVec_def]; split_ifs
    · exfalso; dsimp only at *; rw [hk] at *; omega
    · exfalso; dsimp only at *; rw [hk] at *; omega
    · congr 1; dsimp only; rw [hk]; omega
  · by_cases heven : Even n
    · exact (hC_even n heven).symm
    · rcases Int.not_even_iff_odd.mp heven with ⟨k, rfl⟩
      refine (hC_supp _ ?_).symm
      rw [lt_abs]; by_contra hle; exact hn ⟨⟨k, rfl⟩, by omega, by omega⟩

/-! ### 3. Giesekus Harmonic Balance Algebraic Residuals (`eq:eq_for_T11`–`eq:eq_for_T12`) -/

/-- Algebraic HB residual $R_k^{11}(\bm{M})$ (Eq. `eq:eq_for_T11`, Supp. Eq. (20)). -/
noncomputable def giesekusHBRes11 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (A C : ℤ → ℂ) (k : ℤ) : ℂ :=
  ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) *
      ((∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), A (2 * m) * A (2 * (k - m))) +
        (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (k - m) - 1))) +
    (Complex.I * (2 * k : ℤ) * s.angFreq + (p.relaxTime⁻¹ : ℝ)) * A (2 * k) -
    ((s.strainAmp * s.angFreq : ℝ) : ℂ) * (C (2 * k - 1) + C (2 * k + 1))
theorem giesekusHBRes11_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (A C : ℤ → ℂ) (k : ℤ) : giesekusHBRes11 p s H A C k =
    ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) *
        ((∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), A (2 * m) * A (2 * (k - m))) +
          (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (k - m) - 1))) +
      (Complex.I * (2 * k : ℤ) * s.angFreq + (p.relaxTime⁻¹ : ℝ)) * A (2 * k) -
      ((s.strainAmp * s.angFreq : ℝ) : ℂ) * (C (2 * k - 1) + C (2 * k + 1)) := by rfl

/-- Algebraic HB residual $R_k^{22}(\bm{M})$ (Eq. `eq:eq_for_T22`, Supp. Eq. (21)). -/
noncomputable def giesekusHBRes22 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (B C : ℤ → ℂ) (k : ℤ) : ℂ :=
  ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) *
      ((∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), B (2 * m) * B (2 * (k - m))) +
        (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (k - m) - 1))) +
    (Complex.I * (2 * k : ℤ) * s.angFreq + (p.relaxTime⁻¹ : ℝ)) * B (2 * k)
theorem giesekusHBRes22_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (B C : ℤ → ℂ) (k : ℤ) : giesekusHBRes22 p s H B C k =
    ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) *
        ((∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), B (2 * m) * B (2 * (k - m))) +
          (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (k - m) - 1))) +
      (Complex.I * (2 * k : ℤ) * s.angFreq + (p.relaxTime⁻¹ : ℝ)) * B (2 * k) := by rfl

/-- Algebraic HB residual $R_k^{12}(\bm{M})$ with Kronecker delta at $k = -1, 0$
(Eq. `eq:eq_for_T12`, Supp. Eq. (22)). -/
noncomputable def giesekusHBRes12 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (A B C : ℤ → ℂ) (k : ℤ) : ℂ :=
  (Complex.I * (2 * k + 1 : ℤ) * s.angFreq + (p.relaxTime⁻¹ : ℝ)) * C (2 * k + 1) +
    ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) *
      (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
        C (2 * m + 1) * (A (2 * (k - m)) + B (2 * (k - m)))) -
    ((s.strainAmp * s.angFreq : ℝ) : ℂ) * ((B (2 * k) + B (2 * k + 2)) / 2) -
    if k = -1 ∨ k = 0 then ((p.modulus * s.strainAmp * s.angFreq / 2 : ℝ) : ℂ) else 0
theorem giesekusHBRes12_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (A B C : ℤ → ℂ) (k : ℤ) : giesekusHBRes12 p s H A B C k =
    (Complex.I * (2 * k + 1 : ℤ) * s.angFreq + (p.relaxTime⁻¹ : ℝ)) * C (2 * k + 1) +
      ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) *
        (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
          C (2 * m + 1) * (A (2 * (k - m)) + B (2 * (k - m)))) -
      ((s.strainAmp * s.angFreq : ℝ) : ℂ) * ((B (2 * k) + B (2 * k + 2)) / 2) -
      if k = -1 ∨ k = 0 then ((p.modulus * s.strainAmp * s.angFreq / 2 : ℝ) : ℂ) else 0 := by rfl

/-- Stacked $(6H - 2)$-dimensional Giesekus HB residual vector $\bm{R}(\bm{M})$ (`eq:vectorR`). -/
noncomputable def giesekusHBResidualVec (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (M : Fin (6 * H - 2) → ℂ) : Fin (6 * H - 2) → ℂ :=
  packHBVec H
    (fun n ↦ giesekusHBRes11 p s H (unpackA11 H M) (unpackC12 H M) (n / 2))
    (fun n ↦ giesekusHBRes22 p s H (unpackB22 H M) (unpackC12 H M) (n / 2))
    (fun n ↦ giesekusHBRes12 p s H (unpackA11 H M) (unpackB22 H M) (unpackC12 H M) ((n - 1) / 2))
theorem giesekusHBResidualVec_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (M : Fin (6 * H - 2) → ℂ) : giesekusHBResidualVec p s H M = packHBVec H
      (fun n ↦ giesekusHBRes11 p s H (unpackA11 H M) (unpackC12 H M) (n / 2))
      (fun n ↦ giesekusHBRes22 p s H (unpackB22 H M) (unpackC12 H M) (n / 2))
      (fun n ↦ giesekusHBRes12 p s H (unpackA11 H M) (unpackB22 H M) (unpackC12 H M)
        ((n - 1) / 2)) := by rfl

/-- Vanishing of $\bm{R}(\bm{M}) = \bm{0}$ is equivalent to componentwise HB residual vanishing. -/
theorem giesekusHBResidualVec_eq_zero_iff (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (M : Fin (6 * H - 2) → ℂ) : giesekusHBResidualVec p s H M = 0 ↔
      (∀ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
        giesekusHBRes11 p s H (unpackA11 H M) (unpackC12 H M) k = 0) ∧
      (∀ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
        giesekusHBRes22 p s H (unpackB22 H M) (unpackC12 H M) k = 0) ∧
      (∀ k ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
        giesekusHBRes12 p s H (unpackA11 H M) (unpackB22 H M) (unpackC12 H M) k = 0) := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h11, h22, h12⟩ ↦ ?_⟩
  · rw [Finset.mem_Icc] at hk
    let j : Fin (6 * H - 2) := ⟨(k + ((H : ℤ) - 1)).toNat, by omega⟩
    have hj := congrFun h j; have hlt : j.1 < 2 * H - 1 := by dsimp only [j]; omega
    rw [giesekusHBResidualVec_def, packHBVec_def, Pi.zero_apply] at hj; simp only [hlt] at hj
    rwa [show 2 * ((j.1 : ℤ) - ((H : ℤ) - 1)) / 2 = k by dsimp only [j]; omega] at hj
  · rw [Finset.mem_Icc] at hk
    let j : Fin (6 * H - 2) := ⟨(2 * H - 1) + (k + ((H : ℤ) - 1)).toNat, by omega⟩
    have hj := congrFun h j
    have hge : ¬(j.1 < 2 * H - 1) := by dsimp only [j]; omega
    have hlt : j.1 < 4 * H - 2 := by dsimp only [j]; omega
    rw [giesekusHBResidualVec_def, packHBVec_def, Pi.zero_apply] at hj; simp only [hge, hlt] at hj
    rwa [show 2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1)) / 2 = k by
      dsimp only [j]; omega] at hj
  · rw [Finset.mem_Icc] at hk
    let j : Fin (6 * H - 2) := ⟨(4 * H - 2) + (k + (H : ℤ)).toNat, by omega⟩
    have hj := congrFun h j
    have hge1 : ¬(j.1 < 2 * H - 1) := by dsimp only [j]; omega
    have hge2 : ¬(j.1 < 4 * H - 2) := by dsimp only [j]; omega
    rw [giesekusHBResidualVec_def, packHBVec_def, Pi.zero_apply] at hj; simp only [hge1, hge2] at hj
    rwa [show (2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1 - 1) / 2 = k by
      dsimp only [j]; omega] at hj
  · ext j; have hj := j.2; rw [giesekusHBResidualVec_def, packHBVec_def, Pi.zero_apply]
    split_ifs with h1 h2
    · rw [show 2 * ((j.1 : ℤ) - ((H : ℤ) - 1)) / 2 = (j.1 : ℤ) - ((H : ℤ) - 1) by omega]
      exact h11 _ (Finset.mem_Icc.mpr (by omega))
    · rw [show 2 * ((j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1)) / 2 =
        (j.1 : ℤ) - ((2 * H - 1 : ℕ) : ℤ) - ((H : ℤ) - 1) by omega]
      exact h22 _ (Finset.mem_Icc.mpr (by omega))
    · rw [show (2 * ((j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ)) + 1 - 1) / 2 =
        (j.1 : ℤ) - ((4 * H - 2 : ℕ) : ℤ) - (H : ℤ) by omega]
      exact h12 _ (Finset.mem_Icc.mpr (by omega))

/-! ### 4. Fourier Projection & Convolution Derivation (Supplementary Material Eqs. (10)–(22)) -/

/-- Complexified $(1,1)$ Giesekus ODE residual for complex-valued stress trajectories. -/
noncomputable def complexGiesekusRes11 (p : GiesekusParams) (s : OscillatoryShear)
    (s11 s12 ds11 : ℝ → ℂ) (t : ℝ) : ℂ :=
  ds11 t + s11 t / (p.relaxTime : ℝ) +
    ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) * (s11 t ^ 2 + s12 t ^ 2) -
    2 * (s.shearRate t : ℂ) * s12 t
theorem complexGiesekusRes11_def (p : GiesekusParams) (s : OscillatoryShear)
    (s11 s12 ds11 : ℝ → ℂ) (t : ℝ) : complexGiesekusRes11 p s s11 s12 ds11 t =
    ds11 t + s11 t / (p.relaxTime : ℝ) +
      ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) * (s11 t ^ 2 + s12 t ^ 2) -
      2 * (s.shearRate t : ℂ) * s12 t := by rfl

/-- Complexified $(2,2)$ Giesekus ODE residual for complex-valued stress trajectories. -/
noncomputable def complexGiesekusRes22 (p : GiesekusParams) (s22 s12 ds22 : ℝ → ℂ) (t : ℝ) : ℂ :=
  ds22 t + s22 t / (p.relaxTime : ℝ) +
    ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) * (s22 t ^ 2 + s12 t ^ 2)
theorem complexGiesekusRes22_def (p : GiesekusParams) (s22 s12 ds22 : ℝ → ℂ) (t : ℝ) :
    complexGiesekusRes22 p s22 s12 ds22 t = ds22 t + s22 t / (p.relaxTime : ℝ) +
      ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) * (s22 t ^ 2 + s12 t ^ 2) := by rfl

/-- Complexified $(1,2)$ Giesekus ODE residual for complex-valued stress trajectories. -/
noncomputable def complexGiesekusRes12 (p : GiesekusParams) (s : OscillatoryShear)
    (s11 s22 s12 ds12 : ℝ → ℂ) (t : ℝ) : ℂ :=
  ds12 t + s12 t / (p.relaxTime : ℝ) +
    ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) * ((s11 t + s22 t) * s12 t) -
    s22 t * (s.shearRate t : ℂ) - ((p.modulus * s.shearRate t : ℝ) : ℂ)
theorem complexGiesekusRes12_def (p : GiesekusParams) (s : OscillatoryShear)
    (s11 s22 s12 ds12 : ℝ → ℂ) (t : ℝ) : complexGiesekusRes12 p s s11 s22 s12 ds12 t =
    ds12 t + s12 t / (p.relaxTime : ℝ) +
      ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ) * ((s11 t + s22 t) * s12 t) -
      s22 t * (s.shearRate t : ℂ) - ((p.modulus * s.shearRate t : ℝ) : ℂ) := by rfl

/-- On real-valued trajectories, the real parts of `complexGiesekusRes11/22/12` recover
`giesekusResidual11/22/12`. -/
theorem complexGiesekusRes_re_of_im_eq_zero (p : GiesekusParams) (s : OscillatoryShear)
    {s11 s22 s12 ds11 ds22 ds12 : ℝ → ℂ} (h11 : ∀ t, (s11 t).im = 0)
    (h22 : ∀ t, (s22 t).im = 0) (h12 : ∀ t, (s12 t).im = 0) (t : ℝ) :
    (complexGiesekusRes11 p s s11 s12 ds11 t).re =
      giesekusResidual11 p (s.shearRate t) (ds11 t).re (s11 t).re (s12 t).re ∧
    (complexGiesekusRes22 p s22 s12 ds22 t).re =
      giesekusResidual22 p (ds22 t).re (s22 t).re (s12 t).re ∧
    (complexGiesekusRes12 p s s11 s22 s12 ds12 t).re =
      giesekusResidual12 p (s.shearRate t) (ds12 t).re (s11 t).re (s22 t).re (s12 t).re := by
  have h11e : s11 t = ((s11 t).re : ℂ) := Complex.ext rfl (h11 t)
  have h22e : s22 t = ((s22 t).re : ℂ) := Complex.ext rfl (h22 t)
  have h12e : s12 t = ((s12 t).re : ℂ) := Complex.ext rfl (h12 t)
  refine ⟨?_, ?_, ?_⟩
  · rw [complexGiesekusRes11_def, giesekusResidual11_def, h11e, h12e]
    simp only [Complex.add_re, Complex.sub_re, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, Complex.ofReal_re]
  · rw [complexGiesekusRes22_def, giesekusResidual22_def, h22e, h12e]
    simp only [Complex.add_re, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [complexGiesekusRes12_def, giesekusResidual12_def, h11e, h22e, h12e]
    simp only [Complex.add_re, Complex.sub_re, ← Complex.ofReal_div,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

private noncomputable def shearRateFourierCoeff (s : OscillatoryShear) (n : ℤ) : ℂ :=
  if n = 1 ∨ n = -1 then ((s.strainAmp * s.angFreq / 2 : ℝ) : ℂ) else 0

private lemma shearRate_eq_trigPolyEval (s : OscillatoryShear) (t : ℝ) :
    (s.shearRate t : ℂ) = trigPolyEval 1 (shearRateFourierCoeff s) s.angFreq t := by
  rw [trigPolyEval_def]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [shearRateFourierCoeff, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one,
    mul_zero, zero_mul, Complex.exp_zero, show ¬((0 : ℤ) = 1 ∨ (0 : ℤ) = -1) by omega,
    or_true, true_or, ↓reduceIte]
  rw [OscillatoryShear.shearRate_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.cos, Complex.ofReal_div, Complex.ofReal_ofNat]; push_cast; ring

private lemma fourierCoeffOn_add_pt {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (n : ℤ) :
    fourierCoeffOn hab (fun t ↦ f t + g t) n = fourierCoeffOn hab f n + fourierCoeffOn hab g n :=
  TauCeti.fourierCoeffOn_add hab (hf.intervalIntegrable a b) (hg.intervalIntegrable a b) n

private lemma fourierCoeffOn_sub_pt {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (n : ℤ) :
    fourierCoeffOn hab (fun t ↦ f t - g t) n = fourierCoeffOn hab f n - fourierCoeffOn hab g n := by
  have h := fourierCoeffOn_add_pt hab (hf.sub hg) hg n
  simp only [Pi.sub_apply, sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private lemma fourierCoeffOn_lin_part {a b : ℝ} (hab : a < b) {f df : ℝ → ℂ} (hf : Continuous f)
    (hdf : Continuous df) (lam : ℝ) (n : ℤ) :
    fourierCoeffOn hab (fun t ↦ df t + f t / (lam : ℂ)) n =
      fourierCoeffOn hab df n + ((lam⁻¹ : ℝ) : ℂ) * fourierCoeffOn hab f n := by
  rw [fourierCoeffOn_add_pt hab hdf (hf.div_const _),
    show (fun t ↦ f t / (lam : ℂ)) = fun t ↦ ((lam⁻¹ : ℝ) : ℂ) * f t by
    ext t; simp [div_eq_mul_inv, mul_comm], fourierCoeffOn.const_mul]

private lemma fourierCoeffOn_even_mode {H : ℕ} (hH : 1 ≤ H) {A : ℤ → ℂ}
    (hA_odd : ∀ n : ℤ, Odd n → A n = 0) (hA_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → A n = 0)
    {ω : ℝ} (hω : 0 < ω) (hT : (0 : ℝ) < 2 * Real.pi / ω) (n : ℤ) :
    fourierCoeffOn hT (giesekusEvenSeries H A ω) n = A n := by
  rw [show giesekusEvenSeries H A ω = trigPolyEval (2 * H - 2) A ω from
      funext fun t ↦ giesekusEvenSeries_eq_trigPolyEval hH hA_odd ω t,
    fourierCoeffOn_trigPolyEval (2 * H - 2) A hω hT n]
  split_ifs with hn
  · rfl
  · exact (hA_supp n (by rw [Finset.mem_Icc] at hn; rw [lt_abs]; omega)).symm

private lemma fourierCoeffOn_odd_mode {H : ℕ} (hH : 1 ≤ H) {C : ℤ → ℂ}
    (hC_even : ∀ n : ℤ, Even n → C n = 0) (hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → C n = 0)
    {ω : ℝ} (hω : 0 < ω) (hT : (0 : ℝ) < 2 * Real.pi / ω) (n : ℤ) :
    fourierCoeffOn hT (giesekusOddSeries H C ω) n = C n := by
  rw [show giesekusOddSeries H C ω = trigPolyEval (2 * H - 1) C ω from
      funext fun t ↦ giesekusOddSeries_eq_trigPolyEval hH hC_even ω t,
    fourierCoeffOn_trigPolyEval (2 * H - 1) C hω hT n]
  split_ifs with hn
  · rfl
  · exact (hC_supp n (by rw [Finset.mem_Icc] at hn; rw [lt_abs]; omega)).symm

private lemma sum_Icc_two_mul_sub_two_even {H : ℕ} (hH : 1 ≤ H) {f : ℤ → ℂ}
    (hf : ∀ j : ℤ, Odd j → f j = 0) :
    ∑ j ∈ Finset.Icc (-((2 * H - 2 : ℕ) : ℤ)) ((2 * H - 2 : ℕ) : ℤ), f j =
      ∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), f (2 * m) := by
  have heven : ∀ j ∈ Finset.Icc (-((2 * H - 2 : ℕ) : ℤ)) ((2 * H - 2 : ℕ) : ℤ),
      j ∉ (Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)).image (fun m : ℤ ↦ 2 * m) → f j = 0 :=
    fun j hj hnot ↦ (Int.even_or_odd j).elim (fun ⟨m, hm⟩ ↦ absurd (Finset.mem_image.mpr
      ⟨m, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩) hnot) (hf j)
  rw [← Finset.sum_subset (fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩; rw [Finset.mem_Icc] at hm ⊢; omega) heven,
    Finset.sum_image (fun _ _ _ _ hm ↦ by omega)]

private lemma sum_Icc_two_mul_sub_one_odd {H : ℕ} (hH : 1 ≤ H) {f : ℤ → ℂ}
    (hf : ∀ j : ℤ, Even j → f j = 0) :
    ∑ j ∈ Finset.Icc (-((2 * H - 1 : ℕ) : ℤ)) ((2 * H - 1 : ℕ) : ℤ), f j =
      ∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), f (2 * m + 1) := by
  have hodd : ∀ j ∈ Finset.Icc (-((2 * H - 1 : ℕ) : ℤ)) ((2 * H - 1 : ℕ) : ℤ),
      j ∉ (Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1)).image (fun m : ℤ ↦ 2 * m + 1) → f j = 0 :=
    fun j hj hnot ↦ (Int.even_or_odd j).elim (hf j) fun ⟨m, hm⟩ ↦ absurd (Finset.mem_image.mpr
      ⟨m, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩) hnot
  rw [← Finset.sum_subset (fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩; rw [Finset.mem_Icc] at hm ⊢; omega) hodd,
    Finset.sum_image (fun _ _ _ _ hm ↦ by omega)]

private lemma fourierCoeffOn_shearRate_mul (s : OscillatoryShear) {N : ℕ} {U : ℤ → ℂ}
    (hU_supp : ∀ n : ℤ, (N : ℤ) < |n| → U n = 0) (hω : 0 < s.angFreq)
    (hT : (0 : ℝ) < 2 * Real.pi / s.angFreq) (k : ℤ) :
    fourierCoeffOn hT (fun t ↦ (s.shearRate t : ℂ) * trigPolyEval N U s.angFreq t) k =
      ((s.strainAmp * s.angFreq / 2 : ℝ) : ℂ) * (U (k - 1) + U (k + 1)) := by
  simp_rw [shearRate_eq_trigPolyEval s]
  rw [fourierCoeffOn_trigPolyEval_mul 1 N (shearRateFourierCoeff s) U hω hT hU_supp k,
    discreteConv_def]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [shearRateFourierCoeff, show ¬((0 : ℤ) = 1 ∨ (0 : ℤ) = -1) by omega,
    or_true, true_or, ↓reduceIte, zero_mul, zero_add]
  rw [show k - (-1 : ℤ) = k + 1 by ring, show k - (1 : ℤ) = k - 1 by ring]; ring

private lemma fourierCoeffOn_even_sq {H : ℕ} (hH : 1 ≤ H) {U : ℤ → ℂ}
    (hU_odd : ∀ n : ℤ, Odd n → U n = 0) (hU_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → U n = 0)
    {ω : ℝ} (hω : 0 < ω) (hT : (0 : ℝ) < 2 * Real.pi / ω) (k : ℤ) :
    fourierCoeffOn hT (fun t ↦ giesekusEvenSeries H U ω t ^ 2) (2 * k) =
      ∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), U (2 * m) * U (2 * (k - m)) := by
  simp_rw [sq, giesekusEvenSeries_eq_trigPolyEval hH hU_odd ω]
  rw [fourierCoeffOn_trigPolyEval_mul (2 * H - 2) (2 * H - 2) U U hω hT
      (fun n hn ↦ hU_supp n (by omega)) (2 * k), discreteConv_def,
    sum_Icc_two_mul_sub_two_even hH (fun j hj ↦ by rw [hU_odd j hj, zero_mul])]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * k - 2 * m = 2 * (k - m) by ring]

private lemma fourierCoeffOn_odd_sq {H : ℕ} (hH : 1 ≤ H) {C : ℤ → ℂ}
    (hC_even : ∀ n : ℤ, Even n → C n = 0) (hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → C n = 0)
    {ω : ℝ} (hω : 0 < ω) (hT : (0 : ℝ) < 2 * Real.pi / ω) (k : ℤ) :
    fourierCoeffOn hT (fun t ↦ giesekusOddSeries H C ω t ^ 2) (2 * k) =
      ∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (k - m) - 1) := by
  simp_rw [sq, giesekusOddSeries_eq_trigPolyEval hH hC_even ω]
  rw [fourierCoeffOn_trigPolyEval_mul (2 * H - 1) (2 * H - 1) C C hω hT
      (fun n hn ↦ hC_supp n (by omega)) (2 * k), discreteConv_def,
    sum_Icc_two_mul_sub_one_odd hH (fun j hj ↦ by rw [hC_even j hj, zero_mul])]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * k - (2 * m + 1) = 2 * (k - m) - 1 by ring]

private lemma shearRate_complex_half_period (s : OscillatoryShear) (hω : 0 < s.angFreq) (t : ℝ) :
    (s.shearRate (t + Real.pi / s.angFreq) : ℂ) = -(s.shearRate t : ℂ) := by
  rw [show Real.pi / s.angFreq = s.period / 2 by rw [OscillatoryShear.period_def]; ring,
    s.shearRate_add_half_period hω.ne', Complex.ofReal_neg]

/-- **Fourier projection & convolution derivation for $(1,1)$ (Supp. Eqs. (10)–(13), (20))**: the
$2k$-th Fourier coefficient of `complexGiesekusRes11` equals `giesekusHBRes11 p s H A C k`. -/
theorem fourierCoeffOn_complexGiesekusRes11_even (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 1 ≤ H) (hω : 0 < s.angFreq) (hT : (0 : ℝ) < 2 * Real.pi / s.angFreq)
    {A C : ℤ → ℂ} (hA_odd : ∀ n : ℤ, Odd n → A n = 0)
    (hA_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → A n = 0) (hC_even : ∀ n : ℤ, Even n → C n = 0)
    (hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → C n = 0) (k : ℤ) :
    fourierCoeffOn hT (complexGiesekusRes11 p s (giesekusEvenSeries H A s.angFreq)
    (giesekusOddSeries H C s.angFreq)
    (giesekusEvenSeries H (fun n ↦ Complex.I * n * s.angFreq * A n) s.angFreq)) (2 * k) =
    giesekusHBRes11 p s H A C k := by
  let ω := s.angFreq; let s11 := giesekusEvenSeries H A ω
  let ds11 := giesekusEvenSeries H (fun n ↦ Complex.I * n * ω * A n) ω
  let s12 := giesekusOddSeries H C ω
  let αc : ℂ := ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ)
  have hcs11 : Continuous s11 := continuous_giesekusEvenSeries H A ω
  have hcds11 : Continuous ds11 := continuous_giesekusEvenSeries H _ ω
  have hcs12 : Continuous s12 := continuous_giesekusOddSeries H C ω
  have hcgd : Continuous (fun t ↦ (s.shearRate t : ℂ)) := by
    simp only [OscillatoryShear.shearRate_def]; fun_prop
  have hfn : complexGiesekusRes11 p s s11 s12 ds11 =
      fun t ↦ ((ds11 t + s11 t / (p.relaxTime : ℝ)) + αc * (s11 t ^ 2 + s12 t ^ 2)) -
        (2 : ℂ) * ((s.shearRate t : ℂ) * trigPolyEval (2 * H - 1) C ω t) := funext fun t ↦ by
    rw [complexGiesekusRes11_def]; dsimp only [ω, s11, ds11, s12, αc]
    rw [giesekusOddSeries_eq_trigPolyEval hH hC_even]; ring
  rw [hfn, fourierCoeffOn_sub_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_add_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_lin_part hT hcs11 hcds11 p.relaxTime, fourierCoeffOn.const_mul,
    fourierCoeffOn_add_pt hT (by fun_prop) (by fun_prop), fourierCoeffOn.const_mul,
    fourierCoeffOn_even_mode hH (fun n hn ↦ by rw [hA_odd n hn, mul_zero])
      (fun n hn ↦ by rw [hA_supp n hn, mul_zero]) hω hT (2 * k),
    fourierCoeffOn_even_mode hH hA_odd hA_supp hω hT (2 * k),
    fourierCoeffOn_even_sq hH hA_odd hA_supp hω hT k,
    fourierCoeffOn_odd_sq hH hC_even hC_supp hω hT k,
    fourierCoeffOn_shearRate_mul s (fun n hn ↦ hC_supp n (by omega)) hω hT (2 * k),
    giesekusHBRes11_def]; dsimp only [ω, αc]; push_cast; ring

/-- Opposite-parity vanishing for `complexGiesekusRes11`: every odd Fourier coefficient vanishes. -/
theorem fourierCoeffOn_complexGiesekusRes11_odd (p : GiesekusParams) (s : OscillatoryShear)
    (H : ℕ) (hω : 0 < s.angFreq) (hT : (0 : ℝ) < 2 * Real.pi / s.angFreq)
    (A C : ℤ → ℂ) {n : ℤ} (hn : Odd n) :
    fourierCoeffOn hT (complexGiesekusRes11 p s (giesekusEvenSeries H A s.angFreq)
      (giesekusOddSeries H C s.angFreq)
      (giesekusEvenSeries H (fun m ↦ Complex.I * m * s.angFreq * A m) s.angFreq)) n = 0 := by
  refine fourierCoeffOn_eq_zero_of_half_period_eq hω hT ?_ ?_ hn
  · unfold complexGiesekusRes11; simp only [OscillatoryShear.shearRate_def]; fun_prop
  · intro t; rw [complexGiesekusRes11_def p s, complexGiesekusRes11_def p s,
      giesekusEvenSeries_half_period_eq _ _ hω.ne', giesekusEvenSeries_half_period_eq _ _ hω.ne',
      giesekusOddSeries_half_period_neg _ _ hω.ne', shearRate_complex_half_period s hω t]; ring

/-- **Fourier projection & convolution derivation for $(2,2)$ (Supp. Eqs. (14), (21))**: the
$2k$-th Fourier coefficient of `complexGiesekusRes22` equals `giesekusHBRes22 p s H B C k`. -/
theorem fourierCoeffOn_complexGiesekusRes22_even (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 1 ≤ H) (hω : 0 < s.angFreq) (hT : (0 : ℝ) < 2 * Real.pi / s.angFreq)
    {B C : ℤ → ℂ} (hB_odd : ∀ n : ℤ, Odd n → B n = 0)
    (hB_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → B n = 0) (hC_even : ∀ n : ℤ, Even n → C n = 0)
    (hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → C n = 0) (k : ℤ) :
    fourierCoeffOn hT (complexGiesekusRes22 p (giesekusEvenSeries H B s.angFreq)
    (giesekusOddSeries H C s.angFreq)
    (giesekusEvenSeries H (fun n ↦ Complex.I * n * s.angFreq * B n) s.angFreq)) (2 * k) =
    giesekusHBRes22 p s H B C k := by
  let ω := s.angFreq; let s22 := giesekusEvenSeries H B ω
  let ds22 := giesekusEvenSeries H (fun n ↦ Complex.I * n * ω * B n) ω
  let s12 := giesekusOddSeries H C ω
  let αc : ℂ := ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ)
  have hcs22 : Continuous s22 := continuous_giesekusEvenSeries H B ω
  have hcds22 : Continuous ds22 := continuous_giesekusEvenSeries H _ ω
  have hcs12 : Continuous s12 := continuous_giesekusOddSeries H C ω
  have hfn : complexGiesekusRes22 p s22 s12 ds22 =
      fun t ↦ (ds22 t + s22 t / (p.relaxTime : ℝ)) + αc * (s22 t ^ 2 + s12 t ^ 2) :=
    funext fun _ ↦ rfl
  rw [hfn, fourierCoeffOn_add_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_lin_part hT hcs22 hcds22 p.relaxTime, fourierCoeffOn.const_mul,
    fourierCoeffOn_add_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_even_mode hH (fun n hn ↦ by rw [hB_odd n hn, mul_zero])
      (fun n hn ↦ by rw [hB_supp n hn, mul_zero]) hω hT (2 * k),
    fourierCoeffOn_even_mode hH hB_odd hB_supp hω hT (2 * k),
    fourierCoeffOn_even_sq hH hB_odd hB_supp hω hT k,
    fourierCoeffOn_odd_sq hH hC_even hC_supp hω hT k, giesekusHBRes22_def]; dsimp only [ω, αc]; ring

/-- Opposite-parity vanishing for `complexGiesekusRes22`: every odd Fourier coefficient vanishes. -/
theorem fourierCoeffOn_complexGiesekusRes22_odd (p : GiesekusParams) {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (H : ℕ) (B C : ℤ → ℂ) {n : ℤ} (hn : Odd n) :
    fourierCoeffOn hT (complexGiesekusRes22 p (giesekusEvenSeries H B ω) (giesekusOddSeries H C ω)
    (giesekusEvenSeries H (fun m ↦ Complex.I * m * ω * B m) ω)) n = 0 := by
  refine fourierCoeffOn_eq_zero_of_half_period_eq hω hT ?_ ?_ hn
  · unfold complexGiesekusRes22; fun_prop
  · intro t; simp only [complexGiesekusRes22_def p, giesekusEvenSeries_half_period_eq _ _ hω.ne',
      giesekusOddSeries_half_period_neg _ _ hω.ne']; ring

/-- **Fourier projection & convolution derivation for $(1,2)$ (Supp. Eqs. (15)–(19), (22))**:
the $(2k + 1)$-th Fourier coefficient of `complexGiesekusRes12` equals `giesekusHBRes12`. -/
theorem fourierCoeffOn_complexGiesekusRes12_odd (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 1 ≤ H) (hω : 0 < s.angFreq) (hT : (0 : ℝ) < 2 * Real.pi / s.angFreq)
    {A B C : ℤ → ℂ} (hA_odd : ∀ n : ℤ, Odd n → A n = 0)
    (hA_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → A n = 0) (hB_odd : ∀ n : ℤ, Odd n → B n = 0)
    (hB_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → B n = 0) (hC_even : ∀ n : ℤ, Even n → C n = 0)
    (hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → C n = 0) (k : ℤ) :
    fourierCoeffOn hT (complexGiesekusRes12 p s (giesekusEvenSeries H A s.angFreq)
    (giesekusEvenSeries H B s.angFreq) (giesekusOddSeries H C s.angFreq)
    (giesekusOddSeries H (fun n ↦ Complex.I * n * s.angFreq * C n) s.angFreq)) (2 * k + 1) =
    giesekusHBRes12 p s H A B C k := by
  let ω := s.angFreq; let s11 := giesekusEvenSeries H A ω
  let s22 := giesekusEvenSeries H B ω; let s12 := giesekusOddSeries H C ω
  let ds12 := giesekusOddSeries H (fun n ↦ Complex.I * n * ω * C n) ω
  let αc : ℂ := ((p.anisotropy / (p.relaxTime * p.modulus) : ℝ) : ℂ)
  have hcs11 : Continuous s11 := continuous_giesekusEvenSeries H A ω
  have hcs22 : Continuous s22 := continuous_giesekusEvenSeries H B ω
  have hcs12 : Continuous s12 := continuous_giesekusOddSeries H C ω
  have hcds12 : Continuous ds12 := continuous_giesekusOddSeries H _ ω
  have hcgd : Continuous (fun t ↦ (s.shearRate t : ℂ)) := by
    simp only [OscillatoryShear.shearRate_def]; fun_prop
  have hfn : complexGiesekusRes12 p s s11 s22 s12 ds12 =
      fun t ↦ ((ds12 t + s12 t / (p.relaxTime : ℝ)) + αc * ((s11 t + s22 t) * s12 t) -
        (s.shearRate t : ℂ) * trigPolyEval (2 * H - 2) B ω t) -
        (p.modulus : ℂ) * (s.shearRate t : ℂ) := funext fun t ↦ by
    rw [complexGiesekusRes12_def]; dsimp only [ω, s11, s22, s12, ds12, αc]
    rw [giesekusEvenSeries_eq_trigPolyEval hH hB_odd]; push_cast; ring
  rw [hfn, fourierCoeffOn_sub_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_sub_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_add_pt hT (by fun_prop) (by fun_prop),
    fourierCoeffOn_lin_part hT hcs12 hcds12 p.relaxTime, fourierCoeffOn.const_mul,
    fourierCoeffOn.const_mul, fourierCoeffOn_odd_mode hH (fun n hn ↦ by rw [hC_even n hn, mul_zero])
    (fun n hn ↦ by rw [hC_supp n hn, mul_zero]) hω hT (2 * k + 1),
    fourierCoeffOn_odd_mode hH hC_even hC_supp hω hT (2 * k + 1),
    fourierCoeffOn_shearRate_mul s (fun n hn ↦ hB_supp n (by omega)) hω hT (2 * k + 1)]
  have hcubic : fourierCoeffOn hT (fun t ↦ (s11 t + s22 t) * s12 t) (2 * k + 1) =
      ∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
        C (2 * m + 1) * (A (2 * (k - m)) + B (2 * (k - m))) := by
    have hprod : (fun t ↦ (s11 t + s22 t) * s12 t) =
        fun t ↦ trigPolyEval (2 * H - 1) C ω t *
          trigPolyEval (2 * H - 2) (fun n ↦ A n + B n) ω t := by
      ext t; dsimp only [s11, s22, s12]
      rw [giesekusEvenSeries_eq_trigPolyEval hH hA_odd,
        giesekusEvenSeries_eq_trigPolyEval hH hB_odd,
        giesekusOddSeries_eq_trigPolyEval hH hC_even, ← trigPolyEval_add, mul_comm]
    rw [hprod, fourierCoeffOn_trigPolyEval_mul (2 * H - 1) (2 * H - 2) C (fun n ↦ A n + B n)
        hω hT (fun n hn ↦ by rw [hA_supp n (by omega), hB_supp n (by omega), add_zero])
        (2 * k + 1), discreteConv_def,
      sum_Icc_two_mul_sub_one_odd hH (fun j hj ↦ by rw [hC_even j hj, zero_mul])]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show 2 * k + 1 - (2 * m + 1) = 2 * (k - m) by ring]
  have hgd_only : fourierCoeffOn hT (fun t ↦ (s.shearRate t : ℂ)) (2 * k + 1) =
      if k = -1 ∨ k = 0 then ((s.strainAmp * ω / 2 : ℝ) : ℂ) else 0 := by
    simp_rw [shearRate_eq_trigPolyEval s]
    rw [fourierCoeffOn_trigPolyEval 1 (shearRateFourierCoeff s) hω hT (2 * k + 1)]
    dsimp only [shearRateFourierCoeff, ω]
    by_cases hk : k = -1 ∨ k = 0
    · have hm : 2 * k + 1 ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) := by rw [Finset.mem_Icc]; omega
      have h1 : 2 * k + 1 = 1 ∨ 2 * k + 1 = -1 := by omega
      simp only [hm, h1, hk, ↓reduceIte]
    · have h1 : ¬(2 * k + 1 = 1 ∨ 2 * k + 1 = -1) := by omega
      simp only [h1, hk, ↓reduceIte]; split_ifs <;> rfl
  rw [hcubic, hgd_only, giesekusHBRes12_def, show 2 * k + 1 - 1 = 2 * k by ring,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring]
  split_ifs with hk <;> (dsimp only [ω, αc]; push_cast; ring)

/-- Opposite-parity vanishing for `complexGiesekusRes12`: every even Fourier coefficient
vanishes. -/
theorem fourierCoeffOn_complexGiesekusRes12_even (p : GiesekusParams) (s : OscillatoryShear)
    (H : ℕ) (hω : 0 < s.angFreq) (hT : (0 : ℝ) < 2 * Real.pi / s.angFreq)
    (A B C : ℤ → ℂ) {n : ℤ} (hn : Even n) :
    fourierCoeffOn hT (complexGiesekusRes12 p s (giesekusEvenSeries H A s.angFreq)
      (giesekusEvenSeries H B s.angFreq) (giesekusOddSeries H C s.angFreq)
      (giesekusOddSeries H (fun m ↦ Complex.I * m * s.angFreq * C m) s.angFreq)) n = 0 := by
  refine fourierCoeffOn_eq_zero_of_half_period_neg hω hT ?_ ?_ hn
  · unfold complexGiesekusRes12; simp only [OscillatoryShear.shearRate_def]; fun_prop
  · intro t; rw [complexGiesekusRes12_def p s, complexGiesekusRes12_def p s,
      giesekusEvenSeries_half_period_eq _ _ hω.ne', giesekusEvenSeries_half_period_eq _ _ hω.ne',
      giesekusOddSeries_half_period_neg _ _ hω.ne', giesekusOddSeries_half_period_neg _ _ hω.ne',
      Complex.ofReal_mul, Complex.ofReal_mul, shearRate_complex_half_period s hω t]; ring

/-! ### 5. Conjugate-Symmetry Closure, Dynamic Moduli & Dimensionless Derivatives -/

private lemma sum_Icc_odd_conj_reidx (H : ℕ) (f g : ℤ → ℂ)
    (hfg : ∀ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), starRingEnd ℂ (f m) = g (-m - 1)) :
    starRingEnd ℂ (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), f m) =
      ∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), g m := by
  rw [map_sum, Finset.sum_congr rfl hfg]
  exact Finset.sum_bij (fun m _ ↦ -m - 1) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; exact ⟨-m - 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_even_conj_symm (H : ℕ) {U : ℤ → ℂ} (hU : IsConjugateSymmetric U) (k : ℤ) :
    starRingEnd ℂ (∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), U (2 * m) * U (2 * (k - m))) =
      ∑ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1), U (2 * m) * U (2 * (-k - m)) := by
  have hterm : ∀ m ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
      starRingEnd ℂ (U (2 * m) * U (2 * (k - m))) = U (2 * (-m)) * U (2 * (-k - (-m))) :=
    fun m _ ↦ by
      rw [map_mul, ← hU.neg_apply (2 * m), ← hU.neg_apply (2 * (k - m))]
      congr 1 <;> congr 1 <;> ring
  rw [map_sum, Finset.sum_congr rfl hterm]
  exact Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact ⟨-m, Finset.mem_Icc.mpr (by omega), neg_neg m⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_odd_conj_symm (H : ℕ) {C : ℤ → ℂ} (hC : IsConjugateSymmetric C) (k : ℤ) :
    starRingEnd ℂ (∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (k - m) - 1)) =
    ∑ m ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1), C (2 * m + 1) * C (2 * (-k - m) - 1) :=
  sum_Icc_odd_conj_reidx H _ _ fun m _ ↦ by
    rw [map_mul, ← hC.neg_apply (2 * m + 1), ← hC.neg_apply (2 * (k - m) - 1)]
    congr 1 <;> congr 1 <;> ring

/-- Conjugate symmetry of `A, C` implies conjugate symmetry of `giesekusHBRes11` ($R_{-k}^{11} =
\overline{R_k^{11}}$). -/
theorem isConjugateSymmetric_giesekusHBRes11 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    {A C : ℤ → ℂ} (hA : IsConjugateSymmetric A) (hC : IsConjugateSymmetric C) :
    IsConjugateSymmetric (giesekusHBRes11 p s H A C) := by
  rw [isConjugateSymmetric_iff]; intro k; rw [giesekusHBRes11_def p s, giesekusHBRes11_def p s]
  simp only [map_sub, map_add, map_mul, sum_Icc_even_conj_symm H hA k,
    sum_Icc_odd_conj_symm H hC k, Complex.conj_I, Complex.conj_ofReal, map_intCast,
    ← hA.neg_apply (2 * k), ← hC.neg_apply (2 * k - 1), ← hC.neg_apply (2 * k + 1),
    show -(2 * k) = 2 * (-k) by ring, show -(2 * k - 1) = 2 * (-k) + 1 by ring,
    show -(2 * k + 1) = 2 * (-k) - 1 by ring]
  push_cast; ring

/-- Conjugate symmetry of `B, C` implies conjugate symmetry of `giesekusHBRes22` ($R_{-k}^{22} =
\overline{R_k^{22}}$). -/
theorem isConjugateSymmetric_giesekusHBRes22 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    {B C : ℤ → ℂ} (hB : IsConjugateSymmetric B) (hC : IsConjugateSymmetric C) :
    IsConjugateSymmetric (giesekusHBRes22 p s H B C) := by
  rw [isConjugateSymmetric_iff]; intro k; rw [giesekusHBRes22_def p s, giesekusHBRes22_def p s]
  simp only [map_add, map_mul, sum_Icc_even_conj_symm H hB k, sum_Icc_odd_conj_symm H hC k,
    Complex.conj_I, Complex.conj_ofReal, map_intCast, ← hB.neg_apply (2 * k),
    show -(2 * k) = 2 * (-k) by ring]
  push_cast; ring

/-- Conjugate symmetry of `A, B, C` implies $R_{-k-1}^{12} = \overline{R_k^{12}}$
(harmonic index $-(2k + 1) = 2(-k - 1) + 1$). -/
theorem giesekusHBRes12_neg_sub_one_of_isConjugateSymmetric (p : GiesekusParams)
    (s : OscillatoryShear) (H : ℕ) {A B C : ℤ → ℂ} (hA : IsConjugateSymmetric A)
    (hB : IsConjugateSymmetric B) (hC : IsConjugateSymmetric C) (k : ℤ) :
    giesekusHBRes12 p s H A B C (-k - 1) = starRingEnd ℂ (giesekusHBRes12 p s H A B C k) := by
  symm; rw [giesekusHBRes12_def, giesekusHBRes12_def]
  simp only [map_sub, map_add, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, map_ofNat, ← hC.neg_apply (2 * k + 1), ← hB.neg_apply (2 * k),
    ← hB.neg_apply (2 * k + 2)]
  have hsum := sum_Icc_odd_conj_reidx H
    (fun m ↦ C (2 * m + 1) * (A (2 * (k - m)) + B (2 * (k - m))))
    (fun m ↦ C (2 * m + 1) * (A (2 * (-k - 1 - m)) + B (2 * (-k - 1 - m)))) fun m _ ↦ by
      rw [map_mul, map_add, ← hC.neg_apply (2 * m + 1), ← hA.neg_apply (2 * (k - m)),
        ← hB.neg_apply (2 * (k - m))]
      congr 1; · congr 1; ring
      · congr 1 <;> congr 1 <;> ring
  have hdelta : starRingEnd ℂ (if k = -1 ∨ k = 0 then
      ((p.modulus * s.strainAmp * s.angFreq / 2 : ℝ) : ℂ) else 0) =
    if -k - 1 = -1 ∨ -k - 1 = 0 then
      ((p.modulus * s.strainAmp * s.angFreq / 2 : ℝ) : ℂ) else 0 := by
    by_cases hk : k = -1 ∨ k = 0
    · have hk' : -k - 1 = -1 ∨ -k - 1 = 0 := by omega
      simp only [hk, hk', ↓reduceIte, Complex.conj_ofReal]
    · have hk' : ¬(-k - 1 = -1 ∨ -k - 1 = 0) := by omega
      simp only [hk, hk', ↓reduceIte, map_zero]
  rw [hsum, hdelta, show -(2 * k + 1) = 2 * (-k - 1) + 1 by ring,
    show -(2 * k) = 2 * (-k - 1) + 2 by ring, show -(2 * k + 2) = 2 * (-k - 1) by ring]
  push_cast; ring

/-- Real sine-and-cosine expansion of `giesekusEvenSeries` under conjugate symmetry ($H \ge 1$). -/
theorem giesekusEvenSeries_eq_real_sincos {H : ℕ} (hH : 1 ≤ H) {A : ℤ → ℂ}
    (hA : IsConjugateSymmetric A) (ω t : ℝ) :
    giesekusEvenSeries H A ω t = (((A 0).re + ∑ k ∈ Finset.Icc 1 (H - 1),
    ((Complex.I * (A (2 * (k : ℤ)) - A (-(2 * (k : ℤ))))).re *
    Real.sin ((2 * (k : ℤ) : ℝ) * ω * t) + (A (2 * (k : ℤ)) + A (-(2 * (k : ℤ)))).re *
    Real.cos ((2 * (k : ℤ) : ℝ) * ω * t)) : ℝ) : ℂ) := by
  let A_even : ℤ → ℂ := fun n ↦ if Even n then A n else 0
  have hAe_symm : IsConjugateSymmetric A_even := by
    rw [isConjugateSymmetric_iff]; intro n; dsimp only [A_even]
    by_cases hn : Even n
    · simp only [hn, hn.neg, ↓reduceIte, hA.neg_apply]
    · simp only [hn, show ¬Even (-n) from fun h ↦ hn (by simpa using h.neg), ↓reduceIte, map_zero]
  have hAe_odd : ∀ n : ℤ, Odd n → A_even n = 0 := fun n hn ↦ by
    dsimp only [A_even]; simp only [Int.not_even_iff_odd.mpr hn, ↓reduceIte]
  rw [show giesekusEvenSeries H A ω t = giesekusEvenSeries H A_even ω t from
      Finset.sum_congr rfl fun k _ ↦ by
        have he : Even (2 * k) := ⟨k, by ring⟩; dsimp only [A_even]; simp only [he, ↓reduceIte],
    giesekusEvenSeries_eq_trigPolyEval hH hAe_odd ω t, trigPolyEval_eq_real_sincos hAe_symm ω t]
  congr 1; simp only [A_even, Even.zero, ↓reduceIte]; congr 1
  have hodd_sum : ∀ n ∈ Finset.Icc 1 (2 * H - 2),
      n ∉ (Finset.Icc 1 (H - 1)).image (fun k : ℕ ↦ 2 * k) →
        (Complex.I * (A_even (n : ℤ) - A_even (-(n : ℤ)))).re * Real.sin ((n : ℝ) * ω * t) +
          (A_even (n : ℤ) + A_even (-(n : ℤ))).re * Real.cos ((n : ℝ) * ω * t) = 0 :=
    fun n hn hnot ↦ by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | hn_odd
      · exfalso; apply hnot; refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ?_, by omega⟩
        rw [Finset.mem_Icc] at hn; omega
      · have hn_z : Odd (n : ℤ) := by exact_mod_cast hn_odd
        rw [hAe_odd _ hn_z, hAe_odd _ hn_z.neg]; simp
  rw [← Finset.sum_subset (fun n hn ↦ by
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk ⊢; omega) hodd_sum,
      Finset.sum_image (fun _ _ _ _ hk ↦ by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he1 : A_even ((2 * k : ℕ) : ℤ) = A (2 * (k : ℤ)) := by
    change (if Even ((2 * k : ℕ) : ℤ) then A ((2 * k : ℕ) : ℤ) else 0) = A (2 * (k : ℤ))
    have he : Even ((2 * k : ℕ) : ℤ) := ⟨(k : ℤ), by push_cast; ring⟩
    simp only [he, ↓reduceIte]; push_cast; rfl
  have he2 : A_even (-((2 * k : ℕ) : ℤ)) = A (-(2 * (k : ℤ))) := by
    change (if Even (-((2 * k : ℕ) : ℤ)) then A (-((2 * k : ℕ) : ℤ)) else 0) = A (-(2 * (k : ℤ)))
    have he : Even (-((2 * k : ℕ) : ℤ)) := ⟨-(k : ℤ), by push_cast; ring⟩
    simp only [he, ↓reduceIte]; push_cast; rfl
  rw [he1, he2]; push_cast; rfl

/-- Real sine-and-cosine expansion of `giesekusOddSeries` under conjugate symmetry. -/
theorem giesekusOddSeries_eq_real_sincos (H : ℕ) {C : ℤ → ℂ} (hC : IsConjugateSymmetric C)
    (ω t : ℝ) : giesekusOddSeries H C ω t = ((∑ k ∈ Finset.range H,
    ((Complex.I * (C (2 * (k : ℤ) + 1) - C (-(2 * (k : ℤ) + 1)))).re *
    Real.sin ((2 * (k : ℤ) + 1 : ℝ) * ω * t) + (C (2 * (k : ℤ) + 1) + C (-(2 * (k : ℤ) + 1))).re *
    Real.cos ((2 * (k : ℤ) + 1 : ℝ) * ω * t)) : ℝ) : ℂ) := by
  induction H with
  | zero => simp [giesekusOddSeries_def]
  | succ H ih =>
    have hsplit : Finset.Icc (-((H + 1 : ℕ) : ℤ)) (((H + 1 : ℕ) : ℤ) - 1) =
        insert (-((H + 1 : ℕ) : ℤ)) (insert (H : ℤ) (Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [giesekusOddSeries_def, hsplit,
      Finset.sum_insert (by simp [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp [Finset.mem_Icc]), ← giesekusOddSeries_def, ih,
      Finset.sum_range_succ]
    set m : ℤ := 2 * (H : ℤ) + 1; set θ : ℝ := (m : ℝ) * ω * t
    have hm_neg : 2 * (-((H + 1 : ℕ) : ℤ)) + 1 = -m := by dsimp only [m]; push_cast; ring
    have hθ : (2 * ((H : ℤ) : ℝ) + 1) * ω * t = θ := by simp only [θ, m]; push_cast; ring
    have hsin : Complex.I * (C m - C (-m)) = (((Complex.I * (C m - C (-m))).re : ℝ) : ℂ) :=
      Complex.ext rfl (conjSymm_sinCoeff_im_eq_zero hC m)
    have hcos : C m + C (-m) = (((C m + C (-m)).re : ℝ) : ℂ) :=
      Complex.ext rfl (conjSymm_cosCoeff_im_eq_zero hC m)
    have hpos_arg : Complex.I * (m : ℂ) * (ω : ℂ) * (t : ℂ) = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have hneg_arg : Complex.I * ((-m : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I :=
      by simp only [θ]; push_cast; ring
    rw [hm_neg, hθ]
    change C (-m) * Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) +
      (C m * Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ) * (t : ℂ)) + _) =
      (((∑ x ∈ Finset.range H, _) +
        ((Complex.I * (C m - C (-m))).re * Real.sin θ + (C m + C (-m)).re * Real.cos θ) : ℝ) : ℂ)
    rw [hpos_arg, hneg_arg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hsin, ← hcos]; ring

/-- Normalized complex shear sine modulus $G_n' = i(C_n - C_{-n}) / \gamma_0$ (`eq:shear`). -/
noncomputable def hbShearModulus' (C : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) : ℂ :=
  Complex.I * (C n - C (-n)) / (γ₀ : ℂ)
theorem hbShearModulus'_def (C : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbShearModulus' C γ₀ n = Complex.I * (C n - C (-n)) / (γ₀ : ℂ) := by rfl
/-- Normalized complex shear cosine modulus $G_n'' = (C_n + C_{-n}) / \gamma_0$ ($n \ne 0$). -/
noncomputable def hbShearModulus'' (C : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) : ℂ :=
  (if n = 0 then C 0 else C n + C (-n)) / (γ₀ : ℂ)
theorem hbShearModulus''_def (C : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbShearModulus'' C γ₀ n = (if n = 0 then C 0 else C n + C (-n)) / (γ₀ : ℂ) := by rfl
/-- Normalized complex $N_1$ sine modulus $F_n' = i((A_n-B_n)-(A_{-n}-B_{-n}))/\gamma_0^2$. -/
noncomputable def hbFirstNormalModulus' (A B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) : ℂ :=
  Complex.I * ((A n - B n) - (A (-n) - B (-n))) / ((γ₀ ^ 2 : ℝ) : ℂ)
theorem hbFirstNormalModulus'_def (A B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbFirstNormalModulus' A B γ₀ n =
      Complex.I * ((A n - B n) - (A (-n) - B (-n))) / ((γ₀ ^ 2 : ℝ) : ℂ) := by rfl
/-- Normalized complex $N_1$ cosine modulus: $(A_0 - B_0)/\gamma_0^2$ at $n = 0$, else
$((A_n - B_n) + (A_{-n} - B_{-n})) / \gamma_0^2$. -/
noncomputable def hbFirstNormalModulus'' (A B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) : ℂ :=
  (if n = 0 then A 0 - B 0 else (A n - B n) + (A (-n) - B (-n))) / ((γ₀ ^ 2 : ℝ) : ℂ)
theorem hbFirstNormalModulus''_def (A B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbFirstNormalModulus'' A B γ₀ n =
      (if n = 0 then A 0 - B 0 else (A n - B n) + (A (-n) - B (-n))) / ((γ₀ ^ 2 : ℝ) : ℂ) := by
  rfl
/-- Normalized complex $N_2$ sine modulus $S_n' = i(B_n - B_{-n}) / \gamma_0^2$. -/
noncomputable def hbSecondNormalModulus' (B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) : ℂ :=
  Complex.I * (B n - B (-n)) / ((γ₀ ^ 2 : ℝ) : ℂ)
theorem hbSecondNormalModulus'_def (B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbSecondNormalModulus' B γ₀ n = Complex.I * (B n - B (-n)) / ((γ₀ ^ 2 : ℝ) : ℂ) := by rfl
/-- Normalized complex $N_2$ cosine modulus: $B_0/\gamma_0^2$ at $n = 0$, else
$(B_n + B_{-n}) / \gamma_0^2$. -/
noncomputable def hbSecondNormalModulus'' (B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) : ℂ :=
  (if n = 0 then B 0 else B n + B (-n)) / ((γ₀ ^ 2 : ℝ) : ℂ)
theorem hbSecondNormalModulus''_def (B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbSecondNormalModulus'' B γ₀ n =
      (if n = 0 then B 0 else B n + B (-n)) / ((γ₀ ^ 2 : ℝ) : ℂ) := by rfl
/-- Literally printed unnormalized $G_n' = i(C_n - C_{-n})$ (`giesekus.latex`, ll. 543–545). -/
def hbShearModulus'Printed (C : ℤ → ℂ) (n : ℤ) : ℂ := Complex.I * (C n - C (-n))
/-- Literally printed unnormalized $G_n'' = C_n + C_{-n}$ (`giesekus.latex`, ll. 543–545). -/
def hbShearModulus''Printed (C : ℤ → ℂ) (n : ℤ) : ℂ := C n + C (-n)
/-- Literally printed unnormalized $F_n' = i((A_n - B_n) - (A_{-n} - B_{-n}))$ (ll. 543–545). -/
def hbFirstNormalModulus'Printed (A B : ℤ → ℂ) (n : ℤ) : ℂ :=
  Complex.I * ((A n - B n) - (A (-n) - B (-n)))
/-- Literally printed unnormalized $F_n'' = (A_n - B_n) + (A_{-n} - B_{-n})$ (ll. 543–545). -/
def hbFirstNormalModulus''Printed (A B : ℤ → ℂ) (n : ℤ) : ℂ := (A n - B n) + (A (-n) - B (-n))
/-- Literally printed unnormalized $S_n' = i(B_n - B_{-n})$ (`giesekus.latex`, ll. 543–545). -/
def hbSecondNormalModulus'Printed (B : ℤ → ℂ) (n : ℤ) : ℂ := Complex.I * (B n - B (-n))
/-- Literally printed unnormalized $S_n'' = B_n + B_{-n}$ (`giesekus.latex`, ll. 543–545). -/
def hbSecondNormalModulus''Printed (B : ℤ → ℂ) (n : ℤ) : ℂ := B n + B (-n)

/-- Algebraic relation $F_n' = P_n' - Q_n'$ (lines 634–636). -/
theorem hbFirstNormalModulus'_eq_sub (A B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbFirstNormalModulus' A B γ₀ n =
      hbSecondNormalModulus' A γ₀ n - hbSecondNormalModulus' B γ₀ n := by
  rw [hbFirstNormalModulus'_def, hbSecondNormalModulus'_def, hbSecondNormalModulus'_def]; ring
/-- Algebraic relation $F_n'' = P_n'' - Q_n''$ (lines 634–636). -/
theorem hbFirstNormalModulus''_eq_sub (A B : ℤ → ℂ) (γ₀ : ℝ) (n : ℤ) :
    hbFirstNormalModulus'' A B γ₀ n =
      hbSecondNormalModulus'' A γ₀ n - hbSecondNormalModulus'' B γ₀ n := by
  rw [hbFirstNormalModulus''_def, hbSecondNormalModulus''_def, hbSecondNormalModulus''_def]
  split_ifs <;> ring

private lemma div_ofReal_re (z : ℂ) (r : ℝ) : (z / (r : ℂ)).re = z.re / r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- Reconstruction of `giesekusOddSeries` from `hbShearModulus'` and `hbShearModulus''`
(Eq. `eq:shear`). -/
theorem giesekusOddSeries_eq_hbShearModulus (H : ℕ) {C : ℤ → ℂ} (hC : IsConjugateSymmetric C)
    {γ₀ : ℝ} (hγ : γ₀ ≠ 0) (ω t : ℝ) : (giesekusOddSeries H C ω t).re = γ₀ * ∑ k ∈ Finset.range H,
    ((hbShearModulus' C γ₀ (2 * (k : ℤ) + 1)).re * Real.sin ((2 * (k : ℤ) + 1 : ℝ) * ω * t) +
     (hbShearModulus'' C γ₀ (2 * (k : ℤ) + 1)).re * Real.cos ((2 * (k : ℤ) + 1 : ℝ) * ω * t)) := by
  rw [giesekusOddSeries_eq_real_sincos H hC ω t, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnz : 2 * (k : ℤ) + 1 ≠ 0 := by omega
  rw [hbShearModulus'_def, hbShearModulus''_def]; simp only [hnz, ↓reduceIte]
  rw [div_ofReal_re, div_ofReal_re]; field_simp [hγ]
/-- Reconstruction of `giesekusEvenSeries` from `hbSecondNormalModulus'` and
`hbSecondNormalModulus''` (Eq. `eq:secondNormal`). -/
theorem giesekusEvenSeries_eq_hbSecondNormalModulus {H : ℕ} (hH : 1 ≤ H) {B : ℤ → ℂ}
    (hB : IsConjugateSymmetric B) {γ₀ : ℝ} (hγ : γ₀ ≠ 0) (ω t : ℝ) :
    (giesekusEvenSeries H B ω t).re = γ₀ ^ 2 * ∑ k ∈ Finset.range H,
      ((hbSecondNormalModulus' B γ₀ (2 * (k : ℤ))).re * Real.sin ((2 * (k : ℤ) : ℝ) * ω * t) +
       (hbSecondNormalModulus'' B γ₀ (2 * (k : ℤ))).re *
         Real.cos ((2 * (k : ℤ) : ℝ) * ω * t)) := by
  rw [giesekusEvenSeries_eq_real_sincos hH hB ω t, Complex.ofReal_re]
  have hrange : Finset.range H = insert 0 ((Finset.Icc 1 (H - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]; congr 1
  · rw [hbSecondNormalModulus'_def, hbSecondNormalModulus''_def]
    simp only [Nat.cast_zero, Int.cast_zero, mul_zero, neg_zero, sub_self, zero_div,
      Complex.zero_re, Real.sin_zero, zero_mul, ↓reduceIte, Real.cos_zero, mul_one, zero_add,
      div_ofReal_re]
    field_simp [hγ]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : 2 * (k : ℤ) ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    rw [hbSecondNormalModulus'_def, hbSecondNormalModulus''_def]; simp only [hk0, ↓reduceIte]
    rw [div_ofReal_re, div_ofReal_re]; field_simp [hγ]
/-- Reconstruction of $N_1 = \sigma_{11} - \sigma_{22}$ from `hbFirstNormalModulus'` and
`hbFirstNormalModulus''` (Eq. `eq:firstNormal`). -/
theorem giesekusEvenSeries_sub_eq_hbFirstNormalModulus {H : ℕ} (hH : 1 ≤ H) {A B : ℤ → ℂ}
    (hA : IsConjugateSymmetric A) (hB : IsConjugateSymmetric B) {γ₀ : ℝ} (hγ : γ₀ ≠ 0)
    (ω t : ℝ) : (giesekusEvenSeries H A ω t - giesekusEvenSeries H B ω t).re =
    γ₀ ^ 2 * ∑ k ∈ Finset.range H,
      ((hbFirstNormalModulus' A B γ₀ (2 * (k : ℤ))).re * Real.sin ((2 * (k : ℤ) : ℝ) * ω * t) +
       (hbFirstNormalModulus'' A B γ₀ (2 * (k : ℤ))).re *
         Real.cos ((2 * (k : ℤ) : ℝ) * ω * t)) := by
  rw [Complex.sub_re, giesekusEvenSeries_eq_hbSecondNormalModulus hH hA hγ ω t,
    giesekusEvenSeries_eq_hbSecondNormalModulus hH hB hγ ω t, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hbFirstNormalModulus'_eq_sub, hbFirstNormalModulus''_eq_sub, Complex.sub_re, Complex.sub_re]
  ring

/-- Dimensionless Fourier series of $\tilde{\sigma}_{11}(\tilde{t})$ (Eq. `eq:sigma`, line 623). -/
noncomputable def nondimFourierSigma11 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (P' P'' : ℕ → ℝ) (tTilde : ℝ) : ℝ :=
  (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
    s.strainAmp ^ 2 * (P' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde) +
      P'' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde))
theorem nondimFourierSigma11_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (P' P'' : ℕ → ℝ) (tTilde : ℝ) : nondimFourierSigma11 p s H P' P'' tTilde =
    (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
      s.strainAmp ^ 2 * (P' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde) +
        P'' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde)) := by rfl

/-- Dimensionless Fourier series of $\tilde{\sigma}_{22}(\tilde{t})$ (Eq. `eq:sigma`, line 624). -/
noncomputable def nondimFourierSigma22 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (Q' Q'' : ℕ → ℝ) (tTilde : ℝ) : ℝ :=
  (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
    s.strainAmp ^ 2 * (Q' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde) +
      Q'' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde))
theorem nondimFourierSigma22_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (Q' Q'' : ℕ → ℝ) (tTilde : ℝ) : nondimFourierSigma22 p s H Q' Q'' tTilde =
    (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
      s.strainAmp ^ 2 * (Q' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde) +
        Q'' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde)) := by rfl

/-- Dimensionless Fourier series of $\tilde{\sigma}_{12}(\tilde{t})$ (Eq. `eq:sigma`, line 625). -/
noncomputable def nondimFourierSigma12 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (G' G'' : ℕ → ℝ) (tTilde : ℝ) : ℝ :=
  (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
    s.strainAmp * (G' (2 * k + 1) * Real.sin ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde) +
      G'' (2 * k + 1) * Real.cos ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde))
theorem nondimFourierSigma12_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (G' G'' : ℕ → ℝ) (tTilde : ℝ) : nondimFourierSigma12 p s H G' G'' tTilde =
    (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
      s.strainAmp * (G' (2 * k + 1) * Real.sin ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde) +
        G'' (2 * k + 1) * Real.cos ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde)) := by rfl

/-- Bridge between `nondimFourierSigma11` (`eq:sigma`) and `giesekusEvenSeries`. -/
theorem nondimFourierSigma11_eq_giesekusEvenSeries (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 1 ≤ H) {A : ℤ → ℂ} (hA : IsConjugateSymmetric A) (hγ : s.strainAmp ≠ 0)
    (tTilde : ℝ) : nondimFourierSigma11 p s H
      (fun n ↦ (hbSecondNormalModulus' A s.strainAmp n).re)
      (fun n ↦ (hbSecondNormalModulus'' A s.strainAmp n).re) tTilde =
    (giesekusEvenSeries H A s.angFreq (p.relaxTime * tTilde)).re /
      (p.modulus * weissenbergNumber p s) := by
  rw [nondimFourierSigma11_def, giesekusEvenSeries_eq_hbSecondNormalModulus hH hA hγ,
    ← Finset.mul_sum, deborahNumber_def]
  have harg : ∀ k : ℕ, (2 * (k : ℝ)) * (p.relaxTime * s.angFreq) * tTilde =
      (2 * ((k : ℤ) : ℝ)) * s.angFreq * (p.relaxTime * tTilde) := fun k ↦ by push_cast; ring
  simp_rw [harg]; push_cast; rw [one_div_mul_eq_div]
/-- Bridge between `nondimFourierSigma22` (`eq:sigma`) and `giesekusEvenSeries`. -/
theorem nondimFourierSigma22_eq_giesekusEvenSeries (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 1 ≤ H) {B : ℤ → ℂ} (hB : IsConjugateSymmetric B) (hγ : s.strainAmp ≠ 0)
    (tTilde : ℝ) : nondimFourierSigma22 p s H
      (fun n ↦ (hbSecondNormalModulus' B s.strainAmp n).re)
      (fun n ↦ (hbSecondNormalModulus'' B s.strainAmp n).re) tTilde =
    (giesekusEvenSeries H B s.angFreq (p.relaxTime * tTilde)).re /
      (p.modulus * weissenbergNumber p s) :=
  nondimFourierSigma11_eq_giesekusEvenSeries p s hH hB hγ tTilde
/-- Bridge between `nondimFourierSigma12` (`eq:sigma`) and `giesekusOddSeries`. -/
theorem nondimFourierSigma12_eq_giesekusOddSeries (p : GiesekusParams) (s : OscillatoryShear)
    (H : ℕ) {C : ℤ → ℂ} (hC : IsConjugateSymmetric C) (hγ : s.strainAmp ≠ 0) (tTilde : ℝ) :
    nondimFourierSigma12 p s H
      (fun n ↦ (hbShearModulus' C s.strainAmp n).re)
      (fun n ↦ (hbShearModulus'' C s.strainAmp n).re) tTilde =
    (giesekusOddSeries H C s.angFreq (p.relaxTime * tTilde)).re /
      (p.modulus * weissenbergNumber p s) := by
  rw [nondimFourierSigma12_def, giesekusOddSeries_eq_hbShearModulus H hC hγ, ← Finset.mul_sum,
    deborahNumber_def]
  have harg : ∀ k : ℕ, (2 * (k : ℝ) + 1) * (p.relaxTime * s.angFreq) * tTilde =
      (2 * ((k : ℤ) : ℝ) + 1) * s.angFreq * (p.relaxTime * tTilde) := fun k ↦ by push_cast; ring
  simp_rw [harg]; push_cast; rw [one_div_mul_eq_div]

/-- Symbolic $\tilde{t}$-derivative of $\tilde{\sigma}_{11}$ (Eq. `eq:dSigma`, line 650). -/
noncomputable def nondimFourierDSigma11 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (P' P'' : ℕ → ℝ) (tTilde : ℝ) : ℝ :=
  (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
    (2 * k : ℝ) * deborahNumber p s * s.strainAmp ^ 2 *
      (P' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde) -
        P'' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde))
theorem nondimFourierDSigma11_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (P' P'' : ℕ → ℝ) (tTilde : ℝ) : nondimFourierDSigma11 p s H P' P'' tTilde =
    (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
      (2 * k : ℝ) * deborahNumber p s * s.strainAmp ^ 2 *
        (P' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde) -
          P'' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde)) := by rfl

/-- Symbolic $\tilde{t}$-derivative of $\tilde{\sigma}_{22}$ (Eq. `eq:dSigma`, line 651). -/
noncomputable def nondimFourierDSigma22 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (Q' Q'' : ℕ → ℝ) (tTilde : ℝ) : ℝ :=
  (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
    (2 * k : ℝ) * deborahNumber p s * s.strainAmp ^ 2 *
      (Q' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde) -
        Q'' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde))
theorem nondimFourierDSigma22_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (Q' Q'' : ℕ → ℝ) (tTilde : ℝ) : nondimFourierDSigma22 p s H Q' Q'' tTilde =
    (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
      (2 * k : ℝ) * deborahNumber p s * s.strainAmp ^ 2 *
        (Q' (2 * k) * Real.cos ((2 * k : ℝ) * deborahNumber p s * tTilde) -
          Q'' (2 * k) * Real.sin ((2 * k : ℝ) * deborahNumber p s * tTilde)) := by rfl

/-- Symbolic $\tilde{t}$-derivative of $\tilde{\sigma}_{12}$ (Eq. `eq:dSigma`, line 652). -/
noncomputable def nondimFourierDSigma12 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (G' G'' : ℕ → ℝ) (tTilde : ℝ) : ℝ :=
  (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
    (2 * k + 1 : ℝ) * deborahNumber p s * s.strainAmp *
      (G' (2 * k + 1) * Real.cos ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde) -
        G'' (2 * k + 1) * Real.sin ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde))
theorem nondimFourierDSigma12_def (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (G' G'' : ℕ → ℝ) (tTilde : ℝ) : nondimFourierDSigma12 p s H G' G'' tTilde =
    (1 / (p.modulus * weissenbergNumber p s)) * ∑ k ∈ Finset.range H,
      (2 * k + 1 : ℝ) * deborahNumber p s * s.strainAmp *
        (G' (2 * k + 1) * Real.cos ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde) -
          G'' (2 * k + 1) * Real.sin ((2 * k + 1 : ℝ) * deborahNumber p s * tTilde)) := by rfl

private theorem hasDerivAt_real_mode (a b c freq t : ℝ) :
    HasDerivAt (fun x ↦ a * (b * Real.sin (freq * x) + c * Real.cos (freq * x)))
      (freq * a * (b * Real.cos (freq * t) - c * Real.sin (freq * t))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ freq * x) freq t := by
    simpa using (hasDerivAt_id t).const_mul freq
  have hsin : HasDerivAt (fun x ↦ Real.sin (freq * x)) (Real.cos (freq * t) * freq) t :=
    (Real.hasDerivAt_sin (freq * t)).comp t hlin
  have hcos : HasDerivAt (fun x ↦ Real.cos (freq * x)) (-(Real.sin (freq * t) * freq)) t := by
    simpa [Function.comp_def, neg_mul] using (Real.hasDerivAt_cos (freq * t)).comp t hlin
  refine (((hsin.const_mul b).add (hcos.const_mul c)).const_mul a).congr_deriv ?_; ring

/-- Exact $\tilde{t}$-derivative identity connecting `eq:sigma` and `eq:dSigma` for
$\tilde{\sigma}_{11}$. -/
theorem hasDerivAt_nondimFourierSigma11 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (P' P'' : ℕ → ℝ) (tTilde : ℝ) : HasDerivAt (nondimFourierSigma11 p s H P' P'')
    (nondimFourierDSigma11 p s H P' P'' tTilde) tTilde := by
  have hsum := HasDerivAt.fun_sum (u := Finset.range H) fun k _ ↦
    hasDerivAt_real_mode (s.strainAmp ^ 2) (P' (2 * k)) (P'' (2 * k))
      ((2 * k : ℝ) * deborahNumber p s) tTilde
  convert hsum.const_mul (1 / (p.modulus * weissenbergNumber p s)) using 1
  · ext x; rw [nondimFourierSigma11_def]
  · rw [nondimFourierDSigma11_def]

/-- Exact $\tilde{t}$-derivative identity connecting `eq:sigma` and `eq:dSigma` for
$\tilde{\sigma}_{22}$. -/
theorem hasDerivAt_nondimFourierSigma22 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (Q' Q'' : ℕ → ℝ) (tTilde : ℝ) : HasDerivAt (nondimFourierSigma22 p s H Q' Q'')
    (nondimFourierDSigma22 p s H Q' Q'' tTilde) tTilde :=
  hasDerivAt_nondimFourierSigma11 p s H Q' Q'' tTilde

/-- Exact $\tilde{t}$-derivative identity connecting `eq:sigma` and `eq:dSigma` for
$\tilde{\sigma}_{12}$. -/
theorem hasDerivAt_nondimFourierSigma12 (p : GiesekusParams) (s : OscillatoryShear) (H : ℕ)
    (G' G'' : ℕ → ℝ) (tTilde : ℝ) : HasDerivAt (nondimFourierSigma12 p s H G' G'')
    (nondimFourierDSigma12 p s H G' G'' tTilde) tTilde := by
  have hsum := HasDerivAt.fun_sum (u := Finset.range H) fun k _ ↦
    hasDerivAt_real_mode s.strainAmp (G' (2 * k + 1)) (G'' (2 * k + 1))
      ((2 * k + 1 : ℝ) * deborahNumber p s) tTilde
  convert hsum.const_mul (1 / (p.modulus * weissenbergNumber p s)) using 1
  · ext x; rw [nondimFourierSigma12_def]
  · rw [nondimFourierDSigma12_def]

/-! ### 6. Exact UCM ($\alpha = 0$) Algebraic Root of the Giesekus HB System ($H \ge 2$) -/

/-- Exact UCM ($\alpha = 0$) Fourier coefficients $A_n$ of $\sigma_{11}$, supported on
$\{-2, 0, 2\}$. -/
noncomputable def ucmCoeff11 (p : GiesekusParams) (s : OscillatoryShear) (n : ℤ) : ℂ :=
  let G'1 := storageModulus p.modulus p.relaxTime s.angFreq
  let G''1 := lossModulus p.modulus p.relaxTime s.angFreq
  let G'2 := storageModulus p.modulus p.relaxTime (2 * s.angFreq)
  let G''2 := lossModulus p.modulus p.relaxTime (2 * s.angFreq)
  if n = 0 then ((s.strainAmp ^ 2 * G'1 : ℝ) : ℂ)
  else if n = 2 then ((s.strainAmp ^ 2 / 2 * (-G'1 + G'2 / 2) : ℝ) : ℂ) -
    Complex.I * ((s.strainAmp ^ 2 / 2 * (G''1 - G''2 / 2) : ℝ) : ℂ)
  else if n = -2 then ((s.strainAmp ^ 2 / 2 * (-G'1 + G'2 / 2) : ℝ) : ℂ) +
    Complex.I * ((s.strainAmp ^ 2 / 2 * (G''1 - G''2 / 2) : ℝ) : ℂ)
  else 0
theorem ucmCoeff11_def (p : GiesekusParams) (s : OscillatoryShear) (n : ℤ) : ucmCoeff11 p s n =
    let G'1 := storageModulus p.modulus p.relaxTime s.angFreq
    let G''1 := lossModulus p.modulus p.relaxTime s.angFreq
    let G'2 := storageModulus p.modulus p.relaxTime (2 * s.angFreq)
    let G''2 := lossModulus p.modulus p.relaxTime (2 * s.angFreq)
    if n = 0 then ((s.strainAmp ^ 2 * G'1 : ℝ) : ℂ)
    else if n = 2 then ((s.strainAmp ^ 2 / 2 * (-G'1 + G'2 / 2) : ℝ) : ℂ) -
      Complex.I * ((s.strainAmp ^ 2 / 2 * (G''1 - G''2 / 2) : ℝ) : ℂ)
    else if n = -2 then ((s.strainAmp ^ 2 / 2 * (-G'1 + G'2 / 2) : ℝ) : ℂ) +
      Complex.I * ((s.strainAmp ^ 2 / 2 * (G''1 - G''2 / 2) : ℝ) : ℂ)
    else 0 := by rfl

/-- Exact UCM ($\alpha = 0$) Fourier coefficients $B_n = 0$ of $\sigma_{22}$. -/
def ucmCoeff22 (_p : GiesekusParams) (_s : OscillatoryShear) (_n : ℤ) : ℂ := 0
theorem ucmCoeff22_def (p : GiesekusParams) (s : OscillatoryShear) (n : ℤ) :
    ucmCoeff22 p s n = 0 := by rfl

/-- Exact UCM ($\alpha = 0$) Fourier coefficients $C_n$ of $\sigma_{12}$, supported on
$\{-1, 1\}$. -/
noncomputable def ucmCoeff12 (p : GiesekusParams) (s : OscillatoryShear) (n : ℤ) : ℂ :=
  let G'1 := storageModulus p.modulus p.relaxTime s.angFreq
  let G''1 := lossModulus p.modulus p.relaxTime s.angFreq
  if n = 1 then ((s.strainAmp / 2 * G''1 : ℝ) : ℂ) - Complex.I * ((s.strainAmp / 2 * G'1 : ℝ) : ℂ)
  else if n = -1 then
    ((s.strainAmp / 2 * G''1 : ℝ) : ℂ) + Complex.I * ((s.strainAmp / 2 * G'1 : ℝ) : ℂ)
  else 0
theorem ucmCoeff12_def (p : GiesekusParams) (s : OscillatoryShear) (n : ℤ) : ucmCoeff12 p s n =
    let G'1 := storageModulus p.modulus p.relaxTime s.angFreq
    let G''1 := lossModulus p.modulus p.relaxTime s.angFreq
    if n = 1 then ((s.strainAmp / 2 * G''1 : ℝ) : ℂ) - Complex.I * ((s.strainAmp / 2 * G'1 : ℝ) : ℂ)
    else if n = -1 then
      ((s.strainAmp / 2 * G''1 : ℝ) : ℂ) + Complex.I * ((s.strainAmp / 2 * G'1 : ℝ) : ℂ)
    else 0 := by rfl

private lemma ucmCoeff11_eq_zero_of_ne (p : GiesekusParams) (s : OscillatoryShear) {n : ℤ}
    (h0 : n ≠ 0) (h2 : n ≠ 2) (hm2 : n ≠ -2) : ucmCoeff11 p s n = 0 := by
  rw [ucmCoeff11_def]; dsimp only; simp only [h0, h2, hm2, ↓reduceIte]

private lemma ucmCoeff12_eq_zero_of_ne (p : GiesekusParams) (s : OscillatoryShear) {n : ℤ}
    (h1 : n ≠ 1) (hm1 : n ≠ -1) : ucmCoeff12 p s n = 0 := by
  rw [ucmCoeff12_def]; dsimp only; simp only [h1, hm1, ↓reduceIte]

theorem isConjugateSymmetric_ucmCoeff11 (p : GiesekusParams) (s : OscillatoryShear) :
    IsConjugateSymmetric (ucmCoeff11 p s) := by
  rw [isConjugateSymmetric_iff]; intro n
  by_cases h0 : n = 0
  · subst h0; simp [ucmCoeff11_def]
  · by_cases h2 : n = 2
    · subst h2; simp [ucmCoeff11_def, map_ofNat, sub_eq_add_neg, neg_mul]
    · by_cases hm2 : n = -2
      · subst hm2; simp [ucmCoeff11_def, map_ofNat, sub_eq_add_neg, neg_mul]
      · rw [ucmCoeff11_eq_zero_of_ne p s h0 h2 hm2,
          ucmCoeff11_eq_zero_of_ne p s (by omega) (by omega) (by omega), map_zero]

theorem isConjugateSymmetric_ucmCoeff22 (p : GiesekusParams) (s : OscillatoryShear) :
    IsConjugateSymmetric (ucmCoeff22 p s) := by
  rw [isConjugateSymmetric_iff]; intro _; simp [ucmCoeff22_def p s]

theorem isConjugateSymmetric_ucmCoeff12 (p : GiesekusParams) (s : OscillatoryShear) :
    IsConjugateSymmetric (ucmCoeff12 p s) := by
  rw [isConjugateSymmetric_iff]; intro n
  by_cases h1 : n = 1
  · subst h1; simp [ucmCoeff12_def, map_ofNat, sub_eq_add_neg, neg_mul]
  · by_cases hm1 : n = -1
    · subst hm1; simp [ucmCoeff12_def, map_ofNat, sub_eq_add_neg, neg_mul]
    · rw [ucmCoeff12_eq_zero_of_ne p s h1 hm1,
        ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega), map_zero]

/-- In the UCM limit ($\alpha = 0$, $\lambda \ne 0$), `(ucmCoeff11, ucmCoeff12)` solves the
$(1,1)$ Giesekus HB algebraic equations $R_k^{11} = 0$ for every $k \in \mathbb{Z}$. -/
theorem giesekusHBRes11_ucm {p : GiesekusParams} (s : OscillatoryShear)
    (hlam : p.relaxTime ≠ 0) (hα : p.anisotropy = 0) (H : ℕ) (k : ℤ) :
    giesekusHBRes11 p s H (ucmCoeff11 p s) (ucmCoeff12 p s) k = 0 := by
  rw [giesekusHBRes11_def, hα, zero_div, Complex.ofReal_zero, zero_mul, zero_add]
  have hden1 : (1 + (s.angFreq : ℂ) ^ 2 * (p.relaxTime : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + s.angFreq ^ 2 * p.relaxTime ^ 2).ne'
  have hden2 : (1 + (s.angFreq : ℂ) ^ 2 * (p.relaxTime : ℂ) ^ 2 * 4) ≠ 0 := by norm_cast; positivity
  have hlamc : (p.relaxTime : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  by_cases hk0 : k = 0
  · subst hk0; simp only [ucmCoeff11_def, ucmCoeff12_def, storageModulus_def, lossModulus_def,
      mul_zero, zero_sub, zero_add, show ¬((-1 : ℤ) = 1) by omega, ↓reduceIte]
    push_cast; field_simp [hlamc, hden1]; ring
  · by_cases hk1 : k = 1
    · subst hk1; simp only [ucmCoeff11_def, ucmCoeff12_def, storageModulus_def, lossModulus_def,
        mul_one, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) - 1 = 1 by omega,
        show (2 : ℤ) + 1 = 3 by omega, show (3 : ℤ) ≠ 1 by omega, show (3 : ℤ) ≠ -1 by omega,
        ↓reduceIte, add_zero]
      push_cast; field_simp [hlamc, hden1]; ring_nf; simp only [Complex.I_sq]
      field_simp [hden2]; ring
    · by_cases hkm1 : k = -1
      · subst hkm1; simp only [ucmCoeff11_def, ucmCoeff12_def, storageModulus_def, lossModulus_def,
          show 2 * (-1 : ℤ) = -2 by omega, show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 2 by omega,
          show (-2 : ℤ) - 1 = -3 by omega, show (-2 : ℤ) + 1 = -1 by omega,
          show (-3 : ℤ) ≠ 1 by omega, show (-3 : ℤ) ≠ -1 by omega, show (-1 : ℤ) ≠ 1 by omega,
          ↓reduceIte, zero_add]
        push_cast; field_simp [hlamc, hden1]; ring_nf; simp only [Complex.I_sq]
        field_simp [hden2]; ring
      · rw [ucmCoeff11_eq_zero_of_ne p s (by omega) (by omega) (by omega),
          ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega),
          ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega)]; ring

/-- In the UCM limit ($\alpha = 0$), `(ucmCoeff22, ucmCoeff12)` solves the $(2,2)$ Giesekus HB
algebraic equations $R_k^{22} = 0$ for every $k \in \mathbb{Z}$ and $H \ge 0$. -/
theorem giesekusHBRes22_ucm {p : GiesekusParams} (s : OscillatoryShear)
    (hα : p.anisotropy = 0) (H : ℕ) (k : ℤ) :
    giesekusHBRes22 p s H (ucmCoeff22 p s) (ucmCoeff12 p s) k = 0 := by
  simp [giesekusHBRes22_def p s, ucmCoeff22_def p s, hα]

/-- In the UCM limit ($\alpha = 0$, $\lambda \ne 0$), `(ucmCoeff11, ucmCoeff22, ucmCoeff12)` solves
the $(1,2)$ Giesekus HB algebraic equations $R_k^{12} = 0$ for every $k \in \mathbb{Z}$ and
$H \ge 0$. -/
theorem giesekusHBRes12_ucm {p : GiesekusParams} (s : OscillatoryShear)
    (hlam : p.relaxTime ≠ 0) (hα : p.anisotropy = 0) (H : ℕ) (k : ℤ) :
    giesekusHBRes12 p s H (ucmCoeff11 p s) (ucmCoeff22 p s) (ucmCoeff12 p s) k = 0 := by
  rw [giesekusHBRes12_def, hα, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  simp only [ucmCoeff22_def, add_zero, zero_div, mul_zero, sub_zero]
  have hden1 : (1 + (s.angFreq : ℂ) ^ 2 * (p.relaxTime : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + s.angFreq ^ 2 * p.relaxTime ^ 2).ne'
  have hlamc : (p.relaxTime : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  by_cases hk0 : k = 0
  · subst hk0; simp only [ucmCoeff12_def, storageModulus_def, lossModulus_def, mul_zero, zero_add,
      or_true, ↓reduceIte]
    push_cast; field_simp [hlamc, hden1]; ring_nf; simp only [Complex.I_sq]; ring
  · by_cases hkm1 : k = -1
    · subst hkm1; simp only [ucmCoeff12_def, storageModulus_def, lossModulus_def,
        show 2 * (-1 : ℤ) + 1 = -1 by omega, show (-1 : ℤ) ≠ 1 by omega, true_or, ↓reduceIte]
      push_cast; field_simp [hlamc, hden1]; ring_nf; simp only [Complex.I_sq]; ring
    · rw [ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega)]
      simp only [show ¬(k = -1 ∨ k = 0) by omega, ↓reduceIte, mul_zero, sub_self]

/-- For every $H \ge 2$, the packed UCM coefficient vector solves $\bm{R}(\bm{M}) = \bm{0}$ when
$\alpha = 0$ and $\lambda \ne 0$. -/
theorem giesekusHBResidualVec_ucm {p : GiesekusParams} (s : OscillatoryShear)
    (hlam : p.relaxTime ≠ 0) (hα : p.anisotropy = 0) {H : ℕ} (hH : 2 ≤ H) :
    giesekusHBResidualVec p s H
      (packHBVec H (ucmCoeff11 p s) (ucmCoeff22 p s) (ucmCoeff12 p s)) = 0 := by
  have hA_odd : ∀ n : ℤ, Odd n → ucmCoeff11 p s n = 0 := fun n ⟨m, hm⟩ ↦
    ucmCoeff11_eq_zero_of_ne p s (by omega) (by omega) (by omega)
  have hA_supp : ∀ n : ℤ, 2 * (H : ℤ) - 2 < |n| → ucmCoeff11 p s n = 0 := fun n hn ↦ by
    rw [lt_abs] at hn; exact ucmCoeff11_eq_zero_of_ne p s (by omega) (by omega) (by omega)
  have hC_even : ∀ n : ℤ, Even n → ucmCoeff12 p s n = 0 := fun n ⟨m, hm⟩ ↦
    ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega)
  have hC_supp : ∀ n : ℤ, 2 * (H : ℤ) - 1 < |n| → ucmCoeff12 p s n = 0 := fun n hn ↦ by
    rw [lt_abs] at hn; exact ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega)
  rw [giesekusHBResidualVec_eq_zero_iff, unpackA11_packHBVec H hA_odd hA_supp,
    unpackB22_packHBVec (B := ucmCoeff22 p s) H (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    unpackC12_packHBVec H hC_even hC_supp]
  exact ⟨fun k _ ↦ giesekusHBRes11_ucm s hlam hα H k, fun k _ ↦ giesekusHBRes22_ucm s hα H k,
    fun k _ ↦ giesekusHBRes12_ucm s hlam hα H k⟩

/-- For every $H \ge 2$, synthesizing `ucmCoeff11` via `giesekusEvenSeries` recovers
`ucmFirstNormalStress p s t`. -/
theorem giesekusEvenSeries_ucm_re (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 2 ≤ H) (t : ℝ) :
    (giesekusEvenSeries H (ucmCoeff11 p s) s.angFreq t).re = ucmFirstNormalStress p s t := by
  rw [giesekusEvenSeries_eq_real_sincos (by omega : 1 ≤ H)
    (isConjugateSymmetric_ucmCoeff11 p s) s.angFreq t, Complex.ofReal_re]
  have hIcc : Finset.Icc 1 (H - 1) = insert 1 ((Finset.Icc 1 (H - 1)) \ {1}) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_eq_zero fun k hk ↦ by
    simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_singleton] at hk
    rw [ucmCoeff11_eq_zero_of_ne p s (by omega) (by omega) (by omega),
      ucmCoeff11_eq_zero_of_ne p s (by omega) (by omega) (by omega)]; simp, add_zero]
  simp only [ucmCoeff11_def, ucmFirstNormalStress_def, ↓reduceIte, sq]; simp; ring

/-- For every $H \ge 1$, synthesizing `ucmCoeff12` via `giesekusOddSeries` recovers
`saosShearStress p s t`. -/
theorem giesekusOddSeries_ucm_re (p : GiesekusParams) (s : OscillatoryShear)
    {H : ℕ} (hH : 1 ≤ H) (t : ℝ) :
    (giesekusOddSeries H (ucmCoeff12 p s) s.angFreq t).re = saosShearStress p s t := by
  rw [giesekusOddSeries_eq_real_sincos H (isConjugateSymmetric_ucmCoeff12 p s) s.angFreq t,
    Complex.ofReal_re]
  have hrange : Finset.range H = insert 0 ((Finset.range H) \ {0}) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_eq_zero fun k hk ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk
    rw [ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega),
      ucmCoeff12_eq_zero_of_ne p s (by omega) (by omega)]; simp, add_zero]
  simp only [ucmCoeff12_def, saosShearStress_def]; simp; ring

/-- For $\gamma_0 \ne 0$, `hbShearModulus'` and `hbShearModulus''` on `ucmCoeff12` recover
$G'(\omega), G''(\omega)$. -/
theorem hbShearModulus_ucm {p : GiesekusParams} {s : OscillatoryShear} (hγ : s.strainAmp ≠ 0) :
    hbShearModulus' (ucmCoeff12 p s) s.strainAmp 1 =
      (storageModulus p.modulus p.relaxTime s.angFreq : ℂ) ∧
    hbShearModulus'' (ucmCoeff12 p s) s.strainAmp 1 =
      (lossModulus p.modulus p.relaxTime s.angFreq : ℂ) := by
  have hγc : (s.strainAmp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  simp only [hbShearModulus'_def, hbShearModulus''_def, ucmCoeff12_def,
    show (1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
  constructor
  · field_simp [hγc]; push_cast
    linear_combination -(s.strainAmp : ℂ) *
      (storageModulus p.modulus p.relaxTime s.angFreq : ℂ) * Complex.I_sq
  · field_simp [hγc]; push_cast; ring
/-- For $\gamma_0 \ne 0$, `hbFirstNormalModulus'` and `hbFirstNormalModulus''` on
`ucmCoeff11, ucmCoeff22` recover $F_0'', F_2', F_2''$. -/
theorem hbFirstNormalModulus_ucm {p : GiesekusParams} {s : OscillatoryShear}
    (hγ : s.strainAmp ≠ 0) :
    hbFirstNormalModulus'' (ucmCoeff11 p s) (ucmCoeff22 p s) s.strainAmp 0 =
      (storageModulus p.modulus p.relaxTime s.angFreq : ℂ) ∧
    hbFirstNormalModulus' (ucmCoeff11 p s) (ucmCoeff22 p s) s.strainAmp 2 =
      ((lossModulus p.modulus p.relaxTime s.angFreq -
        lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2 : ℝ) : ℂ) ∧
    hbFirstNormalModulus'' (ucmCoeff11 p s) (ucmCoeff22 p s) s.strainAmp 2 =
      ((-storageModulus p.modulus p.relaxTime s.angFreq +
        storageModulus p.modulus p.relaxTime (2 * s.angFreq) / 2 : ℝ) : ℂ) := by
  have hγc : (s.strainAmp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  simp only [hbFirstNormalModulus'_def, hbFirstNormalModulus''_def, ucmCoeff11_def, ucmCoeff22_def,
    show (2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 2 by omega, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hγc]; push_cast; ring
  · field_simp [hγc]; push_cast
    linear_combination -2 * ((s.strainAmp : ℂ) ^ 2 / 2 *
      ((lossModulus p.modulus p.relaxTime s.angFreq : ℂ) -
        (lossModulus p.modulus p.relaxTime (2 * s.angFreq) : ℂ) / 2)) * Complex.I_sq
  · field_simp [hγc]; push_cast; ring
/-- Counterexample showing the literally printed formulas (`giesekus.latex`, ll. 543–545) scale
incorrectly for $\gamma_0 \ne 1$ and double the $n = 0$ mode even at $\gamma_0 = 1$. -/
theorem hbModuliPrinted_counterexample :
    let p : GiesekusParams := ⟨1, 1, 0, 0⟩
    let s₁ : OscillatoryShear := ⟨1, 1⟩
    let s₂ : OscillatoryShear := ⟨2, 1⟩
    hbShearModulus'Printed (ucmCoeff12 p s₂) 1 ≠
      (storageModulus p.modulus p.relaxTime s₂.angFreq : ℂ) ∧
    hbShearModulus''Printed (ucmCoeff12 p s₂) 1 ≠
      (lossModulus p.modulus p.relaxTime s₂.angFreq : ℂ) ∧
    hbFirstNormalModulus'Printed (ucmCoeff11 p s₂) (ucmCoeff22 p s₂) 2 ≠
      hbFirstNormalModulus' (ucmCoeff11 p s₂) (ucmCoeff22 p s₂) s₂.strainAmp 2 ∧
    hbFirstNormalModulus''Printed (ucmCoeff11 p s₁) (ucmCoeff22 p s₁) 0 ≠
      (storageModulus p.modulus p.relaxTime s₁.angFreq : ℂ) ∧
    hbSecondNormalModulus'Printed (ucmCoeff11 p s₂) 2 ≠
      hbSecondNormalModulus' (ucmCoeff11 p s₂) s₂.strainAmp 2 ∧
    hbSecondNormalModulus''Printed (ucmCoeff11 p s₁) 0 ≠ (ucmCoeff11 p s₁ 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have hre := congrArg Complex.re h
      simp only [hbShearModulus'Printed, hbShearModulus''Printed, hbFirstNormalModulus'Printed,
        hbFirstNormalModulus''Printed, hbSecondNormalModulus'Printed,
        hbSecondNormalModulus''Printed, hbFirstNormalModulus'_def, hbSecondNormalModulus'_def,
        ucmCoeff11_def, ucmCoeff22_def, ucmCoeff12_def, storageModulus_def, lossModulus_def,
        div_ofReal_re, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, show (-1 : ℤ) ≠ 1 by omega,
        show (2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 2 by omega,
        ↓reduceIte] at hre
      norm_num at hre

end Papers.arxiv_2301_11131

end
