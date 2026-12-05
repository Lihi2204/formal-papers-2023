module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Sensing and Communication Metrics for Multi-functional OFDM

Formalization of the sensing metric (`aISPLD`) and communication achievable-rate metric (`R`) from
Section II-C and Section II-D of Zhang–Aditya–Clerckx (`arXiv:2311.00104v1`), under standard Lean
axioms, using canonical index type `Fin 2 × Fin K` (`(0, k)` = real part, `(1, k)` = imaginary).

## Source correspondence

* `RadComPow_double_column.tex`, `eq_aISPLD` (lines 449–459): `velRange`, `card_velRange`,
  `zero_mem_velRange`, `velRange_eq_of_even`, `sensingSideMain`, `sensingSideMean`,
  `sensingSideTerm`, `sensingSideTerm_eq_kronecker`, `aISPLD`, `sensingSideTerm_nonneg`.
* `RadComPow_double_column.tex`, Remarks 3–4 / `remark_sensing` (lines 462–467):
  `aISPLD_zero_var`, `aISPLD_zero_var_of_neZero`, `aISPLD_zero_var_invariance`,
  `prose_mu_eq_p_counterexample`.
* `RadComPow_double_column.tex`, `eq_SPCA_UB` (lines 470–481): `fSensingR`, `fSensingI`,
  `gTildeRV`, `gTilde2`, `aISPLDMat`, `aISPLDMat_eq_aISPLD`, `aISPLDMat_vecMulVec_eq_aISPLD`,
  `aISPLDMatTypo_ne_aISPLD_witness`.
* `RadComPow_double_column.tex`, `eq_MI_communication_scaler` and `eq_MI_communication`
  (lines 494–507): `commRateScalar`, `commRateScalar_eq_split`, `commChannelMat`,
  `commChannelMat_eq_kronecker_diagonal`, `commChannelMat_eq_diagonal_kronecker_col`,
  `commRateMat`, `commRateMat_eq_commRateScalar`, `concaveOn_commRateMat`,
  `strictConcaveOn_commRateMat`, `commChannelMatTypo_counterexample`.

## Formalization notes

* `eq_SPCA_UB` writes `\mathbf{f}_n` instead of `\mathbf{f}_r`; `aISPLDMat` uses `r` and
  `aISPLDMatTypo_ne_aISPLD_witness` gives a concrete counterexample for `n = 0` vs `r = 1`.
* Remarks 3–4 write `\mu = p` instead of `p_k = \mu_k^2`; `prose_mu_eq_p_counterexample` refutes
  `\mu = p` while `aISPLD_zero_var` proves the intended identity under `p_i = \mu_i^2`.
* `eq_MI_communication` writes `H_C` with complex `h_C` instead of `|h_C|²`;
  `commChannelMatTypo_counterexample` exhibits a non-real determinant `-3 + 4i` for `h_C 0 = i`.
-/

public section

namespace Papers.arxiv_2311_00104

noncomputable section

open Complex Real Set
open scoped Kronecker Matrix

/-! ### 1. Velocity Range, DFT Sensing Row, and Scalar aISPLD Metric -/

/-- Integer Doppler-velocity index window `[-⌊M/2⌋, M - ⌊M/2⌋)`. -/
def velRange (M : ℕ) : Finset ℤ :=
  Finset.Ico (-(M / 2 : ℤ)) ((M : ℤ) - M / 2)

/-- Definitional unfolding of `velRange`. -/
theorem velRange_def (M : ℕ) :
    velRange M = Finset.Ico (-(M / 2 : ℤ)) ((M : ℤ) - M / 2) := by rfl

/-- The velocity grid `velRange M` has cardinality `M`. -/
theorem card_velRange (M : ℕ) : (velRange M).card = M := by
  rw [velRange_def, Int.card_Ico]; omega

/-- Zero Doppler velocity belongs to `velRange M` whenever `1 ≤ M`. -/
theorem zero_mem_velRange {M : ℕ} (hM : 1 ≤ M) : (0 : ℤ) ∈ velRange M := by
  rw [velRange_def, Finset.mem_Ico]; omega

/-- For even `M = 2 * h`, `velRange (2 * h) = [-h, h)`. -/
theorem velRange_eq_of_even {h : ℕ} :
    velRange (2 * h) = Finset.Ico (-(h : ℤ)) (h : ℤ) := by
  rw [velRange_def]; congr 1 <;> omega

private lemma exp_dft_eq_unnormalizedDftMatrix {K K_G : ℕ} (hKG : K_G ≤ K)
    (r : Fin K_G) (k : Fin K) :
    Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (k : ℂ) / (K : ℂ)) =
      Matrix.unnormalizedDftMatrix K (Fin.castLE hKG r) k := by
  simp [Matrix.unnormalizedDftMatrix_apply]

/-- Modulo identification of the sensing DFT exponential with `Matrix.unnormalizedDftMatrix` for
`0 < K`. -/
theorem exp_dft_eq_unnormalizedDftMatrix_mod {K : ℕ} (hK : 0 < K) (r : ℕ) (k : Fin K) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)) =
      Matrix.unnormalizedDftMatrix K ⟨r % K, Nat.mod_lt r hK⟩ k := by
  rw [Matrix.unnormalizedDftMatrix_apply]
  have hdiv : r = K * (r / K) + r % K := (Nat.div_add_mod r K).symm
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hexp :
      2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ) =
        (((r / K : ℕ) * (k : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((r % K : ℕ) : ℂ) * (k : ℂ) / (K : ℂ) := by
    calc
      2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)
          = 2 * Real.pi * Complex.I * (((K * (r / K) + r % K : ℕ) : ℂ)) * (k : ℂ) /
              (K : ℂ) := by
            congr 3; exact congrArg Nat.cast hdiv
      _ = _ := by push_cast; field_simp [hK0]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- The sensing DFT inner sum equals the Kronecker product `(1_2^T ⊗ f_r) *ᵥ p` evaluated at
`(0, 0)`. -/
theorem sum_dft_mul_eq_kronecker_mulVec {K K_G : ℕ} (hKG : K_G ≤ K) (r : Fin K_G)
    (p : Fin 2 × Fin K → ℝ) :
    (∑ i : Fin 2 × Fin K,
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
          (p i : ℂ)) =
      (((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℂ)) ⊗ₖ
        (Matrix.of fun (_ : Fin 1) (k : Fin K) ↦
          Matrix.unnormalizedDftMatrix K (Fin.castLE hKG r) k)) *ᵥ
        (fun i ↦ (p i : ℂ))) (0, 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.of_apply, one_mul,
    Matrix.unnormalizedDftMatrix_apply, Fin.val_castLE]

/-- The quadratic power contribution `g_{r,v}(p)` to the `(r, v)` sensing side-lobe bound. -/
def sensingSideMain (K M r : ℕ) (v : ℤ) (p : Fin 2 × Fin K → ℝ) : ℝ :=
  (M : ℝ) ^ 2 * (if v = 0 then 1 else 0) *
      ‖∑ i : Fin 2 × Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
          (p i : ℂ)‖ ^ 2 +
    2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2

/-- Definitional unfolding of `sensingSideMain`. -/
theorem sensingSideMain_def (K M r : ℕ) (v : ℤ) (p : Fin 2 × Fin K → ℝ) :
    sensingSideMain K M r v p =
      (M : ℝ) ^ 2 * (if v = 0 then 1 else 0) *
          ‖∑ i : Fin 2 × Fin K,
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
              (p i : ℂ)‖ ^ 2 +
        2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2 := by rfl

/-- The fourth-order mean subtraction term `g_2(μ)` in the sensing side-lobe bound. -/
def sensingSideMean {K : ℕ} (M : ℕ) (μ : Fin 2 × Fin K → ℝ) : ℝ :=
  -(2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, |μ i| ^ 4)

/-- Definitional unfolding of `sensingSideMean`. -/
theorem sensingSideMean_def {K : ℕ} (M : ℕ) (μ : Fin 2 × Fin K → ℝ) :
    sensingSideMean M μ = -(2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, |μ i| ^ 4) := by rfl

/-- Combined radicand `g_{r,v}(p) + g_2(μ)` for range bin `r` and Doppler bin `v`. -/
def sensingSideTerm (K M r : ℕ) (v : ℤ) (p μ : Fin 2 × Fin K → ℝ) : ℝ :=
  sensingSideMain K M r v p + sensingSideMean M μ

/-- Splitting `sensingSideTerm` into `sensingSideMain` and `sensingSideMean`. -/
theorem sensingSideTerm_eq_add (K M r : ℕ) (v : ℤ) (p μ : Fin 2 × Fin K → ℝ) :
    sensingSideTerm K M r v p μ = sensingSideMain K M r v p + sensingSideMean M μ := by rfl

/-- Full expanded formula for `sensingSideTerm`. -/
theorem sensingSideTerm_def (K M r : ℕ) (v : ℤ) (p μ : Fin 2 × Fin K → ℝ) :
    sensingSideTerm K M r v p μ =
      (M : ℝ) ^ 2 * (if v = 0 then 1 else 0) *
          ‖∑ i : Fin 2 × Fin K,
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
              (p i : ℂ)‖ ^ 2 +
        2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2 -
        2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, |μ i| ^ 4 := by
  rw [sensingSideTerm_eq_add, sensingSideMain_def, sensingSideMean_def, sub_eq_add_neg, add_assoc]

/-- Kronecker-product expression for `sensingSideTerm` when `K_G ≤ K`. -/
theorem sensingSideTerm_eq_kronecker {K K_G : ℕ} (hKG : K_G ≤ K) (M : ℕ) (r : Fin K_G)
    (v : ℤ) (p μ : Fin 2 × Fin K → ℝ) :
    sensingSideTerm K M r v p μ =
      (M : ℝ) ^ 2 * (if v = 0 then 1 else 0) *
          ‖(((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℂ)) ⊗ₖ
            (Matrix.of fun (_ : Fin 1) (k : Fin K) ↦
              Matrix.unnormalizedDftMatrix K (Fin.castLE hKG r) k)) *ᵥ
            (fun i ↦ (p i : ℂ))) (0, 0)‖ ^ 2 +
        2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2 -
        2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, |μ i| ^ 4 := by
  rw [sensingSideTerm_def, sum_dft_mul_eq_kronecker_mulVec hKG r p]

/-- Average integrated-side-to-peak-lobe-difference (`aISPLD`) sensing metric as a function of the
subcarrier power vector `p` and mean vector `μ`. -/
def aISPLD (K K_G M : ℕ) (p μ : Fin 2 × Fin K → ℝ) : ℝ :=
  -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * (∑ i : Fin 2 × Fin K, p i) +
    ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      Real.sqrt (sensingSideTerm K M rv.1 rv.2 p μ)

/-- Definitional unfolding of `aISPLD`. -/
theorem aISPLD_def (K K_G M : ℕ) (p μ : Fin 2 × Fin K → ℝ) :
    aISPLD K K_G M p μ =
      -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * (∑ i : Fin 2 × Fin K, p i) +
        ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
          Real.sqrt (sensingSideTerm K M rv.1 rv.2 p μ) := by rfl

/-- Nonnegativity of the side-lobe radicand whenever `μ_i^2 ≤ p_i` for every component `i`. -/
theorem sensingSideTerm_nonneg (K M r : ℕ) (v : ℤ) {p μ : Fin 2 × Fin K → ℝ}
    (hpmu : ∀ i : Fin 2 × Fin K, μ i ^ 2 ≤ p i) :
    0 ≤ sensingSideTerm K M r v p μ := by
  rw [sensingSideTerm_def]
  have h1 : 0 ≤ (M : ℝ) ^ 2 * (if v = 0 then (1 : ℝ) else 0) *
      ‖∑ i : Fin 2 × Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
          (p i : ℂ)‖ ^ 2 := by split_ifs <;> positivity
  have h2 : ∑ i : Fin 2 × Fin K, |μ i| ^ 4 ≤ ∑ i : Fin 2 × Fin K, p i ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : μ i ^ 2 ≤ p i := hpmu i
    have h4 : |μ i| ^ 4 = (μ i ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    rw [h4]; nlinarith [sq_nonneg (μ i)]
  have h3 : 0 ≤ 2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2 -
      2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, |μ i| ^ 4 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  linarith

/-! ### 2. Matrix Reformulation `aISPLDMat` and Zero-Variance Invariance -/

/-- Real part of the scaled sensing steering vector `f^R_{r,v}`. -/
def fSensingR (K M r : ℕ) (v : ℤ) : Fin 2 × Fin K → ℝ :=
  fun i ↦ (M : ℝ) * (if v = 0 then 1 else 0) *
    (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ))).re

/-- Definitional unfolding of `fSensingR`. -/
theorem fSensingR_def (K M r : ℕ) (v : ℤ) :
    fSensingR K M r v = fun i ↦ (M : ℝ) * (if v = 0 then 1 else 0) *
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ))).re := by rfl

/-- Entrywise evaluation of `fSensingR`. -/
@[simp] theorem fSensingR_apply (K M r : ℕ) (v : ℤ) (i : Fin 2 × Fin K) :
    fSensingR K M r v i = (M : ℝ) * (if v = 0 then 1 else 0) *
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ))).re := by rfl

/-- Imaginary part of the scaled sensing steering vector `f^I_{r,v}`. -/
def fSensingI (K M r : ℕ) (v : ℤ) : Fin 2 × Fin K → ℝ :=
  fun i ↦ (M : ℝ) * (if v = 0 then 1 else 0) *
    (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ))).im

/-- Definitional unfolding of `fSensingI`. -/
theorem fSensingI_def (K M r : ℕ) (v : ℤ) :
    fSensingI K M r v = fun i ↦ (M : ℝ) * (if v = 0 then 1 else 0) *
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ))).im := by rfl

/-- Entrywise evaluation of `fSensingI`. -/
@[simp] theorem fSensingI_apply (K M r : ℕ) (v : ℤ) (i : Fin 2 × Fin K) :
    fSensingI K M r v i = (M : ℝ) * (if v = 0 then 1 else 0) *
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ))).im := by rfl

/-- Matrix-form quadratic term `g̃_{r,v}(P)` in the `aISPLD` reformulation. -/
def gTildeRV (K M r : ℕ) (v : ℤ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (fSensingR K M r v ⬝ᵥ P.diag) ^ 2 + (fSensingI K M r v ⬝ᵥ P.diag) ^ 2 +
    2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, P.diag i ^ 2

/-- Definitional unfolding of `gTildeRV`. -/
theorem gTildeRV_def (K M r : ℕ) (v : ℤ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    gTildeRV K M r v P =
      (fSensingR K M r v ⬝ᵥ P.diag) ^ 2 + (fSensingI K M r v ⬝ᵥ P.diag) ^ 2 +
        2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, P.diag i ^ 2 := by rfl

/-- Matrix-form mean subtraction term `g̃_2(U) = -2M ‖diag(U)‖²`. -/
def gTilde2 {K : ℕ} (M : ℕ) (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  -(2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, U.diag i ^ 2)

/-- Definitional unfolding of `gTilde2`. -/
theorem gTilde2_def {K : ℕ} (M : ℕ) (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    gTilde2 M U = -(2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, U.diag i ^ 2) := by rfl

/-- Matrix reformulation `aISPLDMat K K_G M P U` of the sensing metric. -/
def aISPLDMat (K K_G M : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
    ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      Real.sqrt (gTildeRV K M rv.1 rv.2 P + gTilde2 M U)

/-- Definitional unfolding of `aISPLDMat`. -/
theorem aISPLDMat_def (K K_G M : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    aISPLDMat K K_G M P U =
      -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
        ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
          Real.sqrt (gTildeRV K M rv.1 rv.2 P + gTilde2 M U) := by rfl

private lemma dot_fSensing_sq_add_sq (K M r : ℕ) (v : ℤ) (p : Fin 2 × Fin K → ℝ) :
    (fSensingR K M r v ⬝ᵥ p) ^ 2 + (fSensingI K M r v ⬝ᵥ p) ^ 2 =
      (M : ℝ) ^ 2 * (if v = 0 then 1 else 0) *
        ‖∑ i : Fin 2 × Fin K,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
            (p i : ℂ)‖ ^ 2 := by
  set S : ℂ := ∑ i : Fin 2 × Fin K,
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) * (p i : ℂ)
  set c : ℝ := (M : ℝ) * (if v = 0 then 1 else 0)
  have hre : fSensingR K M r v ⬝ᵥ p = c * S.re := by
    simp only [dotProduct, fSensingR_apply, S, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c]; ring
  have him : fSensingI K M r v ⬝ᵥ p = c * S.im := by
    simp only [dotProduct, fSensingI_apply, S, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c]; ring
  have hnorm : S.re ^ 2 + S.im ^ 2 = ‖S‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hc2 : c ^ 2 = (M : ℝ) ^ 2 * (if v = 0 then 1 else 0) := by
    dsimp only [c]; split_ifs <;> ring
  rw [hre, him, show (c * S.re) ^ 2 + (c * S.im) ^ 2 = c ^ 2 * (S.re ^ 2 + S.im ^ 2) by ring,
    hnorm, hc2]

/-- Termwise equivalence between `gTildeRV + gTilde2` and `sensingSideTerm`. -/
theorem gTildeRV_add_gTilde2_eq_sensingSideTerm {K : ℕ} (M r : ℕ) (v : ℤ)
    {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {p μ : Fin 2 × Fin K → ℝ}
    (hP : P.diag = p) (hU : ∀ i, U.diag i = μ i ^ 2) :
    gTildeRV K M r v P + gTilde2 M U = sensingSideTerm K M r v p μ := by
  rw [gTildeRV_def, gTilde2_def, sensingSideTerm_def, hP, dot_fSensing_sq_add_sq]
  have hUsum : ∑ i : Fin 2 × Fin K, U.diag i ^ 2 = ∑ i : Fin 2 × Fin K, |μ i| ^ 4 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hU i, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  rw [hUsum]; ring

/-- Matrix-to-vector equivalence `aISPLDMat K K_G M P U = aISPLD K K_G M p μ` when
`P.diag = p` and `U.diag i = μ i ^ 2`. -/
theorem aISPLDMat_eq_aISPLD (K K_G M : ℕ)
    {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {p μ : Fin 2 × Fin K → ℝ}
    (hP : P.diag = p) (hU : ∀ i, U.diag i = μ i ^ 2) :
    aISPLDMat K K_G M P U = aISPLD K K_G M p μ := by
  rw [aISPLDMat_def, aISPLD_def, show P.trace = ∑ i : Fin 2 × Fin K, p i by rw [Matrix.trace, hP]]
  congr 1
  exact Finset.sum_congr rfl fun rv _ ↦
    congrArg Real.sqrt (gTildeRV_add_gTilde2_eq_sensingSideTerm M rv.1 rv.2 hP hU)

/-- Rank-1 special case of `aISPLDMat_eq_aISPLD` for `U = Matrix.vecMulVec μ μ`. -/
theorem aISPLDMat_vecMulVec_eq_aISPLD (K K_G M : ℕ)
    {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {p μ : Fin 2 × Fin K → ℝ}
    (hP : P.diag = p) :
    aISPLDMat K K_G M P (Matrix.vecMulVec μ μ) = aISPLD K K_G M p μ :=
  aISPLDMat_eq_aISPLD K K_G M hP fun i ↦ by simp [Matrix.vecMulVec_apply, sq]

/-- Nonnegativity of the matrix-form radicand whenever `0 ≤ U.diag i ≤ P.diag i`. -/
theorem gTildeRV_add_gTilde2_nonneg {K : ℕ} (M r : ℕ) (v : ℤ)
    {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hU0 : ∀ i, 0 ≤ U.diag i) (hUP : ∀ i, U.diag i ≤ P.diag i) :
    0 ≤ gTildeRV K M r v P + gTilde2 M U := by
  have h := sensingSideTerm_nonneg K M r v
    (p := P.diag) (μ := fun i ↦ Real.sqrt (U.diag i)) fun i ↦ by
      rw [Real.sq_sqrt (hU0 i)]; exact hUP i
  have hEq : gTildeRV K M r v P + gTilde2 M U =
      sensingSideTerm K M r v P.diag (fun i ↦ Real.sqrt (U.diag i)) :=
    gTildeRV_add_gTilde2_eq_sensingSideTerm M r v rfl fun i ↦ (Real.sq_sqrt (hU0 i)).symm
  rwa [hEq]

/-- Exact cancellation of `2M ‖p‖²` and `g_2(μ)` in the zero-variance regime `p_i = μ_i^2`. -/
theorem sensingSideMean_add_two_mul_sq_eq_zero {K : ℕ} (M : ℕ) {p μ : Fin 2 × Fin K → ℝ}
    (hvar : ∀ i, p i = μ i ^ 2) :
    2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2 + sensingSideMean M μ = 0 := by
  rw [sensingSideMean_def]
  have hsum : ∑ i : Fin 2 × Fin K, p i ^ 2 = ∑ i : Fin 2 × Fin K, |μ i| ^ 4 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hvar i, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  rw [hsum]; ring

/-- All nonzero Doppler terms (`v ≠ 0`) vanish in the zero-variance regime `p_i = μ_i^2`. -/
theorem sensingSideTerm_of_zero_var_ne_zero (K M r : ℕ) {v : ℤ} (hv : v ≠ 0)
    {p μ : Fin 2 × Fin K → ℝ} (hvar : ∀ i, p i = μ i ^ 2) :
    sensingSideTerm K M r v p μ = 0 := by
  rw [sensingSideTerm_eq_add, sensingSideMain_def, ite_eq_right_iff.mpr fun h ↦ (hv h).elim,
    mul_zero, zero_mul, zero_add]
  exact sensingSideMean_add_two_mul_sq_eq_zero M hvar

private lemma sum_dft_finTwo_collapse (K r : ℕ) (p : Fin 2 × Fin K → ℝ) :
    (∑ i : Fin 2 × Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i.2 : ℂ) / (K : ℂ)) *
          (p i : ℂ)) =
      ∑ k : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)) *
          ((p (0, k) + p (1, k) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Zero-variance specialization (`p_i = μ_i^2`) of `aISPLD`: all `v ≠ 0` terms vanish and only
the per-subcarrier total powers `p (0, k) + p (1, k)` appear. -/
theorem aISPLD_zero_var (K K_G M : ℕ) {p μ : Fin 2 × Fin K → ℝ}
    (hvar : ∀ i, p i = μ i ^ 2) :
    aISPLD K K_G M p μ =
      -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * (∑ i : Fin 2 × Fin K, p i) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin K_G ↦ (r : ℕ) ≠ 0),
          (M : ℝ) * ‖∑ k : Fin K,
            Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (k : ℂ) / (K : ℂ)) *
              ((p (0, k) + p (1, k) : ℝ) : ℂ)‖ := by
  rw [aISPLD_def]; congr 1
  by_cases hM : M = 0
  · subst hM; simp [velRange_def]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    let S := (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0)
    have hfilt :
        ∑ rv ∈ S, Real.sqrt (sensingSideTerm K M rv.1 rv.2 p μ) =
          ∑ rv ∈ S.filter (fun rv : Fin K_G × ℤ ↦ rv.2 = 0),
            Real.sqrt (sensingSideTerm K M rv.1 rv.2 p μ) := by
      rw [Finset.sum_filter (p := fun rv : Fin K_G × ℤ ↦ rv.2 = 0)]
      refine Finset.sum_congr rfl fun rv _ ↦ ?_
      split_ifs with hv
      · rfl
      · rw [sensingSideTerm_of_zero_var_ne_zero K M rv.1 hv hvar, Real.sqrt_zero]
    rw [hfilt]
    refine Finset.sum_bij' (fun rv _ ↦ rv.1) (fun r _ ↦ (r, (0 : ℤ))) ?_ ?_ ?_ ?_ ?_
    · intro rv hrv
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hrv ⊢
      exact hrv.1.2.resolve_right (not_not.mpr hrv.2)
    · intro r hr
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r, zero_mem_velRange hM1⟩,
          Or.inl (Finset.mem_filter.mp hr).2⟩, rfl⟩
    · intro rv hrv; exact Prod.ext rfl (Finset.mem_filter.mp hrv).2.symm
    · intro _ _; rfl
    · intro rv hrv
      have hv0 : rv.2 = 0 := (Finset.mem_filter.mp hrv).2
      rw [hv0, sensingSideTerm_eq_add, sensingSideMain_def,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one, add_assoc,
        sensingSideMean_add_two_mul_sq_eq_zero M hvar, add_zero, sum_dft_finTwo_collapse,
        ← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg M) (norm_nonneg _))]

/-- Zero-variance specialization of `aISPLD` using `r ≠ 0` directly when `NeZero K_G`. -/
theorem aISPLD_zero_var_of_neZero (K K_G M : ℕ) [NeZero K_G] {p μ : Fin 2 × Fin K → ℝ}
    (hvar : ∀ i, p i = μ i ^ 2) :
    aISPLD K K_G M p μ =
      -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * (∑ i : Fin 2 × Fin K, p i) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin K_G ↦ r ≠ 0),
          (M : ℝ) * ‖∑ k : Fin K,
            Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (k : ℂ) / (K : ℂ)) *
              ((p (0, k) + p (1, k) : ℝ) : ℂ)‖ := by
  rw [aISPLD_zero_var K K_G M hvar, show Finset.univ.filter (fun r : Fin K_G ↦ (r : ℕ) ≠ 0) =
    Finset.univ.filter (fun r : Fin K_G ↦ r ≠ 0) from by ext r; simp]

/-- Invariance of zero-variance `aISPLD` under arbitrary real/imaginary power splitting with the
same per-subcarrier totals `p (0, k) + p (1, k)`. -/
theorem aISPLD_zero_var_invariance (K K_G M : ℕ) {p μ p' μ' : Fin 2 × Fin K → ℝ}
    (hvar : ∀ i, p i = μ i ^ 2) (hvar' : ∀ i, p' i = μ' i ^ 2)
    (hsum : ∀ k : Fin K, p' (0, k) + p' (1, k) = p (0, k) + p (1, k)) :
    aISPLD K K_G M p' μ' = aISPLD K K_G M p μ := by
  rw [aISPLD_zero_var K K_G M hvar', aISPLD_zero_var K K_G M hvar]
  have htot : ∑ i : Fin 2 × Fin K, p' i = ∑ i : Fin 2 × Fin K, p i := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib,
      Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hsum k
  rw [htot]; simp_rw [hsum]

/-- Remark 3 (`RadComPow_double_column.tex:462`): for a fixed power vector `p`, allocating all
power to the symbol means (`p i = μ₀ i ^ 2`, zero variance) minimizes `aISPLD` among all feasible
mean vectors satisfying `μ i ^ 2 ≤ p i`. -/
theorem aISPLD_zero_var_le (K K_G M : ℕ) {p μ₀ μ : Fin 2 × Fin K → ℝ}
    (hvar : ∀ i, p i = μ₀ i ^ 2) (hle : ∀ i, μ i ^ 2 ≤ p i) :
    aISPLD K K_G M p μ₀ ≤ aISPLD K K_G M p μ := by
  rw [aISPLD_def, aISPLD_def]
  gcongr with rv _
  rw [sensingSideTerm_def, sensingSideTerm_def]
  have hsum : ∑ i : Fin 2 × Fin K, |μ i| ^ 4 ≤ ∑ i : Fin 2 × Fin K, |μ₀ i| ^ 4 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : |μ i| ^ 4 = (μ i ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
    have h2 : |μ₀ i| ^ 4 = (p i) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← hvar i]
    rw [h1, h2]
    exact pow_le_pow_left₀ (sq_nonneg _) (hle i) 2
  have hM : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hsum hM]

private lemma sum_dft_const_eq_zero {K r : ℕ} (hr0 : 0 < r) (hrK : r < K) :
    ∑ k : Fin K, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (K : ℂ))
  have hterm : ∀ k : Fin K,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)) = ω ^ (k : ℕ) := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ω ^ k) K]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_trans hr0 hrK)
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : ((r : ℂ) / (K : ℂ)) = (n : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc (2 : ℂ) * Real.pi * Complex.I * ((r : ℂ) / (K : ℂ))
          = 2 * Real.pi * Complex.I * (r : ℂ) / (K : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
    have hdiv : (r : ℝ) / (K : ℝ) = (n : ℝ) :=
      Complex.ofReal_injective (by simpa using hrat)
    have hrn : (r : ℝ) = (n : ℝ) * (K : ℝ) := (div_eq_iff (ne_of_gt hKpos)).mp hdiv
    have hlt : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) * (K : ℝ) := by
        linarith [show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr0]
      nlinarith
    have hlt1 : (n : ℝ) < 1 := by
      have : (n : ℝ) * (K : ℝ) < (K : ℝ) := by
        linarith [show (r : ℝ) < (K : ℝ) by exact_mod_cast hrK]
      nlinarith
    have hn1 : (0 : ℤ) < n := by exact_mod_cast hlt
    have hn2 : n < 1 := by exact_mod_cast hlt1
    omega
  rw [geom_sum_eq hω_ne]
  have hωK : ω ^ K = 1 := by
    rw [← Complex.exp_nat_mul]
    have hKne : ((K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (lt_trans hr0 hrK))
    have harg : (K : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (K : ℂ)) =
        (r : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hKne]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I r
  rw [hωK, sub_self, zero_div]

/-- Remark 3 (`RadComPow_double_column.tex:462`): under a fixed transmit power constraint
`∑ p = ∑ p₀` with `K_G ≤ K`, a zero-variance allocation (`p₀ i = μ₀ i ^ 2`) with uniform total
power across subcarriers (`p₀ (0, k) + p₀ (1, k) = c`) eliminates all sidelobes and globally
minimizes `aISPLD` at `-(M : ℝ) * (K_G * M - 1) * ∑ p₀`. -/
theorem aISPLD_uniform_zero_var_min {K K_G M : ℕ} (hKG : K_G ≤ K)
    {p₀ μ₀ p μ : Fin 2 × Fin K → ℝ}
    (hvar₀ : ∀ i, p₀ i = μ₀ i ^ 2)
    (hunif : ∃ c : ℝ, ∀ k : Fin K, p₀ (0, k) + p₀ (1, k) = c)
    (htot : ∑ i : Fin 2 × Fin K, p i = ∑ i : Fin 2 × Fin K, p₀ i) :
    aISPLD K K_G M p₀ μ₀ = -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * (∑ i, p₀ i) ∧
      aISPLD K K_G M p₀ μ₀ ≤ aISPLD K K_G M p μ := by
  obtain ⟨c, hc⟩ := hunif
  have hmin : aISPLD K K_G M p₀ μ₀ = -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * (∑ i, p₀ i) := by
    rw [aISPLD_zero_var K K_G M hvar₀]
    have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin K_G ↦ (r : ℕ) ≠ 0),
        (M : ℝ) * ‖∑ k : Fin K,
          Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (k : ℂ) / (K : ℂ)) *
            ((p₀ (0, k) + p₀ (1, k) : ℝ) : ℂ)‖ = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : 0 < (r : ℕ) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hr).2
      have hrK : (r : ℕ) < K := lt_of_lt_of_le r.isLt hKG
      have hsum : (∑ k : Fin K,
          Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) * (k : ℂ) / (K : ℂ)) *
            ((p₀ (0, k) + p₀ (1, k) : ℝ) : ℂ)) = 0 := by
        simp_rw [hc, ← Finset.sum_mul, sum_dft_const_eq_zero hr0 hrK, zero_mul]
      rw [hsum, norm_zero, mul_zero]
    rw [hzero, add_zero]
  refine ⟨hmin, ?_⟩
  rw [hmin, aISPLD_def, htot]
  have hnn : 0 ≤ ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      Real.sqrt (sensingSideTerm K M rv.1 rv.2 p μ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  linarith

/-- Erroneous matrix reformulation using a fixed row index `n` in place of the loop index `r`. -/
def aISPLDMatTypo (K K_G M n : ℕ) (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
    ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      Real.sqrt (gTildeRV K M n rv.2 P + gTilde2 M U)

/-- Definitional unfolding of `aISPLDMatTypo`. -/
theorem aISPLDMatTypo_def (K K_G M n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    aISPLDMatTypo K K_G M n P U = -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
      ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        Real.sqrt (gTildeRV K M n rv.2 P + gTilde2 M U) := by rfl

/-- Concrete counterexample (`K = 2, K_G = 2, M = 2, n = 0`) showing that replacing `f_r` by fixed
row `f_n` breaks `aISPLDMat = aISPLD`. -/
theorem aISPLDMatTypo_ne_aISPLD_witness :
    let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 0
    let p : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
    P.diag = p ∧ (∀ i, U.diag i = μ i ^ 2) ∧ aISPLDMatTypo 2 2 2 0 P U ≠ aISPLD 2 2 2 p μ := by
  intro P U p μ
  have hP : P.diag = p := by ext i; simp [P, p]
  have hU : ∀ i, U.diag i = μ i ^ 2 := fun i ↦ by simp [U, μ]
  refine ⟨hP, hU, ?_⟩
  have hS : (Finset.univ ×ˢ velRange 2).filter
      (fun rv : Fin 2 × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0) =
      {((0 : Fin 2), (-1 : ℤ)), ((1 : Fin 2), (-1 : ℤ)), ((1 : Fin 2), (0 : ℤ))} := by
    rw [velRange_def]; decide
  have hsum0 : (∑ i : Fin 2 × Fin 2,
      Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (i.2 : ℂ) / ((2 : ℕ) : ℂ)) *
        (p i : ℂ)) = 4 := by
    simp only [p, Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Complex.ofReal_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    norm_num
  have hsum1 : (∑ i : Fin 2 × Fin 2,
      Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * (i.2 : ℂ) / ((2 : ℕ) : ℂ)) *
        (p i : ℂ)) = 0 := by
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
      rw [show 2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by norm_num; ring,
        Complex.exp_pi_mul_I]
    rw [Fintype.sum_prod_type]
    simp only [p, Complex.ofReal_one, mul_one, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Complex.exp_zero]
    rw [hexp1]; ring
  have hs0m1 : sensingSideTerm 2 2 0 (-1) p μ = 16 := by
    rw [sensingSideTerm_def]; simp [p, μ]; norm_num
  have hs1m1 : sensingSideTerm 2 2 1 (-1) p μ = 16 := by
    rw [sensingSideTerm_def]; simp [p, μ]; norm_num
  have hs10 : sensingSideTerm 2 2 1 0 p μ = 16 := by
    rw [sensingSideTerm_def, hsum1]; simp [p, μ]; norm_num
  have hs00 : sensingSideTerm 2 2 0 0 p μ = 80 := by
    rw [sensingSideTerm_def, hsum0]; simp [p, μ]; norm_num
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha : aISPLD 2 2 2 p μ = -12 := by
    rw [aISPLD_def, hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [hs0m1, hs1m1, hs10, h4, show ∑ i : Fin 2 × Fin 2, p i = 4 by simp [p]]; norm_num
  have ht : aISPLDMatTypo 2 2 2 0 P U = -16 + Real.sqrt 80 := by
    rw [aISPLDMatTypo_def, hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only; simp_rw [gTildeRV_add_gTilde2_eq_sensingSideTerm 2 0 _ hP hU]
    rw [hs0m1, hs00, h4, show P.trace = 4 by simp [Matrix.trace, P]]; ring
  rw [ha, ht]; intro heq
  have hsq : Real.sqrt 80 = 4 := by linarith
  have h80 : (80 : ℝ) = 16 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num)] at h; linarith
  norm_num at h80

/-- Concrete counterexample showing that the prose shorthand `μ = p` (with `p = fun _ ↦ 2`)
does not satisfy `2M ‖p‖² + g_2(μ) = 0`. -/
theorem prose_mu_eq_p_counterexample {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    let p : Fin 2 × Fin K → ℝ := fun _ ↦ 2
    2 * (M : ℝ) * ∑ i : Fin 2 × Fin K, p i ^ 2 + sensingSideMean M p ≠ 0 := by
  intro p; rw [sensingSideMean_def]
  have hcard : (Finset.univ : Finset (Fin 2 × Fin K)).card = 2 * K := by simp [Fintype.card_prod]
  have h1 : ∑ i : Fin 2 × Fin K, p i ^ 2 = 8 * (K : ℝ) := by
    simp [p, Finset.sum_const, hcard]; ring
  have h2 : ∑ i : Fin 2 × Fin K, |p i| ^ 4 = 32 * (K : ℝ) := by
    simp [p, Finset.sum_const, hcard]; ring
  rw [h1, h2]
  have hKM : 0 < (K : ℝ) * (M : ℝ) := mul_pos (by exact_mod_cast hK) (by exact_mod_cast hM)
  nlinarith

/-! ### 3. Communication Achievable-Rate Metric and Concavity -/

/-- Scalar communication achievable rate `R` averaged over `K` subcarriers and `M` symbols. -/
def commRateScalar (K M : ℕ) (B σnC : ℝ) (hC : Fin K → ℂ) (σ : Fin 2 × Fin K → ℝ) : ℝ :=
  (2 * (K : ℝ) * (M : ℝ))⁻¹ *
    ∑ _m : Fin M, ∑ i : Fin 2 × Fin K,
      Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC))

/-- Definitional unfolding of `commRateScalar`. -/
theorem commRateScalar_def (K M : ℕ) (B σnC : ℝ) (hC : Fin K → ℂ)
    (σ : Fin 2 × Fin K → ℝ) :
    commRateScalar K M B σnC hC σ =
      (2 * (K : ℝ) * (M : ℝ))⁻¹ *
        ∑ _m : Fin M, ∑ i : Fin 2 × Fin K,
          Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC)) := by rfl

/-- Splitting `commRateScalar` into real (`i.1 = 0`) and imaginary (`i.1 = 1`) terms. -/
theorem commRateScalar_eq_split (K M : ℕ) (B σnC : ℝ) (hC : Fin K → ℂ)
    (σ : Fin 2 × Fin K → ℝ) :
    commRateScalar K M B σnC hC σ =
      (2 * (K : ℝ) * (M : ℝ))⁻¹ *
        ∑ _m : Fin M, ∑ k : Fin K,
          Real.log (1 + 2 * (K : ℝ) * ‖hC k‖ ^ 2 * σ (0, k) / (B * σnC)) +
      (2 * (K : ℝ) * (M : ℝ))⁻¹ *
        ∑ _m : Fin M, ∑ k : Fin K,
          Real.log (1 + 2 * (K : ℝ) * ‖hC k‖ ^ 2 * σ (1, k) / (B * σnC)) := by
  rw [commRateScalar_def]
  have hsplit :
      (∑ _m : Fin M, ∑ i : Fin 2 × Fin K,
          Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC))) =
        (∑ _m : Fin M, ∑ k : Fin K,
          Real.log (1 + 2 * (K : ℝ) * ‖hC k‖ ^ 2 * σ (0, k) / (B * σnC))) +
        (∑ _m : Fin M, ∑ k : Fin K,
          Real.log (1 + 2 * (K : ℝ) * ‖hC k‖ ^ 2 * σ (1, k) / (B * σnC))) := by
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  rw [hsplit, mul_add]

/-- Communication channel gain matrix `H_C = diag (1_2 ⊗ |h_C|^2)` on `Fin 2 × Fin K`. -/
def commChannelMat (K : ℕ) (hC : Fin K → ℂ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.diagonal (fun i : Fin 2 × Fin K ↦ ‖hC i.2‖ ^ 2)

/-- Definitional unfolding of `commChannelMat`. -/
theorem commChannelMat_def (K : ℕ) (hC : Fin K → ℂ) :
    commChannelMat K hC = Matrix.diagonal (fun i : Fin 2 × Fin K ↦ ‖hC i.2‖ ^ 2) := by rfl

/-- Entrywise evaluation of `commChannelMat`. -/
@[simp] theorem commChannelMat_apply (K : ℕ) (hC : Fin K → ℂ) (i j : Fin 2 × Fin K) :
    commChannelMat K hC i j = if i = j then ‖hC i.2‖ ^ 2 else 0 := by
  simp [commChannelMat_def, Matrix.diagonal_apply]

/-- Kronecker-product block-diagonal form `I_2 ⊗ diag(|h_C|^2)` of `commChannelMat`. -/
theorem commChannelMat_eq_kronecker_diagonal (K : ℕ) (hC : Fin K → ℂ) :
    commChannelMat K hC =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Matrix.diagonal (fun k : Fin K ↦ ‖hC k‖ ^ 2) := by
  rw [commChannelMat_def, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]; simp

/-- Diagonal-of-Kronecker-column form `diag(1_2 ⊗ |h_C|^2)` of `commChannelMat`. -/
theorem commChannelMat_eq_diagonal_kronecker_col (K : ℕ) (hC : Fin K → ℂ) :
    commChannelMat K hC =
      Matrix.diagonal (fun i : Fin 2 × Fin K ↦
        (Matrix.replicateCol (Fin 1) (1 : Fin 2 → ℝ) ⊗ₖ
          Matrix.replicateCol (Fin 1) (fun k : Fin K ↦ ‖hC k‖ ^ 2)) i (0, 0)) := by
  rw [commChannelMat_def]; congr 1; ext i; simp

/-- Determinant-form communication achievable rate `R(σ)` in terms of `commChannelMat`. -/
def commRateMat (K : ℕ) (B σnC : ℝ) (hC : Fin K → ℂ) (σ : Fin 2 × Fin K → ℝ) : ℝ :=
  (2 * (K : ℝ))⁻¹ *
    Real.log
      (Matrix.det
        (1 + ((2 * (K : ℝ)) / (B * σnC)) • (commChannelMat K hC * Matrix.diagonal σ)))

/-- Definitional unfolding of `commRateMat`. -/
theorem commRateMat_def (K : ℕ) (B σnC : ℝ) (hC : Fin K → ℂ) (σ : Fin 2 × Fin K → ℝ) :
    commRateMat K B σnC hC σ =
      (2 * (K : ℝ))⁻¹ *
        Real.log
          (Matrix.det
            (1 + ((2 * (K : ℝ)) / (B * σnC)) • (commChannelMat K hC * Matrix.diagonal σ))) := by
  rfl

/-- Expansion of `commRateMat` as a sum of componentwise logarithms for `σ ≥ 0`. -/
theorem commRateMat_eq_sum_log {K : ℕ} {B σnC : ℝ} (hB : 0 < B) (hσn : 0 < σnC)
    (hC : Fin K → ℂ) {σ : Fin 2 × Fin K → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    commRateMat K B σnC hC σ =
      (2 * (K : ℝ))⁻¹ * ∑ i : Fin 2 × Fin K,
        Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC)) := by
  rw [commRateMat_def, commChannelMat_def]
  have hmat :
      (1 + ((2 * (K : ℝ)) / (B * σnC)) •
          (Matrix.diagonal (fun i : Fin 2 × Fin K ↦ ‖hC i.2‖ ^ 2) * Matrix.diagonal σ)) =
        Matrix.diagonal (fun i : Fin 2 × Fin K ↦
          1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin 2 × Fin K)),
      1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC) ≠ 0 := fun i _ ↦ by
    have hnonneg : 0 ≤ 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ i / (B * σnC) :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hσ i))
        (mul_pos hB hσn).le
    linarith
  rw [hmat, Matrix.det_diagonal, Real.log_prod hne]

/-- Equivalence between matrix-form `commRateMat` and scalar-form `commRateScalar`. -/
theorem commRateMat_eq_commRateScalar {K M : ℕ} (_hK : 1 ≤ K) (hM : 1 ≤ M) {B σnC : ℝ}
    (hB : 0 < B) (hσn : 0 < σnC) (hC : Fin K → ℂ) {σ : Fin 2 × Fin K → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) :
    commRateMat K B σnC hC σ = commRateScalar K M B σnC hC σ := by
  rw [commRateMat_eq_sum_log hB hσn hC hσ, commRateScalar_def]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [show (2 * (K : ℝ) * (M : ℝ))⁻¹ = (2 * (K : ℝ))⁻¹ * (M : ℝ)⁻¹ by rw [mul_inv], mul_assoc,
    ← mul_assoc (M : ℝ)⁻¹ (M : ℝ), inv_mul_cancel₀ hM0, one_mul]

private lemma convex_nonneg_orthant (K : ℕ) :
    Convex ℝ {σ : Fin 2 × Fin K → ℝ | ∀ i, 0 ≤ σ i} :=
  fun _ h₁ _ h₂ _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (h₁ i)) (mul_nonneg hb (h₂ i))

private lemma commRate_comb_eq (K : ℕ) (a b : ℝ) (f g : Fin 2 × Fin K → ℝ) :
    a * ((2 * (K : ℝ))⁻¹ * ∑ i, f i) + b * ((2 * (K : ℝ))⁻¹ * ∑ i, g i) =
      (2 * (K : ℝ))⁻¹ * ∑ i : Fin 2 × Fin K, (a * f i + b * g i) := by
  rw [Finset.sum_add_distrib, mul_add]
  congr 1 <;> rw [← Finset.mul_sum] <;> ring

private lemma commRate_term_le {K : ℕ} {B σnC : ℝ} (hB : 0 < B) (hσn : 0 < σnC)
    (hC : Fin K → ℂ) {σ₁ σ₂ : Fin 2 × Fin K → ℝ} (h₁ : ∀ i, 0 ≤ σ₁ i) (h₂ : ∀ i, 0 ≤ σ₂ i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin 2 × Fin K) :
    a * Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ₁ i / (B * σnC)) +
      b * Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ₂ i / (B * σnC)) ≤
      Real.log (1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * (a • σ₁ + b • σ₂) i / (B * σnC)) := by
  let c : ℝ := 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 / (B * σnC)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_pos hB hσn).le
  have hx : 0 < 1 + c * σ₁ i := by nlinarith [h₁ i]
  have hy : 0 < 1 + c * σ₂ i := by nlinarith [h₂ i]
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have h1 : 1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ₁ i / (B * σnC) = 1 + c * σ₁ i := by dsimp [c]; ring
  have h2 : 1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * σ₂ i / (B * σnC) = 1 + c * σ₂ i := by dsimp [c]; ring
  have hlin : a • (1 + c * σ₁ i) + b • (1 + c * σ₂ i) =
      1 + 2 * (K : ℝ) * ‖hC i.2‖ ^ 2 * (a • σ₁ + b • σ₂) i / (B * σnC) := by
    dsimp [c]; linear_combination hab
  rw [h1, h2, ← hlin]; exact hlog

/-- Concavity of the determinant-form communication rate `commRateMat` on the nonnegative
variance orthant `{σ | ∀ i, 0 ≤ σ i}`. -/
theorem concaveOn_commRateMat {K : ℕ} (hK : 1 ≤ K) {B σnC : ℝ} (hB : 0 < B) (hσn : 0 < σnC)
    (hC : Fin K → ℂ) :
    ConcaveOn ℝ {σ : Fin 2 × Fin K → ℝ | ∀ i, 0 ≤ σ i} (commRateMat K B σnC hC) := by
  refine ⟨convex_nonneg_orthant K, fun σ₁ h₁ σ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hcomb := convex_nonneg_orthant K h₁ h₂ ha hb hab
  rw [commRateMat_eq_sum_log hB hσn hC h₁, commRateMat_eq_sum_log hB hσn hC h₂,
    commRateMat_eq_sum_log hB hσn hC hcomb, smul_eq_mul, smul_eq_mul, commRate_comb_eq]
  have _ := hK
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ commRate_term_le hB hσn hC h₁ h₂ ha hb hab i) (by positivity)

/-- Strict concavity of `commRateMat` on `{σ | ∀ i, 0 ≤ σ i}` when every subcarrier channel gain
is nonzero (`∀ k, hC k ≠ 0`). -/
theorem strictConcaveOn_commRateMat {K : ℕ} (hK : 1 ≤ K) {B σnC : ℝ} (hB : 0 < B)
    (hσn : 0 < σnC) {hC : Fin K → ℂ} (hhC : ∀ k : Fin K, hC k ≠ 0) :
    StrictConcaveOn ℝ {σ : Fin 2 × Fin K → ℝ | ∀ i, 0 ≤ σ i} (commRateMat K B σnC hC) := by
  refine ⟨convex_nonneg_orthant K, fun σ₁ h₁ σ₂ h₂ hne a b ha hb hab ↦ ?_⟩
  have hcomb := convex_nonneg_orthant K h₁ h₂ ha.le hb.le hab
  rw [commRateMat_eq_sum_log hB hσn hC h₁, commRateMat_eq_sum_log hB hσn hC h₂,
    commRateMat_eq_sum_log hB hσn hC hcomb, smul_eq_mul, smul_eq_mul, commRate_comb_eq]
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2 × Fin K, σ₁ i ≠ σ₂ i := Function.ne_iff.mp hne
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum
    (fun i _ ↦ commRate_term_le hB hσn hC h₁ h₂ ha.le hb.le hab i)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩) (by positivity)
  let c : ℝ := 2 * (K : ℝ) * ‖hC i₀.2‖ ^ 2 / (B * σnC)
  have hcpos : 0 < c := div_pos
    (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (hhC i₀.2)))) (mul_pos hB hσn)
  have hx : 0 < 1 + c * σ₁ i₀ := by nlinarith [h₁ i₀]
  have hy : 0 < 1 + c * σ₂ i₀ := by nlinarith [h₂ i₀]
  have hxy : 1 + c * σ₁ i₀ ≠ 1 + c * σ₂ i₀ :=
    fun heq ↦ hi₀ (mul_left_cancel₀ hcpos.ne' (add_left_cancel heq))
  have hlog := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have h1 : 1 + 2 * (K : ℝ) * ‖hC i₀.2‖ ^ 2 * σ₁ i₀ / (B * σnC) = 1 + c * σ₁ i₀ := by
    dsimp [c]; ring
  have h2 : 1 + 2 * (K : ℝ) * ‖hC i₀.2‖ ^ 2 * σ₂ i₀ / (B * σnC) = 1 + c * σ₂ i₀ := by
    dsimp [c]; ring
  have hlin : a • (1 + c * σ₁ i₀) + b • (1 + c * σ₂ i₀) =
      1 + 2 * (K : ℝ) * ‖hC i₀.2‖ ^ 2 * (a • σ₁ + b • σ₂) i₀ / (B * σnC) := by
    dsimp [c]; linear_combination hab
  rw [h1, h2, ← hlin]; exact hlog

/-- Erroneous complex channel matrix `diag(1_2 ⊗ h_C)` using `h_C` instead of `|h_C|²`. -/
def commChannelMatTypo (K : ℕ) (hC : Fin K → ℂ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℂ :=
  Matrix.diagonal (fun i : Fin 2 × Fin K ↦ hC i.2)

/-- Definitional unfolding of `commChannelMatTypo`. -/
theorem commChannelMatTypo_def (K : ℕ) (hC : Fin K → ℂ) :
    commChannelMatTypo K hC = Matrix.diagonal (fun i : Fin 2 × Fin K ↦ hC i.2) := by rfl

/-- Entrywise evaluation of `commChannelMatTypo`. -/
@[simp] theorem commChannelMatTypo_apply (K : ℕ) (hC : Fin K → ℂ) (i j : Fin 2 × Fin K) :
    commChannelMatTypo K hC i j = if i = j then hC i.2 else 0 := by
  simp [commChannelMatTypo_def, Matrix.diagonal_apply]

/-- Agreement of `commChannelMatTypo` with `diag(1_2 ⊗ h_C)`. -/
theorem commChannelMatTypo_eq_diagonal_kronecker_col (K : ℕ) (hC : Fin K → ℂ) :
    commChannelMatTypo K hC =
      Matrix.diagonal (fun i : Fin 2 × Fin K ↦
        (Matrix.replicateCol (Fin 1) (1 : Fin 2 → ℂ) ⊗ₖ
          Matrix.replicateCol (Fin 1) hC) i (0, 0)) := by
  rw [commChannelMatTypo_def]; congr 1; ext i; simp

/-- Concrete counterexample (`K = 1, B = 1, σnC = 1, σ = 1, h_C 0 = i`) showing that the literal
`H_C` with complex entries yields determinant `-3 + 4i` (non-real, imaginary part `4 ≠ 0`) instead
of the true determinant `9`. -/
theorem commChannelMatTypo_counterexample :
    let hC : Fin 1 → ℂ := fun _ ↦ Complex.I
    Matrix.det (1 + (2 : ℂ) • (commChannelMatTypo 1 hC * 1)) = -3 + 4 * Complex.I ∧
      (Matrix.det (1 + (2 : ℂ) • (commChannelMatTypo 1 hC * 1))).im = 4 ∧
      Matrix.det (1 + ((2 * (1 : ℝ)) / (1 * 1)) •
        (commChannelMat 1 hC * Matrix.diagonal 1)) = 9 ∧
      Matrix.det (1 + (2 : ℂ) • (commChannelMatTypo 1 hC * 1)) ≠ (9 : ℂ) := by
  intro hC
  have htypo : Matrix.det (1 + (2 : ℂ) • (commChannelMatTypo 1 hC * 1)) = -3 + 4 * Complex.I := by
    rw [Matrix.mul_one, commChannelMatTypo_def]
    have hdiag : (1 + (2 : ℂ) • Matrix.diagonal (fun i : Fin 2 × Fin 1 ↦ hC i.2)) =
        Matrix.diagonal (fun _ : Fin 2 × Fin 1 ↦ 1 + 2 * Complex.I) := by
      ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, hC]
      split_ifs <;> ring
    rw [hdiag, Matrix.det_diagonal]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    linear_combination 4 * Complex.I_sq
  have hreal : Matrix.det (1 + ((2 * (1 : ℝ)) / (1 * 1)) •
      (commChannelMat 1 hC * Matrix.diagonal 1)) = 9 := by
    rw [commChannelMat_def, show (1 : Fin 2 × Fin 1 → ℝ) = fun _ ↦ 1 from rfl,
      Matrix.diagonal_one, Matrix.mul_one]
    have hdiag : (1 + ((2 * (1 : ℝ)) / (1 * 1)) •
        Matrix.diagonal (fun i : Fin 2 × Fin 1 ↦ ‖hC i.2‖ ^ 2)) =
        Matrix.diagonal (fun _ : Fin 2 × Fin 1 ↦ (3 : ℝ)) := by
      ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, hC, Complex.norm_I, one_pow]
      split_ifs <;> norm_num
    rw [hdiag, Matrix.det_diagonal]; norm_num
  exact ⟨htypo, by rw [htypo]; simp, hreal,
    fun h ↦ by rw [htypo] at h; have him := congrArg Complex.im h; simp at him⟩

end

end Papers.arxiv_2311_00104

end
