module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.SpectralInstability
public import Papers.arxiv_2307_09128.Defs

import PaperLib.Analysis.ODE.LocalStability
import Papers.arxiv_2307_09128.Equilibria
import Papers.arxiv_2307_09128.Responses

/-!
# Local Linear and Nonlinear Stability of Equilibrium Points

This module formalizes the local stability and instability analysis of all equilibrium types of
`hpField` in `arXiv:2307.09128` Section 3 (`\label{EqPtSt}`, lines 159-200):
- Trivial equilibrium `E₀ = (0, 0, 0)`: explicit diagonal Jacobian, characteristic polynomial,
  eigenvalues `1, -d₁, -d₂`, and unconditional Lyapunov instability.
- Axial prey-only equilibrium `E₁ = (1, 0, 0)`: upper-triangular Jacobian, characteristic
  polynomial, Hurwitz stability iff `f₁ 1 < d₁` (when `0 < d₂`), Poincaré-Lyapunov local
  exponential decay when `f₁ 1 < d₁`, and instability when `d₁ < f₁ 1`.
- Planar boundary equilibrium `E_b = (x_b, y_b, 0)`: Jacobian, block-triangular characteristic
  polynomial, Hurwitz stability iff `f₂ y_b < d₂` and `1 - 2 * x_b - y_b * f₁'(x_b) < 0`, local
  exponential decay, and instability when either inequality reverses strictly.
- Interior equilibrium `E_* = (x_*, y_*, z_*)`: Jacobian, Routh-Hurwitz polynomial coefficients
  `interiorP₂`, `interiorP₁`, `interiorP₀`, cubic Routh-Hurwitz criterion, local exponential
  decay, and unconditional instability at the lower interior branch `E_⋆`.

## Main declarations

- `Papers.«arxiv-2307.09128».hpJacobian_E₀`, `charpoly_hpJacobian_E₀`,
  `eigenvalues_hpJacobian_E₀`, `not_isLyapunovStable_E₀`
- `Papers.«arxiv-2307.09128».hpJacobian_E₁`, `charpoly_hpJacobian_E₁`,
  `eigenvalues_hpJacobian_E₁`, `isHurwitzStable_E₁_iff`, `exists_ball_localExpDecay_E₁`,
  `not_isLyapunovStable_E₁`
- `Papers.«arxiv-2307.09128».hpJacobian_Eb`, `charpoly_hpJacobian_Eb`, `isHurwitzStable_Eb_iff`,
  `exists_ball_localExpDecay_Eb`, `not_isLyapunovStable_Eb`
- `Papers.«arxiv-2307.09128».interiorP₂`, `interiorP₂_def`, `interiorP₂_apply`,
  `interiorP₁`, `interiorP₁_def`, `interiorP₁_apply`,
  `interiorP₀`, `interiorP₀_def`, `interiorP₀_apply`,
  `hpJacobian_interior`, `det_hpJacobian_interior`, `charpoly_hpJacobian_interior`,
  `isHurwitzStable_interior_iff`, `exists_ball_localExpDecay_interior`, `interiorP₀_neg_of_pos`,
  `not_isLyapunovStable_interior_star`

## Source correspondence

- `Arxiv_submission.tex` (`\label{EqPtSt}`, lines 159-200;
  also lines 157, 268, 317 for `E_⋆` instability).

## Formalization notes

None.
-/

public section

open Filter Polynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2307_09128

/-! ### 1. Tridiagonal `3 × 3` Characteristic Polynomial Helper -/

private lemma charpoly_tridiag (a b c d e g h : ℝ) :
    (Matrix.of ![![a, b, 0], ![c, d, e], ![0, g, h]]).charpoly =
      X ^ 3 - C (a + d + h) * X ^ 2 +
        C ((a * d - b * c) + a * h + (d * h - e * g)) * X -
        C ((a * d - b * c) * h - a * e * g) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a, b, 0], ![c, d, e], ![0, g, h]]
  have htr : M.trace = a + d + h := by
    rw [Matrix.trace_fin_three]
    simp only [M, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  have hm2 : M.principalMinorSum 2 = (a * d - b * c) + a * h + (d * h - e * g) := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [M, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero]
  have hdet : M.det = (a * d - b * c) * h - a * e * g := by
    rw [Matrix.det_fin_three]
    simp only [M, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_mul,
      sub_zero]
    ring
  rw [show Matrix.of ![![a, b, 0], ![c, d, e], ![0, g, h]] = M from rfl,
    Matrix.charpoly_fin_three, htr, hm2, hdet]

/-! ### 2. Trivial Equilibrium `E₀ = (0, 0, 0)` -/

/-- The Jacobian matrix of `hpField` at the trivial equilibrium `E₀ = (0, 0, 0)` is the diagonal
matrix `Matrix.diagonal ![1, -d₁, -d₂]`. -/
theorem hpJacobian_E₀ {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) :
    hpJacobian f₁ f₂ d₁ d₂ E₀ = Matrix.diagonal ![1, -d₁, -d₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hpJacobian_apply, E₀_zero, E₀_one, E₀_two, hf₁, hf₂]

/-- Characteristic polynomial of the Jacobian at `E₀ = (0, 0, 0)`. -/
theorem charpoly_hpJacobian_E₀ {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) :
    (hpJacobian f₁ f₂ d₁ d₂ E₀).charpoly = (X - 1) * (X + C d₁) * (X + C d₂) := by
  have hmat : hpJacobian f₁ f₂ d₁ d₂ E₀ =
      Matrix.of ![![1, 0, 0], ![0, -d₁, 0], ![0, 0, -d₂]] := by
    rw [hpJacobian_E₀ hf₁ hf₂ d₁ d₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, charpoly_tridiag]
  simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one]
  ring

/-- Eigenvalues of the Jacobian at `E₀ = (0, 0, 0)` are `1`, `-d₁`, and `-d₂`. -/
theorem eigenvalues_hpJacobian_E₀ {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0)
    (d₁ d₂ : ℝ) (z : ℂ) :
    aeval z (hpJacobian f₁ f₂ d₁ d₂ E₀).charpoly = 0 ↔
      z = 1 ∨ z = -(d₁ : ℂ) ∨ z = -(d₂ : ℂ) := by
  rw [charpoly_hpJacobian_E₀ hf₁ hf₂ d₁ d₂, map_mul, map_mul, mul_eq_zero, mul_eq_zero,
    map_sub, map_add, map_add, aeval_X, map_one, aeval_C, aeval_C, Complex.coe_algebraMap,
    sub_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, or_assoc]

/-- The trivial equilibrium `E₀ = (0, 0, 0)` is unconditionally Lyapunov unstable (`1 > 0` is an
eigenvalue with eigenvector `![1, 0, 0]`). -/
theorem not_isLyapunovStable_E₀ {f₁ f₂ : ℝ → ℝ} (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0)
    (hf₁ : ContDiffAt ℝ 1 f₁ 0) (hf₂ : ContDiffAt ℝ 1 f₂ 0) (d₁ d₂ : ℝ) :
    ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E₀ := by
  have heq : hpField f₁ f₂ d₁ d₂ E₀ = 0 :=
    ((feasibleEquilibrium_iff _ _ _ _ _).mp (E₀_isEquilibrium hf₁0 hf₂0 d₁ d₂)).2
  have hc1 : ContDiffAt ℝ 1 (hpField f₁ f₂ d₁ d₂) E₀ := by
    refine contDiffAt_hpField ?_ ?_
    · simpa only [E₀_zero] using hf₁
    · simpa only [E₀_one] using hf₂
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ E₀).mulVecLin) E₀ := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [E₀_zero] using hf₁.differentiableAt one_ne_zero
    · simpa only [E₀_one] using hf₂.differentiableAt one_ne_zero
  have hv_ne : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
    simpa using congrFun h 0
  have hmv : hpJacobian f₁ f₂ d₁ d₂ E₀ *ᵥ ![1, 0, 0] = (1 : ℝ) • ![1, 0, 0] := by
    rw [hpJacobian_E₀ hf₁0 hf₂0 d₁ d₂]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  exact ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos heq hc1 hf'
    ⟨1, ![1, 0, 0], one_pos, hv_ne, hmv⟩

/-! ### 3. Axial Equilibrium `E₁ = (1, 0, 0)` -/

/-- The Jacobian matrix of `hpField` at the axial equilibrium `E₁ = (1, 0, 0)` is upper
triangular with diagonal entries `-1`, `f₁ 1 - d₁`, and `-d₂`. -/
theorem hpJacobian_E₁ {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) :
    hpJacobian f₁ f₂ d₁ d₂ E₁ =
      Matrix.of
        ![![-1, -f₁ 1, 0],
          ![0, f₁ 1 - d₁, 0],
          ![0, 0, -d₂]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hpJacobian_apply, E₁_zero, E₁_one, E₁_two, hf₂]; norm_num

/-- Characteristic polynomial of the Jacobian at `E₁ = (1, 0, 0)`. -/
theorem charpoly_hpJacobian_E₁ {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) :
    (hpJacobian f₁ f₂ d₁ d₂ E₁).charpoly =
      (X + 1) * (X - C (f₁ 1 - d₁)) * (X + C d₂) := by
  rw [hpJacobian_E₁ hf₂ d₁ d₂, charpoly_tridiag]
  simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one]
  ring

/-- Eigenvalues of the Jacobian at `E₁ = (1, 0, 0)` are `-1`, `f₁ 1 - d₁`, and `-d₂`. -/
theorem eigenvalues_hpJacobian_E₁ {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) (z : ℂ) :
    aeval z (hpJacobian f₁ f₂ d₁ d₂ E₁).charpoly = 0 ↔
      z = -1 ∨ z = ((f₁ 1 - d₁ : ℝ) : ℂ) ∨ z = -(d₂ : ℂ) := by
  rw [charpoly_hpJacobian_E₁ hf₂ d₁ d₂, map_mul, map_mul, mul_eq_zero, mul_eq_zero,
    map_add, map_sub, map_add, aeval_X, map_one, aeval_C, aeval_C, Complex.coe_algebraMap,
    add_eq_zero_iff_eq_neg, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Assuming `d₂ > 0`, the Jacobian at `E₁ = (1, 0, 0)` is Hurwitz stable iff `f₁ 1 < d₁`. -/
theorem isHurwitzStable_E₁_iff {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) :
    (hpJacobian f₁ f₂ d₁ d₂ E₁).IsHurwitzStable ↔ f₁ 1 < d₁ := by
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [eigenvalues_hpJacobian_E₁ hf₂ d₁ d₂]
  constructor
  · intro h
    have hre := h ((f₁ 1 - d₁ : ℝ) : ℂ) (Or.inr (Or.inl rfl))
    rw [Complex.ofReal_re] at hre
    linarith
  · intro hlt z hz
    rcases hz with rfl | rfl | rfl
    · norm_num
    · rw [Complex.ofReal_re]; linarith
    · rw [Complex.neg_re, Complex.ofReal_re]; linarith

/-- When `d₂ > 0` and `f₁ 1 < d₁`, the axial equilibrium `E₁ = (1, 0, 0)` is locally exponentially
stable within any prescribed ball radius `r > 0`. -/
theorem exists_ball_localExpDecay_E₁ {f₁ f₂ : ℝ → ℝ} (hf₂0 : f₂ 0 = 0)
    (hf₁_diff : DifferentiableAt ℝ f₁ 1) (hf₂_diff : DifferentiableAt ℝ f₂ 0)
    {d₁ d₂ r : ℝ} (hd₂ : 0 < d₂) (hlt : f₁ 1 < d₁) (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (hpField f₁ f₂ d₁ d₂ (x t)) (Ici 0) t) →
        ‖x 0 - E₁‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - E₁‖ < r ∧
          ‖x t - E₁‖ ≤ K * Real.exp (-α * t) * ‖x 0 - E₁‖ := by
  have heq : hpField f₁ f₂ d₁ d₂ E₁ = 0 :=
    ((feasibleEquilibrium_iff _ _ _ _ _).mp (E₁_isEquilibrium hf₂0 d₁ d₂)).2
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ E₁).mulVecLin) E₁ := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [E₁_zero] using hf₁_diff
    · simpa only [E₁_one] using hf₂_diff
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr heq hf'
    ((isHurwitzStable_E₁_iff hf₂0 hd₂).mpr hlt)

/-- When `d₁ < f₁ 1`, the axial equilibrium `E₁ = (1, 0, 0)` is Lyapunov unstable. -/
theorem not_isLyapunovStable_E₁ {f₁ f₂ : ℝ → ℝ} (hf₂0 : f₂ 0 = 0)
    (hf₁ : ContDiffAt ℝ 1 f₁ 1) (hf₂ : ContDiffAt ℝ 1 f₂ 0) {d₁ d₂ : ℝ} (hgt : d₁ < f₁ 1) :
    ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E₁ := by
  have heq : hpField f₁ f₂ d₁ d₂ E₁ = 0 :=
    ((feasibleEquilibrium_iff _ _ _ _ _).mp (E₁_isEquilibrium hf₂0 d₁ d₂)).2
  have hc1 : ContDiffAt ℝ 1 (hpField f₁ f₂ d₁ d₂) E₁ := by
    refine contDiffAt_hpField ?_ ?_
    · simpa only [E₁_zero] using hf₁
    · simpa only [E₁_one] using hf₂
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ E₁).mulVecLin) E₁ := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [E₁_zero] using hf₁.differentiableAt one_ne_zero
    · simpa only [E₁_one] using hf₂.differentiableAt one_ne_zero
  refine ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue heq hc1 hf' ?_
  refine ⟨f₁ 1 - d₁, sub_pos.mpr hgt, ?_⟩
  exact (eigenvalues_hpJacobian_E₁ hf₂0 d₁ d₂ (f₁ 1 - d₁ : ℝ)).mpr (Or.inr (Or.inl rfl))

/-! ### 4. Planar Boundary Equilibrium `E_b = (x_b, y_b, 0)` -/

/-- The Jacobian matrix of `hpField` at a planar boundary equilibrium `E_b = (x_b, y_b, 0)`
satisfying `f₁ x_b = d₁`. -/
theorem hpJacobian_Eb {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xb yb : ℝ} (hf₁ : f₁ xb = d₁) :
    hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0] =
      Matrix.of
        ![![1 - 2 * xb - yb * deriv f₁ xb, -f₁ xb, 0],
          ![yb * deriv f₁ xb, 0, -f₂ yb],
          ![0, 0, f₂ yb - d₂]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hpJacobian_apply, hf₁, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero] <;>
    ring

/-- Block-triangular characteristic polynomial of the Jacobian at `E_b = (x_b, y_b, 0)` when
`f₁ x_b = d₁`. -/
theorem charpoly_hpJacobian_Eb {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xb yb : ℝ} (hf₁ : f₁ xb = d₁) :
    (hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0]).charpoly =
      (X - C (f₂ yb - d₂)) *
        (X ^ 2 - C (1 - 2 * xb - yb * deriv f₁ xb) * X +
          C (yb * f₁ xb * deriv f₁ xb)) := by
  rw [hpJacobian_Eb hf₁, charpoly_tridiag]
  simp only [map_add, map_sub, map_mul, map_neg, map_zero]
  ring

/-- When `f₁ x_b = d₁`, `y_b > 0`, `f₁ x_b > 0`, and `f₁'(x_b) > 0`, the Jacobian at
`E_b = (x_b, y_b, 0)` is Hurwitz stable iff `f₂ y_b < d₂` and
`1 - 2 * x_b - y_b * f₁'(x_b) < 0`. -/
theorem isHurwitzStable_Eb_iff {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xb yb : ℝ} (hf₁ : f₁ xb = d₁)
    (hyb : 0 < yb) (hf₁_pos : 0 < f₁ xb) (hf₁'_pos : 0 < deriv f₁ xb) :
    (hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0]).IsHurwitzStable ↔
      f₂ yb < d₂ ∧ 1 - 2 * xb - yb * deriv f₁ xb < 0 := by
  set tr : ℝ := 1 - 2 * xb - yb * deriv f₁ xb
  set det : ℝ := yb * f₁ xb * deriv f₁ xb
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![tr, -1], ![det, 0]]
  have htr : M₂.trace = tr := by
    rw [Matrix.trace_fin_two]
    simp [M₂]
  have hdet : M₂.det = det := by
    rw [Matrix.det_fin_two]
    simp [M₂]
  have hchar2 : M₂.charpoly = X ^ 2 - C tr * X + C det := by
    rw [Matrix.charpoly_fin_two, htr, hdet]
  have hchar : (hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0]).charpoly =
      (X - C (f₂ yb - d₂)) * M₂.charpoly := by
    rw [charpoly_hpJacobian_Eb hf₁, hchar2]
  have hiff : (hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0]).IsHurwitzStable ↔
      f₂ yb - d₂ < 0 ∧ M₂.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff]
    simp_rw [hchar, map_mul, mul_eq_zero]
    constructor
    · intro h
      refine ⟨?_, fun z hz ↦ h z (Or.inr hz)⟩
      have hroot : aeval ((f₂ yb - d₂ : ℝ) : ℂ) (X - C (f₂ yb - d₂)) = 0 := by
        rw [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_self]
      simpa only [Complex.ofReal_re] using h ((f₂ yb - d₂ : ℝ) : ℂ) (Or.inl hroot)
    · rintro ⟨hlt, hM₂⟩ z (hlin | hz)
      · rw [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] at hlin
        rw [hlin, Complex.ofReal_re]
        exact hlt
      · exact hM₂ z hz
  rw [hiff, Matrix.isHurwitzStable_fin_two_iff, htr, hdet]
  have hdet_pos : 0 < det := mul_pos (mul_pos hyb hf₁_pos) hf₁'_pos
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2, hdet_pos⟩

private lemma eq_of_hpField_Eb {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xb yb : ℝ}
    (heq : hpField f₁ f₂ d₁ d₂ ![xb, yb, 0] = 0) (hyb : 0 < yb) : f₁ xb = d₁ := by
  have h1 : f₁ xb * yb - d₁ * yb - f₂ yb * 0 = 0 := by
    simpa [hpField_apply_one] using congrFun heq 1
  have hfac : (f₁ xb - d₁) * yb = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hyb.ne')

/-- Local exponential stability of the planar boundary equilibrium `E_b = (x_b, y_b, 0)` within
any prescribed ball radius `r > 0` when `f₂ y_b < d₂` and `1 - 2 * x_b - y_b * f₁'(x_b) < 0`. -/
theorem exists_ball_localExpDecay_Eb {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xb yb r : ℝ} (hr : 0 < r)
    (heq : hpField f₁ f₂ d₁ d₂ ![xb, yb, 0] = 0)
    (hf₁_diff : DifferentiableAt ℝ f₁ xb) (hf₂_diff : DifferentiableAt ℝ f₂ yb)
    (hyb : 0 < yb) (hf₁_pos : 0 < f₁ xb) (hf₁'_pos : 0 < deriv f₁ xb)
    (hf₂_lt : f₂ yb < d₂) (htr_neg : 1 - 2 * xb - yb * deriv f₁ xb < 0) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (hpField f₁ f₂ d₁ d₂ (x t)) (Ici 0) t) →
        ‖x 0 - ![xb, yb, 0]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![xb, yb, 0]‖ < r ∧
          ‖x t - ![xb, yb, 0]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![xb, yb, 0]‖ := by
  have hf₁_eq : f₁ xb = d₁ := eq_of_hpField_Eb heq hyb
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0]).mulVecLin)
      ![xb, yb, 0] := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [Matrix.cons_val_zero] using hf₁_diff
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hf₂_diff
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr heq hf'
    ((isHurwitzStable_Eb_iff hf₁_eq hyb hf₁_pos hf₁'_pos).mpr ⟨hf₂_lt, htr_neg⟩)

/-- Instability of the planar boundary equilibrium `E_b = (x_b, y_b, 0)` when either
`d₂ < f₂ y_b` or `0 < 1 - 2 * x_b - y_b * f₁'(x_b)`. -/
theorem not_isLyapunovStable_Eb {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xb yb : ℝ}
    (heq : hpField f₁ f₂ d₁ d₂ ![xb, yb, 0] = 0)
    (hf₁ : ContDiffAt ℝ 1 f₁ xb) (hf₂ : ContDiffAt ℝ 1 f₂ yb) (hyb : 0 < yb)
    (hunstab : d₂ < f₂ yb ∨ 0 < 1 - 2 * xb - yb * deriv f₁ xb) :
    ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) ![xb, yb, 0] := by
  have hf₁_eq : f₁ xb = d₁ := eq_of_hpField_Eb heq hyb
  have hc1 : ContDiffAt ℝ 1 (hpField f₁ f₂ d₁ d₂) ![xb, yb, 0] := by
    refine contDiffAt_hpField ?_ ?_
    · simpa only [Matrix.cons_val_zero] using hf₁
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hf₂
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ ![xb, yb, 0]).mulVecLin)
      ![xb, yb, 0] := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [Matrix.cons_val_zero] using hf₁.differentiableAt one_ne_zero
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hf₂.differentiableAt one_ne_zero
  refine ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos heq hc1 hf' ?_
  rcases hunstab with hd₂_lt | htr_pos
  · refine ⟨((f₂ yb - d₂ : ℝ) : ℂ), ?_, by simpa using sub_pos.mpr hd₂_lt⟩
    rw [charpoly_hpJacobian_Eb hf₁_eq, map_mul, mul_eq_zero]
    left
    rw [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_self]
  · set tr : ℝ := 1 - 2 * xb - yb * deriv f₁ xb
    set det : ℝ := yb * f₁ xb * deriv f₁ xb
    by_cases hdisc : 0 ≤ tr ^ 2 - 4 * det
    · set s : ℝ := Real.sqrt (tr ^ 2 - 4 * det)
      set r : ℝ := (tr + s) / 2
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hr_pos : 0 < r := by dsimp [r]; linarith
      have hr_root : r ^ 2 - tr * r + det = 0 := by
        have hs_sq : s ^ 2 = tr ^ 2 - 4 * det := Real.sq_sqrt hdisc
        dsimp [r]
        linear_combination (1 / 4 : ℝ) * hs_sq
      have hr_C : ((r ^ 2 - tr * r + det : ℝ) : ℂ) = 0 := by exact_mod_cast hr_root
      push_cast [tr, det] at hr_C
      refine ⟨(r : ℂ), ?_, by simpa only [Complex.ofReal_re] using hr_pos⟩
      rw [charpoly_hpJacobian_Eb hf₁_eq, map_mul, mul_eq_zero]
      right
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      push_cast
      exact hr_C
    · push Not at hdisc
      set s : ℝ := Real.sqrt (4 * det - tr ^ 2)
      let μ : ℂ := ⟨tr / 2, s / 2⟩
      have hμ_re : 0 < μ.re := by dsimp [μ]; linarith
      have hμ_root : μ ^ 2 - (tr : ℂ) * μ + (det : ℂ) = 0 := by
        have hs_sq : s ^ 2 = 4 * det - tr ^ 2 := Real.sq_sqrt (by linarith)
        apply Complex.ext
        · simp only [μ, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re]
          linear_combination -(1 / 4 : ℝ) * hs_sq
        · simp only [μ, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
          ring
      push_cast [tr, det] at hμ_root
      refine ⟨μ, ?_, hμ_re⟩
      rw [charpoly_hpJacobian_Eb hf₁_eq, map_mul, mul_eq_zero]
      right
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      push_cast
      exact hμ_root

/-! ### 5. Interior Equilibrium `E_* = (x_*, y_*, z_*)` and Instability of `E_⋆` -/

/-- Quadratic coefficient `P₂` of the interior Jacobian characteristic polynomial
(`Arxiv_submission.tex:198`). -/
noncomputable def interiorP₂ (f₁ f₂ : ℝ → ℝ) (d₁ x y z : ℝ) : ℝ :=
  -(1 - 2 * x - y * deriv f₁ x + f₁ x - d₁ - z * deriv f₂ y)

/-- Definitional unfolding of `interiorP₂`. -/
lemma interiorP₂_def (f₁ f₂ : ℝ → ℝ) (d₁ x y z : ℝ) :
    interiorP₂ f₁ f₂ d₁ x y z = -(1 - 2 * x - y * deriv f₁ x + f₁ x - d₁ - z * deriv f₂ y) := by
  rfl

@[simp]
lemma interiorP₂_apply (f₁ f₂ : ℝ → ℝ) (d₁ x y z : ℝ) :
    interiorP₂ f₁ f₂ d₁ x y z = -(1 - 2 * x - y * deriv f₁ x + f₁ x - d₁ - z * deriv f₂ y) := by
  rfl

/-- Linear coefficient `P₁` of the interior Jacobian characteristic polynomial
(`Arxiv_submission.tex:199`). -/
noncomputable def interiorP₁ (f₁ f₂ : ℝ → ℝ) (d₁ d₂ x y z : ℝ) : ℝ :=
  (1 - 2 * x - y * deriv f₁ x) * (f₁ x - d₁ - z * deriv f₂ y) +
    y * f₁ x * deriv f₁ x + d₂ * z * deriv f₂ y

/-- Definitional unfolding of `interiorP₁`. -/
lemma interiorP₁_def (f₁ f₂ : ℝ → ℝ) (d₁ d₂ x y z : ℝ) :
    interiorP₁ f₁ f₂ d₁ d₂ x y z =
      (1 - 2 * x - y * deriv f₁ x) * (f₁ x - d₁ - z * deriv f₂ y) +
        y * f₁ x * deriv f₁ x + d₂ * z * deriv f₂ y := by
  rfl

@[simp]
lemma interiorP₁_apply (f₁ f₂ : ℝ → ℝ) (d₁ d₂ x y z : ℝ) :
    interiorP₁ f₁ f₂ d₁ d₂ x y z =
      (1 - 2 * x - y * deriv f₁ x) * (f₁ x - d₁ - z * deriv f₂ y) +
        y * f₁ x * deriv f₁ x + d₂ * z * deriv f₂ y := by
  rfl

/-- Constant coefficient `P₀` of the interior Jacobian characteristic polynomial
(`Arxiv_submission.tex:199`). -/
noncomputable def interiorP₀ (f₁ f₂ : ℝ → ℝ) (d₂ x y z : ℝ) : ℝ :=
  -d₂ * z * deriv f₂ y * (1 - 2 * x - y * deriv f₁ x)

/-- Definitional unfolding of `interiorP₀`. -/
lemma interiorP₀_def (f₁ f₂ : ℝ → ℝ) (d₂ x y z : ℝ) :
    interiorP₀ f₁ f₂ d₂ x y z = -d₂ * z * deriv f₂ y * (1 - 2 * x - y * deriv f₁ x) := by
  rfl

@[simp]
lemma interiorP₀_apply (f₁ f₂ : ℝ → ℝ) (d₂ x y z : ℝ) :
    interiorP₀ f₁ f₂ d₂ x y z = -d₂ * z * deriv f₂ y * (1 - 2 * x - y * deriv f₁ x) := by
  rfl

/-- The Jacobian matrix of `hpField` at an interior equilibrium `E_* = (x, y, z)` satisfying
`f₂ y = d₂` (`Arxiv_submission.tex:190-196`). -/
theorem hpJacobian_interior {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z : ℝ} (hf₂ : f₂ y = d₂) :
    hpJacobian f₁ f₂ d₁ d₂ ![x, y, z] =
      Matrix.of
        ![![1 - 2 * x - y * deriv f₁ x, -f₁ x, 0],
          ![y * deriv f₁ x, f₁ x - d₁ - z * deriv f₂ y, -d₂],
          ![0, z * deriv f₂ y, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hpJacobian_apply, hf₂, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val,
      sub_self]

/-- Determinant of the interior Jacobian satisfies `det J = -P₀` when `f₂ y = d₂`. -/
theorem det_hpJacobian_interior {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z : ℝ} (hf₂ : f₂ y = d₂) :
    (hpJacobian f₁ f₂ d₁ d₂ ![x, y, z]).det = -interiorP₀ f₁ f₂ d₂ x y z := by
  rw [hpJacobian_interior hf₂, Matrix.det_fin_three, interiorP₀_apply]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero,
    add_zero]
  ring

/-- Characteristic polynomial of the interior Jacobian when `f₂ y = d₂`:
`J.charpoly = X ^ 3 + C P₂ * X ^ 2 + C P₁ * X + C P₀` (`Arxiv_submission.tex:197-199`). -/
theorem charpoly_hpJacobian_interior {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z : ℝ} (hf₂ : f₂ y = d₂) :
    (hpJacobian f₁ f₂ d₁ d₂ ![x, y, z]).charpoly =
      X ^ 3 + C (interiorP₂ f₁ f₂ d₁ x y z) * X ^ 2 +
        C (interiorP₁ f₁ f₂ d₁ d₂ x y z) * X + C (interiorP₀ f₁ f₂ d₂ x y z) := by
  rw [hpJacobian_interior hf₂, charpoly_tridiag, interiorP₂_apply, interiorP₁_apply,
    interiorP₀_apply]
  simp only [map_add, map_sub, map_mul, map_neg, map_zero]
  ring

/-- Cubic Routh-Hurwitz stability criterion at an interior equilibrium (`f₂ y = d₂`):
`J` is Hurwitz stable iff `0 < P₂`, `0 < P₀`, and `P₀ < P₁ * P₂`. -/
theorem isHurwitzStable_interior_iff {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z : ℝ} (hf₂ : f₂ y = d₂) :
    (hpJacobian f₁ f₂ d₁ d₂ ![x, y, z]).IsHurwitzStable ↔
      0 < interiorP₂ f₁ f₂ d₁ x y z ∧
        0 < interiorP₀ f₁ f₂ d₂ x y z ∧
        interiorP₀ f₁ f₂ d₂ x y z <
          interiorP₁ f₁ f₂ d₁ d₂ x y z * interiorP₂ f₁ f₂ d₁ x y z := by
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly (charpoly_hpJacobian_interior hf₂)]
  constructor
  · rintro ⟨h2, _, h0, hp⟩
    exact ⟨h2, h0, by linarith⟩
  · rintro ⟨h2, h0, hp⟩
    exact ⟨h2, by nlinarith, h0, by linarith⟩

private lemma eq_of_hpField_interior {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z : ℝ}
    (heq : hpField f₁ f₂ d₁ d₂ ![x, y, z] = 0) (hz : z ≠ 0) : f₂ y = d₂ := by
  have h2 : f₂ y * z - d₂ * z = 0 := by
    simpa [hpField_apply_two] using congrFun heq 2
  have hfac : (f₂ y - d₂) * z = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hz)

/-- Local exponential stability of an interior equilibrium `E_* = (x, y, z)` within any
prescribed ball radius `r > 0` under the Routh-Hurwitz inequalities `0 < P₂`, `0 < P₀`, and
`P₀ < P₁ * P₂`. -/
theorem exists_ball_localExpDecay_interior {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z r : ℝ} (hr : 0 < r)
    (heq : hpField f₁ f₂ d₁ d₂ ![x, y, z] = 0)
    (hf₁_diff : DifferentiableAt ℝ f₁ x) (hf₂_diff : DifferentiableAt ℝ f₂ y)
    (hP₂ : 0 < interiorP₂ f₁ f₂ d₁ x y z)
    (hP₀ : 0 < interiorP₀ f₁ f₂ d₂ x y z)
    (hRH : interiorP₀ f₁ f₂ d₂ x y z <
      interiorP₁ f₁ f₂ d₁ d₂ x y z * interiorP₂ f₁ f₂ d₁ x y z) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ φ : ℝ → Fin 3 → ℝ, ContinuousOn φ (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (hpField f₁ f₂ d₁ d₂ (φ t)) (Ici 0) t) →
        ‖φ 0 - ![x, y, z]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖φ t - ![x, y, z]‖ < r ∧
          ‖φ t - ![x, y, z]‖ ≤ K * Real.exp (-α * t) * ‖φ 0 - ![x, y, z]‖ := by
  have hz_ne : z ≠ 0 := by
    intro hz0
    subst hz0
    simp only [interiorP₀_apply, mul_zero, zero_mul, lt_self_iff_false] at hP₀
  have hf₂_eq : f₂ y = d₂ := eq_of_hpField_interior heq hz_ne
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ ![x, y, z]).mulVecLin)
      ![x, y, z] := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [Matrix.cons_val_zero] using hf₁_diff
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hf₂_diff
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr heq hf'
    ((isHurwitzStable_interior_iff hf₂_eq).mpr ⟨hP₂, hP₀, hRH⟩)

/-- Along the lower interior branch `E_⋆` where `1 - 2 * x - y * f₁'(x) > 0`, the constant
coefficient `P₀` is strictly negative whenever `d₂ > 0`, `z > 0`, and `f₂'(y) > 0`. -/
theorem interiorP₀_neg_of_pos {f₁ f₂ : ℝ → ℝ} {d₂ x y z : ℝ}
    (hd₂ : 0 < d₂) (hz : 0 < z) (hf₂'_pos : 0 < deriv f₂ y)
    (hstar : 0 < 1 - 2 * x - y * deriv f₁ x) :
    interiorP₀ f₁ f₂ d₂ x y z < 0 := by
  rw [interiorP₀_apply]
  have hpos : 0 < d₂ * z * deriv f₂ y * (1 - 2 * x - y * deriv f₁ x) :=
    mul_pos (mul_pos (mul_pos hd₂ hz) hf₂'_pos) hstar
  linarith

/-- Whenever `1 - 2 * x - y * f₁'(x) > 0`, `d₂ > 0`, `z > 0`, and `f₂'(y) > 0` at an interior
equilibrium `E_⋆ = (x, y, z)`, we have `P₀ < 0` (`det J > 0`), so the characteristic cubic has a
real positive root and `E_⋆` is Lyapunov unstable. -/
theorem not_isLyapunovStable_interior_star {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x y z : ℝ}
    (heq : hpField f₁ f₂ d₁ d₂ ![x, y, z] = 0)
    (hf₁ : ContDiffAt ℝ 1 f₁ x) (hf₂ : ContDiffAt ℝ 1 f₂ y)
    (hd₂ : 0 < d₂) (hz : 0 < z) (hf₂'_pos : 0 < deriv f₂ y)
    (hstar : 0 < 1 - 2 * x - y * deriv f₁ x) :
    ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) ![x, y, z] := by
  have hf₂_eq : f₂ y = d₂ := eq_of_hpField_interior heq hz.ne'
  have hc1 : ContDiffAt ℝ 1 (hpField f₁ f₂ d₁ d₂) ![x, y, z] := by
    refine contDiffAt_hpField ?_ ?_
    · simpa only [Matrix.cons_val_zero] using hf₁
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hf₂
  have hf' : HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ ![x, y, z]).mulVecLin)
      ![x, y, z] := by
    refine hasFDerivAt_hpField_of_differentiableAt ?_ ?_
    · simpa only [Matrix.cons_val_zero] using hf₁.differentiableAt one_ne_zero
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hf₂.differentiableAt one_ne_zero
  set P₂ : ℝ := interiorP₂ f₁ f₂ d₁ x y z
  set P₁ : ℝ := interiorP₁ f₁ f₂ d₁ d₂ x y z
  set P₀ : ℝ := interiorP₀ f₁ f₂ d₂ x y z
  have hP₀ : P₀ < 0 := interiorP₀_neg_of_pos hd₂ hz hf₂'_pos hstar
  let g : ℝ → ℝ := fun r ↦ r ^ 3 + P₂ * r ^ 2 + P₁ * r + P₀
  let B : ℝ := |P₂| + |P₁| + |P₀| + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg P₂, abs_nonneg P₁, abs_nonneg P₀]
  have hg0 : g 0 < 0 := by simpa [g] using hP₀
  have hgB : 0 < g B := by
    have h1 : B ≤ B ^ 2 := by nlinarith
    have h2 : 1 ≤ B ^ 2 := by nlinarith
    have hP2_bd : -(|P₂| * B ^ 2) ≤ P₂ * B ^ 2 := by
      nlinarith [neg_abs_le P₂, sq_nonneg B]
    have hP1_bd : -(|P₁| * B ^ 2) ≤ P₁ * B := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le P₁) (by linarith : (0 : ℝ) ≤ B)
      nlinarith [abs_nonneg P₁]
    have hP0_bd : -(|P₀| * B ^ 2) ≤ P₀ := by
      have := neg_abs_le P₀
      nlinarith [abs_nonneg P₀]
    dsimp [g]
    nlinarith [show B ^ 3 = B * B ^ 2 by ring,
      show B * B ^ 2 - (|P₂| + |P₁| + |P₀|) * B ^ 2 = B ^ 2 by dsimp [B]; ring]
  have hcont : Continuous g := by fun_prop
  obtain ⟨lam, hlam_mem, hlam_root⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ B) hcont.continuousOn ⟨hg0.le, hgB.le⟩
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 fun h ↦ by rw [← h] at hlam_root; linarith
  refine ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue heq hc1 hf' ?_
  refine ⟨lam, hlam_pos, ?_⟩
  rw [charpoly_hpJacobian_interior hf₂_eq]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  exact_mod_cast hlam_root

end Papers.arxiv_2307_09128
