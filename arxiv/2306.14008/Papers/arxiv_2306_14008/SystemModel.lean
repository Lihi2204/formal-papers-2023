module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hybrid Active-Passive RIS Architecture, Channel Model, and Static-UAV Network

Formalization of Sections II-A and II-B of Nhan Thanh Nguyen,
Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and Markku
Juntti, *"Fairness Enhancement of UAV Systems with Hybrid Active-Passive RIS"*,
`arXiv:2306.14008v1`:

1. **Hybrid RIS Matrix Decomposition**: indicator matrix `activeIndicatorMatrix`, full RIS
   coefficient matrix `risMatrix`, active amplification matrix `activeRisMatrix`, passive
   reflection matrix `passiveRisMatrix`, Hadamard product identities, additive decomposition,
   orthogonality, passive specialization, and polar phase decomposition `exists_polar_phase`.
2. **Air-Ground Channel Model**: large-scale path-loss and small-scale fading channels
   `directChannel`, `uavRisChannel`, `risUeChannel`, and cascaded effective channel
   `effectiveChannel` with inner-product, entrywise sum, and RIS-linear expansions.
3. **Static-UAV Network Signal and Power Model**: network parameters `StaticNetwork`, decision
   variables `StaticDecision`, active RIS Frobenius identities (`activeRis_noise_frobenius_sq`,
   `activeRis_power_frobenius_sq`), effective RIS-amplified noise variance `staticNoiseVar`,
   achievable SINR `staticSinr`, achievable rate `staticRate`, and active RIS transmit power
   `staticRisPower` with Frobenius-norm characterizations (`staticNoiseVar_eq_frobenius`,
   `staticRisPower_eq_frobenius`).

## Main declarations

- `Papers.arxiv_2306_14008.activeIndicatorMatrix`, `Papers.arxiv_2306_14008.risMatrix`,
  `Papers.arxiv_2306_14008.activeRisMatrix`, `Papers.arxiv_2306_14008.passiveRisMatrix`,
  `Papers.arxiv_2306_14008.activeRisMatrix_eq_hadamard`,
  `Papers.arxiv_2306_14008.passiveRisMatrix_eq_hadamard`,
  `Papers.arxiv_2306_14008.risMatrix_eq_passive_add_active`,
  `Papers.arxiv_2306_14008.activeRisMatrix_mul_passiveRisMatrix`,
  `Papers.arxiv_2306_14008.passiveRisMatrix_mul_activeRisMatrix`,
  `Papers.arxiv_2306_14008.exists_polar_phase`.
- `Papers.arxiv_2306_14008.directChannel`, `Papers.arxiv_2306_14008.uavRisChannel`,
  `Papers.arxiv_2306_14008.risUeChannel`, `Papers.arxiv_2306_14008.effectiveChannel`,
  `Papers.arxiv_2306_14008.inner_effectiveChannel`,
  `Papers.arxiv_2306_14008.inner_effectiveChannel_eq_sum`,
  `Papers.arxiv_2306_14008.inner_effectiveChannel_eq_linear_ris`.
- `Papers.arxiv_2306_14008.StaticNetwork`, `Papers.arxiv_2306_14008.StaticDecision`,
  `Papers.arxiv_2306_14008.activeRis_noise_frobenius_sq`,
  `Papers.arxiv_2306_14008.activeRis_power_frobenius_sq`,
  `Papers.arxiv_2306_14008.staticNoiseVar`,
  `Papers.arxiv_2306_14008.staticNoiseVar_eq_frobenius`,
  `Papers.arxiv_2306_14008.staticSinr`, `Papers.arxiv_2306_14008.staticRate`,
  `Papers.arxiv_2306_14008.staticRisPower`,
  `Papers.arxiv_2306_14008.staticRisPower_eq_frobenius`.

## Source correspondence

Corresponds to Section II of `main.tex`
(`arXiv:2306.14008v1`):
- Hybrid RIS matrix decomposition: Section II-A-1.
- Channel model: `\label{eq_h2}`,
  `\label{eq_h_eff}`.
- Static-UAV signal, rate, and active RIS power: `\label{eq_signal_model_loc}`, `\label{eq_pris}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2306_14008

/-! ### 1. Hybrid RIS Matrix Decomposition -/

section HybridRis

/-- Diagonal indicator matrix selecting the active RIS elements `A : Finset (Fin N)`. -/
def activeIndicatorMatrix {N : ℕ} (A : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ if n ∈ A then (1 : ℂ) else 0

/-- Definitional equality for `activeIndicatorMatrix`. -/
theorem activeIndicatorMatrix_def {N : ℕ} (A : Finset (Fin N)) :
    activeIndicatorMatrix A = Matrix.diagonal fun n ↦ if n ∈ A then (1 : ℂ) else 0 := rfl

/-- Entrywise evaluation of `activeIndicatorMatrix`. -/
@[simp, grind =]
theorem activeIndicatorMatrix_apply {N : ℕ} (A : Finset (Fin N)) (i j : Fin N) :
    activeIndicatorMatrix A i j = if i = j then (if i ∈ A then 1 else 0) else 0 := by
  rw [activeIndicatorMatrix_def, Matrix.diagonal_apply]

/-- Diagonal matrix of all hybrid RIS reflecting/amplifying coefficients `α : Fin N → ℂ`. -/
def risMatrix {N : ℕ} (α : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal α

/-- Definitional equality for `risMatrix`. -/
theorem risMatrix_def {N : ℕ} (α : Fin N → ℂ) : risMatrix α = Matrix.diagonal α := rfl

/-- Entrywise evaluation of `risMatrix`. -/
@[simp, grind =]
theorem risMatrix_apply {N : ℕ} (α : Fin N → ℂ) (i j : Fin N) :
    risMatrix α i j = if i = j then α i else 0 := by
  rw [risMatrix_def, Matrix.diagonal_apply]

/-- Diagonal matrix of active RIS amplifying coefficients supported on `A`. -/
def activeRisMatrix {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ if n ∈ A then α n else 0

/-- Definitional equality for `activeRisMatrix`. -/
theorem activeRisMatrix_def {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    activeRisMatrix A α = Matrix.diagonal fun n ↦ if n ∈ A then α n else 0 := rfl

/-- Entrywise evaluation of `activeRisMatrix`. -/
@[simp, grind =]
theorem activeRisMatrix_apply {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) (i j : Fin N) :
    activeRisMatrix A α i j = if i = j then (if i ∈ A then α i else 0) else 0 := by
  rw [activeRisMatrix_def, Matrix.diagonal_apply]

/-- Diagonal matrix of passive RIS reflecting coefficients supported outside `A`. -/
def passiveRisMatrix {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ if n ∈ A then 0 else α n

/-- Definitional equality for `passiveRisMatrix`. -/
theorem passiveRisMatrix_def {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    passiveRisMatrix A α = Matrix.diagonal fun n ↦ if n ∈ A then 0 else α n := rfl

/-- Entrywise evaluation of `passiveRisMatrix`. -/
@[simp, grind =]
theorem passiveRisMatrix_apply {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) (i j : Fin N) :
    passiveRisMatrix A α i j = if i = j then (if i ∈ A then 0 else α i) else 0 := by
  rw [passiveRisMatrix_def, Matrix.diagonal_apply]

/-- Active RIS matrix as the Hadamard product of the active indicator and full RIS matrices. -/
theorem activeRisMatrix_eq_hadamard {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    activeRisMatrix A α = Matrix.hadamard (activeIndicatorMatrix A) (risMatrix α) := by
  ext i j
  simp only [activeRisMatrix_apply, Matrix.hadamard_apply, activeIndicatorMatrix_apply,
    risMatrix_apply]
  split_ifs <;> simp

/-- Passive RIS matrix as the Hadamard product of the complement indicator and full RIS matrices. -/
theorem passiveRisMatrix_eq_hadamard {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    passiveRisMatrix A α = Matrix.hadamard (1 - activeIndicatorMatrix A) (risMatrix α) := by
  ext i j
  simp only [passiveRisMatrix_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.one_apply,
    activeIndicatorMatrix_apply, risMatrix_apply]
  split_ifs <;> simp

/-- Additive decomposition of the hybrid RIS matrix into passive and active parts. -/
theorem risMatrix_eq_passive_add_active {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    risMatrix α = passiveRisMatrix A α + activeRisMatrix A α := by
  ext i j
  simp only [risMatrix_apply, Matrix.add_apply, passiveRisMatrix_apply, activeRisMatrix_apply]
  split_ifs <;> simp

/-- Orthogonality of active and passive RIS matrices:
`activeRisMatrix A α * passiveRisMatrix A α = 0`. -/
theorem activeRisMatrix_mul_passiveRisMatrix {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    activeRisMatrix A α * passiveRisMatrix A α = 0 := by
  ext i j
  simp only [Matrix.mul_apply, activeRisMatrix_apply, passiveRisMatrix_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; by_cases hiA : i ∈ A <;> simp [hiA]
  · simp [hik]

/-- Orthogonality of passive and active RIS matrices:
`passiveRisMatrix A α * activeRisMatrix A α = 0`. -/
theorem passiveRisMatrix_mul_activeRisMatrix {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ) :
    passiveRisMatrix A α * activeRisMatrix A α = 0 := by
  ext i j
  simp only [Matrix.mul_apply, passiveRisMatrix_apply, activeRisMatrix_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; by_cases hiA : i ∈ A <;> simp [hiA]
  · simp [hik]

/-- When `A = ∅`, the active indicator matrix vanishes. -/
@[simp]
theorem activeIndicatorMatrix_empty {N : ℕ} :
    activeIndicatorMatrix (∅ : Finset (Fin N)) = 0 := by
  ext i j; simp

/-- When `A = ∅` (fully passive RIS), the active RIS matrix vanishes. -/
@[simp]
theorem activeRisMatrix_empty {N : ℕ} (α : Fin N → ℂ) :
    activeRisMatrix (∅ : Finset (Fin N)) α = 0 := by
  ext i j; simp

/-- When `A = ∅` (fully passive RIS), the passive RIS matrix equals the full RIS matrix. -/
@[simp]
theorem passiveRisMatrix_empty {N : ℕ} (α : Fin N → ℂ) :
    passiveRisMatrix (∅ : Finset (Fin N)) α = risMatrix α := by
  ext i j; simp

/-- Every complex RIS coefficient `z` admits a polar representation `‖z‖ * exp (θ * I)` with
phase `θ ∈ [0, 2π)`. -/
theorem exists_polar_phase (z : ℂ) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), z = (‖z‖ : ℂ) * Complex.exp (θ * Complex.I) := by
  by_cases hnonneg : 0 ≤ Complex.arg z
  · refine ⟨Complex.arg z, ⟨hnonneg, ?_⟩, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  · push Not at hnonneg
    refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

end HybridRis

/-! ### 2. Air-Ground Channel Model -/

section ChannelModel

/-- Direct channel vector `h_{0,k} = ζ₀^{1/2} * ‖v - u‖^{-ε₀/2} • g₀` between the UAV at `v`
and a UE at `u`. -/
noncomputable def directChannel {Nt : ℕ} (ζ₀ ε₀ : ℝ) (v u : EuclideanSpace ℝ (Fin 3))
    (g₀ : EuclideanSpace ℂ (Fin Nt)) : EuclideanSpace ℂ (Fin Nt) :=
  ((ζ₀ ^ (1 / 2 : ℝ) * ‖v - u‖ ^ (-ε₀ / 2 : ℝ) : ℝ) : ℂ) • g₀

/-- Definitional equality for `directChannel`. -/
theorem directChannel_def {Nt : ℕ} (ζ₀ ε₀ : ℝ) (v u : EuclideanSpace ℝ (Fin 3))
    (g₀ : EuclideanSpace ℂ (Fin Nt)) :
    directChannel ζ₀ ε₀ v u g₀ =
      ((ζ₀ ^ (1 / 2 : ℝ) * ‖v - u‖ ^ (-ε₀ / 2 : ℝ) : ℝ) : ℂ) • g₀ := rfl

/-- Coordinate evaluation of `directChannel`. -/
@[simp, grind =]
theorem directChannel_apply {Nt : ℕ} (ζ₀ ε₀ : ℝ) (v u : EuclideanSpace ℝ (Fin 3))
    (g₀ : EuclideanSpace ℂ (Fin Nt)) (j : Fin Nt) :
    directChannel ζ₀ ε₀ v u g₀ j =
      ((ζ₀ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) * (((‖v - u‖ ^ (-(ε₀ * 2⁻¹)) : ℝ) : ℂ) * g₀ j) := by
  rw [directChannel_def]; simp [div_eq_mul_inv, mul_assoc]

/-- Channel matrix `H₁ = ζ₀^{1/2} * ‖v - r‖^{-ε₁/2} • G₁` between the UAV at `v` and the RIS
at `r`. -/
noncomputable def uavRisChannel {N Nt : ℕ} (ζ₀ ε₁ : ℝ) (v r : EuclideanSpace ℝ (Fin 3))
    (G₁ : Matrix (Fin N) (Fin Nt) ℂ) : Matrix (Fin N) (Fin Nt) ℂ :=
  ((ζ₀ ^ (1 / 2 : ℝ) * ‖v - r‖ ^ (-ε₁ / 2 : ℝ) : ℝ) : ℂ) • G₁

/-- Definitional equality for `uavRisChannel`. -/
theorem uavRisChannel_def {N Nt : ℕ} (ζ₀ ε₁ : ℝ) (v r : EuclideanSpace ℝ (Fin 3))
    (G₁ : Matrix (Fin N) (Fin Nt) ℂ) :
    uavRisChannel ζ₀ ε₁ v r G₁ =
      ((ζ₀ ^ (1 / 2 : ℝ) * ‖v - r‖ ^ (-ε₁ / 2 : ℝ) : ℝ) : ℂ) • G₁ := rfl

/-- Entrywise evaluation of `uavRisChannel`. -/
@[simp, grind =]
theorem uavRisChannel_apply {N Nt : ℕ} (ζ₀ ε₁ : ℝ) (v r : EuclideanSpace ℝ (Fin 3))
    (G₁ : Matrix (Fin N) (Fin Nt) ℂ) (n : Fin N) (j : Fin Nt) :
    uavRisChannel ζ₀ ε₁ v r G₁ n j =
      ((ζ₀ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) * (((‖v - r‖ ^ (-(ε₁ * 2⁻¹)) : ℝ) : ℂ) * G₁ n j) := by
  rw [uavRisChannel_def]; simp [div_eq_mul_inv, mul_assoc]

/-- Channel vector `h_{2,k} = ζ₀^{1/2} * ‖r - u‖^{-ε₂/2} • g₂` between the RIS at `r` and a UE
at `u`. -/
noncomputable def risUeChannel {N : ℕ} (ζ₀ ε₂ : ℝ) (r u : EuclideanSpace ℝ (Fin 3))
    (g₂ : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  ((ζ₀ ^ (1 / 2 : ℝ) * ‖r - u‖ ^ (-ε₂ / 2 : ℝ) : ℝ) : ℂ) • g₂

/-- Definitional equality for `risUeChannel`. -/
theorem risUeChannel_def {N : ℕ} (ζ₀ ε₂ : ℝ) (r u : EuclideanSpace ℝ (Fin 3))
    (g₂ : EuclideanSpace ℂ (Fin N)) :
    risUeChannel ζ₀ ε₂ r u g₂ =
      ((ζ₀ ^ (1 / 2 : ℝ) * ‖r - u‖ ^ (-ε₂ / 2 : ℝ) : ℝ) : ℂ) • g₂ := rfl

/-- Coordinate evaluation of `risUeChannel`. -/
@[simp, grind =]
theorem risUeChannel_apply {N : ℕ} (ζ₀ ε₂ : ℝ) (r u : EuclideanSpace ℝ (Fin 3))
    (g₂ : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    risUeChannel ζ₀ ε₂ r u g₂ n =
      ((ζ₀ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) * (((‖r - u‖ ^ (-(ε₂ * 2⁻¹)) : ℝ) : ℂ) * g₂ n) := by
  rw [risUeChannel_def]; simp [div_eq_mul_inv, mul_assoc]

/-- Effective cascaded channel `h_k` between the UAV and a UE such that
`⟪h_k, w⟫_ℂ = ⟪h₀, w⟫_ℂ + ⟪h₂, (risMatrix α * H₁) w⟫_ℂ`. -/
noncomputable def effectiveChannel {N Nt : ℕ} (h₀ : EuclideanSpace ℂ (Fin Nt))
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (h₂ : EuclideanSpace ℂ (Fin N))
    (α : Fin N → ℂ) : EuclideanSpace ℂ (Fin Nt) :=
  h₀ + Matrix.toEuclideanLin (risMatrix α * H₁)ᴴ h₂

/-- Definitional equality for `effectiveChannel`. -/
theorem effectiveChannel_def {N Nt : ℕ} (h₀ : EuclideanSpace ℂ (Fin Nt))
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (h₂ : EuclideanSpace ℂ (Fin N))
    (α : Fin N → ℂ) :
    effectiveChannel h₀ H₁ h₂ α = h₀ + Matrix.toEuclideanLin (risMatrix α * H₁)ᴴ h₂ := rfl

/-- Coordinate evaluation of `effectiveChannel`. -/
@[simp, grind =]
theorem effectiveChannel_apply {N Nt : ℕ} (h₀ : EuclideanSpace ℂ (Fin Nt))
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (h₂ : EuclideanSpace ℂ (Fin N))
    (α : Fin N → ℂ) (j : Fin Nt) :
    effectiveChannel h₀ H₁ h₂ α j =
      h₀ j + ∑ n, (starRingEnd ℂ) (α n) * (starRingEnd ℂ) (H₁ n j) * h₂ n := by
  rw [effectiveChannel_def]
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Matrix.mul_apply, risMatrix_apply, RCLike.star_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm.symm])
    (fun h ↦ absurd (Finset.mem_univ n) h)]
  simp [mul_assoc]

/-- Inner product identity `h_kᴴ w = h_{0,k}ᴴ w + h_{2,k}ᴴ Υ H₁ w` for the effective channel. -/
theorem inner_effectiveChannel {N Nt : ℕ} (h₀ : EuclideanSpace ℂ (Fin Nt))
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (h₂ : EuclideanSpace ℂ (Fin N))
    (α : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin Nt)) :
    ⟪effectiveChannel h₀ H₁ h₂ α, w⟫_ℂ =
      ⟪h₀, w⟫_ℂ + ⟪h₂, Matrix.toEuclideanLin (risMatrix α * H₁) w⟫_ℂ := by
  rw [effectiveChannel_def, inner_add_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- Entrywise sum expansion of `⟪effectiveChannel h₀ H₁ h₂ α, w⟫_ℂ`. -/
theorem inner_effectiveChannel_eq_sum {N Nt : ℕ} (h₀ : EuclideanSpace ℂ (Fin Nt))
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (h₂ : EuclideanSpace ℂ (Fin N))
    (α : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin Nt)) :
    ⟪effectiveChannel h₀ H₁ h₂ α, w⟫_ℂ =
      ∑ j, (starRingEnd ℂ) (h₀ j) * w j +
        ∑ n, ∑ j, (starRingEnd ℂ) (h₂ n) * α n * H₁ n j * w j := by
  rw [inner_effectiveChannel]
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, risMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm.symm])
    (fun h ↦ absurd (Finset.mem_univ n) h)]
  simp [mul_assoc]

/-- Linear expansion of `⟪effectiveChannel h₀ H₁ h₂ α, w⟫_ℂ` in the RIS coefficients `α`. -/
theorem inner_effectiveChannel_eq_linear_ris {N Nt : ℕ} (h₀ : EuclideanSpace ℂ (Fin Nt))
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (h₂ : EuclideanSpace ℂ (Fin N))
    (α : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin Nt)) :
    ⟪effectiveChannel h₀ H₁ h₂ α, w⟫_ℂ =
      ⟪h₀, w⟫_ℂ + ∑ n : Fin N, α n * ((starRingEnd ℂ) (h₂ n) * ∑ j : Fin Nt, H₁ n j * w j) := by
  rw [inner_effectiveChannel_eq_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc ∑ j : Fin Nt, (starRingEnd ℂ) (h₂ n) * α n * H₁ n j * w j
      = ∑ j : Fin Nt, α n * ((starRingEnd ℂ) (h₂ n) * (H₁ n j * w j)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = α n * ((starRingEnd ℂ) (h₂ n) * ∑ j : Fin Nt, H₁ n j * w j) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

end ChannelModel

/-! ### 3. Static-UAV Network Signal and Power Model -/

section StaticNetwork

/-- Static-UAV hybrid RIS-assisted multi-user network parameters. -/
structure StaticNetwork where
  /-- Number of single-antenna ground UEs. -/
  K : ℕ
  /-- Total number of hybrid RIS elements. -/
  N : ℕ
  /-- Number of UAV transmit antennas. -/
  Nt : ℕ
  /-- Index set of active RIS elements. -/
  activeSet : Finset (Fin N)
  /-- Fixed 3D position of the RIS. -/
  risLoc : EuclideanSpace ℝ (Fin 3)
  /-- Fixed 3D positions of the `K` UEs. -/
  ueLoc : Fin K → EuclideanSpace ℝ (Fin 3)
  /-- Small-scale direct fading channels between the UAV and each UE. -/
  g0 : Fin K → EuclideanSpace ℂ (Fin Nt)
  /-- Small-scale fading channel matrix between the UAV and the RIS. -/
  G1 : Matrix (Fin N) (Fin Nt) ℂ
  /-- Small-scale fading channels between the RIS and each UE. -/
  g2 : Fin K → EuclideanSpace ℂ (Fin N)
  /-- Reference path loss at 1 m. -/
  zeta0 : ℝ
  /-- Path-loss exponent of the UAV-UE direct links. -/
  eps0 : ℝ
  /-- Path-loss exponent of the UAV-RIS link. -/
  eps1 : ℝ
  /-- Path-loss exponent of the RIS-UE links. -/
  eps2 : ℝ
  /-- Maximum UAV transmit power budget. -/
  pMaxUav : ℝ
  /-- Maximum active RIS transmit power budget. -/
  pMaxRis : ℝ
  /-- Maximum amplitude gain of active RIS elements. -/
  aMax : ℝ
  /-- AWGN variance at each UE. -/
  sigmaU2 : ℝ
  /-- Effective noise and residual self-interference variance at each active RIS element. -/
  sigmaR2 : ℝ

/-- Extensionality theorem for `StaticNetwork`. -/
@[ext]
theorem StaticNetwork.ext {s₁ s₂ : StaticNetwork}
    (hK : s₁.K = s₂.K) (hN : s₁.N = s₂.N) (hNt : s₁.Nt = s₂.Nt)
    (hActive : HEq s₁.activeSet s₂.activeSet) (hRis : s₁.risLoc = s₂.risLoc)
    (hUe : HEq s₁.ueLoc s₂.ueLoc) (hg0 : HEq s₁.g0 s₂.g0) (hG1 : HEq s₁.G1 s₂.G1)
    (hg2 : HEq s₁.g2 s₂.g2) (hZeta0 : s₁.zeta0 = s₂.zeta0) (hEps0 : s₁.eps0 = s₂.eps0)
    (hEps1 : s₁.eps1 = s₂.eps1) (hEps2 : s₁.eps2 = s₂.eps2) (hPUav : s₁.pMaxUav = s₂.pMaxUav)
    (hPRis : s₁.pMaxRis = s₂.pMaxRis) (hAMax : s₁.aMax = s₂.aMax)
    (hSigmaU2 : s₁.sigmaU2 = s₂.sigmaU2) (hSigmaR2 : s₁.sigmaR2 = s₂.sigmaR2) : s₁ = s₂ := by
  cases s₁; cases s₂; dsimp only at *; subst hK hN hNt; simp only [heq_eq_eq] at *; subst_vars; rfl

/-- Optimization variables `(v, {w_k}, {α_n})` for the static-UAV max-min problem `(P_loc)`. -/
@[ext]
structure StaticDecision (K N Nt : ℕ) where
  /-- 3D deployment position of the static UAV. -/
  uavLoc : EuclideanSpace ℝ (Fin 3)
  /-- Transmit beamforming vectors for each UE `k`. -/
  beamformer : Fin K → EuclideanSpace ℂ (Fin Nt)
  /-- Complex reflecting/amplifying coefficients for each RIS element `n`. -/
  risCoeff : Fin N → ℂ

/-- Exact Frobenius-norm identity for active RIS noise variance:
`σ_r^2 ‖h₂ᴴ Ψ‖_F^2 + σ_u^2 = σ_r^2 ∑_{n ∈ A} |α_n|^2 |h_{2,n}|^2 + σ_u^2`. -/
theorem activeRis_noise_frobenius_sq {N : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ)
    (h₂ : EuclideanSpace ℂ (Fin N)) (sigmaR2 sigmaU2 : ℝ) :
    sigmaR2 * ∑ n ∈ A, ‖α n‖ ^ 2 * ‖h₂ n‖ ^ 2 + sigmaU2 =
      sigmaR2 * ‖(Matrix.of fun n (_ : Fin 1) ↦ h₂ n)ᴴ * activeRisMatrix A α‖ ^ 2 +
        sigmaU2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, activeRisMatrix_apply, RCLike.star_def]
  have hterm : ∀ n : Fin N,
      Complex.normSq (∑ m : Fin N, (starRingEnd ℂ) (h₂ m) *
        if m = n then (if m ∈ A then α m else 0) else 0) =
      if n ∈ A then ‖α n‖ ^ 2 * ‖h₂ n‖ ^ 2 else 0 := fun n ↦ by
    rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm])
      (fun h ↦ absurd (Finset.mem_univ n) h)]
    by_cases hn : n ∈ A
    · simp [hn, Complex.normSq_eq_norm_sq, mul_comm]; ring
    · simp [hn]
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun n : Fin N ↦ n ∈ A) = A := by ext n; simp
  rw [hfilter]

/-- Exact Frobenius-norm identity for active RIS transmit power:
`∑_{n ∈ A} |α_n|^2 (σ_r^2 + ‖h_{1,n}‖^2 p_uav) = σ_r^2 ‖Ψ‖_F^2 + ‖Ψ H₁‖_F^2 p_uav`. -/
theorem activeRis_power_frobenius_sq {N Nt : ℕ} (A : Finset (Fin N)) (α : Fin N → ℂ)
    (H₁ : Matrix (Fin N) (Fin Nt) ℂ) (sigmaR2 pUav : ℝ) :
    ∑ n ∈ A, ‖α n‖ ^ 2 * (sigmaR2 + (∑ j, ‖H₁ n j‖ ^ 2) * pUav) =
      sigmaR2 * ‖activeRisMatrix A α‖ ^ 2 + ‖activeRisMatrix A α * H₁‖ ^ 2 * pUav := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hfilter : Finset.univ.filter (fun n : Fin N ↦ n ∈ A) = A := by ext n; simp
  have hPsi : ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (activeRisMatrix A α i j) =
      ∑ n ∈ A, ‖α n‖ ^ 2 := by
    have hrow : ∀ i : Fin N, ∑ j : Fin N, Complex.normSq (activeRisMatrix A α i j) =
        if i ∈ A then ‖α i‖ ^ 2 else 0 := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [activeRisMatrix_apply, ↓reduceIte]
      split_ifs <;> simp [Complex.normSq_eq_norm_sq]
    simp_rw [hrow, ← Finset.sum_filter, hfilter]
  have hPsiH : ∑ i : Fin N, ∑ j : Fin Nt, Complex.normSq ((activeRisMatrix A α * H₁) i j) =
      ∑ n ∈ A, ‖α n‖ ^ 2 * ∑ j, ‖H₁ n j‖ ^ 2 := by
    have hrow : ∀ i : Fin N, ∑ j : Fin Nt, Complex.normSq ((activeRisMatrix A α * H₁) i j) =
        if i ∈ A then ‖α i‖ ^ 2 * ∑ j, ‖H₁ i j‖ ^ 2 else 0 := fun i ↦ by
      have hentry : ∀ j : Fin Nt, (activeRisMatrix A α * H₁) i j =
          if i ∈ A then α i * H₁ i j else 0 := fun j ↦ by
        simp only [Matrix.mul_apply, activeRisMatrix_apply]
        rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
      simp_rw [hentry]
      by_cases hi : i ∈ A
      · simp [hi, Complex.normSq_eq_norm_sq, mul_pow, ← Finset.mul_sum]
      · simp [hi]
    simp_rw [hrow, ← Finset.sum_filter, hfilter]
  rw [hPsi, hPsiH, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Aggregated noise variance `σ_k^2 = σ_r^2 ‖h_{2,k}ᴴ Ψ‖^2 + σ_u^2` at UE `k` in the
static-UAV network. -/
noncomputable def staticNoiseVar (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) : ℝ :=
  net.sigmaR2 * ∑ n ∈ net.activeSet,
    ‖dec.risCoeff n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 +
    net.sigmaU2

/-- Definitional equality for `staticNoiseVar`. -/
theorem staticNoiseVar_def (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticNoiseVar net dec k =
      net.sigmaR2 * ∑ n ∈ net.activeSet,
        ‖dec.risCoeff n‖ ^ 2 *
          ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 +
        net.sigmaU2 := rfl

/-- Evaluation of `staticNoiseVar`. -/
@[simp, grind =]
theorem staticNoiseVar_apply (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticNoiseVar net dec k =
      net.sigmaR2 * ∑ n ∈ net.activeSet, ‖dec.risCoeff n‖ ^ 2 *
        (|net.zeta0 ^ (2⁻¹ : ℝ)| *
          (|‖net.risLoc - net.ueLoc k‖ ^ (-(net.eps2 * 2⁻¹))| * ‖net.g2 k n‖)) ^ 2 +
        net.sigmaU2 := by
  rw [staticNoiseVar_def]; simp

/-- Frobenius-norm formula `σ_k^2 = σ_r^2 ‖h_{2,k}ᴴ Ψ‖_F^2 + σ_u^2` for `staticNoiseVar`. -/
theorem staticNoiseVar_eq_frobenius (net : StaticNetwork)
    (dec : StaticDecision net.K net.N net.Nt) (k : Fin net.K) :
    staticNoiseVar net dec k =
      net.sigmaR2 *
        ‖(Matrix.of fun n (_ : Fin 1) ↦
          risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n)ᴴ *
          activeRisMatrix net.activeSet dec.risCoeff‖ ^ 2 +
        net.sigmaU2 :=
  activeRis_noise_frobenius_sq net.activeSet dec.risCoeff
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
    net.sigmaR2 net.sigmaU2

/-- Achievable SINR of UE `k` in the static-UAV network. -/
noncomputable def staticSinr (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) : ℝ :=
  let h := effectiveChannel
    (directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k) (net.g0 k))
    (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
    dec.risCoeff
  ‖⟪h, dec.beamformer k⟫_ℂ‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase k, ‖⟪h, dec.beamformer j⟫_ℂ‖ ^ 2) + staticNoiseVar net dec k)

/-- Definitional equality for `staticSinr`. -/
theorem staticSinr_def (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticSinr net dec k =
      let h := effectiveChannel
        (directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k) (net.g0 k))
        (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
        dec.risCoeff
      ‖⟪h, dec.beamformer k⟫_ℂ‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, ‖⟪h, dec.beamformer j⟫_ℂ‖ ^ 2) + staticNoiseVar net dec k) :=
  rfl

/-- Evaluation of `staticSinr`. -/
@[simp, grind =]
theorem staticSinr_apply (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticSinr net dec k =
      ‖⟪effectiveChannel
        (directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k) (net.g0 k))
        (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
        dec.risCoeff, dec.beamformer k⟫_ℂ‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
          ‖⟪effectiveChannel
            (directChannel net.zeta0 net.eps0 dec.uavLoc (net.ueLoc k) (net.g0 k))
            (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
            (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k))
            dec.risCoeff, dec.beamformer j⟫_ℂ‖ ^ 2) +
          (net.sigmaR2 * ∑ n ∈ net.activeSet, ‖dec.risCoeff n‖ ^ 2 *
            (|net.zeta0 ^ (2⁻¹ : ℝ)| *
              (|‖net.risLoc - net.ueLoc k‖ ^ (-(net.eps2 * 2⁻¹))| * ‖net.g2 k n‖)) ^ 2 +
            net.sigmaU2)) := by
  rw [staticSinr_def, staticNoiseVar_apply]

/-- Achievable rate `R_k^{loc} = log (1 + SINR_k^{loc})` (in nats/s/Hz) of UE `k` in the
static-UAV network. -/
noncomputable def staticRate (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) : ℝ :=
  Real.log (1 + staticSinr net dec k)

/-- Definitional equality for `staticRate`. -/
theorem staticRate_def (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticRate net dec k = Real.log (1 + staticSinr net dec k) := rfl

/-- Evaluation of `staticRate`. -/
@[simp, grind =]
theorem staticRate_apply (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt)
    (k : Fin net.K) :
    staticRate net dec k = Real.log (1 + staticSinr net dec k) := rfl

/-- Total transmit power `p^{ris} = ∑_{n ∈ A} |α_n|^2 (σ_r^2 + ‖h_{1,n}‖^2 ∑_k ‖w_k‖^2)`
of the active RIS elements in the static-UAV network. -/
noncomputable def staticRisPower (net : StaticNetwork)
    (dec : StaticDecision net.K net.N net.Nt) : ℝ :=
  ∑ n ∈ net.activeSet, ‖dec.risCoeff n‖ ^ 2 *
    (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1 n j‖ ^ 2) *
        ∑ k, ‖dec.beamformer k‖ ^ 2)

/-- Definitional equality for `staticRisPower`. -/
theorem staticRisPower_def (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) :
    staticRisPower net dec =
      ∑ n ∈ net.activeSet, ‖dec.risCoeff n‖ ^ 2 *
        (net.sigmaR2 +
          (∑ j, ‖uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1 n j‖ ^ 2) *
            ∑ k, ‖dec.beamformer k‖ ^ 2) := rfl

/-- Evaluation of `staticRisPower`. -/
@[simp, grind =]
theorem staticRisPower_apply (net : StaticNetwork) (dec : StaticDecision net.K net.N net.Nt) :
    staticRisPower net dec =
      ∑ n ∈ net.activeSet, ‖dec.risCoeff n‖ ^ 2 *
        (net.sigmaR2 +
          (∑ j, (|net.zeta0 ^ (2⁻¹ : ℝ)| *
            (|‖dec.uavLoc - net.risLoc‖ ^ (-(net.eps1 * 2⁻¹))| * ‖net.G1 n j‖)) ^ 2) *
            ∑ k, ‖dec.beamformer k‖ ^ 2) := by
  rw [staticRisPower_def]; simp

/-- Exact Frobenius-norm identity
`p^{ris} = σ_r^2 ‖Ψ‖_F^2 + ‖Ψ H₁‖_F^2 ∑_k ‖w_k‖^2` for `staticRisPower`. -/
theorem staticRisPower_eq_frobenius (net : StaticNetwork)
    (dec : StaticDecision net.K net.N net.Nt) :
    staticRisPower net dec =
      net.sigmaR2 * ‖activeRisMatrix net.activeSet dec.risCoeff‖ ^ 2 +
        ‖activeRisMatrix net.activeSet dec.risCoeff *
          uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1‖ ^ 2 *
          ∑ k, ‖dec.beamformer k‖ ^ 2 :=
  activeRis_power_frobenius_sq net.activeSet dec.risCoeff
    (uavRisChannel net.zeta0 net.eps1 dec.uavLoc net.risLoc net.G1)
    net.sigmaR2 (∑ k, ‖dec.beamformer k‖ ^ 2)

end StaticNetwork

end Papers.arxiv_2306_14008

end
