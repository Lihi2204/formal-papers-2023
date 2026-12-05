module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2304_11394.CausalityAnalysis
public import Papers.arxiv_2304_11394.SpinSum

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physics Fourier Pairings, Boost Growth Bounds, and Mass-Shell Measure

This module formalizes the harmonic-analytic and Lorentz-measure infrastructure for
Zixuan Feng, *Spin Statistics and Field Equations for any Spin* (`arXiv:2304.11394v1`):

* 3D and 4D physics-convention Fourier test pairings (`exp(±i p·x)`), expressed via Mathlib's
  `𝓕`, with continuity and rapid polynomial decay bounds.
* Continuity and polynomial growth bounds for `pureBoostMatrix`, `pureBoost`, `repSpinMatrix`,
  `repABMatrix`, `boostedU`, and `boostedV`, yielding `L²` membership (`MemLp`) and `L¹`
  integrability of boosted polarization wavepackets against Schwartz test functions.
* Lorentz invariance of the mass-shell measure `d³p / (2 E_m(p))` (`integral_massShell_lorentzInv`)
  via the Jacobian `(fderiv ℝ (massShellBoostMap hm Λ) p).det = E_m(Λ p) / E_m(p)` and the `4 × 4`
  matrix augmentation identity, plus `L²`-norm preservation under `√(E_m(Λ⁻¹ p) / E_m(p))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `spatialPosWavePairing`, `spatialNegWavePairing`, `spacetimePosWavePairing`,
  `spacetimeNegWavePairing`: 3D and 4D physics Fourier test pairings.
* `continuous_repSpinMatrix`, `continuous_repABMatrix`, `continuous_pureBoostMatrix`,
  `continuous_pureBoost`, `continuous_boostedU`, `continuous_boostedV`,
  `exists_bound_repSpinMatrix`, `exists_bound_repABMatrix`, `exists_bound_boostedU`,
  `exists_bound_boostedV`: continuity and polynomial growth bounds.
* `memLp_boostedU_mul_spacetimePosWavePairing`, `memLp_boostedV_mul_spacetimeNegWavePairing`,
  `integrable_boostedU_mul_conjTranspose_mul_spacetimeWavePairing`,
  `integrable_boostedV_mul_conjTranspose_mul_spacetimeWavePairing`: `L²` and `L¹` wavepacket
  integrability lemmas.
* `massShellBoostMap`, `massShellBoostMap_leftInverse`, `hasFDerivAt_massShellBoostMap`,
  `det_fderiv_massShellBoostMap`, `integral_massShell_lorentzInv`,
  `eLpNorm_sqrt_jac_comp_massShellBoostMap`: Lorentz invariance of `d³p / (2 E_m(p))`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L162–L203`): free-field Fourier expansion over `d³p / (2 E_m(p))` with
    polarization matrices `u(p)`, `v(p)`.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology Real TauCeti
open scoped FourierTransform SchwartzMap RealInnerProductSpace

namespace Papers.arxiv_2304_11394

/-! ### 1. 3D and 4D Physics Fourier Test Pairings -/

/-- The 3D positive-frequency physics Fourier pairing `φ ↦ ∫ z, exp(i ⟪p, z⟫) * φ z`. -/
def spatialPosWavePairing (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ z : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * (⟪p, z⟫ : ℂ)) * φ z

/-- Integral formula for `spatialPosWavePairing`. -/
theorem spatialPosWavePairing_apply (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spatialPosWavePairing φ p =
      ∫ z : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * (⟪p, z⟫ : ℂ)) * φ z := by
  rfl

/-- The 3D negative-frequency physics Fourier pairing `φ ↦ ∫ z, exp(-i ⟪p, z⟫) * φ z`. -/
def spatialNegWavePairing (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ z : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪p, z⟫ : ℂ)) * φ z

/-- Integral formula for `spatialNegWavePairing`. -/
theorem spatialNegWavePairing_apply (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spatialNegWavePairing φ p =
      ∫ z : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪p, z⟫ : ℂ)) * φ z := by
  rfl

/-- The 4D on-shell positive-frequency physics Fourier pairing
`f ↦ ∫ x, exp(i (massShellVec m p · x)) * f x`. -/
def spacetimePosWavePairing (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 4),
    Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * f x

/-- Integral formula for `spacetimePosWavePairing`. -/
theorem spacetimePosWavePairing_apply (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m f p =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * f x := by
  rfl

/-- The 4D on-shell negative-frequency physics Fourier pairing
`f ↦ ∫ x, exp(-i (massShellVec m p · x)) * f x`. -/
def spacetimeNegWavePairing (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 4),
    Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * f x

/-- Integral formula for `spacetimeNegWavePairing`. -/
theorem spacetimeNegWavePairing_apply (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m f p =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * f x := by
  rfl

private theorem minkowskiDot_eq_inner_lowerIndex (u : Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiDot u x = ⟪x, WithLp.toLp 2 (lowerIndex u)⟫ := by
  rw [minkowskiDot_eq_sum_lower, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp

/-- `spatialPosWavePairing φ p` equals Mathlib's Schwartz Fourier transform `𝓕 φ` at
`-(2 * π)⁻¹ • p`. -/
theorem spatialPosWavePairing_eq_fourier (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spatialPosWavePairing φ p = 𝓕 φ (-(2 * π)⁻¹ • p) := by
  rw [spatialPosWavePairing_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hinner : -2 * π * ⟪z, -(2 * π)⁻¹ • p⟫ = ⟪p, z⟫ := by
    rw [inner_smul_right, real_inner_comm z p]; field_simp [hpi]
  simp only [smul_eq_mul, hinner]; rw [mul_comm Complex.I]

/-- `spatialNegWavePairing φ p` equals Mathlib's Schwartz Fourier transform `𝓕 φ` at
`(2 * π)⁻¹ • p`. -/
theorem spatialNegWavePairing_eq_fourier (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spatialNegWavePairing φ p = 𝓕 φ ((2 * π)⁻¹ • p) := by
  rw [spatialNegWavePairing_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hinner : -2 * π * ⟪z, (2 * π)⁻¹ • p⟫ = -⟪p, z⟫ := by
    rw [inner_smul_right, real_inner_comm z p]; field_simp [hpi]
  simp only [smul_eq_mul, hinner, Complex.ofReal_neg]; ring_nf

/-- `spacetimePosWavePairing m f p` equals `𝓕 f` evaluated at
`-(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))`. -/
theorem spacetimePosWavePairing_eq_fourier (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m f p =
      𝓕 f (-(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))) := by
  rw [spacetimePosWavePairing_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hinner :
      -2 * π * ⟪x, -(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))⟫ =
        minkowskiDot (massShellVec m p) x := by
    rw [inner_smul_right, ← minkowskiDot_eq_inner_lowerIndex]; field_simp [hpi]
  simp only [smul_eq_mul, hinner]; rw [mul_comm Complex.I]

/-- `spacetimeNegWavePairing m f p` equals `𝓕 f` evaluated at
`(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))`. -/
theorem spacetimeNegWavePairing_eq_fourier (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m f p =
      𝓕 f ((2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))) := by
  rw [spacetimeNegWavePairing_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hinner :
      -2 * π * ⟪x, (2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))⟫ =
        -minkowskiDot (massShellVec m p) x := by
    rw [inner_smul_right, ← minkowskiDot_eq_inner_lowerIndex]; field_simp [hpi]
  simp only [smul_eq_mul, hinner, Complex.ofReal_neg]; ring_nf

private theorem continuous_massShellEnergy_euclidean (m : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m p) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m p) =
      fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2) := by
    funext p; rw [massShellEnergy_def]; simp [dotProduct, Fin.sum_univ_three, sq]
  have hc (i : Fin 3) : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  rw [heq]; fun_prop

private theorem massShellVec_succ (m : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    massShellVec m p i.succ = p i := by
  fin_cases i
  · exact (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m p) 0)
  · exact (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m p) 1)
  · exact (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m p) 2)

private theorem continuous_lowerIndex_massShellVec (m : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (lowerIndex (massShellVec m p))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun μ ↦ ?_)
  have hc (i : Fin 3) : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  cases μ using Fin.cases with
  | zero => simpa [lowerIndex_zero, massShellVec_zero_coord] using
      (continuous_massShellEnergy_euclidean m).neg
  | succ i => simpa [lowerIndex_succ, massShellVec_succ] using hc i

@[fun_prop]
theorem continuous_spatialPosWavePairing (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Continuous (spatialPosWavePairing φ) := by
  rw [funext (spatialPosWavePairing_eq_fourier φ)]
  exact (𝓕 φ).continuous.comp (continuous_id.const_smul (-(2 * π)⁻¹))

@[fun_prop]
theorem continuous_spatialNegWavePairing (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Continuous (spatialNegWavePairing φ) := by
  rw [funext (spatialNegWavePairing_eq_fourier φ)]
  exact (𝓕 φ).continuous.comp (continuous_id.const_smul (2 * π)⁻¹)

@[fun_prop]
theorem continuous_spacetimePosWavePairing (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    Continuous (spacetimePosWavePairing m f) := by
  rw [funext (spacetimePosWavePairing_eq_fourier m f)]
  exact (𝓕 f).continuous.comp ((continuous_lowerIndex_massShellVec m).const_smul (-(2 * π)⁻¹))

@[fun_prop]
theorem continuous_spacetimeNegWavePairing (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    Continuous (spacetimeNegWavePairing m f) := by
  rw [funext (spacetimeNegWavePairing_eq_fourier m f)]
  exact (𝓕 f).continuous.comp ((continuous_lowerIndex_massShellVec m).const_smul (2 * π)⁻¹)

private theorem exists_schwartz_decay_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E, ‖ψ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-((N : ℕ) : ℝ)) := by
  let S₀ := SchwartzMap.seminorm ℝ 0 0 ψ
  let S₁ := SchwartzMap.seminorm ℝ N 0 ψ
  refine ⟨2 ^ N * (S₀ + S₁), by positivity, fun ξ ↦ ?_⟩
  have h0 : ‖ψ ξ‖ ≤ S₀ := by simpa [S₀] using SchwartzMap.norm_le_seminorm ℝ ψ ξ
  have hN : ‖ξ‖ ^ N * ‖ψ ξ‖ ≤ S₁ := by simpa [S₁] using SchwartzMap.le_seminorm ℝ N 0 ψ ξ
  simpa using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
    (norm_nonneg ξ) (norm_nonneg _) h0 (by simpa using hN)

private theorem norm_le_norm_lowerIndex_massShellVec (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ ‖WithLp.toLp 2 (lowerIndex (massShellVec m p))‖ := by
  rw [← Real.sqrt_sq (norm_nonneg p),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (lowerIndex (massShellVec m p))))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_succ,
    Fin.sum_univ_three, WithLp.ofLp_toLp]
  simp only [Real.norm_eq_abs, sq_abs, lowerIndex_zero, lowerIndex_succ, massShellVec_succ]
  nlinarith [sq_nonneg (massShellVec m p 0)]

private theorem rpow_neg_inv_two_pi_le {p : EuclideanSpace ℝ (Fin 3)} {E : Type*}
    [NormedAddCommGroup E] {ξ : E} (hξ : ‖p‖ ≤ 2 * π * ‖ξ‖) (N : ℕ) :
    (1 + ‖ξ‖) ^ (-((N : ℕ) : ℝ)) ≤ (2 * π) ^ N * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hmul : 1 + ‖p‖ ≤ (2 * π) * (1 + ‖ξ‖) := by nlinarith
  have h1 : 0 < 1 + ‖p‖ := by positivity
  have h2 : 0 < 1 + ‖ξ‖ := by positivity
  rw [Real.rpow_neg h2.le, Real.rpow_neg h1.le, Real.rpow_natCast, Real.rpow_natCast,
    inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ h1.le hmul N

private theorem exists_bound_fourier_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψhat : 𝓢(E, ℂ)) {c : ℝ} (hc : |c| = (2 * π)⁻¹)
    (g : EuclideanSpace ℝ (Fin 3) → E) (hg : ∀ p, ‖p‖ ≤ ‖g p‖) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖ψhat (c • g p)‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  obtain ⟨K, hK, hbd⟩ := exists_schwartz_decay_bound ψhat N
  refine ⟨K * (2 * π) ^ N, by positivity, fun p ↦ ?_⟩
  have hnorm : ‖p‖ ≤ 2 * π * ‖c • g p‖ := by
    rw [norm_smul, Real.norm_eq_abs, hc]
    have hpi : (2 * π) ≠ 0 := by positivity
    calc ‖p‖ ≤ ‖g p‖ := hg p
      _ = 2 * π * ((2 * π)⁻¹ * ‖g p‖) := by field_simp [hpi]
  calc ‖ψhat (c • g p)‖ ≤ K * (1 + ‖c • g p‖) ^ (-((N : ℕ) : ℝ)) := hbd _
    _ ≤ K * ((2 * π) ^ N * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (rpow_neg_inv_two_pi_le hnorm N) hK
    _ = K * (2 * π) ^ N * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by ring

/-- Rapid polynomial decay of `spatialPosWavePairing`. -/
theorem exists_bound_spatialPosWavePairing (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖spatialPosWavePairing φ p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  simp_rw [spatialPosWavePairing_eq_fourier]
  exact exists_bound_fourier_smul (𝓕 φ) (by rw [abs_neg, abs_of_pos (inv_pos.mpr Real.two_pi_pos)])
    id (fun _ ↦ le_rfl) N

/-- Rapid polynomial decay of `spatialNegWavePairing`. -/
theorem exists_bound_spatialNegWavePairing (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖spatialNegWavePairing φ p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  simp_rw [spatialNegWavePairing_eq_fourier]
  exact exists_bound_fourier_smul (𝓕 φ) (abs_of_pos (inv_pos.mpr Real.two_pi_pos)) id
    (fun _ ↦ le_rfl) N

/-- Rapid polynomial decay of `spacetimePosWavePairing`. -/
theorem exists_bound_spacetimePosWavePairing (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖spacetimePosWavePairing m f p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  simp_rw [spacetimePosWavePairing_eq_fourier]
  exact exists_bound_fourier_smul (𝓕 f) (by rw [abs_neg, abs_of_pos (inv_pos.mpr Real.two_pi_pos)])
    (fun p ↦ WithLp.toLp 2 (lowerIndex (massShellVec m p)))
    (norm_le_norm_lowerIndex_massShellVec m) N

/-- Rapid polynomial decay of `spacetimeNegWavePairing`. -/
theorem exists_bound_spacetimeNegWavePairing (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖spacetimeNegWavePairing m f p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  simp_rw [spacetimeNegWavePairing_eq_fourier]
  exact exists_bound_fourier_smul (𝓕 f) (abs_of_pos (inv_pos.mpr Real.two_pi_pos))
    (fun p ↦ WithLp.toLp 2 (lowerIndex (massShellVec m p)))
    (norm_le_norm_lowerIndex_massShellVec m) N

/-! ### 2. Continuity and Polynomial Growth of Representations and Boosts -/

private theorem repSpinMatrix_entry_eq_sum (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i j : Fin (d + 1)) (fb : Fin d → Fin 2)
    (hfb : TauCeti.SU2.weightBasis d j.rev = ⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (fb k)) :
    repSpinMatrix d A i j =
      ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
        ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ) *
        ∑ τ : Fin d → Fin 2,
          (if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = i.rev then (1 : ℂ) else 0) *
            ∏ k : Fin d, (A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k) := by
  have hact : repSpin d A (TauCeti.SU2.weightBasis d j.rev) = ∑ τ : Fin d → Fin 2,
      (∏ k : Fin d, (A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)) •
        TauCeti.SU2.weightBasis d (TauCeti.symFinTwoEquiv d (Sym.ofFn τ)) := by
    rw [hfb, repSpin_apply, TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
    have hvec (k : Fin d) : TauCeti.stdRep ℂ 2 (Matrix.SpecialLinearGroup.toGL A)
          (Pi.basisFun ℂ (Fin 2) (fb k)) = ∑ i2 : Fin 2,
            (A : Matrix (Fin 2) (Fin 2) ℂ) i2 (fb k) • Pi.basisFun ℂ (Fin 2) i2 := by
      rw [TauCeti.stdRep_apply_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
      ext p; fin_cases p <;> simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    simp_rw [hvec]; rw [MultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ (SymmetricPower.tprod ℂ)
      (fun k ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)) _]
    congr 1; rw [TauCeti.SU2.weightBasis_apply, Module.Basis.symmetricPower_apply,
      Equiv.symm_apply_apply, SymmetricPower.tprodOfSym_ofFn]
  rw [repSpinMatrix_apply, unitaryWeightBasis_apply, unitaryWeightBasis_apply,
    symPowerHermForm_smul_left, map_smul, symPowerHermForm_smul_right, hact,
    symPowerHermForm_sum_right]
  simp only [symPowerHermForm_smul_right, symPowerHermForm_weightBasis, Complex.star_def,
    Complex.conj_ofReal]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases heq : TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = i.rev
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.symm h),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm heq),
      ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]; simp

@[fun_prop]
theorem continuous_repSpinMatrix (d : ℕ) : Continuous (repSpinMatrix d) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain ⟨fb, hfb⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod d j.rev
  let c : ℂ := ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
    ((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) * ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ)
  rw [show (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ repSpinMatrix d A i j) =
      fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ c * ∑ τ : Fin d → Fin 2,
        (if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = i.rev then (1 : ℂ) else 0) *
          ∏ k : Fin d, (A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k) from
    funext fun A ↦ repSpinMatrix_entry_eq_sum d A i j fb hfb]
  have hcomp (r c₂ : Fin 2) : Continuous (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
      (A : Matrix (Fin 2) (Fin 2) ℂ) r c₂) :=
    (continuous_apply c₂).comp ((continuous_apply r).comp continuous_subtype_val)
  fun_prop

private theorem coe_conjTransposeInvSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ((conjTransposeInvSL A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  rw [conjTransposeInvSL_apply, Matrix.SpecialLinearGroup.coe_inv, coe_conjTransposeSL]

@[fun_prop]
theorem continuous_repABMatrix (d₁ d₂ : ℕ) : Continuous (repABMatrix d₁ d₂) := by
  have hcinv : Continuous conjTransposeInvSL := by
    refine continuous_induced_rng.mpr ?_
    have hcomp (r c₂ : Fin 2) : Continuous (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        (A : Matrix (Fin 2) (Fin 2) ℂ) r c₂) :=
      (continuous_apply c₂).comp ((continuous_apply r).comp continuous_subtype_val)
    have h2 : (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
          (conjTransposeInvSL A : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
          !![star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1), -star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0);
            -star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1),
            star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0)] := by
      funext A; rw [coe_conjTransposeInvSL, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    change Continuous (fun A ↦ (conjTransposeInvSL A : Matrix (Fin 2) (Fin 2) ℂ)); rw [h2]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop)
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  rw [show (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ repABMatrix d₁ d₂ A a b) =
      fun A ↦ repSpinMatrix d₁ A a.1 b.1 * repSpinMatrix d₂ (conjTransposeInvSL A) a.2 b.2 from
    funext fun A ↦ by simp [repABMatrix_apply, Matrix.kroneckerMap_apply]]
  exact (((continuous_apply b.1).comp ((continuous_apply a.1).comp
    (continuous_repSpinMatrix d₁))).mul
    ((continuous_apply b.2).comp ((continuous_apply a.2).comp
      ((continuous_repSpinMatrix d₂).comp hcinv))))

/-- Polynomial growth bound for `repSpinMatrix d A` in the entrywise `L¹` norm of `A`. -/
theorem exists_bound_repSpinMatrix (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin (d + 1)),
      ‖repSpinMatrix d A i j‖ ≤
        C * (1 + ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^ d := by
  let coeff (i j : Fin (d + 1)) : ℝ :=
    Real.sqrt (Nat.choose d i.val : ℝ) * Real.sqrt (Nat.choose d j.val : ℝ) *
      (Nat.choose d i.rev.val : ℝ)⁻¹
  let M : ℝ := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).sup'
    Finset.univ_nonempty (fun p ↦ coeff p.1 p.2)
  have hM : 0 ≤ M := le_trans (by positivity) (Finset.le_sup'
    (fun p : Fin (d + 1) × Fin (d + 1) ↦ coeff p.1 p.2) (Finset.mem_univ ((0, 0))))
  refine ⟨(2 : ℝ) ^ d * M, by positivity, fun A i j ↦ ?_⟩
  obtain ⟨fb, hfb⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod d j.rev
  rw [repSpinMatrix_entry_eq_sum d A i j fb hfb, norm_mul, norm_mul, norm_mul]
  have hsc : ‖((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ)‖ *
      ‖((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ)‖ *
      ‖((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ)‖ = coeff i j := by
    simp only [coeff, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_natCast]
  rw [hsc]
  let S : ℝ := ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum : ‖∑ τ : Fin d → Fin 2,
      (if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = i.rev then (1 : ℂ) else 0) *
        ∏ k : Fin d, (A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)‖ ≤ (2 : ℝ) ^ d * (1 + S) ^ d := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ τ : Fin d → Fin 2,
            ‖(if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = i.rev then (1 : ℂ) else 0) *
              ∏ k : Fin d, (A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)‖
        ≤ ∑ _τ : Fin d → Fin 2, (1 + S) ^ d := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_; rw [norm_mul, norm_prod]
          have hite : ‖if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = i.rev
              then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
          have hprod : (∏ k : Fin d, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)‖) ≤
              (1 + S) ^ d := by
            calc ∏ k : Fin d, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)‖
                ≤ ∏ _k : Fin d, (1 + S) := by
                  gcongr with k _
                  have hle : ‖(A : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)‖ ≤ S :=
                    (Finset.single_le_sum (fun c _ ↦ norm_nonneg _) (Finset.mem_univ (fb k))).trans
                      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                        (Finset.mem_univ (τ k)))
                  linarith
              _ = (1 + S) ^ d := by simp
          simpa using mul_le_mul hite hprod (by positivity) zero_le_one
      _ = (2 : ℝ) ^ d * (1 + S) ^ d := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hcoeff : coeff i j ≤ M :=
    Finset.le_sup' (fun p : Fin (d + 1) × Fin (d + 1) ↦ coeff p.1 p.2) (Finset.mem_univ (i, j))
  calc coeff i j * ‖∑ τ : Fin d → Fin 2, _‖
      ≤ M * ((2 : ℝ) ^ d * (1 + S) ^ d) := mul_le_mul hcoeff hsum (norm_nonneg _) hM
    _ = (2 : ℝ) ^ d * M * (1 + S) ^ d := by ring

private theorem sum_norm_conjTransposeInvSL_eq (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (∑ r : Fin 2, ∑ c : Fin 2,
      ‖((conjTransposeInvSL A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) r c‖) =
      ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖ := by
  have hcoe (r c : Fin 2) :
      ((conjTransposeInvSL A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) r c = (Matrix.adjugate (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) r c :=
    congrFun₂ (coe_conjTransposeInvSL A) r c
  simp only [Fin.sum_univ_two, hcoe, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_apply, Complex.star_def,
    norm_neg, Complex.norm_conj]; ring

private theorem sum_norm_pureBoost_le {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ∑ r : Fin 2, ∑ c : Fin 2,
      ‖((pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ (4 + 4 / m) * (1 + ‖p‖) := by
  set L : Matrix (Fin 2) (Fin 2) ℂ := (pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ)
  have htr_sq : (L * L).trace.re = ∑ r : Fin 2, ∑ c : Fin 2, ‖L r c‖ ^ 2 := by
    rw [show (L * L).trace = (Lᴴ * L).trace by rw [(isHermitian_pureBoost hm p).eq],
      Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.add_re]
    have hterm (r c : Fin 2) : (star (L r c) * L r c).re = ‖L r c‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [hterm]; ring
  have htr_val : (L * L).trace.re = 2 * massShellEnergy m p / m := by
    rw [pureBoost_mul_self hm p, Matrix.trace_smul, vecToHermitian_apply, massShellVec_zero_coord,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have hpauli_tr : (pauli (spatialPart (massShellVec m p))).trace = 0 := by
      simp [Matrix.trace_fin_two, pauli_apply]
    rw [hpauli_tr, sub_zero, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.natCast_re]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖L x.1 x.2‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hcs
  rw [htr_sq.symm.trans htr_val] at hcs
  have hE_pos := massShellEnergy_pos hm p
  have hx_nn : 0 ≤ 2 * massShellEnergy m p / m := by positivity
  have hsum_nn : 0 ≤ ∑ r : Fin 2, ∑ c : Fin 2, ‖L r c‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsqrt : ∑ r : Fin 2, ∑ c : Fin 2, ‖L r c‖ ≤ 2 * Real.sqrt (2 * massShellEnergy m p / m) := by
    rw [← Real.sqrt_sq hsum_nn]
    calc Real.sqrt ((∑ r : Fin 2, ∑ c : Fin 2, ‖L r c‖) ^ 2)
        ≤ Real.sqrt (2 ^ 2 * (2 * massShellEnergy m p / m)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (2 * massShellEnergy m p / m) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have h2sqrt : 2 * Real.sqrt (2 * massShellEnergy m p / m) ≤ 1 + 2 * massShellEnergy m p / m := by
    nlinarith [Real.sq_sqrt hx_nn, sq_nonneg (1 - Real.sqrt (2 * massShellEnergy m p / m))]
  have hE_le : massShellEnergy m p ≤ 2 * ‖p‖ + m := by
    rw [massShellEnergy_def, Real.sqrt_le_left (by positivity)]
    have hdot : p ⬝ᵥ p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hdot]
    have hle (i : Fin 3) : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using sq_le_sq.mpr (by simpa using norm_le_pi_norm p i)
    nlinarith [hle 0, hle 1, hle 2, norm_nonneg p]
  have hdiv : 2 * massShellEnergy m p / m ≤ (4 / m) * ‖p‖ + 2 := by
    rw [div_le_iff₀ hm]
    calc 2 * massShellEnergy m p ≤ 2 * (2 * ‖p‖ + m) := by linarith
      _ = (4 / m * ‖p‖ + 2) * m := by field_simp [hm.ne']; ring
  have h4m : 0 ≤ 4 / m := by positivity
  exact hsqrt.trans (h2sqrt.trans (by nlinarith [norm_nonneg p]))

/-- Polynomial growth bound for `repABMatrix dA dB A` in the entrywise `L¹` norm of `A`. -/
theorem exists_bound_repABMatrix (dA dB : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin (dA + 1) × Fin (dB + 1)),
        ‖repABMatrix dA dB A a b‖ ≤
          C * (1 + ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^
            (dA + dB) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_repSpinMatrix dA
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_repSpinMatrix dB
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun A a b ↦ ?_⟩
  rw [repABMatrix_apply, Matrix.kroneckerMap_apply, norm_mul, pow_add]
  have h2 := hbd₂ (conjTransposeInvSL A) a.2 b.2
  rw [sum_norm_conjTransposeInvSL_eq] at h2
  calc ‖repSpinMatrix dA A a.1 b.1‖ * ‖repSpinMatrix dB (conjTransposeInvSL A) a.2 b.2‖
      ≤ (C₁ * (1 + ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^ dA) *
          (C₂ * (1 + ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^ dB) :=
        mul_le_mul (hbd₁ A a.1 b.1) h2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ *
          ((1 + ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^ dA *
            (1 + ∑ r : Fin 2, ∑ c : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^ dB) := by ring

private theorem exists_bound_boosted_aux {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Fin 3 → ℝ) (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)),
      ‖(((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
          (repABMatrix dA dB (pureBoost hm p) * w)) a σ‖ ≤ C * (1 + ‖p‖) ^ (dA + dB) := by
  obtain ⟨C_rep, hC_rep, hbd⟩ := exists_bound_repABMatrix dA dB
  let W : ℝ := ∑ b : Fin (dA + 1) × Fin (dB + 1), ∑ τ : Fin (dj + 1), ‖w b τ‖
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C_rep * W * (5 + 4 / m) ^ (dA + dB), by positivity, fun p a σ ↦ ?_⟩
  have hsc_le : ‖((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact div_le_one_of_le₀ (le_massShellEnergy hm.le p) (massShellEnergy_pos hm p).le
  have hS : 1 + ∑ r : Fin 2, ∑ c : Fin 2,
      ‖((pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ (5 + 4 / m) * (1 + ‖p‖) := by
    nlinarith [sum_norm_pureBoost_le hm p, norm_nonneg p]
  have hpow : (1 + ∑ r : Fin 2, ∑ c : Fin 2,
      ‖((pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) r c‖) ^ (dA + dB) ≤
      (5 + 4 / m) ^ (dA + dB) * (1 + ‖p‖) ^ (dA + dB) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hS (dA + dB)
  have hmat : ‖(repABMatrix dA dB (pureBoost hm p) * w) a σ‖ ≤
      C_rep * W * (5 + 4 / m) ^ (dA + dB) * (1 + ‖p‖) ^ (dA + dB) := by
    rw [Matrix.mul_apply]; refine (norm_sum_le Finset.univ _).trans ?_
    have hsum : ∑ b : Fin (dA + 1) × Fin (dB + 1), ‖w b σ‖ ≤ W :=
      Finset.sum_le_sum fun b _ ↦
        Finset.single_le_sum (fun τ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
    have hle : ∑ b : Fin (dA + 1) × Fin (dB + 1),
          ‖repABMatrix dA dB (pureBoost hm p) a b * w b σ‖ ≤
        C_rep * ((5 + 4 / m) ^ (dA + dB) * (1 + ‖p‖) ^ (dA + dB)) *
          ∑ b : Fin (dA + 1) × Fin (dB + 1), ‖w b σ‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right
        ((hbd (pureBoost hm p) a b).trans (mul_le_mul_of_nonneg_left hpow hC_rep)) (norm_nonneg _)
    exact hle.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  simpa using mul_le_mul hsc_le hmat (norm_nonneg _) zero_le_one

/-- Polynomial growth bound for `boostedU hm u`. -/
theorem exists_bound_boostedU {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Fin 3 → ℝ) (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)),
      ‖boostedU hm u p a σ‖ ≤ C * (1 + ‖p‖) ^ (dA + dB) := by
  simpa only [boostedU_def] using exists_bound_boosted_aux hm u

/-- Polynomial growth bound for `boostedV hm v`. -/
theorem exists_bound_boostedV {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Fin 3 → ℝ) (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)),
      ‖boostedV hm v p a σ‖ ≤ C * (1 + ‖p‖) ^ (dA + dB) := by
  simpa only [boostedV_def] using exists_bound_boosted_aux hm v

private theorem continuous_massShellEnergy_pi (m : ℝ) : Continuous (massShellEnergy m) := by
  have heq : massShellEnergy m =
      fun p : Fin 3 → ℝ ↦ Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2) := by
    funext p; rw [massShellEnergy_def]; simp [dotProduct, Fin.sum_univ_three, sq]
  rw [heq]; fun_prop

/-- Continuity of `pureBoostMatrix m` on `Fin 3 → ℝ` for `m > 0`. -/
@[fun_prop]
theorem continuous_pureBoostMatrix {m : ℝ} (hm : 0 < m) : Continuous (pureBoostMatrix m) := by
  have heq : pureBoostMatrix m = fun p : Fin 3 → ℝ ↦
      ((Real.sqrt (2 * m * (massShellEnergy m p + m)) : ℝ) : ℂ)⁻¹ •
        (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p) :=
    funext (pureBoostMatrix_def m)
  have hE := continuous_massShellEnergy_pi m
  have hpauli : Continuous (pauli : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [pauli_apply, Matrix.of_apply] <;> fun_prop
  have hne : ∀ p : Fin 3 → ℝ, ((Real.sqrt (2 * m * (massShellEnergy m p + m)) : ℝ) : ℂ) ≠ 0 :=
    fun p ↦ Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by have := massShellEnergy_pos hm p; positivity)).ne'
  rw [heq]; exact ((Complex.continuous_ofReal.comp
    (Continuous.sqrt (continuous_const.mul (hE.add continuous_const)))).inv₀ hne).smul
    (((Complex.continuous_ofReal.comp (hE.add continuous_const)).smul continuous_const).sub hpauli)

/-- Continuity of the pure Lorentz boost `pureBoost hm : (Fin 3 → ℝ) → SL(2, ℂ)`. -/
@[fun_prop]
theorem continuous_pureBoost {m : ℝ} (hm : 0 < m) : Continuous (pureBoost hm) :=
  continuous_induced_rng.mpr
    ((funext (coe_pureBoost hm) : Subtype.val ∘ pureBoost hm = pureBoostMatrix m) ▸
      continuous_pureBoostMatrix hm)

private theorem continuous_boosted_aux {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    Continuous (fun p : Fin 3 → ℝ ↦
      ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
        (repABMatrix dA dB (pureBoost hm p) * w)) := by
  have hsc : Continuous (fun p : Fin 3 → ℝ ↦ ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.div (continuous_massShellEnergy_pi m)
      (fun p ↦ (massShellEnergy_pos hm p).ne')).sqrt)
  have hrep : Continuous (fun p : Fin 3 → ℝ ↦ repABMatrix dA dB (pureBoost hm p)) :=
    (continuous_repABMatrix dA dB).comp (continuous_pureBoost hm)
  refine hsc.smul (continuous_pi fun a ↦ continuous_pi fun σ ↦ by
    simp only [Matrix.mul_apply]
    have hterm (b : Fin (dA + 1) × Fin (dB + 1)) :
        Continuous (fun p : Fin 3 → ℝ ↦ repABMatrix dA dB (pureBoost hm p) a b * w b σ) :=
      ((continuous_apply b).comp ((continuous_apply a).comp hrep)).mul continuous_const
    fun_prop)

/-- Continuity of the boosted particle polarization matrix `boostedU hm u`. -/
@[fun_prop]
theorem continuous_boostedU {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) : Continuous (boostedU hm u) :=
  (funext (boostedU_def hm u) : boostedU hm u = _) ▸ continuous_boosted_aux hm u

/-- Continuity of the boosted antiparticle polarization matrix `boostedV hm v`. -/
@[fun_prop]
theorem continuous_boostedV {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) : Continuous (boostedV hm v) :=
  (funext (boostedV_def hm v) : boostedV hm v = _) ▸ continuous_boosted_aux hm v

private theorem norm_ofLp_le (p : EuclideanSpace ℝ (Fin 3)) : ‖(p : Fin 3 → ℝ)‖ ≤ ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (PiLp.norm_apply_le p)

private theorem integrable_one_add_norm_neg_four :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖p‖) ^ (-4 : ℝ)) volume :=
  integrable_one_add_norm (by simp; norm_num :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 4)

private theorem memLp_continuous_poly_mul_of_rapidDecay
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖f p‖ ≤ C * (1 + ‖p‖) ^ K)
    (hg_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖g p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ))) :
    MemLp (fun p ↦ f p * g p) 2 volume := by
  change MemLp (f * g) 2 volume
  rw [memLp_two_iff_integrable_sq_norm (hf_cont.mul hg_cont).aestronglyMeasurable]
  obtain ⟨K, C₁, hC₁, hbd⟩ := hf_bd; obtain ⟨C₂, hC₂, hdec⟩ := hg_dec (K + 2)
  refine (integrable_one_add_norm_neg_four.const_mul ((C₁ * C₂) ^ 2)).mono'
    ((hf_cont.mul hg_cont).norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have hpos : 0 < 1 + ‖p‖ := by positivity
  have hprod : ‖f p * g p‖ ≤ C₁ * C₂ * (1 + ‖p‖) ^ (-2 : ℝ) := by
    rw [norm_mul]
    calc ‖f p‖ * ‖g p‖
        ≤ (C₁ * (1 + ‖p‖) ^ K) * (C₂ * (1 + ‖p‖) ^ (-((K + 2 : ℕ) : ℝ))) :=
          mul_le_mul (hbd p) (hdec p) (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * ((1 + ‖p‖) ^ (K : ℝ) * (1 + ‖p‖) ^ (-((K : ℝ) + 2))) := by
          push_cast; rw [Real.rpow_natCast]; ring
      _ = C₁ * C₂ * (1 + ‖p‖) ^ (-2 : ℝ) := by rw [← Real.rpow_add hpos]; congr 2; ring
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖f p * g p‖ ^ 2
      ≤ (C₁ * C₂ * (1 + ‖p‖) ^ (-2 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hprod 2
    _ = (C₁ * C₂) ^ 2 * ((1 + ‖p‖) ^ (-2 : ℝ)) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
    _ = (C₁ * C₂) ^ 2 * (1 + ‖p‖) ^ (-4 : ℝ) := by rw [← Real.rpow_mul hpos.le]; norm_num

private theorem integrable_continuous_poly_mul_of_rapidDecay
    (f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_cont : Continuous f) (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hf_bd : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖f p‖ ≤ C * (1 + ‖p‖) ^ K)
    (hg₁_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖g₁ p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (hg₂_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖g₂ p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ))) :
    Integrable (fun p ↦ f p * g₁ p * g₂ p) volume := by
  obtain ⟨K, C, hC, hbd⟩ := hf_bd; obtain ⟨C₁, hC₁, hdec₁⟩ := hg₁_dec (K + 2)
  obtain ⟨C₂, hC₂, hdec₂⟩ := hg₂_dec 2
  refine (integrable_one_add_norm_neg_four.const_mul (C * C₁ * C₂)).mono'
    ((hf_cont.mul hg₁_cont).mul hg₂_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hpos : 0 < 1 + ‖p‖ := by positivity
  rw [norm_mul, norm_mul]
  calc ‖f p‖ * ‖g₁ p‖ * ‖g₂ p‖
      ≤ (C * (1 + ‖p‖) ^ K) * (C₁ * (1 + ‖p‖) ^ (-((K + 2 : ℕ) : ℝ))) *
          (C₂ * (1 + ‖p‖) ^ (-((2 : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul (hbd p) (hdec₁ p) (norm_nonneg _) (by positivity))
          (hdec₂ p) (norm_nonneg _) (by positivity)
    _ = C * C₁ * C₂ *
          ((1 + ‖p‖) ^ (K : ℝ) * (1 + ‖p‖) ^ (-((K : ℝ) + 2)) * (1 + ‖p‖) ^ (-2 : ℝ)) := by
        push_cast; rw [Real.rpow_natCast]; ring
    _ = C * C₁ * C₂ * (1 + ‖p‖) ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 2; ring

private theorem memLp_boosted_aux {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (g : EuclideanSpace ℝ (Fin 3) → ℂ) (hg_cont : Continuous g)
    (hg_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖g p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
          (repABMatrix dA dB (pureBoost hm p) * w)) a σ * g p) 2 volume := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_boosted_aux hm w
  refine memLp_continuous_poly_mul_of_rapidDecay _ g
    ((continuous_apply σ).comp ((continuous_apply a).comp
      ((continuous_boosted_aux hm w).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)))))
    hg_cont ⟨dA + dB, C, hC, fun p ↦ (hbd p a σ).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [norm_ofLp_le p]) (dA + dB)) hC)⟩ hg_dec

private theorem integrable_boosted_aux {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (w₁ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (w₂ : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖g₁ p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (hg₂_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖g₂ p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
            (repABMatrix dA dB (pureBoost hm p) * w₁)) *
          (((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
            (repABMatrix dC dD (pureBoost hm p) * w₂))ᴴ) a b * g₁ p * g₂ p) volume := by
  let M : (Fin 3 → ℝ) → Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ := fun p ↦
    ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) • (repABMatrix dA dB (pureBoost hm p) * w₁)
  let N : (Fin 3 → ℝ) → Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ := fun p ↦
    ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) • (repABMatrix dC dD (pureBoost hm p) * w₂)
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ (M p * (N p)ᴴ) a b) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 3) ↦ (M p * (N p)ᴴ) a b) =
        fun p : EuclideanSpace ℝ (Fin 3) ↦ ∑ σ : Fin (dj + 1), M p a σ * star (N p b σ) from
      funext fun p ↦ by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]]
    have hc := PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)
    have hterm (σ : Fin (dj + 1)) :
        Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ M p a σ * star (N p b σ)) :=
      ((continuous_apply σ).comp ((continuous_apply a).comp
        ((continuous_boosted_aux hm w₁).comp hc))).mul
        (((continuous_apply σ).comp ((continuous_apply b).comp
          ((continuous_boosted_aux hm w₂).comp hc))).star)
    fun_prop
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_boosted_aux hm w₁
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_boosted_aux hm w₂
  refine integrable_continuous_poly_mul_of_rapidDecay _ g₁ g₂ hcont hg₁_cont hg₂_cont
    ⟨dA + dB + (dC + dD), ((dj + 1 : ℕ) : ℝ) * (C₁ * C₂), by positivity, fun p ↦ ?_⟩
    hg₁_dec hg₂_dec
  have hp : 1 + ‖(p : Fin 3 → ℝ)‖ ≤ 1 + ‖p‖ := by linarith [norm_ofLp_le p]
  rw [Matrix.mul_apply]; refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ σ : Fin (dj + 1), ‖M p a σ * star (N p b σ)‖
      ≤ ∑ _σ : Fin (dj + 1), C₁ * C₂ * (1 + ‖p‖) ^ (dA + dB + (dC + dD)) :=
        Finset.sum_le_sum fun σ _ ↦ by
          have h1 := (hbd₁ p a σ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hp (dA + dB)) hC₁)
          have h2 := (hbd₂ p b σ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hp (dC + dD)) hC₂)
          rw [norm_mul, norm_star]
          exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
    _ = ((dj + 1 : ℕ) : ℝ) * (C₁ * C₂) * (1 + ‖p‖) ^ (dA + dB + (dC + dD)) := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `L²` membership of `boostedU hm u p a σ * spacetimePosWavePairing m f p`. -/
theorem memLp_boostedU_mul_spacetimePosWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedU hm u p a σ * spacetimePosWavePairing m f p) 2 volume := by
  simpa only [boostedU_def] using memLp_boosted_aux hm u _
    (continuous_spacetimePosWavePairing m f) (exists_bound_spacetimePosWavePairing m f) a σ

/-- `L²` membership of `boostedU hm u p a σ * spacetimeNegWavePairing m f p`. -/
theorem memLp_boostedU_mul_spacetimeNegWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedU hm u p a σ * spacetimeNegWavePairing m f p) 2 volume := by
  simpa only [boostedU_def] using memLp_boosted_aux hm u _
    (continuous_spacetimeNegWavePairing m f) (exists_bound_spacetimeNegWavePairing m f) a σ

/-- `L²` membership of `boostedV hm v p a σ * spacetimePosWavePairing m f p`. -/
theorem memLp_boostedV_mul_spacetimePosWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedV hm v p a σ * spacetimePosWavePairing m f p) 2 volume := by
  simpa only [boostedV_def] using memLp_boosted_aux hm v _
    (continuous_spacetimePosWavePairing m f) (exists_bound_spacetimePosWavePairing m f) a σ

/-- `L²` membership of `boostedV hm v p a σ * spacetimeNegWavePairing m f p`. -/
theorem memLp_boostedV_mul_spacetimeNegWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedV hm v p a σ * spacetimeNegWavePairing m f p) 2 volume := by
  simpa only [boostedV_def] using memLp_boosted_aux hm v _
    (continuous_spacetimeNegWavePairing m f) (exists_bound_spacetimeNegWavePairing m f) a σ

/-- `L²` membership of `boostedU hm u p a σ * spatialPosWavePairing φ p`. -/
theorem memLp_boostedU_mul_spatialPosWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedU hm u p a σ * spatialPosWavePairing φ p) 2 volume := by
  simpa only [boostedU_def] using memLp_boosted_aux hm u _
    (continuous_spatialPosWavePairing φ) (exists_bound_spatialPosWavePairing φ) a σ

/-- `L²` membership of `boostedU hm u p a σ * spatialNegWavePairing φ p`. -/
theorem memLp_boostedU_mul_spatialNegWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedU hm u p a σ * spatialNegWavePairing φ p) 2 volume := by
  simpa only [boostedU_def] using memLp_boosted_aux hm u _
    (continuous_spatialNegWavePairing φ) (exists_bound_spatialNegWavePairing φ) a σ

/-- `L²` membership of `boostedV hm v p a σ * spatialPosWavePairing φ p`. -/
theorem memLp_boostedV_mul_spatialPosWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedV hm v p a σ * spatialPosWavePairing φ p) 2 volume := by
  simpa only [boostedV_def] using memLp_boosted_aux hm v _
    (continuous_spatialPosWavePairing φ) (exists_bound_spatialPosWavePairing φ) a σ

/-- `L²` membership of `boostedV hm v p a σ * spatialNegWavePairing φ p`. -/
theorem memLp_boostedV_mul_spatialNegWavePairing {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        boostedV hm v p a σ * spatialNegWavePairing φ p) 2 volume := by
  simpa only [boostedV_def] using memLp_boosted_aux hm v _
    (continuous_spatialNegWavePairing φ) (exists_bound_spatialNegWavePairing φ) a σ

/-- `L¹` integrability of `(boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b` paired with
positive- and negative-frequency spacetime Schwartz wavepackets. -/
theorem integrable_boostedU_mul_conjTranspose_mul_spacetimeWavePairing
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) volume := by
  simpa only [boostedU_def] using integrable_boosted_aux hm uAB uCD _ _
    (continuous_spacetimePosWavePairing m f) (continuous_spacetimeNegWavePairing m g)
    (exists_bound_spacetimePosWavePairing m f) (exists_bound_spacetimeNegWavePairing m g) a b

/-- `L¹` integrability of `(boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b` paired with
positive- and negative-frequency spatial Schwartz wavepackets. -/
theorem integrable_boostedU_mul_conjTranspose_mul_spatialWavePairing
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spatialPosWavePairing φ p * spatialNegWavePairing ψ p) volume := by
  simpa only [boostedU_def] using integrable_boosted_aux hm uAB uCD _ _
    (continuous_spatialPosWavePairing φ) (continuous_spatialNegWavePairing ψ)
    (exists_bound_spatialPosWavePairing φ) (exists_bound_spatialNegWavePairing ψ) a b

/-- `L¹` integrability of `(boostedV hm vAB p * (boostedV hm vCD p)ᴴ) a b` paired with
positive- and negative-frequency spacetime Schwartz wavepackets. -/
theorem integrable_boostedV_mul_conjTranspose_mul_spacetimeWavePairing
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (vAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (vCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (boostedV hm vAB p * (boostedV hm vCD p)ᴴ) a b *
          spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) volume := by
  simpa only [boostedV_def] using integrable_boosted_aux hm vAB vCD _ _
    (continuous_spacetimePosWavePairing m f) (continuous_spacetimeNegWavePairing m g)
    (exists_bound_spacetimePosWavePairing m f) (exists_bound_spacetimeNegWavePairing m g) a b

/-- `L¹` integrability of `(boostedV hm vAB p * (boostedV hm vCD p)ᴴ) a b` paired with
positive- and negative-frequency spatial Schwartz wavepackets. -/
theorem integrable_boostedV_mul_conjTranspose_mul_spatialWavePairing
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (vAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (vCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (boostedV hm vAB p * (boostedV hm vCD p)ᴴ) a b *
          spatialPosWavePairing φ p * spatialNegWavePairing ψ p) volume := by
  simpa only [boostedV_def] using integrable_boosted_aux hm vAB vCD _ _
    (continuous_spatialPosWavePairing φ) (continuous_spatialNegWavePairing ψ)
    (exists_bound_spatialPosWavePairing φ) (exists_bound_spatialNegWavePairing ψ) a b

/-! ### 3. Lorentz Invariance of `d³p / (2 E_m(p))` and `L²` Boost Operator -/

/-- The Lorentz boost action `p ↦ spatialPart (Λ *ᵥ massShellVec m p)` on 3-momentum
`EuclideanSpace ℝ (Fin 3)`. -/
def massShellBoostMap {m : ℝ} (_hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p))

/-- Defining formula for `massShellBoostMap`. -/
theorem massShellBoostMap_apply {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellBoostMap hm Λ p =
      WithLp.toLp 2 (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) := by rfl

private theorem massShellVec_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellVec m (massShellBoostMap hm Λ p) = lorentzMatrix Λ *ᵥ massShellVec m p := by
  have hmem : OnMassShell m (lorentzMatrix Λ *ᵥ massShellVec m p) :=
    onMassShell_lorentzMatrix_mulVec hm Λ (onMassShell_massShellVec hm p)
  exact (eq_massShellVec_of_onMassShell hmem).symm

@[simp]
theorem massShellBoostMap_one {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellBoostMap hm 1 p = p := by
  rw [massShellBoostMap_apply, map_one, Matrix.one_mulVec, spatialPart_massShellVec,
    WithLp.toLp_ofLp]

theorem massShellBoostMap_mul {m : ℝ} (hm : 0 < m)
    (Λ₁ Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellBoostMap hm (Λ₁ * Λ₂) p = massShellBoostMap hm Λ₁ (massShellBoostMap hm Λ₂ p) := by
  rw [massShellBoostMap_apply, massShellBoostMap_apply, massShellVec_massShellBoostMap hm Λ₂ p,
    Matrix.mulVec_mulVec, map_mul]

@[simp]
theorem massShellBoostMap_leftInverse {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellBoostMap hm Λ⁻¹ (massShellBoostMap hm Λ p) = p := by
  rw [← massShellBoostMap_mul, inv_mul_cancel, massShellBoostMap_one]

@[simp]
theorem massShellBoostMap_rightInverse {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellBoostMap hm Λ (massShellBoostMap hm Λ⁻¹ p) = p := by
  rw [← massShellBoostMap_mul, mul_inv_cancel, massShellBoostMap_one]

theorem massShellBoostMap_injective {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Function.Injective (massShellBoostMap hm Λ) :=
  Function.LeftInverse.injective (massShellBoostMap_leftInverse hm Λ)

theorem massShellBoostMap_surjective {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Function.Surjective (massShellBoostMap hm Λ) :=
  Function.RightInverse.surjective (massShellBoostMap_rightInverse hm Λ)

private def spatialPartCLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      { toFun := spatialPart
        map_add' := fun u v ↦ by
          ext i; fin_cases i <;>
            simp [spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two]
        map_smul' := fun c v ↦ by
          ext i; fin_cases i <;>
            simp [spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two] })

private theorem spatialPartCLM_apply (v : Fin 4 → ℝ) :
    spatialPartCLM v = WithLp.toLp 2 (spatialPart v) := rfl

private def embSpaceCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p μ ↦ if μ = 0 then 0 else p ⟨μ.val - 1, by omega⟩
      map_add' := fun p q ↦ by
        ext μ; by_cases h : μ = 0 <;> simp [h]
      map_smul' := fun c p ↦ by
        ext μ; by_cases h : μ = 0 <;> simp [h] }

private theorem massShellVec_eq_smul_add (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellVec m p = massShellEnergy m p • Pi.single (0 : Fin 4) 1 + embSpaceCLM p := by
  ext μ; cases μ using Fin.cases with
  | zero => simp [embSpaceCLM, massShellVec_zero_coord]
  | succ i => simp [embSpaceCLM, Fin.succ_ne_zero, massShellVec_succ]

private noncomputable def fderivMassShellEnergy (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (massShellEnergy m p)⁻¹ • innerSL ℝ p

private theorem fderivMassShellEnergy_apply (m : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    fderivMassShellEnergy m p v = (massShellEnergy m p)⁻¹ * ⟪p, v⟫ := rfl

private theorem hasFDerivAt_massShellEnergy {m : ℝ} (_hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m x)
      (fderivMassShellEnergy m p) p := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m x) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖x‖ ^ 2 + m ^ 2) := by
    funext x; rw [massShellEnergy_def]; congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [dotProduct, Fin.sum_univ_three, sq]
  rw [heq]
  have hE : Real.sqrt (‖p‖ ^ 2 + m ^ 2) = massShellEnergy m p := (congr_fun heq p).symm
  refine ((((hasFDerivAt_id p).norm_sq).add_const (m ^ 2)).sqrt (by positivity)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_eq_mul, fderivMassShellEnergy_apply, hE, nsmul_eq_mul, Nat.cast_ofNat]
  change (1 / (2 * massShellEnergy m p)) * (2 * ⟪p, v⟫) = _
  ring

private def lorentzCLM (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (lorentzMatrix Λ))

private theorem lorentzCLM_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    lorentzCLM Λ v = lorentzMatrix Λ *ᵥ v := rfl

private def massShellVecFDeriv (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 4 → ℝ) :=
  (fderivMassShellEnergy m p).smulRight (Pi.single (0 : Fin 4) 1) + embSpaceCLM

private theorem hasFDerivAt_massShellVec {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ massShellVec m x)
      (massShellVecFDeriv m p) p := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ massShellVec m x) = _ from
    funext (massShellVec_eq_smul_add m)]
  exact ((hasFDerivAt_massShellEnergy hm p).smul_const _).add embSpaceCLM.hasFDerivAt

private theorem hasFDerivAt_massShellBoostMap_aux {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (massShellBoostMap hm Λ)
      ((spatialPartCLM.comp (lorentzCLM Λ)).comp (massShellVecFDeriv m p)) p := by
  have heq : massShellBoostMap hm Λ =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (spatialPartCLM.comp (lorentzCLM Λ)) (massShellVec m x) :=
    funext fun x ↦ by
      rw [massShellBoostMap_apply, ContinuousLinearMap.comp_apply, lorentzCLM_apply,
        spatialPartCLM_apply]
  rw [heq]
  exact (spatialPartCLM.comp (lorentzCLM Λ)).hasFDerivAt.comp p (hasFDerivAt_massShellVec hm p)

/-- Differentiability of `massShellBoostMap hm Λ` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasFDerivAt_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (massShellBoostMap hm Λ) (fderiv ℝ (massShellBoostMap hm Λ) p) p := by
  have h := hasFDerivAt_massShellBoostMap_aux hm Λ p; rwa [h.fderiv]

@[fun_prop]
theorem differentiable_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Differentiable ℝ (massShellBoostMap hm Λ) := fun p ↦
  (hasFDerivAt_massShellBoostMap hm Λ p).differentiableAt

@[fun_prop]
theorem continuous_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Continuous (massShellBoostMap hm Λ) :=
  (differentiable_massShellBoostMap hm Λ).continuous

@[fun_prop]
theorem measurable_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Measurable (massShellBoostMap hm Λ) :=
  (continuous_massShellBoostMap hm Λ).measurable

/-- Jacobian determinant of `massShellBoostMap hm Λ` at `p`:
`(fderiv ℝ (massShellBoostMap hm Λ) p).det = E_m(Λ p) / E_m(p)`. -/
theorem det_fderiv_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ (massShellBoostMap hm Λ) p).det =
      massShellEnergy m (massShellBoostMap hm Λ p) / massShellEnergy m p := by
  let q := massShellBoostMap hm Λ p
  let b := PiLp.basisFun (2 : ENNReal) ℝ (Fin 3)
  let e13 : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  have he13_0 : e13.symm 0 = Sum.inl 0 :=
    e13.symm_apply_eq.mpr (by decide : (0 : Fin 4) = e13 (Sum.inl 0))
  have he13_succ (k : Fin 3) : e13.symm k.succ = Sum.inr k :=
    e13.symm_apply_eq.mpr (by fin_cases k <;> decide : k.succ = e13 (Sum.inr k))
  have hEp := massShellEnergy_pos hm p
  have hEq := massShellEnergy_pos hm q
  have hsq_sum (x : EuclideanSpace ℝ (Fin 3)) :
      ∑ j : Fin 3, x j ^ 2 = massShellEnergy m x ^ 2 - m ^ 2 := by
    have h := massShellEnergy_sq m x
    simp only [dotProduct, Fin.sum_univ_three, sq] at h ⊢; linarith
  have hfd_eq : fderiv ℝ (massShellBoostMap hm Λ) p =
      (spatialPartCLM.comp (lorentzCLM Λ)).comp (massShellVecFDeriv m p) :=
    (hasFDerivAt_massShellBoostMap_aux hm Λ p).fderiv
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix b b (fderiv ℝ (massShellBoostMap hm Λ) p).toLinearMap
  have hJdet : J.det = (fderiv ℝ (massShellBoostMap hm Λ) p).det :=
    LinearMap.det_toMatrix b (fderiv ℝ (massShellBoostMap hm Λ) p).toLinearMap
  have hJ_entry (j k : Fin 3) :
      J j k = (lorentzMatrix Λ *ᵥ massShellVecFDeriv m p (b k)) j.succ := by
    dsimp only [J]; rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr]
    change ((fderiv ℝ (massShellBoostMap hm Λ) p) (b k)).ofLp j = _
    rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lorentzCLM_apply, spatialPartCLM_apply, WithLp.ofLp_toLp]
    fin_cases j <;> [exact spatialPart_apply_zero _; exact spatialPart_apply_one _;
      exact spatialPart_apply_two _]
  let y₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (lorentzMatrix Λ *ᵥ massShellVec m x) 0
  have hy₀_eq : y₀ = fun x ↦ massShellEnergy m (massShellBoostMap hm Λ x) := by
    funext x; have h0 := congr_fun (massShellVec_massShellBoostMap hm Λ x) 0
    rw [massShellVec_zero_coord] at h0; exact h0.symm
  have hy₀_deriv₁ : HasFDerivAt y₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp
        ((lorentzCLM Λ).comp (massShellVecFDeriv m p))) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp
      (lorentzCLM Λ)).hasFDerivAt.comp p (hasFDerivAt_massShellVec hm p)
  have hy₀_deriv₂ : HasFDerivAt y₀
      ((fderivMassShellEnergy m q).comp (fderiv ℝ (massShellBoostMap hm Λ) p)) p := by
    rw [hy₀_eq]
    exact (hasFDerivAt_massShellEnergy hm q).comp p (hasFDerivAt_massShellBoostMap hm Λ p)
  have hy₀_fderiv (k : Fin 3) :
      (lorentzMatrix Λ *ᵥ massShellVecFDeriv m p (b k)) 0 =
        ∑ j : Fin 3, (q j / massShellEnergy m q) * J j k := by
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (b k))
      (hy₀_deriv₁.unique hy₀_deriv₂)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      lorentzCLM_apply, fderivMassShellEnergy_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial] at hval
    rw [hval, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : fderiv ℝ (massShellBoostMap hm Λ) p (b k) j = J j k := by
      dsimp only [J]; rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr]; rfl
    change (massShellEnergy m q)⁻¹ * (fderiv ℝ (massShellBoostMap hm Λ) p (b k) j * q j) = _
    rw [hj, div_eq_mul_inv]; ring
  let A_p : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ massShellEnergy m p)
      (Matrix.of fun (_ : Fin 1) (k : Fin 3) ↦ p k / massShellEnergy m p)
      (Matrix.of fun (j : Fin 3) (_ : Fin 1) ↦ p j) 1
  let U_p : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun (j : Fin 3) (_ : Fin 1) ↦ -p j) 1
  have hAU_eq : A_p * U_p = Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ m ^ 2 / massShellEnergy m p)
      (Matrix.of fun (_ : Fin 1) (k : Fin 3) ↦ p k / massShellEnergy m p) 0 1 := by
    dsimp only [A_p, U_p]; rw [Matrix.fromBlocks_multiply]; congr 1
    · ext _ _; simp only [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
      have hs : ∑ j : Fin 3, p j / massShellEnergy m p * -p j =
          -(∑ j : Fin 3, p j ^ 2) / massShellEnergy m p := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hsq_sum p]; field_simp [hEp.ne']; ring
    · simp
    · ext j _; simp
    · simp
  have hdetA : A_p.det = m ^ 2 / massShellEnergy m p := by
    have hmul : (A_p * U_p).det = A_p.det * U_p.det := Matrix.det_mul A_p U_p
    rw [show U_p.det = 1 by simp [U_p], mul_one, hAU_eq, Matrix.det_fromBlocks_zero₂₁] at hmul
    simpa [Matrix.det_unique] using hmul.symm
  let M4 : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    (lorentzMatrix Λ).reindex e13.symm e13.symm
  have hdetM4 : M4.det = 1 := by dsimp only [M4]; rw [Matrix.det_reindex_self, det_lorentzMatrix]
  have hA_col0 (ν : Fin 4) : A_p (e13.symm ν) (Sum.inl 0) = massShellVec m p ν := by
    cases ν using Fin.cases with
    | zero => rw [he13_0]; simp [A_p, massShellVec_zero_coord]
    | succ j => rw [he13_succ j]; simp [A_p, massShellVec_succ]
  have hA_colk (k : Fin 3) (ν : Fin 4) :
      A_p (e13.symm ν) (Sum.inr k) = massShellVecFDeriv m p (b k) ν := by
    have hbk : fderivMassShellEnergy m p (b k) = p k / massShellEnergy m p := by
      rw [fderivMassShellEnergy_apply, PiLp.inner_apply]; dsimp only [b]
      simp [PiLp.basisFun_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial,
        div_eq_mul_inv, mul_comm]
    cases ν using Fin.cases with
    | zero => rw [he13_0]; simp [A_p, massShellVecFDeriv, hbk, embSpaceCLM]
    | succ j =>
      rw [he13_succ j]; simp [A_p, massShellVecFDeriv, embSpaceCLM, Fin.succ_ne_zero, b,
        PiLp.basisFun_apply, PiLp.single_apply, Matrix.one_apply, eq_comm]
  have hMA_entry (μ : Fin 4) (c : Fin 1 ⊕ Fin 3) :
      (M4 * A_p) (e13.symm μ) c =
        ∑ ν : Fin 4, lorentzMatrix Λ μ ν * A_p (e13.symm ν) c := by
    rw [Matrix.mul_apply, ← Fintype.sum_equiv e13.symm]
    intro ν; simp [M4, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hMA_blocks : M4 * A_p = Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ massShellEnergy m q)
      (Matrix.of fun (_ : Fin 1) (k : Fin 3) ↦ ∑ j : Fin 3, (q j / massShellEnergy m q) * J j k)
      (Matrix.of fun (j : Fin 3) (_ : Fin 1) ↦ q j) J := by
    ext r c; rcases r with r0 | r1 <;> rcases c with c0 | c1
    · rw [Fin.eq_zero r0, Fin.eq_zero c0]
      have h0 := hMA_entry 0 (Sum.inl 0); rw [he13_0] at h0; rw [h0]; simp_rw [hA_col0]
      change (lorentzMatrix Λ *ᵥ massShellVec m p) 0 = _
      rw [← massShellVec_massShellBoostMap hm Λ p, massShellVec_zero_coord]; rfl
    · rw [Fin.eq_zero r0]
      have h0 := hMA_entry 0 (Sum.inr c1); rw [he13_0] at h0; rw [h0]; simp_rw [hA_colk]
      exact hy₀_fderiv c1
    · rw [Fin.eq_zero c0]
      have hj := hMA_entry r1.succ (Sum.inl 0); rw [he13_succ r1] at hj; rw [hj]; simp_rw [hA_col0]
      change (lorentzMatrix Λ *ᵥ massShellVec m p) r1.succ = _
      rw [← massShellVec_massShellBoostMap hm Λ p, massShellVec_succ]; rfl
    · have hj := hMA_entry r1.succ (Sum.inr c1); rw [he13_succ r1] at hj; rw [hj]
      simp_rw [hA_colk]; exact (hJ_entry r1 c1).symm
  let V_q : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ -q j / massShellEnergy m q) 0 1
  have hVMA_eq : V_q * (M4 * A_p) = Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ m ^ 2 / massShellEnergy m q) 0
      (Matrix.of fun (j : Fin 3) (_ : Fin 1) ↦ q j) J := by
    rw [hMA_blocks]; dsimp only [V_q]; rw [Matrix.fromBlocks_multiply]; congr 1
    · ext _ _; simp only [Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
      have hs : ∑ j : Fin 3, -q j / massShellEnergy m q * q j =
          -(∑ j : Fin 3, q j ^ 2) / massShellEnergy m q := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hsq_sum q]; field_simp [hEq.ne']; ring
    · ext _ k; simp only [Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.zero_apply]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ by ring
    · simp
    · simp
  have hdet_prod : (V_q * (M4 * A_p)).det = m ^ 2 / massShellEnergy m p := by
    simp only [Matrix.det_mul, show V_q.det = 1 by simp [V_q], hdetM4, hdetA, one_mul]
  rw [hVMA_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique] at hdet_prod
  simp only [Matrix.of_apply] at hdet_prod; rw [hJdet] at hdet_prod
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  field_simp [hEp.ne', hEq.ne'] at hdet_prod ⊢; nlinarith [hdet_prod]

private theorem aestronglyMeasurable_comp_massShellBoostMap_iff {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {E : Type*} [TopologicalSpace E]
    (f : EuclideanSpace ℝ (Fin 3) → E) :
    AEStronglyMeasurable (fun p ↦ f (massShellBoostMap hm Λ p)) volume ↔
      AEStronglyMeasurable f volume := by
  have hdir : ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (g : EuclideanSpace ℝ (Fin 3) → E),
      AEStronglyMeasurable g volume →
        AEStronglyMeasurable (fun p ↦ g (massShellBoostMap hm M p)) volume := by
    intro M g ⟨g₀, hg₀_sm, hg₀_ae⟩
    refine ⟨fun p ↦ g₀ (massShellBoostMap hm M p),
      hg₀_sm.comp_measurable (measurable_massShellBoostMap hm M), ?_⟩
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {p | ¬g (massShellBoostMap hm M p) = g₀ (massShellBoostMap hm M p)} ⊆
        massShellBoostMap hm M⁻¹ '' {q | ¬g q = g₀ q} :=
      fun p hp ↦ ⟨massShellBoostMap hm M p, hp, massShellBoostMap_leftInverse hm M p⟩
    exact measure_mono_null hsub
      (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun p _ ↦
          (hasFDerivAt_massShellBoostMap hm M⁻¹ p).differentiableAt.differentiableWithinAt)
        (ae_iff.mp hg₀_ae))
  refine ⟨fun h ↦ ?_, hdir Λ f⟩
  simpa only [massShellBoostMap_rightInverse] using
    hdir Λ⁻¹ (fun p ↦ f (massShellBoostMap hm Λ p)) h

private theorem massShell_lorentzInv_abs_det_smul {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin 3) → F) (p : EuclideanSpace ℝ (Fin 3)) :
    |(fderiv ℝ (massShellBoostMap hm Λ) p).det| •
        (2 * massShellEnergy m (massShellBoostMap hm Λ p))⁻¹ • f (massShellBoostMap hm Λ p) =
      (2 * massShellEnergy m p)⁻¹ • f (massShellBoostMap hm Λ p) := by
  have hEp := massShellEnergy_pos hm p
  have hEq := massShellEnergy_pos hm (massShellBoostMap hm Λ p)
  rw [det_fderiv_massShellBoostMap hm Λ p, abs_of_pos (div_pos hEq hEp), smul_smul]
  congr 1; field_simp [hEp.ne', hEq.ne']

/-- Integrability equivalence for the Lorentz-invariant mass-shell measure `d³p / (2 E_m(p))`
on an arbitrary real normed space. -/
theorem integrable_massShell_lorentzInv_real_iff {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin 3) → F) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 3) ↦
        (2 * massShellEnergy m q)⁻¹ • f q) volume ↔
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (2 * massShellEnergy m p)⁻¹ • f (massShellBoostMap hm Λ p)) volume := by
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun p _ ↦ (hasFDerivAt_massShellBoostMap hm Λ p).hasFDerivWithinAt)
    (massShellBoostMap_injective hm Λ).injOn
    (fun q : EuclideanSpace ℝ (Fin 3) ↦ (2 * massShellEnergy m q)⁻¹ • f q)
  rw [Set.image_univ, (massShellBoostMap_surjective hm Λ).range_eq,
    integrableOn_univ, integrableOn_univ] at hiff
  exact hiff.trans (integrable_congr (Filter.Eventually.of_forall
    (massShell_lorentzInv_abs_det_smul hm Λ f)))

/-- Lorentz invariance of the mass-shell integral `∫ (2 E_m(p))⁻¹ • f(p) dp` for any
real normed space `F`. -/
theorem integral_massShell_lorentzInv_real {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ q : EuclideanSpace ℝ (Fin 3), (2 * massShellEnergy m q)⁻¹ • f q =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (2 * massShellEnergy m p)⁻¹ • f (massShellBoostMap hm Λ p) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun p _ ↦ (hasFDerivAt_massShellBoostMap hm Λ p).hasFDerivWithinAt)
    (massShellBoostMap_injective hm Λ).injOn
    (fun q : EuclideanSpace ℝ (Fin 3) ↦ (2 * massShellEnergy m q)⁻¹ • f q)
  rw [Set.image_univ, (massShellBoostMap_surjective hm Λ).range_eq,
    setIntegral_univ, setIntegral_univ] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall
    (massShell_lorentzInv_abs_det_smul hm Λ f)))

private theorem ofReal_complex_smul {F : Type*} [AddCommMonoid F] [Module ℂ F]
    [Module ℝ F] [IsScalarTower ℝ ℂ F] (r : ℝ) (x : F) : (r : ℂ) • x = r • x :=
  algebraMap_smul ℂ r x

/-- Integrability equivalence for the Lorentz-invariant mass-shell measure `d³p / (2 E_m(p))`
with complex scalar weights. -/
theorem integrable_massShell_lorentzInv_iff {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * massShellEnergy m q : ℝ)⁻¹ : ℂ) • f q) volume ↔
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * massShellEnergy m p : ℝ)⁻¹ : ℂ) • f (massShellBoostMap hm Λ p)) volume := by
  simpa only [← Complex.ofReal_inv, ofReal_complex_smul] using
    integrable_massShell_lorentzInv_real_iff hm Λ f

/-- **Lorentz invariance of the mass-shell measure `d³p / (2 E_m(p))`**:
`∫ (2 E_m(q))⁻¹ • f(q) dq = ∫ (2 E_m(p))⁻¹ • f(Λ p) dp`. -/
theorem integral_massShell_lorentzInv {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ q : EuclideanSpace ℝ (Fin 3), ((2 * massShellEnergy m q : ℝ)⁻¹ : ℂ) • f q =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        ((2 * massShellEnergy m p : ℝ)⁻¹ : ℂ) • f (massShellBoostMap hm Λ p) := by
  simpa only [← Complex.ofReal_inv, ofReal_complex_smul] using
    integral_massShell_lorentzInv_real hm Λ f

/-- `L²`-norm preservation of the unitary boost factor `√(E_m(Λ⁻¹ p) / E_m(p))` as an
integral of squared norms. -/
theorem integral_norm_sq_sqrt_jac_comp_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ p : EuclideanSpace ℝ (Fin 3),
        ‖((Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) /
            massShellEnergy m p) : ℝ) : ℂ) • f (massShellBoostMap hm Λ⁻¹ p)‖ ^ 2 =
      ∫ q : EuclideanSpace ℝ (Fin 3), ‖f q‖ ^ 2 := by
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun p _ ↦ (hasFDerivAt_massShellBoostMap hm Λ⁻¹ p).hasFDerivWithinAt)
    (massShellBoostMap_injective hm Λ⁻¹).injOn (fun q ↦ ‖f q‖ ^ 2)
  rw [Set.image_univ, (massShellBoostMap_surjective hm Λ⁻¹).range_eq,
    setIntegral_univ, setIntegral_univ] at h
  rw [h]; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hEp := massShellEnergy_pos hm p
  have hEq := massShellEnergy_pos hm (massShellBoostMap hm Λ⁻¹ p)
  rw [ofReal_complex_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_pos hEq hEp).le, det_fderiv_massShellBoostMap hm Λ⁻¹ p,
    abs_of_pos (div_pos hEq hEp), smul_eq_mul]

private theorem aestronglyMeasurable_sqrt_jac_comp_iff {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) /
            massShellEnergy m p) : ℝ) : ℂ) • f (massShellBoostMap hm Λ⁻¹ p)) volume ↔
      AEStronglyMeasurable f volume := by
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
    Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) / massShellEnergy m p)
  have hw : Continuous w :=
    (((continuous_massShellEnergy_euclidean m).comp (continuous_massShellBoostMap hm Λ⁻¹)).div
      (continuous_massShellEnergy_euclidean m) fun p ↦ (massShellEnergy_pos hm p).ne').sqrt
  have hw_pos : ∀ p, 0 < w p := fun p ↦
    Real.sqrt_pos.mpr (div_pos (massShellEnergy_pos hm _) (massShellEnergy_pos hm p))
  simp_rw [ofReal_complex_smul]
  refine ⟨fun h ↦ (aestronglyMeasurable_comp_massShellBoostMap_iff hm Λ⁻¹ f).mp ?_,
    fun hf ↦ hw.measurable.aestronglyMeasurable.smul
      ((aestronglyMeasurable_comp_massShellBoostMap_iff hm Λ⁻¹ f).mpr hf)⟩
  have hinv : (fun p ↦ f (massShellBoostMap hm Λ⁻¹ p)) =
      fun p ↦ (w p)⁻¹ • (w p • f (massShellBoostMap hm Λ⁻¹ p)) :=
    funext fun p ↦ by rw [← mul_smul, inv_mul_cancel₀ (hw_pos p).ne', one_smul]
  exact hinv ▸ hw.measurable.inv.aestronglyMeasurable.smul h

/-- `L²` (`eLpNorm · 2 volume`) invariance under the Lorentz boost with Jacobian square root
`√(E_m(Λ⁻¹ p) / E_m(p))`. -/
theorem eLpNorm_sqrt_jac_comp_massShellBoostMap {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    eLpNorm (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) /
            massShellEnergy m p) : ℝ) : ℂ) • f (massShellBoostMap hm Λ⁻¹ p)) 2 volume =
      eLpNorm f 2 volume := by
  have haesm_iff := aestronglyMeasurable_sqrt_jac_comp_iff hm Λ f
  by_cases hf : AEStronglyMeasurable f volume
  · rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (haesm_iff.mpr hf),
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    congr 1
    have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      MeasurableSet.univ (fun p _ ↦ (hasFDerivAt_massShellBoostMap hm Λ⁻¹ p).hasFDerivWithinAt)
      (massShellBoostMap_injective hm Λ⁻¹).injOn (fun q ↦ ‖f q‖ₑ ^ ((2 : ENNReal).toReal))
    rw [Set.image_univ, (massShellBoostMap_surjective hm Λ⁻¹).range_eq,
      setLIntegral_univ, setLIntegral_univ] at hlint
    rw [hlint]; refine lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hEp := massShellEnergy_pos hm p
    have hEq := massShellEnergy_pos hm (massShellBoostMap hm Λ⁻¹ p)
    rw [ofReal_complex_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), det_fderiv_massShellBoostMap hm Λ⁻¹ p,
      abs_of_pos (div_pos hEq hEp), ENNReal.toReal_ofNat,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (div_pos hEq hEp).le]
  · rw [eLpNorm_of_not_aestronglyMeasurable (fun h ↦ hf (haesm_iff.mp h)),
      eLpNorm_of_not_aestronglyMeasurable hf]

/-- `MemLp · 2` preservation under the Lorentz boost with Jacobian square root
`√(E_m(Λ⁻¹ p) / E_m(p))`. -/
theorem memLp_sqrt_jac_comp_massShellBoostMap_iff {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (f : EuclideanSpace ℝ (Fin 3) → F) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) /
            massShellEnergy m p) : ℝ) : ℂ) • f (massShellBoostMap hm Λ⁻¹ p)) 2 volume ↔
      MemLp f 2 volume := by
  simp only [MemLp, eLpNorm_sqrt_jac_comp_massShellBoostMap]

end Papers.arxiv_2304_11394
