module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Foundations, Toeplitz Symbols, $\beta$-Matrices, Clustering, and Weyl Distribution

This module formalizes under standard Lean axioms the foundational definitions and basic
spectral/analytic properties from Section 2 and the distribution framework of Section 5 of
*The $\beta$ Maps: Strong Clustering and Distribution Results on the Complex Unit Circle*:

- **Fourier coefficients and Toeplitz matrices**: `fourierCoeff`, the $L^1(-\pi, \pi)$ norm bound
  `norm_fourierCoeff_le`, linearity, conjugate-transpose, orthogonality of exponential characters
  `fourierCoeff_exp_int_mul`, the Toeplitz generator `toeplitzGen`, exact entry formulas for
  $T_n(e^{\mathrm{i}\theta})$ and $T_n(e^{-\mathrm{i}\theta})$, characteristic polynomial
  $\det(t I_n - T_n(e^{\mathrm{i}\theta})) = t^n$, Gram matrix diagonal form, and singular values.
- **The $\beta$-matrix family**: canonical basis vectors `stdBasisVec`, all-ones vector `allOnes`,
  geometric vector `betaVec`, complex $\beta$-matrix `betaMatrix` via its rank-one perturbation
  representation and explicit entries, plus the real companion `realBetaMatrix`.
- **Strong and weak eigenvalue and singular-value clustering**: outlier counts
  `eigenOutlierCountPt`, `eigenOutlierCount`, `svOutlierCountPt`, `svOutlierCount` (guarded
  against the empty-set junk value of `Metric.infDist`), `IsClosed` / `ProperSpace` distance
  identifications, unit-circle distance `infDist_sphere_zero_one`, strong/weak clustering predicates
  with $O(1)$ / $o(n)$ characterizations, and non-vacuity checks.
- **Weyl distribution predicates**: `IsWeylEigenDistributed` and `IsWeylSVDistributed`, together
  with the unit-modulus singular-value simplification and check on $T_n(e^{\mathrm{i}\theta})$.

## Main declarations

- `fourierCoeff`, `expPosSymbol`, `expNegSymbol`, `toeplitzGen`,
  `charpoly_toeplitzGen_expPosSymbol`, `singularValues_toEuclideanLin_toeplitzGen_expPosSymbol`.
- `stdBasisVec`, `allOnes`, `betaVec`, `betaMatrix`, `betaMatrix_apply`, `realBetaMatrix`,
  `charpoly_realBetaMatrix_map`.
- `eigenOutlierCountPt`, `eigenOutlierCount`, `IsStronglyClusteredPt`, `IsWeaklyClusteredPt`,
  `IsStronglyClustered`, `IsWeaklyClustered`, `svOutlierCountPt`, `svOutlierCount`,
  `IsStronglySVClusteredPt`, `IsWeaklySVClusteredPt`, `IsStronglySVClustered`,
  `IsWeaklySVClustered`.
- `IsWeylEigenDistributed`, `IsWeylSVDistributed`, `isWeylSVDistributed_one_iff`.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex`:
- `\label{Toeplitz-sequence}`: `fourierCoeff`, `norm_fourierCoeff_le`, `toeplitzGen`,
  `isToeplitz_toeplitzGen`, `toeplitzGen_expPosSymbol_apply`, `toeplitzGen_expNegSymbol_apply`,
  `charpoly_toeplitzGen_expPosSymbol`, `singularValues_toEuclideanLin_toeplitzGen_expPosSymbol`.
- `\label{Beta-mat-seq}`, `\label{Bn explicit}`: `stdBasisVec`, `allOnes`,
  `betaVec`, `betaMatrix`, `betaMatrix_apply`, `betaMatrix_apply_zero_row`,
  `betaMatrix_apply_subdiag`, `betaMatrix_apply_other`, `realBetaMatrix`.
- `\label{def:cluster}`: `eigenOutlierCountPt`, `eigenOutlierCount`, `IsStronglyClusteredPt`,
  `IsWeaklyClusteredPt`, `IsStronglyClustered`, `IsWeaklyClustered`, `svOutlierCountPt`,
  `svOutlierCount`, `IsStronglySVClusteredPt`, `IsWeaklySVClusteredPt`,
  `IsStronglySVClustered`, `IsWeaklySVClustered`.
- `\label{Weyl-distributions}`, `\label{Obs-Weyl1}`: `IsWeylEigenDistributed`,
  `IsWeylSVDistributed`, `isWeylSVDistributed_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open Filter MeasureTheory
open scoped Topology Matrix

/-! ### 1. Fourier Coefficients and Toeplitz Matrices -/

section FourierAndToeplitz

/-- The `k`-th complex Fourier coefficient of a symbol `f : ℝ → ℂ` on `(-π, π)`:
`(1 / (2 π)) ∫_{-π}^{π} f(θ) e^{-i k θ} dθ`. -/
def fourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (-Real.pi)..Real.pi, f θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_def (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff f k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, f θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) :=
  rfl

private lemma continuous_exp_neg_int_mul (k : ℤ) :
    Continuous (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by
  fun_prop

private lemma norm_exp_neg_int_mul (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (k : ℂ) * (θ : ℂ) = (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_inv_two_pi_complex :
    ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [one_div, norm_inv]
  have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_of_nonneg hpi.le, one_div]

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    have hne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hint : ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((Complex.I * (m : ℂ)) * (θ : ℂ)) =
        (Complex.exp ((Complex.I * (m : ℂ)) * (Real.pi : ℂ)) -
          Complex.exp ((Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ))) /
            (Complex.I * (m : ℂ)) :=
      integral_exp_mul_complex hne
    simp_rw [mul_assoc] at hint ⊢
    rw [hint]
    have hexp : Complex.exp (Complex.I * ((m : ℂ) * (Real.pi : ℂ))) =
        Complex.exp (Complex.I * ((m : ℂ) * ((-Real.pi : ℝ) : ℂ))) := by
      have harg : Complex.I * ((m : ℂ) * (Real.pi : ℂ)) =
          Complex.I * ((m : ℂ) * ((-Real.pi : ℝ) : ℂ)) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self, zero_div]

/-- Standard `L¹(-π, π)` bound for Fourier coefficients:
`‖fourierCoeff f k‖ ≤ (1 / (2 π)) ∫_{-π}^{π} ‖f(θ)‖ dθ`. -/
theorem norm_fourierCoeff_le {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi) (k : ℤ) :
    ‖fourierCoeff f k‖ ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, ‖f θ‖ := by
  rw [fourierCoeff_def, norm_mul, norm_inv_two_pi_complex]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ hf.norm
  exact Eventually.of_forall fun θ _ ↦ by
    rw [norm_mul, norm_exp_neg_int_mul, mul_one]

/-- Additivity of Fourier coefficients for `L¹(-π, π)` symbols. -/
theorem fourierCoeff_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeff (fun θ ↦ f θ + g θ) k = fourierCoeff f k + fourierCoeff g k := by
  simp only [fourierCoeff_def, add_mul]
  have hf' := hf.mul_continuousOn (continuous_exp_neg_int_mul k).continuousOn
  have hg' := hg.mul_continuousOn (continuous_exp_neg_int_mul k).continuousOn
  rw [intervalIntegral.integral_add hf' hg', mul_add]

/-- Complex scalar homogeneity of Fourier coefficients for `L¹(-π, π)` symbols. -/
theorem fourierCoeff_smul (c : ℂ) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeff (fun θ ↦ c * f θ) k = c * fourierCoeff f k := by
  rw [fourierCoeff_def, fourierCoeff_def]
  have hmul :
      (∫ θ in (-Real.pi)..Real.pi,
        (c * f θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      c * ∫ θ in (-Real.pi)..Real.pi,
        f θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    simp_rw [mul_assoc c]
    have hf' := hf.mul_continuousOn (continuous_exp_neg_int_mul k).continuousOn
    simpa only [smul_eq_mul] using hf'.integral_smul c
  rw [hmul]
  ring

/-- Fourier coefficients of exponential characters `θ ↦ e^{i m θ}` vanish except at `k = m`. -/
theorem fourierCoeff_exp_int_mul (m k : ℤ) :
    fourierCoeff (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) k =
      if k = m then 1 else 0 := by
  rw [fourierCoeff_def]
  have hint :
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (θ : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hint, integral_exp_int_mul_I]
  split_ifs with hkm hmk
  · have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact_mod_cast this.ne'
    exact one_div_mul_cancel hpi
  · omega
  · omega
  · rw [mul_zero]

/-- Fourier coefficients of a constant function `θ ↦ c`. -/
@[simp] theorem fourierCoeff_const (c : ℂ) (k : ℤ) :
    fourierCoeff (fun _ ↦ c) k = if k = 0 then c else 0 := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ)).intervalIntegrable (-Real.pi) Real.pi
  have hfun : (fun _ : ℝ ↦ c) = (fun θ : ℝ ↦ c * (1 : ℂ)) := by ext θ; rw [mul_one]
  rw [hfun, fourierCoeff_smul c h1]
  have hexp : (fun _ : ℝ ↦ (1 : ℂ)) =
      (fun θ : ℝ ↦ Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ))) := by
    ext θ; simp
  rw [hexp, fourierCoeff_exp_int_mul]
  split_ifs <;> simp

/-- The forward shift symbol `θ ↦ e^{i θ}` on `(-π, π)`. -/
def expPosSymbol : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))

/-- Definitional unfolding of `expPosSymbol`. -/
theorem expPosSymbol_def :
    expPosSymbol = fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) := rfl

/-- Pointwise evaluation of `expPosSymbol`. -/
@[simp, grind =] theorem expPosSymbol_apply (θ : ℝ) :
    expPosSymbol θ = Complex.exp (Complex.I * (θ : ℂ)) := rfl

/-- The backward shift symbol `θ ↦ e^{-i θ}` on `(-π, π)`. -/
def expNegSymbol : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (θ : ℂ))

/-- Definitional unfolding of `expNegSymbol`. -/
theorem expNegSymbol_def :
    expNegSymbol = fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ)) := rfl

/-- Pointwise evaluation of `expNegSymbol`. -/
@[simp, grind =] theorem expNegSymbol_apply (θ : ℝ) :
    expNegSymbol θ = Complex.exp (-Complex.I * (θ : ℂ)) := rfl

/-- Continuity of `expPosSymbol`. -/
theorem continuous_expPosSymbol : Continuous expPosSymbol := by
  rw [expPosSymbol_def]; fun_prop

/-- Continuity of `expNegSymbol`. -/
theorem continuous_expNegSymbol : Continuous expNegSymbol := by
  rw [expNegSymbol_def]; fun_prop

/-- Interval integrability of `expPosSymbol` on `(-π, π)`. -/
theorem intervalIntegrable_expPosSymbol :
    IntervalIntegrable expPosSymbol MeasureTheory.volume (-Real.pi) Real.pi :=
  continuous_expPosSymbol.intervalIntegrable (-Real.pi) Real.pi

/-- Interval integrability of `expNegSymbol` on `(-π, π)`. -/
theorem intervalIntegrable_expNegSymbol :
    IntervalIntegrable expNegSymbol MeasureTheory.volume (-Real.pi) Real.pi :=
  continuous_expNegSymbol.intervalIntegrable (-Real.pi) Real.pi

/-- Pointwise conjugation exchanges `expPosSymbol` and `expNegSymbol`. -/
theorem star_expPosSymbol (θ : ℝ) : star (expPosSymbol θ) = expNegSymbol θ := by
  rw [expPosSymbol_apply, expNegSymbol_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]

/-- Pointwise conjugation exchanges `expNegSymbol` and `expPosSymbol`. -/
theorem star_expNegSymbol (θ : ℝ) : star (expNegSymbol θ) = expPosSymbol θ := by
  rw [← star_expPosSymbol, star_star]

/-- Fourier coefficients of `expPosSymbol` equal `1` at `k = 1` and `0` elsewhere. -/
@[simp] theorem fourierCoeff_expPosSymbol (k : ℤ) :
    fourierCoeff expPosSymbol k = if k = 1 then 1 else 0 := by
  have hfun : expPosSymbol =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ; simp [expPosSymbol_apply]
  rw [hfun, fourierCoeff_exp_int_mul]

/-- Fourier coefficients of `expNegSymbol` equal `1` at `k = -1` and `0` elsewhere. -/
@[simp] theorem fourierCoeff_expNegSymbol (k : ℤ) :
    fourierCoeff expNegSymbol k = if k = -1 then 1 else 0 := by
  have hfun : expNegSymbol =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ; simp [expNegSymbol_apply]
  rw [hfun, fourierCoeff_exp_int_mul]

/-- The `n × n` Toeplitz matrix `T_n(f)` generated by `f : ℝ → ℂ`, with `(s, t)` entry
equal to the `(s - t)`-th Fourier coefficient `fourierCoeff f (s - t)`. -/
def toeplitzGen (f : ℝ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun s t ↦ fourierCoeff f ((s : ℤ) - (t : ℤ))

/-- Definitional unfolding of `toeplitzGen`. -/
theorem toeplitzGen_def (f : ℝ → ℂ) (n : ℕ) :
    toeplitzGen f n = Matrix.of (fun s t : Fin n ↦ fourierCoeff f ((s : ℤ) - (t : ℤ))) := rfl

/-- Entry formula for `toeplitzGen`. -/
@[simp, grind =] theorem toeplitzGen_apply (f : ℝ → ℂ) (n : ℕ) (s t : Fin n) :
    toeplitzGen f n s t = fourierCoeff f ((s : ℤ) - (t : ℤ)) := rfl

/-- Every `toeplitzGen f n` is a Toeplitz matrix. -/
theorem isToeplitz_toeplitzGen (f : ℝ → ℂ) (n : ℕ) : (toeplitzGen f n).IsToeplitz := by
  rw [Matrix.isToeplitz_def]
  intro i j i' j' h
  rw [toeplitzGen_apply, toeplitzGen_apply, h]

/-- Additivity of `toeplitzGen` in `L¹(-π, π)` symbols. -/
theorem toeplitzGen_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi) (n : ℕ) :
    toeplitzGen (fun θ ↦ f θ + g θ) n = toeplitzGen f n + toeplitzGen g n := by
  ext s t
  simp [fourierCoeff_add hf hg]

/-- Scalar homogeneity of `toeplitzGen` in `L¹(-π, π)` symbols. -/
theorem toeplitzGen_smul (c : ℂ) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi) (n : ℕ) :
    toeplitzGen (fun θ ↦ c * f θ) n = c • toeplitzGen f n := by
  ext s t
  simp [fourierCoeff_smul c hf]

/-- Conjugate-transpose identity `(T_n(f))ᴴ = T_n(star ∘ f)` for `L¹(-π, π)` symbols. -/
theorem toeplitzGen_conjTranspose {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi) (n : ℕ) :
    (toeplitzGen f n)ᴴ = toeplitzGen (fun θ ↦ star (f θ)) n := by
  ext s t
  rw [Matrix.conjTranspose_apply, toeplitzGen_apply, toeplitzGen_apply, fourierCoeff_def,
    fourierCoeff_def, Complex.star_def, map_mul]
  have hpre : (starRingEnd ℂ) (1 / (2 * Real.pi : ℂ)) = 1 / (2 * Real.pi : ℂ) := by
    have hcast : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast, Complex.conj_ofReal]
  rw [hpre]
  congr 1
  have hint := hf.mul_continuousOn (continuous_exp_neg_int_mul ((t : ℤ) - (s : ℤ))).continuousOn
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [map_mul]
  congr 1
  simp only [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    map_intCast]
  congr 1
  push_cast
  ring

/-- `T_n(e^{i θ})` is the subdiagonal shift matrix with `1` at `(s, t)` iff `s = t + 1`. -/
theorem toeplitzGen_expPosSymbol_apply (n : ℕ) (s t : Fin n) :
    toeplitzGen expPosSymbol n s t = if (s : ℕ) = (t : ℕ) + 1 then 1 else 0 := by
  rw [toeplitzGen_apply, fourierCoeff_expPosSymbol]
  have hiff : (s : ℤ) - (t : ℤ) = 1 ↔ (s : ℕ) = (t : ℕ) + 1 := by omega
  simp [hiff]

/-- `T_n(e^{-i θ})` is the superdiagonal shift matrix with `1` at `(s, t)` iff `t = s + 1`. -/
theorem toeplitzGen_expNegSymbol_apply (n : ℕ) (s t : Fin n) :
    toeplitzGen expNegSymbol n s t = if (t : ℕ) = (s : ℕ) + 1 then 1 else 0 := by
  rw [toeplitzGen_apply, fourierCoeff_expNegSymbol]
  have hiff : (s : ℤ) - (t : ℤ) = -1 ↔ (t : ℕ) = (s : ℕ) + 1 := by omega
  simp [hiff]

/-- Conjugate transpose of `T_n(e^{i θ})` is `T_n(e^{-i θ})`. -/
@[simp] theorem toeplitzGen_expPosSymbol_conjTranspose (n : ℕ) :
    (toeplitzGen expPosSymbol n)ᴴ = toeplitzGen expNegSymbol n := by
  rw [toeplitzGen_conjTranspose intervalIntegrable_expPosSymbol]
  congr 1
  ext θ
  exact star_expPosSymbol θ

/-- Transpose of `T_n(e^{i θ})` is `T_n(e^{-i θ})`. -/
@[simp] theorem toeplitzGen_expPosSymbol_transpose (n : ℕ) :
    (toeplitzGen expPosSymbol n)ᵀ = toeplitzGen expNegSymbol n := by
  ext s t
  rw [Matrix.transpose_apply, toeplitzGen_expPosSymbol_apply, toeplitzGen_expNegSymbol_apply]

/-- Characteristic polynomial of `T_n(e^{i θ})` equals `X ^ n`. -/
theorem charpoly_toeplitzGen_expPosSymbol (n : ℕ) :
    (toeplitzGen expPosSymbol n).charpoly = Polynomial.X ^ n := by
  rw [← Matrix.charpoly_transpose, toeplitzGen_expPosSymbol_transpose]
  have htri : (toeplitzGen expNegSymbol n).IsUpperTriangular := by
    intro i j hij
    rw [toeplitzGen_expNegSymbol_apply]
    split_ifs with h
    · exfalso; dsimp at hij; omega
    · rfl
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  have hdiag : ∀ i : Fin n, (Polynomial.X - Polynomial.C (toeplitzGen expNegSymbol n i i)) =
      Polynomial.X := fun i ↦ by
    rw [toeplitzGen_expNegSymbol_apply]
    split_ifs with h
    · exfalso; omega
    · simp
  simp_rw [hdiag]
  simp

/-- All eigenvalues of `T_n(e^{i θ})` equal zero. -/
theorem mem_roots_charpoly_toeplitzGen_expPosSymbol {n : ℕ} {z : ℂ}
    (hz : z ∈ (toeplitzGen expPosSymbol n).charpoly.roots) : z = 0 := by
  rw [charpoly_toeplitzGen_expPosSymbol] at hz
  exact (by simpa using hz : ¬n = 0 ∧ z = 0).2

/-- The Gram matrix `T_n(e^{i θ})ᴴ * T_n(e^{i θ})` is diagonal with `1` on the first `n - 1`
indices and `0` at the last index. -/
theorem conjTranspose_mul_toeplitzGen_expPosSymbol_eq_diagonal (n : ℕ) :
    (toeplitzGen expPosSymbol n)ᴴ * toeplitzGen expPosSymbol n =
      Matrix.diagonal (fun j : Fin n ↦ if (j : ℕ) + 1 < n then (1 : ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hterm : ∀ k : Fin n,
      (toeplitzGen expPosSymbol n)ᴴ i k * toeplitzGen expPosSymbol n k j =
        if (k : ℕ) = (i : ℕ) + 1 ∧ (k : ℕ) = (j : ℕ) + 1 then 1 else 0 := fun k ↦ by
    rw [Matrix.conjTranspose_apply, toeplitzGen_expPosSymbol_apply,
      toeplitzGen_expPosSymbol_apply]
    split_ifs <;> simp_all
    omega
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) + 1 < n
    · simp only [↓reduceIte, hi]
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
      · simp
      · intro k _ hk
        have hkne : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hk (Fin.ext (by dsimp; exact heq))
        simp [hkne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [↓reduceIte, hi]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hklt : (k : ℕ) < n := k.isLt
      split_ifs with h
      · exfalso; omega
      · rfl
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    split_ifs with h
    · exfalso; omega
    · rfl

/-- Off-diagonal entries of `T_n(e^{i θ})ᴴ * T_n(e^{i θ})` vanish. -/
theorem conjTranspose_mul_toeplitzGen_expPosSymbol_apply_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ((toeplitzGen expPosSymbol n)ᴴ * toeplitzGen expPosSymbol n) i j = 0 := by
  rw [conjTranspose_mul_toeplitzGen_expPosSymbol_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Diagonal entries of `T_n(e^{i θ})ᴴ * T_n(e^{i θ})` equal `1` for `j + 1 < n`. -/
theorem conjTranspose_mul_toeplitzGen_expPosSymbol_apply_diag_lt {n : ℕ} {j : Fin n}
    (hj : (j : ℕ) + 1 < n) :
    ((toeplitzGen expPosSymbol n)ᴴ * toeplitzGen expPosSymbol n) j j = 1 := by
  rw [conjTranspose_mul_toeplitzGen_expPosSymbol_eq_diagonal, Matrix.diagonal_apply_eq]
  simp [hj]

/-- The last diagonal entry of `T_n(e^{i θ})ᴴ * T_n(e^{i θ})` equals `0` for `n ≥ 1`. -/
theorem conjTranspose_mul_toeplitzGen_expPosSymbol_apply_last {n : ℕ} {j : Fin n}
    (hj : (j : ℕ) = n - 1) :
    ((toeplitzGen expPosSymbol n)ᴴ * toeplitzGen expPosSymbol n) j j = 0 := by
  rw [conjTranspose_mul_toeplitzGen_expPosSymbol_eq_diagonal, Matrix.diagonal_apply_eq]
  split_ifs with h
  · exfalso; omega
  · rfl

/-- Exact singular values of `T_n(e^{i θ})`: `1` for `i + 1 < n` and `0` otherwise. -/
theorem singularValues_toEuclideanLin_toeplitzGen_expPosSymbol (n i : ℕ) :
    (Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)).singularValues i =
      if i + 1 < n then 1 else 0 := by
  let d : Fin n → ℂ := fun j ↦ if (j : ℕ) + 1 < n then 1 else 0
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hnorm_eq : ∀ x : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (toeplitzGen expPosSymbol n) x‖ =
        ‖Matrix.toEuclideanLin D x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply]
    cases n with
    | zero => simp
    | succ m =>
      have hlhs : ∀ k : Fin (m + 1),
          ‖(toeplitzGen expPosSymbol (m + 1) *ᵥ x.ofLp) k‖ ^ 2 =
            if h : (k : ℕ) = 0 then 0 else ‖x.ofLp ⟨(k : ℕ) - 1, by omega⟩‖ ^ 2 := by
        intro k
        simp only [Matrix.mulVec, dotProduct]
        split_ifs with hk
        · have hzero : ∀ j : Fin (m + 1),
              toeplitzGen expPosSymbol (m + 1) k j * x.ofLp j = 0 := fun j ↦ by
            rw [toeplitzGen_expPosSymbol_apply]
            split_ifs with h
            · exfalso; omega
            · exact zero_mul _
          simp_rw [hzero]
          simp
        · have hsum : (∑ j : Fin (m + 1),
              toeplitzGen expPosSymbol (m + 1) k j * x.ofLp j) =
              x.ofLp ⟨(k : ℕ) - 1, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩]
            · rw [toeplitzGen_expPosSymbol_apply]
              split_ifs with h
              · exact one_mul _
              · exfalso; dsimp at h; omega
            · intro j _ hj
              have hne : (j : ℕ) ≠ (k : ℕ) - 1 := fun heq ↦ hj (Fin.ext (by dsimp; exact heq))
              rw [toeplitzGen_expPosSymbol_apply]
              split_ifs with h
              · exfalso; omega
              · exact zero_mul _
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hsum]
      have hrhs : ∀ j : Fin (m + 1),
          ‖(D *ᵥ x.ofLp) j‖ ^ 2 =
            if (j : ℕ) + 1 < m + 1 then ‖x.ofLp j‖ ^ 2 else 0 := fun j ↦ by
        simp only [D, Matrix.mulVec_diagonal, d]
        split_ifs <;> simp
      simp_rw [hlhs, hrhs]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, add_tsub_cancel_right,
        Fin.val_castSucc, Fin.val_last]
      have hcast : ∀ k : Fin m, (k : ℕ) + 1 < m + 1 := fun k ↦ by omega
      simp [hcast]
      rfl
  rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq]
  by_cases hi : i < n
  · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have hanti : Antitone (fun k : Fin n ↦ ‖d (Equiv.refl (Fin n) k)‖) := by
      intro a b hab
      have hab' : (a : ℕ) ≤ b := hab
      dsimp only [Equiv.refl_apply, d]
      split_ifs
      · exact le_rfl
      · exfalso; omega
      · simp
      · exact le_rfl
    have hsv := Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin n) ℂ) d (Equiv.refl (Fin n)) hanti ⟨i, hi⟩
    dsimp only [Equiv.refl_apply, d] at hsv
    convert hsv using 1
    split_ifs <;> simp
  · have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ i := by
      rw [finrank_euclideanSpace_fin]
      exact not_lt.mp hi
    rw [LinearMap.singularValues_of_finrank_le _ hle]
    split_ifs with h
    · exfalso; omega
    · rfl

/-- For `n ≥ 1`, the first `n - 1` singular values of `T_n(e^{i θ})` equal `1`. -/
theorem singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_lt {n i : ℕ} (hi : i < n - 1) :
    (Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)).singularValues i = 1 := by
  rw [singularValues_toEuclideanLin_toeplitzGen_expPosSymbol]
  split_ifs with h
  · rfl
  · exfalso; omega

/-- For `n ≥ 1`, the remaining singular values (`i ≥ n - 1`) of `T_n(e^{i θ})` equal `0`. -/
theorem singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_ge {n i : ℕ} (hn : 1 ≤ n)
    (hi : n - 1 ≤ i) :
    (Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)).singularValues i = 0 := by
  rw [singularValues_toEuclideanLin_toeplitzGen_expPosSymbol]
  split_ifs with h
  · exfalso; omega
  · rfl

/-- For `n ≥ 1`, the singular values of `T_n(e^{i θ})` equal `1` for `i < n - 1` and `0` for
`i ≥ n - 1`. -/
theorem singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_eq_ite_sub {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ) :
    (Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)).singularValues i =
      if i < n - 1 then 1 else 0 := by
  split_ifs with hi
  · exact singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_lt hi
  · exact singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_ge hn (not_lt.mp hi)

end FourierAndToeplitz

/-! ### 2. The $\beta$-Matrix Sequence -/

section BetaMatrix

/-- Standard basis vector `e_{k+1}` of length `n` (zero-indexed at `k : ℕ`), with entry `1` at
coordinate `(i : ℕ) = k` and `0` elsewhere. -/
def stdBasisVec (R : Type*) [Zero R] [One R] (n k : ℕ) : Fin n → R :=
  fun i ↦ if (i : ℕ) = k then 1 else 0

/-- Definitional unfolding of `stdBasisVec`. -/
theorem stdBasisVec_def (R : Type*) [Zero R] [One R] (n k : ℕ) :
    stdBasisVec R n k = fun i : Fin n ↦ if (i : ℕ) = k then 1 else 0 := rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp, grind =] theorem stdBasisVec_apply (R : Type*) [Zero R] [One R] (n k : ℕ) (i : Fin n) :
    stdBasisVec R n k i = if (i : ℕ) = k then 1 else 0 := rfl

/-- When `k < n`, `stdBasisVec R n k` agrees with `Pi.single ⟨k, hk⟩ 1`. -/
theorem stdBasisVec_eq_pi_single (R : Type*) [Zero R] [One R] {n k : ℕ} (hk : k < n) :
    stdBasisVec R n k = Pi.single (⟨k, hk⟩ : Fin n) (1 : R) := by
  ext i
  rw [stdBasisVec_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1
  · rfl

/-- The all-ones vector `e` of length `n`. -/
def allOnes (R : Type*) [One R] (n : ℕ) : Fin n → R := fun _ ↦ 1

/-- Definitional unfolding of `allOnes`. -/
theorem allOnes_def (R : Type*) [One R] (n : ℕ) : allOnes R n = fun _ : Fin n ↦ 1 := rfl

/-- Coordinate evaluation of `allOnes`. -/
@[simp, grind =] theorem allOnes_apply (R : Type*) [One R] (n : ℕ) (i : Fin n) :
    allOnes R n i = 1 := rfl

/-- Decomposition of the all-ones vector as the sum of canonical basis vectors. -/
theorem allOnes_eq_sum_stdBasisVec (R : Type*) [AddCommMonoid R] [One R] (n : ℕ) :
    allOnes R n = ∑ k ∈ Finset.range n, stdBasisVec R n k := by
  ext i
  rw [allOnes_apply, Finset.sum_apply]
  simp only [stdBasisVec_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact absurd (Finset.mem_range.mpr i.isLt) h

/-- The geometric vector `v ∈ ℂⁿ` with `j`-th entry `(β⁻¹)^{j+1}` (zero-indexed). -/
def betaVec (β : ℂ) (n : ℕ) : Fin n → ℂ := fun j ↦ (β⁻¹) ^ ((j : ℕ) + 1)

/-- Definitional unfolding of `betaVec`. -/
theorem betaVec_def (β : ℂ) (n : ℕ) :
    betaVec β n = fun j : Fin n ↦ (β⁻¹) ^ ((j : ℕ) + 1) := rfl

/-- Coordinate evaluation of `betaVec`. -/
@[simp, grind =] theorem betaVec_apply (β : ℂ) (n : ℕ) (j : Fin n) :
    betaVec β n j = (β⁻¹) ^ ((j : ℕ) + 1) := rfl

/-- Relation `betaVec β n j = β ^ (-(j + 1 : ℤ))`, valid for all `β : ℂ`. -/
theorem betaVec_eq_zpow (β : ℂ) (n : ℕ) (j : Fin n) :
    betaVec β n j = β ^ (-((j : ℕ) + 1 : ℤ)) := by
  have hexp : ((j : ℕ) + 1 : ℤ) = (((j : ℕ) + 1 : ℕ) : ℤ) := by norm_cast
  rw [betaVec_apply, hexp, zpow_neg, zpow_natCast, inv_pow]

/-- The `n × n` $\beta$-matrix `B_n = T_n(e^{i θ}) + (v - e_1) eᵀ` for a complex parameter
`β : ℂ`. -/
def betaMatrix (β : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  toeplitzGen expPosSymbol n + Matrix.vecMulVec (betaVec β n - stdBasisVec ℂ n 0) (allOnes ℂ n)

/-- Definitional unfolding of `betaMatrix`. -/
theorem betaMatrix_def (β : ℂ) (n : ℕ) :
    betaMatrix β n =
      toeplitzGen expPosSymbol n +
        Matrix.vecMulVec (betaVec β n - stdBasisVec ℂ n 0) (allOnes ℂ n) := rfl

/-- Explicit entry formula for `betaMatrix β n`. -/
@[simp, grind =] theorem betaMatrix_apply (β : ℂ) (n : ℕ) (i j : Fin n) :
    betaMatrix β n i j =
      if (i : ℕ) = 0 then β⁻¹ - 1
      else (β⁻¹) ^ ((i : ℕ) + 1) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [betaMatrix_def, Matrix.add_apply, toeplitzGen_expPosSymbol_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, betaVec_apply, stdBasisVec_apply, allOnes_apply, mul_one]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · split_ifs <;> simp [add_comm]

/-- First-row entries of `betaMatrix β n` equal `β⁻¹ - 1`. -/
theorem betaMatrix_apply_zero_row {β : ℂ} {n : ℕ} {i j : Fin n} (hi : (i : ℕ) = 0) :
    betaMatrix β n i j = β⁻¹ - 1 := by
  rw [betaMatrix_apply]
  simp [hi]

/-- Subdiagonal entries of `betaMatrix β n` (`i = j + 1`) equal `(β⁻¹)^{i + 1} + 1`. -/
theorem betaMatrix_apply_subdiag {β : ℂ} {n : ℕ} {i j : Fin n} (hij : (i : ℕ) = (j : ℕ) + 1) :
    betaMatrix β n i j = (β⁻¹) ^ ((i : ℕ) + 1) + 1 := by
  rw [betaMatrix_apply]
  simp [hij]

/-- Remaining entries of `betaMatrix β n` (`i ≠ 0` and `i ≠ j + 1`) equal `(β⁻¹)^{i + 1}`. -/
theorem betaMatrix_apply_other {β : ℂ} {n : ℕ} {i j : Fin n}
    (hi : (i : ℕ) ≠ 0) (hij : (i : ℕ) ≠ (j : ℕ) + 1) :
    betaMatrix β n i j = (β⁻¹) ^ ((i : ℕ) + 1) := by
  rw [betaMatrix_apply]
  simp [hi, hij]

/-- Real `n × n` $\beta$-matrix corresponding to a real parameter `β : ℝ`. -/
def realBetaMatrix (β : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then β⁻¹ - 1
    else (β⁻¹) ^ ((i : ℕ) + 1) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `realBetaMatrix`. -/
theorem realBetaMatrix_def (β : ℝ) (n : ℕ) :
    realBetaMatrix β n = Matrix.of (fun i j : Fin n ↦
      if (i : ℕ) = 0 then β⁻¹ - 1
      else (β⁻¹) ^ ((i : ℕ) + 1) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) := rfl

/-- Entry formula for `realBetaMatrix`. -/
@[simp, grind =] theorem realBetaMatrix_apply (β : ℝ) (n : ℕ) (i j : Fin n) :
    realBetaMatrix β n i j =
      if (i : ℕ) = 0 then β⁻¹ - 1
      else (β⁻¹) ^ ((i : ℕ) + 1) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

/-- Complexifying `realBetaMatrix β n` yields `betaMatrix (β : ℂ) n`. -/
theorem map_realBetaMatrix (β : ℝ) (n : ℕ) :
    (realBetaMatrix β n).map Complex.ofReal = betaMatrix (β : ℂ) n := by
  ext i j
  rw [Matrix.map_apply, realBetaMatrix_apply, betaMatrix_apply]
  split_ifs <;> push_cast <;> rfl

/-- For real `β : ℝ`, entries of `betaMatrix (β : ℂ) n` are coercions of `realBetaMatrix β n`. -/
theorem betaMatrix_ofReal_apply (β : ℝ) (n : ℕ) (i j : Fin n) :
    betaMatrix (β : ℂ) n i j = (realBetaMatrix β n i j : ℂ) := by
  rw [← map_realBetaMatrix, Matrix.map_apply]

/-- For real `β : ℝ`, every entry of `betaMatrix (β : ℂ) n` has zero imaginary part. -/
theorem betaMatrix_ofReal_apply_im (β : ℝ) (n : ℕ) (i j : Fin n) :
    (betaMatrix (β : ℂ) n i j).im = 0 := by
  rw [betaMatrix_ofReal_apply, Complex.ofReal_im]

/-- For real `β : ℝ`, the characteristic polynomial of `betaMatrix (β : ℂ) n` is the base change
of the real characteristic polynomial of `realBetaMatrix β n`. -/
theorem charpoly_realBetaMatrix_map (β : ℝ) (n : ℕ) :
    (realBetaMatrix β n).charpoly.map (algebraMap ℝ ℂ) = (betaMatrix (β : ℂ) n).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1
  exact map_realBetaMatrix β n

end BetaMatrix

/-! ### 3. Strong and Weak Clustering and Weyl Distribution -/

section ClusteringAndWeyl

private lemma forall_mem_lt_dist_iff_lt_infDist {α : Type*} [PseudoMetricSpace α] [ProperSpace α]
    {S : Set α} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (z : α) (ε : ℝ) :
    (∀ w ∈ S, ε < dist z w) ↔ ε < Metric.infDist z S := by
  constructor
  · intro h
    obtain ⟨w, hwS, hdist⟩ := hS_cl.exists_infDist_eq_dist hS_ne z
    rw [hdist]
    exact h w hwS
  · intro h w hwS
    exact lt_of_lt_of_le h (Metric.infDist_le_dist_of_mem hwS)

private lemma nat_eventually_le_iff_exists_forall_le (f : ℕ → ℕ) :
    (∃ M : ℕ, ∀ᶠ n in Filter.atTop, f n ≤ M) ↔ ∃ M : ℕ, ∀ n : ℕ, f n ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
    refine ⟨max M ((Finset.range N).sup f), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.le_sup (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · exact le_trans (hN n (not_lt.mp hn)) (le_max_left _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, Eventually.of_forall hM⟩

private lemma isBigO_nat_cast_one_iff (f : ℕ → ℕ) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (f n : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ M : ℕ, ∀ᶠ n in Filter.atTop, f n ≤ M := by
  rw [Asymptotics.isBigO_one_iff]
  constructor
  · rintro ⟨C, hC⟩
    rw [Filter.eventually_map] at hC
    refine ⟨Nat.ceil (max C 0), hC.mono fun n hn ↦ ?_⟩
    rw [Real.norm_natCast] at hn
    exact Nat.cast_le.mp (hn.trans ((le_max_left C 0).trans (Nat.le_ceil _)))
  · rintro ⟨M, hM⟩
    refine ⟨(M : ℝ), Filter.eventually_map.mpr (hM.mono fun n hn ↦ ?_)⟩
    rw [Real.norm_natCast]
    exact Nat.cast_le.mpr hn

private lemma isLittleO_nat_cast_iff_tendsto (f : ℕ → ℕ) :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ (f n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) ↔
      Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  refine Asymptotics.isLittleO_iff_tendsto' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
  exact absurd h0 (by positivity)

private lemma isLittleO_one_nat_cast :
    Asymptotics.IsLittleO Filter.atTop (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_one_left_iff]
  simpa only [Real.norm_natCast] using tendsto_natCast_atTop_atTop

/-- Number of eigenvalues of `A` (with algebraic multiplicity) at distance strictly greater than
`ε` from a point `s : ℂ`. -/
def eigenOutlierCountPt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (ε : ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ ε < dist z s) (Classical.decPred _) A.charpoly.roots

/-- Definitional unfolding of `eigenOutlierCountPt`. -/
theorem eigenOutlierCountPt_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (ε : ℝ) :
    eigenOutlierCountPt A s ε = A.charpoly.roots.countP (fun z ↦ ε < dist z s) :=
  Multiset.countP_congr rfl fun _ _ ↦ rfl

/-- Number of eigenvalues of `A` (with algebraic multiplicity) at distance strictly greater than
`ε` from every point of `S : Set ℂ`. Notice that `S = ∅` gives all eigenvalues (`n`). -/
def eigenOutlierCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) (ε : ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ ∀ w ∈ S, ε < dist z w) (Classical.decPred _) A.charpoly.roots

/-- Definitional unfolding of `eigenOutlierCount`. -/
theorem eigenOutlierCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) (ε : ℝ)
    [inst : DecidablePred (fun z ↦ ∀ w ∈ S, ε < dist z w)] :
    eigenOutlierCount A S ε = A.charpoly.roots.countP (fun z ↦ ∀ w ∈ S, ε < dist z w) := by
  dsimp only [eigenOutlierCount]
  exact @Multiset.countP_congr ℂ A.charpoly.roots A.charpoly.roots rfl _ _
    (Classical.decPred _) inst fun _ _ ↦ rfl

/-- At a singleton `{s}`, `eigenOutlierCount` reduces to `eigenOutlierCountPt`. -/
@[simp, grind =] theorem eigenOutlierCount_singleton {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (ε : ℝ) :
    eigenOutlierCount A {s} ε = eigenOutlierCountPt A s ε := by
  classical
  rw [eigenOutlierCount_def, eigenOutlierCountPt_def]
  exact Multiset.countP_congr rfl fun z _ ↦ propext (by simp)

/-- On the empty set, every eigenvalue is an outlier, so `eigenOutlierCount A ∅ ε = n`. -/
@[simp, grind =] theorem eigenOutlierCount_empty {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    eigenOutlierCount A ∅ ε = n := by
  classical
  rw [eigenOutlierCount_def]
  have htrue : A.charpoly.roots.countP (fun z ↦ ∀ w ∈ (∅ : Set ℂ), ε < dist z w) =
      A.charpoly.roots.card := by
    rw [Multiset.countP_eq_card]
    intro z _ w hw
    exact False.elim hw
  rw [htrue, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Upper bound `eigenOutlierCountPt A s ε ≤ n`. -/
theorem eigenOutlierCountPt_le_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (ε : ℝ) :
    eigenOutlierCountPt A s ε ≤ n := by
  rw [eigenOutlierCountPt_def]
  refine (Multiset.countP_le_card _ _).trans_eq ?_
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Upper bound `eigenOutlierCount A S ε ≤ n`. -/
theorem eigenOutlierCount_le_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) (ε : ℝ) :
    eigenOutlierCount A S ε ≤ n := by
  classical
  rw [eigenOutlierCount_def]
  refine (Multiset.countP_le_card _ _).trans_eq ?_
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Vanishing of `eigenOutlierCountPt A s ε` means all eigenvalues lie within `ε` of `s`. -/
theorem eigenOutlierCountPt_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (ε : ℝ) :
    eigenOutlierCountPt A s ε = 0 ↔ ∀ z ∈ A.charpoly.roots, dist z s ≤ ε := by
  rw [eigenOutlierCountPt_def, Multiset.countP_eq_zero]
  simp

/-- Vanishing of `eigenOutlierCount A S ε` means every eigenvalue lies within `ε` of `S`. -/
theorem eigenOutlierCount_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) (ε : ℝ) :
    eigenOutlierCount A S ε = 0 ↔ ∀ z ∈ A.charpoly.roots, ∃ w ∈ S, dist z w ≤ ε := by
  classical
  rw [eigenOutlierCount_def, Multiset.countP_eq_zero]
  simp

/-- For a nonempty closed set `S ⊆ ℂ`, `eigenOutlierCount` agrees with the `Metric.infDist`
count. -/
theorem eigenOutlierCount_eq_countP_infDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {S : Set ℂ}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (ε : ℝ) :
    eigenOutlierCount A S ε = A.charpoly.roots.countP (fun z ↦ ε < Metric.infDist z S) := by
  classical
  rw [eigenOutlierCount_def]
  exact Multiset.countP_congr rfl fun z _ ↦
    propext (forall_mem_lt_dist_iff_lt_infDist hS_ne hS_cl z ε)

/-- Exact distance from `z : ℂ` to the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem infDist_sphere_zero_one (z : ℂ) :
    Metric.infDist z (Metric.sphere (0 : ℂ) 1) = |‖z‖ - 1| := by
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun w hw ↦ ?_)
  · by_cases hz : z = 0
    · subst hz
      refine (Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) (y := (1 : ℂ)) (by simp)).trans_eq ?_
      simp
    · let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hw : w ∈ Metric.sphere (0 : ℂ) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, w, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ hnorm]
      refine (Metric.infDist_le_dist_of_mem hw).trans_eq ?_
      rw [Complex.dist_eq]
      have hdiff : z - w = (((1 - ‖z‖⁻¹ : ℝ) : ℂ)) * z := by
        dsimp only [w]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |1 - ‖z‖⁻¹| * ‖z‖
          = |1 - ‖z‖⁻¹| * |‖z‖| := by rw [abs_of_pos (norm_pos_iff.mpr hz)]
        _ = |(1 - ‖z‖⁻¹) * ‖z‖| := (abs_mul _ _).symm
        _ = |‖z‖ - 1| := by
            congr 1; rw [sub_mul, one_mul, inv_mul_cancel₀ hnorm]
  · rw [Metric.mem_sphere, dist_zero_right] at hw
    rw [← hw, Complex.dist_eq]
    exact abs_norm_sub_norm_le z w

/-- Distance to the unit circle exceeds `ε` iff `ε < |‖z‖ - 1|`. -/
theorem forall_mem_sphere_zero_one_lt_dist_iff {z : ℂ} {ε : ℝ} :
    (∀ w ∈ Metric.sphere (0 : ℂ) 1, ε < dist z w) ↔ ε < |‖z‖ - 1| := by
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  rw [forall_mem_lt_dist_iff_lt_infDist hne Metric.isClosed_sphere z ε, infDist_sphere_zero_one]

/-- Outlier count relative to the complex unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem eigenOutlierCount_sphere_zero_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    eigenOutlierCount A (Metric.sphere (0 : ℂ) 1) ε =
      A.charpoly.roots.countP (fun z ↦ ε < |‖z‖ - 1|) := by
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  rw [eigenOutlierCount_eq_countP_infDist A hne Metric.isClosed_sphere]
  exact Multiset.countP_congr rfl fun z _ ↦ propext (by rw [infDist_sphere_zero_one])

/-- Strong eigenvalue clustering of a matrix-sequence `{X_n}` at a point `s : ℂ` (`O(1)`
outliers outside every `ε`-neighborhood). -/
def IsStronglyClusteredPt (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) : Prop :=
  ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ (eigenOutlierCountPt (X n) s ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))

/-- Definitional unfolding of `IsStronglyClusteredPt`. -/
theorem isStronglyClusteredPt_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsStronglyClusteredPt X s ↔ ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (eigenOutlierCountPt (X n) s ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) :=
  Iff.rfl

/-- Weak eigenvalue clustering of a matrix-sequence `{X_n}` at a point `s : ℂ` (`o(n)` outliers
outside every `ε`-neighborhood). -/
def IsWeaklyClusteredPt (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) : Prop :=
  ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ ↦ (eigenOutlierCountPt (X n) s ε : ℝ)) (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `IsWeaklyClusteredPt`. -/
theorem isWeaklyClusteredPt_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsWeaklyClusteredPt X s ↔ ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (eigenOutlierCountPt (X n) s ε : ℝ)) (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

/-- Strong eigenvalue clustering of a matrix-sequence `{X_n}` at a set `S : Set ℂ` (`O(1)`
outliers outside every `ε`-neighborhood). -/
def IsStronglyClustered (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) : Prop :=
  ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ (eigenOutlierCount (X n) S ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))

/-- Definitional unfolding of `IsStronglyClustered`. -/
theorem isStronglyClustered_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) :
    IsStronglyClustered X S ↔ ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (eigenOutlierCount (X n) S ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) :=
  Iff.rfl

/-- Weak eigenvalue clustering of a matrix-sequence `{X_n}` at a set `S : Set ℂ` (`o(n)` outliers
outside every `ε`-neighborhood). -/
def IsWeaklyClustered (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) : Prop :=
  ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ ↦ (eigenOutlierCount (X n) S ε : ℝ)) (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `IsWeaklyClustered`. -/
theorem isWeaklyClustered_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) :
    IsWeaklyClustered X S ↔ ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (eigenOutlierCount (X n) S ε : ℝ)) (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

/-- Strong eigenvalue clustering at `{s}` is equivalent to `IsStronglyClusteredPt X s`. -/
@[simp, grind =] theorem isStronglyClustered_singleton
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsStronglyClustered X {s} ↔ IsStronglyClusteredPt X s := by
  simp [isStronglyClustered_def, isStronglyClusteredPt_def]

/-- Weak eigenvalue clustering at `{s}` is equivalent to `IsWeaklyClusteredPt X s`. -/
@[simp, grind =] theorem isWeaklyClustered_singleton
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsWeaklyClustered X {s} ↔ IsWeaklyClusteredPt X s := by
  simp [isWeaklyClustered_def, isWeaklyClusteredPt_def]

/-- Characterization of `IsStronglyClustered` via eventual uniform outlier bounds. -/
theorem isStronglyClustered_iff_eventually_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) :
    IsStronglyClustered X S ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ᶠ n in Filter.atTop, eigenOutlierCount (X n) S ε ≤ M := by
  rw [isStronglyClustered_def]
  exact forall₂_congr fun ε _ ↦ isBigO_nat_cast_one_iff (fun n ↦ eigenOutlierCount (X n) S ε)

/-- Characterization of `IsStronglyClustered` via global uniform outlier bounds. -/
theorem isStronglyClustered_iff_forall_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) :
    IsStronglyClustered X S ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ n : ℕ, eigenOutlierCount (X n) S ε ≤ M := by
  rw [isStronglyClustered_iff_eventually_le]
  exact forall₂_congr fun ε _ ↦ nat_eventually_le_iff_exists_forall_le _

/-- Characterization of `IsStronglyClusteredPt` via eventual uniform outlier bounds. -/
theorem isStronglyClusteredPt_iff_eventually_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsStronglyClusteredPt X s ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ᶠ n in Filter.atTop, eigenOutlierCountPt (X n) s ε ≤ M := by
  simpa using isStronglyClustered_iff_eventually_le X {s}

/-- Characterization of `IsStronglyClusteredPt` via global uniform outlier bounds. -/
theorem isStronglyClusteredPt_iff_forall_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsStronglyClusteredPt X s ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ n : ℕ, eigenOutlierCountPt (X n) s ε ≤ M := by
  simpa using isStronglyClustered_iff_forall_le X {s}

/-- Characterization of `IsWeaklyClustered` as `eigenOutlierCount (X n) S ε / n → 0`. -/
theorem isWeaklyClustered_iff_tendsto
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) :
    IsWeaklyClustered X S ↔
      ∀ ε > 0, Filter.Tendsto (fun n : ℕ ↦ (eigenOutlierCount (X n) S ε : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
  rw [isWeaklyClustered_def]
  exact forall₂_congr fun ε _ ↦ isLittleO_nat_cast_iff_tendsto _

/-- Characterization of `IsWeaklyClusteredPt` as `eigenOutlierCountPt (X n) s ε / n → 0`. -/
theorem isWeaklyClusteredPt_iff_tendsto
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    IsWeaklyClusteredPt X s ↔
      ∀ ε > 0, Filter.Tendsto (fun n : ℕ ↦ (eigenOutlierCountPt (X n) s ε : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
  simpa using isWeaklyClustered_iff_tendsto X {s}

/-- Strong eigenvalue clustering implies weak eigenvalue clustering. -/
theorem IsStronglyClustered.isWeaklyClustered {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℂ} (hX : IsStronglyClustered X S) : IsWeaklyClustered X S := by
  rw [isWeaklyClustered_def]
  rw [isStronglyClustered_def] at hX
  exact fun ε hε ↦ (hX ε hε).trans_isLittleO isLittleO_one_nat_cast

/-- Strong point eigenvalue clustering implies weak point eigenvalue clustering. -/
theorem IsStronglyClusteredPt.isWeaklyClusteredPt {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ}
    {s : ℂ} (hX : IsStronglyClusteredPt X s) : IsWeaklyClusteredPt X s := by
  rw [← isWeaklyClustered_singleton]
  exact ((isStronglyClustered_singleton X s).mpr hX).isWeaklyClustered

/-- Non-vacuity guard: no matrix-sequence is weakly eigenvalue clustered at the empty set. -/
theorem not_isWeaklyClustered_empty (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsWeaklyClustered X ∅ := by
  rw [isWeaklyClustered_iff_tendsto]
  intro h
  have ht := h 1 one_pos
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (eigenOutlierCount (X n) ∅ 1 : ℝ) / (n : ℝ) = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [eigenOutlierCount_empty]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    ht.congr' hev
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)

/-- Number of singular values of `A` at distance strictly greater than `ε` from `s : ℝ`. -/
def svOutlierCountPt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (ε : ℝ) : ℕ :=
  (@Finset.filter (Fin n)
    (fun i ↦ ε < |(Matrix.toEuclideanLin A).singularValues i - s|)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `svOutlierCountPt`. -/
theorem svOutlierCountPt_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (ε : ℝ) :
    svOutlierCountPt A s ε =
      (Finset.univ.filter
        fun i : Fin n ↦ ε < |(Matrix.toEuclideanLin A).singularValues i - s|).card :=
  rfl

/-- Number of singular values of `A` at distance strictly greater than `ε` from every point of
`S : Set ℝ`. Notice that `S = ∅` gives all singular values (`n`). -/
def svOutlierCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) (ε : ℝ) : ℕ :=
  (@Finset.filter (Fin n)
    (fun i ↦ ∀ w ∈ S, ε < dist ((Matrix.toEuclideanLin A).singularValues i) w)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `svOutlierCount`. -/
theorem svOutlierCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) (ε : ℝ)
    [DecidablePred fun i : Fin n ↦
      ∀ w ∈ S, ε < dist ((Matrix.toEuclideanLin A).singularValues i) w] :
    svOutlierCount A S ε =
      (Finset.univ.filter fun i : Fin n ↦
        ∀ w ∈ S, ε < dist ((Matrix.toEuclideanLin A).singularValues i) w).card := by
  dsimp only [svOutlierCount]
  congr 1
  ext i
  simp

/-- At a singleton `{s}`, `svOutlierCount` reduces to `svOutlierCountPt`. -/
@[simp, grind =] theorem svOutlierCount_singleton {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (ε : ℝ) :
    svOutlierCount A {s} ε = svOutlierCountPt A s ε := by
  classical
  rw [svOutlierCount_def, svOutlierCountPt_def]
  congr 1
  ext i
  simp [Real.dist_eq]

/-- On the empty set, every singular value is an outlier, so `svOutlierCount A ∅ ε = n`. -/
@[simp, grind =] theorem svOutlierCount_empty {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    svOutlierCount A ∅ ε = n := by
  classical
  rw [svOutlierCount_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
      ∀ w ∈ (∅ : Set ℝ), ε < dist ((Matrix.toEuclideanLin A).singularValues i) w) =
      Finset.univ := by
    ext i
    simp
  rw [hfilt, Finset.card_fin]

/-- For a nonempty closed set `S ⊆ ℝ`, `svOutlierCount` agrees with the `Metric.infDist`
filter cardinality. -/
theorem svOutlierCount_eq_card_filter_infDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {S : Set ℝ} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (ε : ℝ) :
    svOutlierCount A S ε =
      (Finset.univ.filter fun i : Fin n ↦
        ε < Metric.infDist ((Matrix.toEuclideanLin A).singularValues i) S).card := by
  classical
  rw [svOutlierCount_def]
  congr 1
  ext i
  simp [forall_mem_lt_dist_iff_lt_infDist hS_ne hS_cl]

/-- Upper bound `svOutlierCountPt A s ε ≤ n`. -/
theorem svOutlierCountPt_le_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (ε : ℝ) :
    svOutlierCountPt A s ε ≤ n := by
  rw [svOutlierCountPt_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Upper bound `svOutlierCount A S ε ≤ n`. -/
theorem svOutlierCount_le_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) (ε : ℝ) :
    svOutlierCount A S ε ≤ n := by
  classical
  rw [svOutlierCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Vanishing of `svOutlierCountPt A s ε` means all singular values lie within `ε` of `s`. -/
theorem svOutlierCountPt_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (ε : ℝ) :
    svOutlierCountPt A s ε = 0 ↔
      ∀ i : Fin n, |(Matrix.toEuclideanLin A).singularValues i - s| ≤ ε := by
  rw [svOutlierCountPt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Vanishing of `svOutlierCount A S ε` means every singular value lies within `ε` of `S`. -/
theorem svOutlierCount_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) (ε : ℝ) :
    svOutlierCount A S ε = 0 ↔
      ∀ i : Fin n, ∃ w ∈ S, dist ((Matrix.toEuclideanLin A).singularValues i) w ≤ ε := by
  classical
  rw [svOutlierCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Strong singular-value clustering of a matrix-sequence `{X_n}` at `s : ℝ` (`O(1)`
outliers outside every `ε`-neighborhood). -/
def IsStronglySVClusteredPt (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : Prop :=
  ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ (svOutlierCountPt (X n) s ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))

/-- Definitional unfolding of `IsStronglySVClusteredPt`. -/
theorem isStronglySVClusteredPt_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsStronglySVClusteredPt X s ↔ ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (svOutlierCountPt (X n) s ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) :=
  Iff.rfl

/-- Weak singular-value clustering of a matrix-sequence `{X_n}` at `s : ℝ` (`o(n)` outliers
outside every `ε`-neighborhood). -/
def IsWeaklySVClusteredPt (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : Prop :=
  ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ ↦ (svOutlierCountPt (X n) s ε : ℝ)) (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `IsWeaklySVClusteredPt`. -/
theorem isWeaklySVClusteredPt_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsWeaklySVClusteredPt X s ↔ ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (svOutlierCountPt (X n) s ε : ℝ)) (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

/-- Strong singular-value clustering of a matrix-sequence `{X_n}` at `S : Set ℝ` (`O(1)`
outliers outside every `ε`-neighborhood). -/
def IsStronglySVClustered (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) : Prop :=
  ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ (svOutlierCount (X n) S ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))

/-- Definitional unfolding of `IsStronglySVClustered`. -/
theorem isStronglySVClustered_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) :
    IsStronglySVClustered X S ↔ ∀ ε > 0, Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (svOutlierCount (X n) S ε : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) :=
  Iff.rfl

/-- Weak singular-value clustering of a matrix-sequence `{X_n}` at `S : Set ℝ` (`o(n)` outliers
outside every `ε`-neighborhood). -/
def IsWeaklySVClustered (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) : Prop :=
  ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ ↦ (svOutlierCount (X n) S ε : ℝ)) (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `IsWeaklySVClustered`. -/
theorem isWeaklySVClustered_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) :
    IsWeaklySVClustered X S ↔ ∀ ε > 0, Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (svOutlierCount (X n) S ε : ℝ)) (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

/-- Strong singular-value clustering at `{s}` is equivalent to `IsStronglySVClusteredPt X s`. -/
@[simp, grind =] theorem isStronglySVClustered_singleton
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsStronglySVClustered X {s} ↔ IsStronglySVClusteredPt X s := by
  simp [isStronglySVClustered_def, isStronglySVClusteredPt_def]

/-- Weak singular-value clustering at `{s}` is equivalent to `IsWeaklySVClusteredPt X s`. -/
@[simp, grind =] theorem isWeaklySVClustered_singleton
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsWeaklySVClustered X {s} ↔ IsWeaklySVClusteredPt X s := by
  simp [isWeaklySVClustered_def, isWeaklySVClusteredPt_def]

/-- Characterization of `IsStronglySVClustered` via eventual uniform outlier bounds. -/
theorem isStronglySVClustered_iff_eventually_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) :
    IsStronglySVClustered X S ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ᶠ n in Filter.atTop, svOutlierCount (X n) S ε ≤ M := by
  rw [isStronglySVClustered_def]
  exact forall₂_congr fun ε _ ↦ isBigO_nat_cast_one_iff (fun n ↦ svOutlierCount (X n) S ε)

/-- Characterization of `IsStronglySVClustered` via global uniform outlier bounds. -/
theorem isStronglySVClustered_iff_forall_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) :
    IsStronglySVClustered X S ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ n : ℕ, svOutlierCount (X n) S ε ≤ M := by
  rw [isStronglySVClustered_iff_eventually_le]
  exact forall₂_congr fun ε _ ↦ nat_eventually_le_iff_exists_forall_le _

/-- Characterization of `IsStronglySVClusteredPt` via eventual uniform outlier bounds. -/
theorem isStronglySVClusteredPt_iff_eventually_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsStronglySVClusteredPt X s ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ᶠ n in Filter.atTop, svOutlierCountPt (X n) s ε ≤ M := by
  simpa using isStronglySVClustered_iff_eventually_le X {s}

/-- Characterization of `IsStronglySVClusteredPt` via global uniform outlier bounds. -/
theorem isStronglySVClusteredPt_iff_forall_le
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsStronglySVClusteredPt X s ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ n : ℕ, svOutlierCountPt (X n) s ε ≤ M := by
  simpa using isStronglySVClustered_iff_forall_le X {s}

/-- Characterization of `IsWeaklySVClustered` as `svOutlierCount (X n) S ε / n → 0`. -/
theorem isWeaklySVClustered_iff_tendsto
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ) :
    IsWeaklySVClustered X S ↔
      ∀ ε > 0, Filter.Tendsto (fun n : ℕ ↦ (svOutlierCount (X n) S ε : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
  rw [isWeaklySVClustered_def]
  exact forall₂_congr fun ε _ ↦ isLittleO_nat_cast_iff_tendsto _

/-- Characterization of `IsWeaklySVClusteredPt` as `svOutlierCountPt (X n) s ε / n → 0`. -/
theorem isWeaklySVClusteredPt_iff_tendsto
    (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    IsWeaklySVClusteredPt X s ↔
      ∀ ε > 0, Filter.Tendsto (fun n : ℕ ↦ (svOutlierCountPt (X n) s ε : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
  simpa using isWeaklySVClustered_iff_tendsto X {s}

/-- Strong singular-value clustering implies weak singular-value clustering. -/
theorem IsStronglySVClustered.isWeaklySVClustered
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} {S : Set ℝ}
    (hX : IsStronglySVClustered X S) : IsWeaklySVClustered X S := by
  rw [isWeaklySVClustered_def]
  rw [isStronglySVClustered_def] at hX
  exact fun ε hε ↦ (hX ε hε).trans_isLittleO isLittleO_one_nat_cast

/-- Strong point singular-value clustering implies weak point singular-value clustering. -/
theorem IsStronglySVClusteredPt.isWeaklySVClusteredPt
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hX : IsStronglySVClusteredPt X s) : IsWeaklySVClusteredPt X s := by
  rw [← isWeaklySVClustered_singleton]
  exact ((isStronglySVClustered_singleton X s).mpr hX).isWeaklySVClustered

/-- Non-vacuity guard: no matrix-sequence is weakly singular-value clustered at the empty set. -/
theorem not_isWeaklySVClustered_empty (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsWeaklySVClustered X ∅ := by
  rw [isWeaklySVClustered_iff_tendsto]
  intro h
  have ht := h 1 one_pos
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (svOutlierCount (X n) ∅ 1 : ℝ) / (n : ℝ) = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [svOutlierCount_empty]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    ht.congr' hev
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)

/-- Weyl eigenvalue distribution of a matrix-sequence `{X_n}` with complex symbol `g : ℝ → ℂ` on
`(-π, π)`. -/
def IsWeylEigenDistributed (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ F : ℂ → ℂ, Continuous F → Bornology.IsBounded (Function.support F) →
    Filter.Tendsto (fun n : ℕ ↦ (((X n).charpoly.roots.map F).sum) / (n : ℂ))
      Filter.atTop (nhds ((1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, F (g θ)))

/-- Definitional unfolding of `IsWeylEigenDistributed`. -/
theorem isWeylEigenDistributed_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (g : ℝ → ℂ) :
    IsWeylEigenDistributed X g ↔
      ∀ F : ℂ → ℂ, Continuous F → Bornology.IsBounded (Function.support F) →
        Filter.Tendsto (fun n : ℕ ↦ (((X n).charpoly.roots.map F).sum) / (n : ℂ))
          Filter.atTop (nhds ((1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, F (g θ))) :=
  Iff.rfl

/-- Weyl singular-value distribution of a matrix-sequence `{X_n}` with symbol `a : ℝ → ℝ` on
`(-π, π)`. -/
def IsWeylSVDistributed (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (a : ℝ → ℝ) : Prop :=
  ∀ F : NNReal → ℂ, Continuous F → Bornology.IsBounded (Function.support F) →
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ i : Fin n,
        F ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
          (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩) / (n : ℂ))
      Filter.atTop
      (nhds ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Real.toNNReal |a θ|)))

/-- Definitional unfolding of `IsWeylSVDistributed`. -/
theorem isWeylSVDistributed_def (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (a : ℝ → ℝ) :
    IsWeylSVDistributed X a ↔
      ∀ F : NNReal → ℂ, Continuous F → Bornology.IsBounded (Function.support F) →
        Filter.Tendsto
          (fun n : ℕ ↦ (∑ i : Fin n,
            F ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
              (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩) / (n : ℂ))
          Filter.atTop
          (nhds ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (-Real.pi)..Real.pi, F (Real.toNNReal |a θ|))) :=
  Iff.rfl

/-- Normalized constant integral `(1 / (2 π)) ∫_{-π}^{π} c dθ = c`. -/
theorem integral_const_unit_real_eq (c : ℂ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ _θ in (-Real.pi)..Real.pi, c = c := by
  rw [intervalIntegral.integral_const, Complex.real_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  have hsub : ((Real.pi - -Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    push_cast; ring
  rw [hsub, ← mul_assoc, one_div_mul_cancel hpi, one_mul]

/-- Characterization of Weyl singular-value distribution for the constant symbol `1`, where the
limit integral simplifies to `F 1`. -/
theorem isWeylSVDistributed_one_iff (X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) :
    IsWeylSVDistributed X (fun _ ↦ 1) ↔
      ∀ F : NNReal → ℂ, Continuous F → Bornology.IsBounded (Function.support F) →
        Filter.Tendsto
          (fun n : ℕ ↦ (∑ i : Fin n,
            F ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
              (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩) / (n : ℂ))
          Filter.atTop (nhds (F 1)) := by
  rw [isWeylSVDistributed_def]
  refine forall₃_congr fun F _ _ ↦ ?_
  have h1 : Real.toNNReal |(1 : ℝ)| = 1 := by simp
  simp_rw [h1, integral_const_unit_real_eq]

/-! ### 4. Benchmark Sanity Checks on `T_n(e^{i θ})` -/

/-- Benchmark check: `T_n(e^{i θ})` is strongly eigenvalue-clustered at `0`. -/
theorem isStronglyClusteredPt_zero_toeplitzGen_expPosSymbol :
    IsStronglyClusteredPt (toeplitzGen expPosSymbol) 0 := by
  rw [isStronglyClusteredPt_iff_forall_le]
  intro ε hε
  refine ⟨0, fun n ↦ ?_⟩
  rw [Nat.le_zero, eigenOutlierCountPt_def, Multiset.countP_eq_zero]
  intro z hz
  rw [mem_roots_charpoly_toeplitzGen_expPosSymbol hz, dist_self]
  exact not_lt.mpr hε.le

/-- Benchmark check: `T_n(e^{i θ})` is strongly singular-value clustered at `1`. -/
theorem isStronglySVClusteredPt_one_toeplitzGen_expPosSymbol :
    IsStronglySVClusteredPt (toeplitzGen expPosSymbol) 1 := by
  rw [isStronglySVClusteredPt_iff_forall_le]
  intro ε hε
  refine ⟨1, fun n ↦ ?_⟩
  rw [svOutlierCountPt_def]
  cases n with
  | zero => simp
  | succ m =>
    have hsub : (Finset.univ.filter fun i : Fin (m + 1) ↦
        ε < |(Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues i - 1|) ⊆
        {Fin.last m} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        singularValues_toEuclideanLin_toeplitzGen_expPosSymbol] at hi
      by_cases hlt : (i : ℕ) + 1 < m + 1
      · simp only [hlt, ↓reduceIte, sub_self, abs_zero] at hi
        exact absurd hi hε.not_gt
      · simp only [Finset.mem_singleton]
        exact Fin.ext (by dsimp; omega)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

/-- Benchmark check: `T_n(e^{i θ})` is Weyl singular-value distributed as `1`. -/
theorem isWeylSVDistributed_one_toeplitzGen_expPosSymbol :
    IsWeylSVDistributed (toeplitzGen expPosSymbol) (fun _ ↦ 1) := by
  rw [isWeylSVDistributed_one_iff]
  intro F _ _
  have hsum : ∀ m : ℕ,
      (∑ i : Fin (m + 1),
        F ⟨(Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues i,
          (Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues_nonneg i⟩) /
        ((m + 1 : ℕ) : ℂ) =
      (1 - 1 / ((m + 1 : ℕ) : ℂ)) * F 1 + F 0 / ((m + 1 : ℕ) : ℂ) := by
    intro m
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m,
        F ⟨(Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues i.castSucc,
          (Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues_nonneg
            i.castSucc⟩ = F 1 := fun i ↦
      congrArg F <| Subtype.ext <| by
        simpa [Fin.val_castSucc] using
          singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_lt (n := m + 1)
            (i := (i : ℕ)) (by omega)
    have hlast :
        F ⟨(Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues (Fin.last m),
          (Matrix.toEuclideanLin (toeplitzGen expPosSymbol (m + 1))).singularValues_nonneg
            (Fin.last m)⟩ = F 0 :=
      congrArg F <| Subtype.ext <| by
        simpa [Fin.val_last] using
          singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_ge (n := m + 1)
            (i := m) (by omega) (by omega)
    simp_rw [hcast, hlast]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hne]
    push_cast
    ring
  have hlim_real : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim_complex : Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ)) Filter.atTop (nhds 0) := by
    have hcoe : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ)) =
        fun n : ℕ ↦ (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [hcoe]
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real)
  have ht : Filter.Tendsto
      (fun n : ℕ ↦ (1 - 1 / (n : ℂ)) * F 1 + F 0 / (n : ℂ)) Filter.atTop (nhds (F 1)) := by
    have hA : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℂ)) * F 1)
        Filter.atTop (nhds ((1 - 0) * F 1)) :=
      (tendsto_const_nhds.sub hlim_complex).mul tendsto_const_nhds
    have hB : Filter.Tendsto (fun n : ℕ ↦ F 0 / (n : ℂ)) Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ ↦ F 0 / (n : ℂ)) = fun n : ℕ ↦ F 0 * ((1 : ℂ) / (n : ℂ)) := by
        ext n; rw [mul_one_div]
      rw [heq]
      simpa using tendsto_const_nhds.mul hlim_complex
    simpa using hA.add hB
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (hsum m).symm

end ClusteringAndWeyl

end Papers.arxiv_2311_12568
