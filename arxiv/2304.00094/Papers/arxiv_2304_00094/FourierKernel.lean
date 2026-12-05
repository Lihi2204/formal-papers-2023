module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, "Optimal
   density compensation factors for the reconstruction of the Fourier transform of bandlimited
   functions", arXiv:2304.00094, https://arxiv.org/abs/2304.00094. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00094.TrigPoly
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sinc Kernels, Frequency Cubes, and Triangular Pulses

This module develops multivariate sinc kernels, frequency cubes, product-Fubini Fourier
identities, box-indicator inverse Fourier transforms, and the one-dimensional triangular-pulse /
Fejér $\mathrm{sinc}^2$ Fourier transform pair on `EuclideanSpace ℝ (Fin d)` and `ℝ` in Lean with
standard axioms:

1. **Frequency cubes, multivariate sinc, and equispaced grid (`halfOpenFreqCube`, `openFreqCube`,
   `dSinc`, `equispacedGrid`)**: half-open and open frequency cubes `[-M / 2, M / 2)^d` and
   `(-M / 2, M / 2)^d`, measurability, lattice membership equivalence with `multiIndexBox d M` for
   even `M`, the `d`-variate unnormalized sinc function `dSinc`, and equispaced sampling grids
   `y_ℓ = ℓ / M`.
2. **Product-Fubini identities (`integrable_prod_euclidean`, `integral_prod_euclidean`,
   `fourierIntegral_prod_euclidean`, `fourierInvIntegral_prod_euclidean`)**: factorization of
   integrability, Lebesgue integrals, and forward/inverse Fourier transforms for coordinatewise
   products on `EuclideanSpace ℝ (Fin d)`.
3. **Box-indicator inverse Fourier transforms (`fourierInv_indicator_Ico_real`,
   `fourierInv_indicator_halfOpenFreqCube`, `integral_halfOpenFreqCube_exp`)**: exact evaluation
   of the inverse Fourier transform of the frequency-cube indicator as
   `M ^ d * dSinc ((M * π) • x)`.
4. **Triangular pulse and Fejér kernel (`triangularPulse1D`, `integrable_sinc_sq`,
   `fourierInv_triangularPulse1D`, `fourier_sinc_sq`)**: compact support, integrability, and the
   1D Fourier transform pair between `max (1 - |v| / B) 0` and
   `B * Real.sinc (B * π * x) ^ 2`.
-/

@[expose] public section

open scoped FourierTransform

namespace Papers.arxiv_2304_00094

/-! ### Frequency cubes, multivariate sinc, and equispaced grid -/

section FreqCubeAndSinc

/-- Half-open frequency cube `[-M / 2, M / 2)^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def halfOpenFreqCube (d M : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i, v i ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2)}

/-- Definitional formula for `halfOpenFreqCube`. -/
theorem halfOpenFreqCube_def (d M : ℕ) :
    halfOpenFreqCube d M = {v | ∀ i, v i ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2)} :=
  rfl

/-- Open frequency cube `(-M / 2, M / 2)^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def openFreqCube (d M : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i, v i ∈ Set.Ioo (-(M : ℝ) / 2) ((M : ℝ) / 2)}

/-- Definitional formula for `openFreqCube`. -/
theorem openFreqCube_def (d M : ℕ) :
    openFreqCube d M = {v | ∀ i, v i ∈ Set.Ioo (-(M : ℝ) / 2) ((M : ℝ) / 2)} :=
  rfl

/-- Membership characterization for `halfOpenFreqCube`. -/
@[simp, grind =]
theorem mem_halfOpenFreqCube_iff {d M : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ halfOpenFreqCube d M ↔ ∀ i : Fin d, -(M : ℝ) / 2 ≤ v i ∧ v i < (M : ℝ) / 2 :=
  Iff.rfl

/-- Membership characterization for `openFreqCube`. -/
@[simp, grind =]
theorem mem_openFreqCube_iff {d M : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ openFreqCube d M ↔ ∀ i : Fin d, -(M : ℝ) / 2 < v i ∧ v i < (M : ℝ) / 2 :=
  Iff.rfl

/-- The open frequency cube is contained in the half-open frequency cube. -/
theorem openFreqCube_subset_halfOpenFreqCube (d M : ℕ) :
    openFreqCube d M ⊆ halfOpenFreqCube d M := by
  intro v hv i
  exact Set.Ioo_subset_Ico_self (hv i)

/-- `halfOpenFreqCube d M` is Lebesgue measurable. -/
@[measurability]
theorem measurableSet_halfOpenFreqCube (d M : ℕ) :
    MeasurableSet (halfOpenFreqCube d M) := by
  have heq : halfOpenFreqCube d M =
      ⋂ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ⁻¹'
        Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2) := by
    ext v
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (by fun_prop)

/-- `openFreqCube d M` is Lebesgue measurable. -/
@[measurability]
theorem measurableSet_openFreqCube (d M : ℕ) :
    MeasurableSet (openFreqCube d M) := by
  have heq : openFreqCube d M =
      ⋂ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ⁻¹'
        Set.Ioo (-(M : ℝ) / 2) ((M : ℝ) / 2) := by
    ext v
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (by fun_prop)

/-- For even `M`, an integer lattice vector lies in `halfOpenFreqCube d M` if and only if its
multi-index lies in `multiIndexBox d M`. -/
theorem zLatticeVec_mem_halfOpenFreqCube_iff {d M : ℕ} (hM : Even M) (k : Fin d → ℤ) :
    WithLp.toLp 2 (fun i ↦ (k i : ℝ)) ∈ halfOpenFreqCube d M ↔ k ∈ multiIndexBox d M := by
  rw [mem_halfOpenFreqCube_iff, mem_multiIndexBox_real_iff hM]
  refine forall_congr' fun i ↦ ?_
  simp [neg_div]

/-- Multivariate unnormalized sinc function `dSinc x = ∏ i, Real.sinc (x i)`. -/
noncomputable def dSinc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.sinc (x i)

/-- Definitional formula for `dSinc`. -/
theorem dSinc_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    dSinc x = ∏ i : Fin d, Real.sinc (x i) :=
  rfl

/-- Evaluating `dSinc` at `0` gives `1`. -/
@[simp]
theorem dSinc_zero {d : ℕ} : dSinc (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [dSinc]

/-- `dSinc` is an even function: `dSinc (-x) = dSinc x`. -/
theorem dSinc_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : dSinc (-x) = dSinc x := by
  simp [dSinc]

/-- Uniform bound `|dSinc x| ≤ 1` for all `x : EuclideanSpace ℝ (Fin d)`. -/
theorem abs_dSinc_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : |dSinc x| ≤ 1 := by
  rw [dSinc_def, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg (Real.sinc (x i)))
    fun i _ ↦ Real.abs_sinc_le_one (x i)).trans_eq (by simp)

/-- `dSinc` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_dSinc {d : ℕ} : Continuous (dSinc (d := d)) := by
  unfold dSinc
  fun_prop

/-- Equispaced grid point `y_ℓ = (ℓ₁ / M, ..., ℓ_d / M)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def equispacedGrid (d M : ℕ) (ℓ : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (ℓ i : ℝ) / (M : ℝ))

/-- Definitional formula for `equispacedGrid`. -/
theorem equispacedGrid_def (d M : ℕ) (ℓ : Fin d → ℤ) :
    equispacedGrid d M ℓ = WithLp.toLp 2 (fun i ↦ (ℓ i : ℝ) / (M : ℝ)) :=
  rfl

/-- Coordinatewise evaluation of `equispacedGrid`. -/
@[simp]
theorem equispacedGrid_apply (d M : ℕ) (ℓ : Fin d → ℤ) (i : Fin d) :
    equispacedGrid d M ℓ i = (ℓ i : ℝ) / (M : ℝ) :=
  rfl

end FreqCubeAndSinc

/-! ### Product Fubini identities on Euclidean space -/

section ProductFubini

/-- A coordinatewise product of integrable functions on `ℝ` is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_prod_euclidean {d : ℕ} (g : Fin d → ℝ → ℂ)
    (hg : ∀ i, MeasureTheory.Integrable (g i)) :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i, g i (x i)) := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← he.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  exact MeasureTheory.Integrable.fintype_prod hg

/-- Product Fubini theorem on `EuclideanSpace ℝ (Fin d)`: the integral of a coordinatewise
product equals the product of the 1D integrals. -/
theorem integral_prod_euclidean {d : ℕ} (g : Fin d → ℝ → ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin d), ∏ i, g i (x i)) = ∏ i, ∫ t : ℝ, g i t := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← he.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i, g i (x i))]
  simpa using MeasureTheory.integral_fintype_prod_volume_eq_prod g

/-- The Fourier transform of a coordinatewise product on `EuclideanSpace ℝ (Fin d)` factors as
the product of the 1D Fourier transforms. -/
theorem fourierIntegral_prod_euclidean {d : ℕ} (g : Fin d → ℝ → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i, g i (x i)) v = ∏ i, 𝓕 (g i) (v i) := by
  rw [Real.fourier_eq']
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((↑(-2 * Real.pi * inner ℝ x v) * Complex.I)) • ∏ i, g i (x i)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, Complex.exp (↑(-2 * Real.pi * x i * v i) * Complex.I) • g i (x i) := by
    ext x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
      Complex.exp_sum, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    ring
  rw [hfun, integral_prod_euclidean
    (fun i t ↦ Complex.exp (↑(-2 * Real.pi * t * v i) * Complex.I) • g i t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Real.fourier_real_eq_integral_exp_smul (g i) (v i)).symm

/-- The inverse Fourier transform of a coordinatewise product on `EuclideanSpace ℝ (Fin d)`
factors as the product of the 1D inverse Fourier transforms. -/
theorem fourierInvIntegral_prod_euclidean {d : ℕ} (g : Fin d → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (fun v : EuclideanSpace ℝ (Fin d) ↦ ∏ i, g i (v i)) x = ∏ i, 𝓕⁻ (g i) (x i) := by
  rw [Real.fourierInv_eq_fourier_neg, fourierIntegral_prod_euclidean]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PiLp.neg_apply, ← Real.fourierInv_eq_fourier_neg]

end ProductFubini

/-! ### Box indicator inverse Fourier transforms -/

section BoxIndicatorFourier

/-- Inverse Fourier transform of the indicator of `[-M / 2, M / 2)` on `ℝ`. -/
theorem fourierInv_indicator_Ico_real {M : ℝ} (hM : 0 < M) (x : ℝ) :
    𝓕⁻ (Set.indicator (Set.Ico (-M / 2) (M / 2)) (fun _ ↦ (1 : ℂ))) x =
      ((M * Real.sinc (M * Real.pi * x) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hfun : (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * v * -x) * Complex.I) •
        Set.indicator (Set.Ico (-M / 2) (M / 2)) (fun _ ↦ (1 : ℂ)) v) =
      Set.indicator (Set.Ico (-M / 2) (M / 2))
        (fun v : ℝ ↦ Complex.exp (↑(2 * Real.pi * x * v) * Complex.I)) := by
    ext v
    by_cases hv : v ∈ Set.Ico (-M / 2) (M / 2)
    · simp only [Set.indicator_of_mem hv, smul_eq_mul, mul_one]
      congr 2
      push_cast
      ring
    · simp [hv]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hx : x = 0
  · subst hx
    simp [show (M : ℂ) / 2 - -(M : ℂ) / 2 = (M : ℂ) by ring]
  · have ha : 2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I)) ha (a := -M / 2) (b := M / 2)
    have hlim1 : 2 * Real.pi * x * (-M / 2) = -(M * Real.pi * x) := by ring
    have hlim2 : 2 * Real.pi * x * (M / 2) = M * Real.pi * x := by ring
    rw [hlim1, hlim2, integral_exp_mul_I_eq_sinc] at hcomp
    rw [hcomp, Complex.real_smul]
    push_cast
    field_simp [Real.pi_ne_zero, hx]

/-- Inverse Fourier transform of the indicator of `halfOpenFreqCube d M`. -/
theorem fourierInv_indicator_halfOpenFreqCube {d M : ℕ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (Set.indicator (halfOpenFreqCube d M) (fun _ ↦ (1 : ℂ))) x =
      (((M ^ d : ℕ) * dSinc ((M * Real.pi) • x) : ℝ) : ℂ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hprod : Set.indicator (halfOpenFreqCube d M) (fun _ ↦ (1 : ℂ)) =
      fun v : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, Set.indicator (Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2))
          (fun _ ↦ (1 : ℂ)) (v i) := by
    ext v
    by_cases hv : v ∈ halfOpenFreqCube d M
    · rw [Set.indicator_of_mem hv]
      symm
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hv i) _
    · rw [Set.indicator_of_notMem hv]
      symm
      simp only [mem_halfOpenFreqCube_iff, not_forall] at hv
      obtain ⟨i, hi⟩ := hv
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (by simpa using hi) _)
  rw [hprod, fourierInvIntegral_prod_euclidean]
  simp_rw [fourierInv_indicator_Ico_real hM_pos]
  rw [dSinc_def]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]

/-- Explicit evaluation of `∫ v in halfOpenFreqCube d M, exp (2 * π * i * ⟨v, x⟩)`. -/
theorem integral_halfOpenFreqCube_exp {d M : ℕ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ v in halfOpenFreqCube d M,
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v x : ℝ))) =
      (((M ^ d : ℕ) * dSinc ((M * Real.pi) • x) : ℝ) : ℂ) := by
  rw [← fourierInv_indicator_halfOpenFreqCube hM x, Real.fourierInv_eq']
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((↑(2 * Real.pi * inner ℝ v x) * Complex.I)) •
        Set.indicator (halfOpenFreqCube d M) (fun _ ↦ (1 : ℂ)) v) =
      Set.indicator (halfOpenFreqCube d M)
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v x : ℝ))) := by
    ext v
    by_cases hv : v ∈ halfOpenFreqCube d M
    · simp only [Set.indicator_of_mem hv, smul_eq_mul, mul_one]
      congr 1
      push_cast
      ring
    · simp [hv]
  rw [hfun, MeasureTheory.integral_indicator (measurableSet_halfOpenFreqCube d M)]

end BoxIndicatorFourier

/-! ### One-dimensional triangular pulse and Fejér sinc-squared Fourier pair -/

section TriangularPulseAndFejer

/-- One-dimensional triangular pulse `max (1 - |v| / B) 0` of half-width `B`. -/
noncomputable def triangularPulse1D (B v : ℝ) : ℝ :=
  max (1 - |v| / B) 0

/-- Definitional formula for `triangularPulse1D`. -/
theorem triangularPulse1D_def (B v : ℝ) :
    triangularPulse1D B v = max (1 - |v| / B) 0 :=
  rfl

/-- Nonnegativity of `triangularPulse1D`. -/
theorem triangularPulse1D_nonneg (B v : ℝ) : 0 ≤ triangularPulse1D B v :=
  le_max_right _ _

/-- `triangularPulse1D B v` vanishes whenever `B ≤ |v|` (for `0 < B`). -/
theorem triangularPulse1D_eq_zero_of_abs_ge {B v : ℝ} (hB : 0 < B) (hv : B ≤ |v|) :
    triangularPulse1D B v = 0 := by
  rw [triangularPulse1D_def, max_eq_right_iff, sub_nonpos, one_le_div hB]
  exact hv

/-- For `0 < B`, `triangularPulse1D B` has compact support contained in `[-B, B]`. -/
theorem hasCompactSupport_triangularPulse1D {B : ℝ} (hB : 0 < B) :
    HasCompactSupport (triangularPulse1D B) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B))
    fun v hv ↦ ?_
  rw [Function.mem_support] at hv
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  have habs : B ≤ |v| := by
    rcases hnot with hlt | hgt
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl hgt.le)
  exact hv (triangularPulse1D_eq_zero_of_abs_ge hB habs)

/-- `triangularPulse1D B` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_triangularPulse1D (B : ℝ) : Continuous (triangularPulse1D B) := by
  unfold triangularPulse1D
  fun_prop

/-- For `0 < B`, `triangularPulse1D B` is integrable on `ℝ`. -/
theorem integrable_triangularPulse1D {B : ℝ} (hB : 0 < B) :
    MeasureTheory.Integrable (triangularPulse1D B) :=
  (continuous_triangularPulse1D B).integrable_of_hasCompactSupport
    (hasCompactSupport_triangularPulse1D hB)

/-- For `0 < B`, `x ↦ Real.sinc (B * π * x) ^ 2` is integrable on `ℝ`. -/
theorem integrable_sinc_sq {B : ℝ} (hB : 0 < B) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.sinc (B * Real.pi * x) ^ 2) := by
  let c : ℝ := B * Real.pi
  have hc : 0 < c := mul_pos hB Real.pi_pos
  have hdom : MeasureTheory.Integrable (fun x : ℝ ↦ (1 + c⁻¹ ^ 2) * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (1 + c⁻¹ ^ 2)
  refine hdom.mono'
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sinc (c * x) ^ 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have h1 : Real.sinc (c * x) ^ 2 ≤ 1 := by
    rw [← one_pow 2, sq_le_sq, abs_one]
    exact Real.abs_sinc_le_one (c * x)
  have h2 : Real.sinc (c * x) ^ 2 * x ^ 2 ≤ c⁻¹ ^ 2 := by
    by_cases hx : x = 0
    · subst hx
      simp [sq_nonneg]
    · have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
      rw [Real.sinc_of_ne_zero hcx, div_pow, mul_pow]
      have heq : Real.sin (c * x) ^ 2 / (c ^ 2 * x ^ 2) * x ^ 2 =
          (Real.sin (c * x) * c⁻¹) ^ 2 := by
        field_simp [hx]
      rw [heq]
      have hsin : (Real.sin (c * x) * c⁻¹) ^ 2 ≤ (1 * c⁻¹) ^ 2 := by
        rw [sq_le_sq, abs_mul, abs_mul, abs_one, abs_of_pos (inv_pos.mpr hc)]
        exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (inv_nonneg.mpr hc.le)
      simpa using hsin
  linarith

/-- Inverse Fourier transform of `triangularPulse1D B` is `x ↦ B * Real.sinc (B * π * x) ^ 2`. -/
theorem fourierInv_triangularPulse1D {B : ℝ} (hB : 0 < B) (x : ℝ) :
    𝓕⁻ (fun v : ℝ ↦ (triangularPulse1D B v : ℂ)) x =
      ((B * Real.sinc (B * Real.pi * x) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hsupp : (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * v * -x) * Complex.I) • (triangularPulse1D B v : ℂ)) =
      Set.indicator (Set.Icc (-B) B) (fun v : ℝ ↦
        Complex.exp (↑(2 * Real.pi * x * v) * Complex.I) * (triangularPulse1D B v : ℂ)) := by
    ext v
    by_cases hv : v ∈ Set.Icc (-B) B
    · simp only [Set.indicator_of_mem hv, smul_eq_mul]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hv]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
      have habs : B ≤ |v| := by
        rcases hv with hlt | hgt
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl hgt.le)
      simp [triangularPulse1D_eq_zero_of_abs_ge hB habs]
  rw [hsupp, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun v : ℝ ↦
      Complex.exp (↑(2 * Real.pi * x * v) * Complex.I) * (triangularPulse1D B v : ℂ)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-B) 0) (hcont.intervalIntegrable 0 B)]
  have hneg : (∫ v in (-B)..0,
      Complex.exp (↑(2 * Real.pi * x * v) * Complex.I) * (triangularPulse1D B v : ℂ)) =
      ∫ u in 0..B,
        Complex.exp (↑(-(2 * Real.pi * x * u)) * Complex.I) * (triangularPulse1D B u : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun v : ℝ ↦
      Complex.exp (↑(2 * Real.pi * x * v) * Complex.I) * (triangularPulse1D B v : ℂ))
      (a := 0) (b := B)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have htri : triangularPulse1D B (-u) = triangularPulse1D B u := by
      simp [triangularPulse1D]
    rw [htri]
    congr 2
    push_cast
    ring
  have hcont_neg : Continuous (fun u : ℝ ↦
      Complex.exp (↑(-(2 * Real.pi * x * u)) * Complex.I) * (triangularPulse1D B u : ℂ)) := by
    fun_prop
  rw [hneg, ← intervalIntegral.integral_add
    (hcont_neg.intervalIntegrable 0 B) (hcont.intervalIntegrable 0 B)]
  have hreal : (∫ u in 0..B,
      (Complex.exp (↑(-(2 * Real.pi * x * u)) * Complex.I) * (triangularPulse1D B u : ℂ) +
        Complex.exp (↑(2 * Real.pi * x * u) * Complex.I) * (triangularPulse1D B u : ℂ))) =
      ((∫ u in 0..B, 2 * Real.cos (2 * Real.pi * x * u) * (1 - u / B) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hB.le, Set.mem_Icc] at hu
    have htri : triangularPulse1D B u = 1 - u / B := by
      rw [triangularPulse1D_def, abs_of_nonneg hu.1, max_eq_left]
      rw [sub_nonneg, div_le_one hB]
      exact hu.2
    rw [htri]
    push_cast
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hreal]
  congr 1
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    let F : ℝ → ℝ := fun u ↦ 2 * u - u ^ 2 / B
    have hderiv : ∀ u ∈ Set.uIcc 0 B,
        HasDerivAt F (2 * (1 - u / B)) u := by
      intro u _
      have hd : HasDerivAt (fun u : ℝ ↦ 2 * u - u ^ 2 / B)
          (2 * 1 - (2 * u ^ (2 - 1)) / B) u :=
        ((hasDerivAt_id' u).const_mul 2).sub ((hasDerivAt_pow 2 u).div_const B)
      convert hd using 1
      field_simp [hB.ne']
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ ↦ 2 * (1 - u / B)).intervalIntegrable 0 B)
    rw [hint]
    dsimp only [F]
    field_simp [hB.ne']
    ring
  · set a : ℝ := 2 * Real.pi * x
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    let F : ℝ → ℝ := fun u ↦
      2 * (1 - u / B) * Real.sin (a * u) / a - 2 * Real.cos (a * u) / (B * a ^ 2)
    have hderiv : ∀ u ∈ Set.uIcc 0 B,
        HasDerivAt F (2 * Real.cos (a * u) * (1 - u / B)) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u / B)) (2 * (0 - 1 / B)) u :=
        ((hasDerivAt_const u 1).sub ((hasDerivAt_id' u).div_const B)).const_mul 2
      have ha_u : HasDerivAt (fun u : ℝ ↦ a * u) (0 * u + a * 1) u :=
        (hasDerivAt_const u a).mul (hasDerivAt_id' u)
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (a * u))
          (Real.cos (a * u) * (0 * u + a * 1)) u :=
        (Real.hasDerivAt_sin (a * u)).comp u ha_u
      have h3 : HasDerivAt (fun u : ℝ ↦ Real.cos (a * u))
          (-Real.sin (a * u) * (0 * u + a * 1)) u :=
        (Real.hasDerivAt_cos (a * u)).comp u ha_u
      have hd := ((h1.mul h2).div_const a).sub ((h3.const_mul 2).div_const (B * a ^ 2))
      convert hd using 1
      field_simp [hB.ne', ha]
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ ↦
        2 * Real.cos (a * u) * (1 - u / B)).intervalIntegrable 0 B)
    rw [hint]
    dsimp only [F]
    have hBx : B * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero hB.ne' Real.pi_ne_zero) hx
    rw [Real.sinc_of_ne_zero hBx]
    have hcos : Real.cos (a * B) = 1 - 2 * Real.sin (B * Real.pi * x) ^ 2 := by
      have h2 : a * B = 2 * (B * Real.pi * x) := by dsimp [a]; ring
      rw [h2, Real.sin_sq_eq_half_sub]
      ring
    simp only [mul_zero, Real.sin_zero, mul_one, Real.cos_zero]
    rw [hcos]
    dsimp only [a]
    field_simp [hB.ne', Real.pi_ne_zero, hx]
    ring

/-- Fourier transform of `x ↦ B * Real.sinc (B * π * x) ^ 2` is `triangularPulse1D B`. -/
theorem fourier_sinc_sq {B : ℝ} (hB : 0 < B) (v : ℝ) :
    𝓕 (fun x : ℝ ↦ ((B * Real.sinc (B * Real.pi * x) ^ 2 : ℝ) : ℂ)) v =
      (triangularPulse1D B v : ℂ) := by
  let f : ℝ → ℂ := fun w ↦ (triangularPulse1D B w : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : MeasureTheory.Integrable f := (integrable_triangularPulse1D hB).ofReal
  have hinv_eq : 𝓕⁻ f = fun x : ℝ ↦ ((B * Real.sinc (B * Real.pi * x) ^ 2 : ℝ) : ℂ) := by
    ext x
    exact fourierInv_triangularPulse1D hB x
  have hf_fourier_int : MeasureTheory.Integrable (𝓕 f) := by
    have hfeq : 𝓕 f = fun w : ℝ ↦ ((B * Real.sinc (B * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
      ext w
      have hneg := congrFun hinv_eq (-w)
      rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hneg
      simpa [mul_neg] using hneg
    rw [hfeq]
    exact ((integrable_sinc_sq hB).const_mul B).ofReal
  have hrec := hf_cont.fourier_fourierInv_eq hf_int hf_fourier_int
  rw [hinv_eq] at hrec
  exact congrFun hrec v

end TriangularPulseAndFejer

end Papers.arxiv_2304_00094
