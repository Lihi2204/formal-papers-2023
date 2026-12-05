module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Gaussian Measures and Orthogonal Invariance

Self-contained construction of the 1D standard normal probability measure `gauss1D` and product
standard Gaussian measure `gaussPi ι` on `ι → ℝ`, together with exact low-order moments, MGF,
orthogonal invariance, 2D rotational invariance, and integrability of Lipschitz functions.

## Main definitions

- `eucNorm`: Euclidean `ℓ₂` norm on `ι → ℝ`.
- `gauss1D`: standard 1D Gaussian probability measure `N(0, 1)` on `ℝ`.
- `gaussPi`: product standard Gaussian probability measure `N(0, I_ι)` on `ι → ℝ`.

## Main results

- `integral_exp_mul_gauss1D`, `integral_id_gauss1D`, `integral_sq_gauss1D`,
  `integral_cube_gauss1D`, `integral_pow_four_gauss1D`: MGF and moments of `gauss1D`.
- `measurePreserving_orth_gaussPi`: orthogonal invariance of `gaussPi`.
- `measurePreserving_rot_gaussPi`: 2D rotational invariance of `(gaussPi ι).prod (gaussPi ι)`.
-/

public section

namespace Papers.arxiv_2301_12925

open MeasureTheory Finset Filter Topology Matrix
open scoped BigOperators ENNReal Real

section EuclideanNorm

/-- Euclidean `ℓ₂` norm on `ι → ℝ`. -/
@[expose] noncomputable def eucNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (x i) ^ 2)

theorem eucNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    eucNorm x ^ 2 = ∑ i : ι, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem eucNorm_zero {ι : Type*} [Fintype ι] : eucNorm (0 : ι → ℝ) = 0 := by
  simp [eucNorm]

theorem eucNorm_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : eucNorm (-x) = eucNorm x := by
  simp [eucNorm]

theorem eucNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  have h : ∑ i : ι, ((c • x) i) ^ 2 = c ^ 2 * ∑ i : ι, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_pow]
  rw [eucNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, eucNorm]

theorem abs_sum_mul_le_eucNorm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |∑ i : ι, x i * y i| ≤ eucNorm x * eucNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) x y
  have hsq : |∑ i : ι, x i * y i| ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq]
    exact hcs
  have hnn : 0 ≤ eucNorm x * eucNorm y := mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  nlinarith [abs_nonneg (∑ i : ι, x i * y i)]

theorem eucNorm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hcs := abs_sum_mul_le_eucNorm x y
  have hsq : eucNorm (x + y) ^ 2 ≤ (eucNorm x + eucNorm y) ^ 2 := by
    rw [eucNorm_sq, add_sq, eucNorm_sq, eucNorm_sq]
    have hexp : ∑ i : ι, ((x + y) i) ^ 2 =
        ∑ i : ι, (x i) ^ 2 + 2 * (∑ i : ι, x i * y i) + ∑ i : ι, (y i) ^ 2 := by
      simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib]
      have hmid : ∑ i : ι, 2 * x i * y i = 2 * ∑ i : ι, x i * y i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmid]
    rw [hexp]
    linarith [le_abs_self (∑ i : ι, x i * y i)]
  nlinarith [eucNorm_nonneg (x + y), eucNorm_nonneg x, eucNorm_nonneg y]

theorem eucNorm_sub_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  rw [sub_eq_add_neg]
  exact (eucNorm_add_le x (-y)).trans (by rw [eucNorm_neg])

theorem eucNorm_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    eucNorm x ≤ ∑ i : ι, |x i| := by
  have hsq : eucNorm x ^ 2 ≤ (∑ i : ι, |x i|) ^ 2 := by
    rw [eucNorm_sq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hdiag : (x i) ^ 2 = |x i| * |x i| := by rw [← sq, sq_abs]
    rw [hdiag]
    exact Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
      (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have hnn : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [eucNorm_nonneg x]

theorem norm_le_eucNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ≤ eucNorm x := by
  rw [pi_norm_le_iff_of_nonneg (eucNorm_nonneg x)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : |x i| ^ 2 ≤ eucNorm x ^ 2 := by
    rw [sq_abs, eucNorm_sq]
    exact Finset.single_le_sum (f := fun j ↦ (x j) ^ 2)
      (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x i), eucNorm_nonneg x]

theorem eucNorm_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    eucNorm x ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
  have hsq : eucNorm x ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * ‖x‖) ^ 2 := by
    rw [eucNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, (x i) ^ 2
        ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  nlinarith [eucNorm_nonneg x]

theorem continuous_eucNorm {ι : Type*} [Fintype ι] : Continuous (eucNorm (ι := ι)) := by
  refine Real.continuous_sqrt.comp ?_
  have hsum : ∀ s : Finset ι, Continuous (fun x : ι → ℝ ↦ ∑ i ∈ s, (x i) ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).pow 2).add ih
  exact hsum univ

/-- Any Euclidean-Lipschitz function on `ι → ℝ` is continuous. -/
theorem continuous_of_eucLipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hK0 : K = 0
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [Real.dist_eq]
    have := hlip y x
    rw [hK0, zero_mul] at this
    linarith [abs_nonneg (f y - f x)]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    let M : ℝ := max 1 (Real.sqrt (Fintype.card ι : ℝ))
    refine ⟨ε / (2 * K * M), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hlip y x
    have h2 : eucNorm (y - x) ≤ M * ‖y - x‖ :=
      (eucNorm_le_sqrt_card_mul_norm _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [dist_eq_norm] at hy
    have h3 : K * eucNorm (y - x) ≤ K * (M * ‖y - x‖) := mul_le_mul_of_nonneg_left h2 hK
    have hKM : 0 < K * M := by positivity
    have h4 : K * (M * ‖y - x‖) < K * (M * (ε / (2 * K * M))) := by nlinarith
    have hMne : M ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have h5 : K * (M * (ε / (2 * K * M))) = ε / 2 := by field_simp [hKpos.ne', hMne]
    linarith

end EuclideanNorm

section StandardGaussian1D

private theorem integrable_exp_neg_abs :
    Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0) volume := by
    refine (integrableOn_exp_Iic 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    simp only [Set.mem_Iic] at hx
    rw [abs_of_nonpos hx, neg_neg]
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

/-- `exp (c * |x| - a * x²)` is Lebesgue integrable on `ℝ` for every `a > 0` and `c : ℝ`. -/
theorem integrable_exp_quad {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x| - a * x ^ 2)) volume := by
  let C : ℝ := Real.exp ((|c| + 1) ^ 2 / (4 * a))
  refine (integrable_exp_neg_abs.const_mul C).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_abs).sub (continuous_const.mul (continuous_id.pow 2))))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ a * (|x| - (|c| + 1) / (2 * a)) ^ 2 := by positivity
    have hca : c * |x| ≤ |c| * |x| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg x)
    have hax : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hident : a * (|x| - (|c| + 1) / (2 * a)) ^ 2 =
        a * |x| ^ 2 - (|c| + 1) * |x| + (|c| + 1) ^ 2 / (4 * a) := by
      field_simp; ring
    rw [hax]
    linarith

private theorem integrable_abs_pow_mul_gauss {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ |x| ^ n * Real.exp (-a * x ^ 2)) volume := by
  refine ((integrable_exp_quad ha 1).const_mul (n.factorial : ℝ)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((continuous_abs.pow n).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (Real.exp_pos _).le)]
    have hfact : |x| ^ n ≤ (n.factorial : ℝ) * Real.exp |x| := by
      have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      exact (div_le_iff₀ hpos).mp h |>.trans_eq (mul_comm _ _)
    calc |x| ^ n * Real.exp (-a * x ^ 2)
        ≤ ((n.factorial : ℝ) * Real.exp |x|) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right hfact (Real.exp_pos _).le
      _ = (n.factorial : ℝ) * Real.exp (1 * |x| - a * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem integrable_pow_mul_gauss (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(x ^ 2) / 2)) volume := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  refine (integrable_abs_pow_mul_gauss (n := n) ha).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((continuous_id.pow n).mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have heq : -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 := by ring
    rw [heq]

/-- Gaussian normalization constant `∫ x : ℝ, exp (-x² / 2) dx`. -/
noncomputable def gaussZ : ℝ := ∫ x : ℝ, Real.exp (-(x ^ 2) / 2)

private theorem integrable_gaussDensity :
    Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) volume := by
  simpa using integrable_pow_mul_gauss 0

theorem gaussZ_pos : 0 < gaussZ := by
  have hsub : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(1 : ℝ) / 2) ≤
      ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(x ^ 2) / 2) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      integrable_gaussDensity.integrableOn measurableSet_Icc fun x hx ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith
  have hle : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(x ^ 2) / 2) ≤ gaussZ :=
    setIntegral_le_integral integrable_gaussDensity (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
  have hconst : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(1 : ℝ) / 2) = Real.exp (-(1 : ℝ) / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    norm_num
  linarith [Real.exp_pos (-(1 : ℝ) / 2)]

/-- Standard 1D Gaussian probability measure `N(0, 1)` on `ℝ`. -/
noncomputable def gauss1D : Measure ℝ :=
  (ENNReal.ofReal gaussZ)⁻¹ •
    volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))

theorem isProbabilityMeasure_gauss1D : IsProbabilityMeasure gauss1D := by
  refine ⟨?_⟩
  rw [gauss1D, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_gaussDensity
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr gaussZ_pos).ne' ENNReal.ofReal_ne_top

theorem integral_gauss1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ x, f x ∂gauss1D) = gaussZ⁻¹ • ∫ x, Real.exp (-(x ^ 2) / 2) • f x := by
  rw [gauss1D, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal gaussZ_pos.le]
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem integrable_gauss1D_of_integrable_mul {f : ℝ → ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * f x) volume) :
    Integrable f gauss1D := by
  rw [gauss1D]
  have hsm : Integrable f
      (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))) := by
    have hdm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).measurable
    rw [integrable_withDensity_iff hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  exact hsm.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr gaussZ_pos).ne')

/-- Moment generating function of `N(0, 1)`: `E[exp (t X)] = exp (t² / 2)`. -/
theorem integral_exp_mul_gauss1D (t : ℝ) :
    (∫ x, Real.exp (t * x) ∂gauss1D) = Real.exp (t ^ 2 / 2) := by
  rw [integral_gauss1D, smul_eq_mul]
  have hrew : ∀ x : ℝ, Real.exp (-(x ^ 2) / 2) • Real.exp (t * x) =
      Real.exp (t ^ 2 / 2) * Real.exp (-((x - t) ^ 2) / 2) := fun x ↦ by
    rw [smul_eq_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew, integral_const_mul]
  have hshift : (∫ x : ℝ, Real.exp (-((x - t) ^ 2) / 2)) = gaussZ :=
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(u ^ 2) / 2)) t
  rw [hshift, mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ gaussZ_pos.ne', one_mul]

/-- Integrability of `exp (t * x)` under `gauss1D`. -/
theorem integrable_exp_mul_gauss1D (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) gauss1D := by
  refine integrable_gauss1D_of_integrable_mul ?_
  have hrew : (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * Real.exp (t * x)) =
      fun x ↦ Real.exp (t ^ 2 / 2) * Real.exp (-((x - t) ^ 2) / 2) := funext fun x ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hrew]
  exact (integrable_gaussDensity.comp_sub_right t).const_mul _

/-- Integrability of `x ^ n` under `gauss1D`. -/
theorem integrable_pow_gauss1D (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) gauss1D := by
  refine integrable_gauss1D_of_integrable_mul ?_
  simpa only [mul_comm] using integrable_pow_mul_gauss n

/-- Mean of `N(0, 1)` is `0`. -/
theorem integral_id_gauss1D : (∫ x : ℝ, x ∂gauss1D) = 0 := by
  rw [integral_gauss1D, smul_eq_mul]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u ↦ -Real.exp (-(u ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).fun_neg.div_const 2
      convert hp using 1; ring
    have h2 := ((Real.hasDerivAt_exp _).comp x h1).fun_neg
    convert h2 using 1
    · funext u; simp
    · simp
  have hint' : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * x) volume := by
    simpa only [pow_one, mul_comm] using integrable_pow_mul_gauss 1
  have hint_f : Integrable (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) volume :=
    integrable_gaussDensity.neg.congr (ae_of_all _ fun _ ↦ rfl)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint' hint_f
  simp only [smul_eq_mul, h0, mul_zero]

/-- Second moment of `N(0, 1)` is `1`. -/
theorem integral_sq_gauss1D : (∫ x : ℝ, x ^ 2 ∂gauss1D) = 1 := by
  rw [integral_gauss1D, smul_eq_mul]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u ↦ -u * Real.exp (-(u ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * x ^ 2 - Real.exp (-(x ^ 2) / 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).fun_neg.div_const 2
      convert hp using 1; ring
    have h2 := (hasDerivAt_id x).fun_neg.fun_mul ((Real.hasDerivAt_exp _).comp x h1)
    convert h2 using 1
    · funext u; simp
    · simp; ring
  have hint_f : Integrable (fun x : ℝ ↦ -x * Real.exp (-(x ^ 2) / 2)) volume :=
    (integrable_pow_mul_gauss 1).neg.congr (ae_of_all _ fun x ↦ by simp)
  have hint_2 : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * x ^ 2) volume := by
    simpa only [mul_comm] using integrable_pow_mul_gauss 2
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hint_2.sub integrable_gaussDensity) hint_f
  rw [integral_sub hint_2 integrable_gaussDensity, sub_eq_zero] at h0
  simp only [smul_eq_mul, h0]
  exact inv_mul_cancel₀ gaussZ_pos.ne'

/-- Third moment of `N(0, 1)` is `0`. -/
theorem integral_cube_gauss1D : (∫ x : ℝ, x ^ 3 ∂gauss1D) = 0 := by
  rw [integral_gauss1D, smul_eq_mul]
  have hodd : (∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * x ^ 3) =
      -(∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * x ^ 3) := by
    calc ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * x ^ 3
        = ∫ x : ℝ, Real.exp (-((-x) ^ 2) / 2) * (-x) ^ 3 :=
          (integral_neg_eq_self (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * x ^ 3) volume).symm
      _ = ∫ x : ℝ, -(Real.exp (-(x ^ 2) / 2) * x ^ 3) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [neg_sq]; ring)
      _ = -(∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * x ^ 3) := integral_neg _
  have h0 : (∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * x ^ 3) = 0 := by linarith
  simp only [smul_eq_mul, h0, mul_zero]

/-- Fourth moment of `N(0, 1)` is `3`. -/
theorem integral_pow_four_gauss1D : (∫ x : ℝ, x ^ 4 ∂gauss1D) = 3 := by
  rw [integral_gauss1D, smul_eq_mul]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u ↦ -u ^ 3 * Real.exp (-(u ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * x ^ 4 - 3 * (Real.exp (-(x ^ 2) / 2) * x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).fun_neg.div_const 2
      convert hp using 1; ring
    have h2 := (hasDerivAt_pow 3 x).fun_neg.fun_mul ((Real.hasDerivAt_exp _).comp x h1)
    convert h2 using 1
    · funext u; simp
    · simp; ring
  have hint_f : Integrable (fun x : ℝ ↦ -x ^ 3 * Real.exp (-(x ^ 2) / 2)) volume :=
    (integrable_pow_mul_gauss 3).neg.congr (ae_of_all _ fun x ↦ by simp)
  have hint_4 : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * x ^ 4) volume := by
    simpa only [mul_comm] using integrable_pow_mul_gauss 4
  have hint_2 : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * x ^ 2) volume := by
    simpa only [mul_comm] using integrable_pow_mul_gauss 2
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hint_4.sub (hint_2.const_mul 3)) hint_f
  rw [integral_sub hint_4 (hint_2.const_mul 3), integral_const_mul, sub_eq_zero] at h0
  have hsq_val : (∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * x ^ 2) = gaussZ := by
    have h2 := integral_sq_gauss1D
    rw [integral_gauss1D, smul_eq_mul] at h2
    simp only [smul_eq_mul] at h2
    have hmul := congrArg (gaussZ * ·) h2
    rw [← mul_assoc, mul_inv_cancel₀ gaussZ_pos.ne', one_mul, mul_one] at hmul
    exact hmul
  simp only [smul_eq_mul, h0, hsq_val]
  field_simp [gaussZ_pos.ne']

/-- First absolute moment bound `E[|X|] ≤ 1` for `X ~ N(0, 1)`. -/
theorem integral_abs_gauss1D_le : (∫ x : ℝ, |x| ∂gauss1D) ≤ 1 := by
  have : IsProbabilityMeasure gauss1D := isProbabilityMeasure_gauss1D
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) gauss1D := by
    simpa [Real.norm_eq_abs] using (integrable_pow_gauss1D 1).norm
  have hint_rhs : Integrable (fun x : ℝ ↦ (x ^ 2 + 1) / 2) gauss1D :=
    ((integrable_pow_gauss1D 2).add (integrable_const 1)).div_const 2
  calc ∫ x : ℝ, |x| ∂gauss1D
      ≤ ∫ x : ℝ, (x ^ 2 + 1) / 2 ∂gauss1D :=
        integral_mono hint_abs hint_rhs fun x ↦ by
          have : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
          rw [sub_sq, sq_abs] at this
          linarith
    _ = ((∫ x : ℝ, x ^ 2 ∂gauss1D) + ∫ _ : ℝ, (1 : ℝ) ∂gauss1D) / 2 := by
        rw [integral_div, integral_add (integrable_pow_gauss1D 2) (integrable_const 1)]
    _ = 1 := by rw [integral_sq_gauss1D, integral_const, probReal_univ, one_smul]; norm_num

end StandardGaussian1D

section ProductGaussian

private local instance instIsProbGauss1D : IsProbabilityMeasure gauss1D :=
  isProbabilityMeasure_gauss1D

/-- Product standard Gaussian probability measure `N(0, I_ι)` on `ι → ℝ`. -/
noncomputable def gaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ gauss1D)

theorem isProbabilityMeasure_gaussPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) := by
  unfold gaussPi
  infer_instance

/-- Measure of a measurable rectangle under `gaussPi ι`. -/
theorem gaussPi_pi {ι : Type*} [Fintype ι] (S : ι → Set ℝ) :
    gaussPi ι (Set.univ.pi S) = ∏ i : ι, gauss1D (S i) := by
  unfold gaussPi
  exact Measure.pi_pi (fun _ : ι ↦ gauss1D) S

private local instance instIsProbGaussPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

private theorem lintegral_pi_prod_gauss {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] :
    ∀ {n : ℕ} (f : Fin n → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ x : Fin n → α, ∏ i : Fin n, f i (x i) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      ∏ i : Fin n, ∫⁻ a, f i a ∂μ
  | 0, f, _ => by
    have : IsProbabilityMeasure (Measure.pi (fun _ : Fin 0 ↦ μ)) := by
      refine ⟨?_⟩
      have huniv : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ ↦ Set.univ) := by
        ext; simp
      rw [huniv, Measure.pi_pi]
      simp
    simp
  | n + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hrew : (∫⁻ x : Fin (n + 1) → α, ∏ i : Fin (n + 1), f i (x i)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
        ∫⁻ p : α × (Fin n → α), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
          ∂(μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun x ↦ ?_
      rw [Fin.prod_univ_succ]; rfl
    rw [hrew, lintegral_prod]
    · have hm_tail : Measurable (fun g : Fin n → α ↦ ∏ i : Fin n, f i.succ (g i)) :=
        Finset.measurable_prod univ fun (i : Fin n) _ ↦ (hf i.succ).comp (measurable_pi_apply i)
      simp_rw [lintegral_const_mul _ hm_tail, lintegral_mul_const _ (hf 0),
        lintegral_pi_prod_gauss μ (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]
    · exact ((hf 0).comp measurable_fst).mul
        ((Finset.measurable_prod univ fun (i : Fin n) _ ↦
          (hf i.succ).comp (measurable_pi_apply i)).comp measurable_snd) |>.aemeasurable

private theorem lintegral_pi_prod_fintype {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → α, ∏ i : ι, f i (x i) ∂Measure.pi (fun _ : ι ↦ μ)) =
      ∏ i : ι, ∫⁻ a, f i a ∂μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e.symm
  have hmp : MeasurePreserving ePi (Measure.pi (fun _ : Fin (Fintype.card ι) ↦ μ))
      (Measure.pi (fun _ : ι ↦ μ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e.symm
  rw [← hmp.lintegral_comp_emb ePi.measurableEmbedding]
  have hrew : (fun y : Fin (Fintype.card ι) → α ↦ ∏ i : ι, f i (ePi y i)) =
      fun y ↦ ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j) := funext fun y ↦ by
    refine (Fintype.prod_equiv e.symm (fun j ↦ f (e.symm j) (y j))
      (fun i ↦ f i (ePi y i)) fun j ↦ ?_).symm
    dsimp only [ePi]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hrew, lintegral_pi_prod_gauss μ (fun j ↦ f (e.symm j)) (fun j ↦ hf (e.symm j))]
  exact (Fintype.prod_equiv e (fun i ↦ ∫⁻ a, f i a ∂μ)
    (fun j ↦ ∫⁻ a, f (e.symm j) a ∂μ) fun i ↦ by simp).symm

/-- Density representation of `gaussPi ι` with respect to Lebesgue `volume` on `ι → ℝ`. -/
theorem gaussPi_eq_withDensity (ι : Type*) [Fintype ι] :
    gaussPi ι = (ENNReal.ofReal (gaussZ ^ Fintype.card ι))⁻¹ •
      volume.withDensity
        (fun x : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) := by
  unfold gaussPi
  refine Measure.pi_eq fun E hE ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ (MeasurableSet.univ_pi hE),
    ← lintegral_indicator (MeasurableSet.univ_pi hE)]
  have hind : ∀ x : ι → ℝ,
      (Set.univ.pi E).indicator
        (fun x : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) x =
      ∏ i : ι, (E i).indicator
        (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(u ^ 2) / 2))) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi E
    · rw [Set.indicator_of_mem hx]
      have hexp : Real.exp (-(∑ i : ι, (x i) ^ 2) / 2) =
          ∏ i : ι, Real.exp (-((x i) ^ 2) / 2) := by
        rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      rw [hexp, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i trivial)
          (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(u ^ 2) / 2)))).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  simp_rw [hind]
  have hvol : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) := rfl
  have hm_i : ∀ i : ι, Measurable (fun u : ℝ ↦ (E i).indicator
      (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(u ^ 2) / 2))) u) := fun i ↦
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).measurable).indicator
      (hE i)
  rw [hvol, lintegral_pi_prod_fintype (volume : Measure ℝ) _ hm_i]
  have hZ : (ENNReal.ofReal (gaussZ ^ Fintype.card ι))⁻¹ =
      ∏ _i : ι, (ENNReal.ofReal gaussZ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow,
      ENNReal.ofReal_pow gaussZ_pos.le]
  rw [hZ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gauss1D, smul_apply, smul_eq_mul, withDensity_apply _ (hE i),
    ← lintegral_indicator (hE i)]

/-- Orthogonal invariance of `gaussPi`: any linear map preserving the Euclidean squared norm
preserves `gaussPi ι`. -/
theorem measurePreserving_orth_gaussPi {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hT : ∀ x : ι → ℝ, ∑ i : ι, (T x i) ^ 2 = ∑ i : ι, (x i) ^ 2) :
    MeasurePreserving T (gaussPi ι) (gaussPi ι) := by
  classical
  have hT_cont : Continuous T := T.continuous_of_finiteDimensional
  have hinner : ∀ x y : ι → ℝ, ∑ i : ι, T x i * T y i = ∑ i : ι, x i * y i := by
    intro x y
    have h1 := hT (x + y)
    have h2 := hT x
    have h3 := hT y
    have hexp : ∀ u v : ι → ℝ,
        ∑ i : ι, (u i + v i) ^ 2 =
          (∑ i : ι, (u i) ^ 2) + 2 * (∑ i : ι, u i * v i) + ∑ i : ι, (v i) ^ 2 := fun u v ↦ by
      simp only [add_sq, Finset.sum_add_distrib]
      have hm : ∑ i : ι, 2 * u i * v i = 2 * ∑ i : ι, u i * v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hm]
    have hL : ∑ i : ι, (T (x + y) i) ^ 2 = ∑ i : ι, (T x i + T y i) ^ 2 := by
      simp [map_add]
    have hR : ∑ i : ι, ((x + y) i) ^ 2 = ∑ i : ι, (x i + y i) ^ 2 := rfl
    rw [hL, hR, hexp (T x) (T y), hexp x y] at h1
    linarith
  let A : Matrix ι ι ℝ := LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) T
  have hAtA : Aᵀ * A = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hA : ∀ i c : ι, A i c = T (Pi.single c 1) i := fun i c ↦ by simp [A]
    have hsum : ∑ i : ι, Aᵀ j i * A i k = ∑ i : ι, T (Pi.single j 1) i * T (Pi.single k 1) i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, hA i j, hA i k]
    rw [hsum, hinner]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hjk, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbj : b = j
      · subst hbj; simp [Pi.single_eq_of_ne hjk]
      · simp [Pi.single_eq_of_ne hbj]
  have hdet_sq : (LinearMap.det T) ^ 2 = 1 := by
    have h1 : A.det * A.det = 1 := by
      have := congrArg Matrix.det hAtA
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ ι) T, sq]
    exact h1
  have hdet_ne : LinearMap.det T ≠ 0 := by
    intro h0; rw [h0] at hdet_sq; norm_num at hdet_sq
  have hdet_abs : |LinearMap.det T| = 1 := by
    have hsq : |LinearMap.det T| ^ 2 = 1 := by rw [sq_abs]; exact hdet_sq
    nlinarith [abs_nonneg (LinearMap.det T)]
  have hvol_map : Measure.map T (volume : Measure (ι → ℝ)) = volume := by
    rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne volume, abs_inv, hdet_abs,
      inv_one, ENNReal.ofReal_one, one_smul]
  refine ⟨hT_cont.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply hT_cont.measurable hE, gaussPi_eq_withDensity, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, withDensity_apply _ (hT_cont.measurable hE), withDensity_apply _ hE,
    ← lintegral_indicator (hT_cont.measurable hE), ← lintegral_indicator hE]
  congr 1
  have hchg : (∫⁻ y, E.indicator
      (fun x : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) y
      ∂Measure.map T volume) =
      ∫⁻ x, E.indicator
        (fun x : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) (T x)
        ∂volume := by
    refine lintegral_map ?_ hT_cont.measurable
    have hm : Measurable (fun x : ι → ℝ ↦
        ENNReal.ofReal (Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) := by
      have heq : (fun x : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) =
          fun x ↦ ENNReal.ofReal (Real.exp (-(eucNorm x ^ 2) / 2)) :=
        funext fun x ↦ by rw [eucNorm_sq]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp ((continuous_eucNorm.pow 2).neg.div_const 2)).measurable
    exact hm.indicator hE
  conv_rhs => rw [← hvol_map, hchg]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : T x ∈ E
  · have hx' : x ∈ T ⁻¹' E := hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hT x]
  · have hx' : x ∉ T ⁻¹' E := hx
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

private theorem integral_pi_prod_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (f : Fin n → α → ℝ), (∀ i, Integrable (f i) μ) →
      Integrable (fun x : Fin n → α ↦ ∏ i : Fin n, f i (x i)) (Measure.pi (fun _ : Fin n ↦ μ)) ∧
      (∫ x : Fin n → α, ∏ i : Fin n, f i (x i) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      ∏ i : Fin n, ∫ a, f i a ∂μ
  | 0, f, _ => by
    refine ⟨integrable_const _, ?_⟩
    simp [probReal_univ]
  | n + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have ih := integral_pi_prod_real μ (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    have hprod_int : Integrable (fun p : α × (Fin n → α) ↦
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
        (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) :=
      (hf 0).mul_prod ih.1
    have hcomp_int : Integrable (fun x : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), f i (x i))
        (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) := by
      have h1 := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      simp [Fin.prod_univ_succ, Fin.tail]
    refine ⟨hcomp_int, ?_⟩
    have heq : (∫ x : Fin (n + 1) → α, ∏ i : Fin (n + 1), f i (x i)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
        ∫ p : α × (Fin n → α), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
          ∂(μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) := by
      rw [← hmp.integral_comp' (g := fun p : α × (Fin n → α) ↦
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Fin.prod_univ_succ, Fin.tail]
    rw [heq, integral_prod_mul (f := f 0) (g := fun g : Fin n → α ↦ ∏ i : Fin n, f i.succ (g i)),
      ih.2, Fin.prod_univ_succ]

theorem integral_pi_prod_fintype_real {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x : ι → α ↦ ∏ i : ι, f i (x i)) (Measure.pi (fun _ : ι ↦ μ)) ∧
    (∫ x : ι → α, ∏ i : ι, f i (x i) ∂Measure.pi (fun _ : ι ↦ μ)) =
      ∏ i : ι, ∫ a, f i a ∂μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e.symm
  have hmp : MeasurePreserving ePi (Measure.pi (fun _ : Fin (Fintype.card ι) ↦ μ))
      (Measure.pi (fun _ : ι ↦ μ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e.symm
  have hfin := integral_pi_prod_real μ (fun j ↦ f (e.symm j)) (fun j ↦ hf (e.symm j))
  have hrew : ∀ y : Fin (Fintype.card ι) → α,
      (∏ i : ι, f i (ePi y i)) = ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j) := fun y ↦ by
    refine (Fintype.prod_equiv e.symm (fun j ↦ f (e.symm j) (y j))
      (fun i ↦ f i (ePi y i)) fun j ↦ ?_).symm
    dsimp only [ePi]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp_emb ePi.measurableEmbedding]
    exact hfin.1.congr (ae_of_all _ fun y ↦ (hrew y).symm)
  · rw [← hmp.integral_comp' (g := fun x : ι → α ↦ ∏ i : ι, f i (x i))]
    simp_rw [hrew, hfin.2]
    exact (Fintype.prod_equiv e (fun i ↦ ∫ a, f i a ∂μ)
      (fun j ↦ ∫ a, f (e.symm j) a ∂μ) fun i ↦ by simp).symm

/-- Factorization of product expectations under `gaussPi ι`. -/
theorem integral_prod_gaussPi {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) gauss1D) :
    (∫ x : ι → ℝ, ∏ i : ι, f i (x i) ∂gaussPi ι) = ∏ i : ι, ∫ a, f i a ∂gauss1D :=
  (integral_pi_prod_fintype_real gauss1D f hf).2

/-- MGF of a linear functional under `gaussPi`: `E[exp (⟨a, X⟩)] = exp (‖a‖₂² / 2)`. -/
theorem integral_exp_dot_gaussPi {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∫ x : ι → ℝ, Real.exp (∑ i : ι, a i * x i) ∂gaussPi ι) =
      Real.exp ((∑ i : ι, (a i) ^ 2) / 2) := by
  have hrew : (fun x : ι → ℝ ↦ Real.exp (∑ i : ι, a i * x i)) =
      fun x ↦ ∏ i : ι, Real.exp (a i * x i) := funext fun x ↦ Real.exp_sum _ _
  rw [hrew, gaussPi, (integral_pi_prod_fintype_real gauss1D _
    fun i ↦ integrable_exp_mul_gauss1D (a i)).2]
  simp_rw [integral_exp_mul_gauss1D]
  rw [← Real.exp_sum, ← Finset.sum_div]

/-- `exp (c * eucNorm x)` is integrable under `gaussPi ι` for every `c : ℝ`. -/
theorem integrable_exp_mul_eucNorm_gaussPi {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (c * eucNorm x)) (gaussPi ι) := by
  have hdom := (integral_pi_prod_fintype_real gauss1D
    (fun (_ : ι) (u : ℝ) ↦ Real.exp (|c| * u) + Real.exp (-|c| * u))
    (fun _ ↦ (integrable_exp_mul_gauss1D |c|).add (integrable_exp_mul_gauss1D (-|c|)))).1
  refine hdom.mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_eucNorm)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (c * eucNorm x)
      ≤ Real.exp (|c| * ∑ i : ι, |x i|) := by
        refine Real.exp_le_exp.mpr ?_
        calc c * eucNorm x
            ≤ |c| * eucNorm x := mul_le_mul_of_nonneg_right (le_abs_self c) (eucNorm_nonneg x)
          _ ≤ |c| * ∑ i : ι, |x i| :=
              mul_le_mul_of_nonneg_left (eucNorm_le_sum_abs x) (abs_nonneg c)
    _ = ∏ i : ι, Real.exp (|c| * |x i|) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ i : ι, (Real.exp (|c| * x i) + Real.exp (-|c| * x i)) := by
        have hple : ∀ (s : Finset ι),
            ∏ i ∈ s, Real.exp (|c| * |x i|) ≤
              ∏ i ∈ s, (Real.exp (|c| * x i) + Real.exp (-|c| * x i)) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have h1 : Real.exp (|c| * |x a|) ≤ Real.exp (|c| * x a) + Real.exp (-|c| * x a) := by
              rcases le_total 0 (x a) with h | h
              · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-|c| * x a)]
              · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|c| * x a)]
            exact mul_le_mul h1 ih (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        exact hple univ

/-- `eucNorm x ^ n` is integrable under `gaussPi ι` for every `n : ℕ`. -/
theorem integrable_eucNorm_pow_gaussPi {ι : Type*} [Fintype ι] (n : ℕ) :
    Integrable (fun x : ι → ℝ ↦ eucNorm x ^ n) (gaussPi ι) := by
  refine ((integrable_exp_mul_eucNorm_gaussPi (ι := ι) 1).const_mul (n.factorial : ℝ)).mono'
    (continuous_eucNorm.pow n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (eucNorm_nonneg x) n)]
  have h := Real.pow_div_factorial_le_exp (eucNorm x) (eucNorm_nonneg x) n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simpa only [one_mul, mul_comm] using (div_le_iff₀ hpos).mp h

/-- Coordinate expectation `E[f (x i)] = E_g[f g]` under `gaussPi`. -/
theorem integral_eval_gaussPi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) (f : ℝ → E) (hf : AEStronglyMeasurable f gauss1D) :
    (∫ x : ι → ℝ, f (x i) ∂gaussPi ι) = ∫ u : ℝ, f u ∂gauss1D := by
  have hmp : MeasurePreserving (Function.eval i) (gaussPi ι) gauss1D :=
    MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gauss1D) i
  have h1 := integral_map (μ := gaussPi ι) hmp.measurable.aemeasurable
    (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at h1
  exact h1.symm

/-- Expected Euclidean norm bound `E[eucNorm X] ≤ √(card ι)`. -/
theorem integral_eucNorm_gaussPi_le {ι : Type*} [Fintype ι] :
    (∫ x : ι → ℝ, eucNorm x ∂gaussPi ι) ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  have hsq : (∫ x : ι → ℝ, eucNorm x ∂gaussPi ι) ^ 2 ≤
      ∫ x : ι → ℝ, eucNorm x ^ 2 ∂gaussPi ι := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ 2) := convexOn_pow 2
    exact hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun x ↦ eucNorm_nonneg x)
      (by simpa using integrable_eucNorm_pow_gaussPi (ι := ι) 1)
      (integrable_eucNorm_pow_gaussPi (ι := ι) 2)
  have heval : (∫ x : ι → ℝ, eucNorm x ^ 2 ∂gaussPi ι) = (Fintype.card ι : ℝ) := by
    simp_rw [eucNorm_sq]
    have hint : ∀ i : ι, Integrable (fun x : ι → ℝ ↦ (x i) ^ 2) (gaussPi ι) := fun i ↦
      (integrable_eucNorm_pow_gaussPi (ι := ι) 2).mono'
        ((continuous_apply i).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), eucNorm_sq]
          exact Finset.single_le_sum (f := fun j ↦ (x j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
    rw [integral_finsetSum univ fun i _ ↦ hint i]
    have hterm : ∀ i : ι, (∫ x : ι → ℝ, (x i) ^ 2 ∂gaussPi ι) = 1 := fun i ↦ by
      rw [integral_eval_gaussPi i (fun u ↦ u ^ 2) (continuous_pow 2).aestronglyMeasurable,
        integral_sq_gauss1D]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [heval] at hsq
  have hint_nn : 0 ≤ ∫ x : ι → ℝ, eucNorm x ∂gaussPi ι :=
    integral_nonneg fun x ↦ eucNorm_nonneg x
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι)),
    Real.sqrt_nonneg (Fintype.card ι : ℝ)]

/-- `exp (c * eucNorm y - a * eucNorm y ^ 2)` is Lebesgue integrable on `ι → ℝ` for `a > 0`. -/
theorem integrable_exp_neg_quad_pi {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun y : ι → ℝ ↦ Real.exp (c * eucNorm y - a * eucNorm y ^ 2)) volume := by
  have hprod : Integrable (fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (|c| * |y i| - a * (y i) ^ 2))
      volume := by
    have hvol : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) := rfl
    rw [hvol]
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let ePi : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
    have hmp : MeasurePreserving ePi
        (Measure.pi (fun _ : Fin (Fintype.card ι) ↦ (volume : Measure ℝ)))
        (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ (volume : Measure ℝ)) e.symm
    rw [← hmp.integrable_comp_emb ePi.measurableEmbedding]
    have hfin : ∀ n : ℕ, Integrable (fun y : Fin n → ℝ ↦
        ∏ i : Fin n, Real.exp (|c| * |y i| - a * (y i) ^ 2))
        (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))) := by
      intro n
      induction n with
      | zero =>
        have : IsProbabilityMeasure (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))) := by
          refine ⟨?_⟩
          have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by
            ext; simp
          rw [huniv, Measure.pi_pi]; simp
        exact (integrable_const (1 : ℝ)).congr (ae_of_all _ fun _ ↦ by simp)
      | succ n ih =>
        let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
        have hmp0 := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0
        have hp : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
            Real.exp (|c| * |p.1| - a * p.1 ^ 2) *
              ∏ i : Fin n, Real.exp (|c| * |p.2 i| - a * (p.2 i) ^ 2))
            ((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)))) :=
          (integrable_exp_quad ha |c|).mul_prod ih
        have h1 := (hmp0.integrable_comp_emb e0.measurableEmbedding).mpr hp
        refine h1.congr (ae_of_all _ fun y ↦ ?_)
        simp [Fin.prod_univ_succ, Fin.tail]
    refine (hfin (Fintype.card ι)).congr (ae_of_all _ fun y ↦ ?_)
    refine Fintype.prod_equiv e.symm (fun j ↦ Real.exp (|c| * |y j| - a * (y j) ^ 2))
      (fun i ↦ Real.exp (|c| * |ePi y i| - a * (ePi y i) ^ 2)) fun j ↦ ?_
    dsimp only [ePi]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  refine hprod.mono'
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_eucNorm).sub
        (continuous_const.mul (continuous_eucNorm.pow 2)))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, eucNorm_sq]
  have h1 : c * eucNorm y ≤ |c| * eucNorm y :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (eucNorm_nonneg y)
  have h2 : |c| * eucNorm y ≤ |c| * ∑ i : ι, |y i| :=
    mul_le_mul_of_nonneg_left (eucNorm_le_sum_abs y) (abs_nonneg c)
  linarith

/-- Product of two `gaussPi ι` measures is invariant under the 2D rotation
`(x, y) ↦ (sin θ • x + cos θ • y, cos θ • x - sin θ • y)`. -/
theorem measurePreserving_rot_gaussPi {ι : Type*} [Fintype ι] (θ : ℝ) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (Real.sin θ • p.1 + Real.cos θ • p.2, Real.cos θ • p.1 - Real.sin θ • p.2))
      ((gaussPi ι).prod (gaussPi ι)) ((gaussPi ι).prod (gaussPi ι)) := by
  classical
  let e : (ι ⊕ ι → ℝ) ≃ᵐ (ι → ℝ) × (ι → ℝ) :=
    { toFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun i ↦ z (Sum.inr i))
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun z ↦ funext fun k ↦ by cases k <;> rfl
      right_inv := fun ⟨x, y⟩ ↦ by ext i <;> rfl
      measurable_toFun :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i))
      measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
        cases k with
        | inl i => exact (measurable_pi_apply i).comp measurable_fst
        | inr i => exact (measurable_pi_apply i).comp measurable_snd }
  have hmp_e : MeasurePreserving e (gaussPi (ι ⊕ ι)) ((gaussPi ι).prod (gaussPi ι)) := by
    refine ⟨e.measurable, ?_⟩
    have hboxes : ∀ (S T : ι → Set ℝ), (∀ i, MeasurableSet (S i)) → (∀ i, MeasurableSet (T i)) →
        ((gaussPi (ι ⊕ ι)).map e) (Set.univ.pi S ×ˢ Set.univ.pi T) =
        gaussPi ι (Set.univ.pi S) * gaussPi ι (Set.univ.pi T) := fun S T hS hT ↦ by
      rw [Measure.map_apply e.measurable ((MeasurableSet.univ_pi hS).prod
        (MeasurableSet.univ_pi hT))]
      have hpre_box : e ⁻¹' (Set.univ.pi S ×ˢ Set.univ.pi T) =
          Set.univ.pi (Sum.elim S T) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
          Sum.forall, Sum.elim_inl, Sum.elim_inr]
        rfl
      rw [hpre_box, gaussPi, gaussPi, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
        Fintype.prod_sum_type]
      simp
    have hmap_prob : IsProbabilityMeasure ((gaussPi (ι ⊕ ι)).map e) :=
      ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext_of_generateFrom_of_iUnion
      (C := Set.image2 (· ×ˢ ·)
        (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)})
        (Set.univ.pi '' {T : ι → Set ℝ | ∀ i, MeasurableSet (T i)}))
      (B := fun _ : ℕ ↦ Set.univ) ?_ ?_ ?_ ?_ ?_ ?_
    · have hgen : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
          MeasurableSpace.generateFrom
            (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)}) := by
        refine le_antisymm ?_ ?_
        · rw [MeasurableSpace.pi, iSup_le_iff]
          intro i t ⟨s, hs, ht⟩
          subst ht
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨fun j ↦ if j = i then s else Set.univ, fun j ↦ ?_, ?_⟩
          · dsimp only; split_ifs; exacts [hs, MeasurableSet.univ]
          · ext x; simp [Set.mem_pi]
        · rw [MeasurableSpace.generateFrom_le_iff]
          rintro _ ⟨S, hS, rfl⟩
          exact MeasurableSet.univ_pi hS
      have hspan : IsCountablySpanning
          (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)}) :=
        ⟨fun _ ↦ Set.univ.pi (fun _ ↦ Set.univ),
          fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, rfl⟩,
          by simp [Set.iUnion_const]⟩
      have hprod_m : (Prod.instMeasurableSpace : MeasurableSpace ((ι → ℝ) × (ι → ℝ))) =
          @Prod.instMeasurableSpace _ _
            (MeasurableSpace.generateFrom
              (Set.univ.pi '' {S : ι → Set ℝ | ∀ i, MeasurableSet (S i)}))
            (MeasurableSpace.generateFrom
              (Set.univ.pi '' {T : ι → Set ℝ | ∀ i, MeasurableSet (T i)})) := by
        rw [← hgen]
      rw [hprod_m]
      exact generateFrom_prod_eq hspan hspan
    · rintro _ ⟨_, ⟨S₁, hS₁, rfl⟩, _, ⟨T₁, hT₁, rfl⟩, rfl⟩
        _ ⟨_, ⟨S₂, hS₂, rfl⟩, _, ⟨T₂, hT₂, rfl⟩, rfl⟩ _
      rw [Set.prod_inter_prod, ← Set.pi_inter_distrib, ← Set.pi_inter_distrib]
      exact ⟨_, ⟨fun i ↦ S₁ i ∩ S₂ i, fun i ↦ (hS₁ i).inter (hS₂ i), rfl⟩,
        _, ⟨fun i ↦ T₁ i ∩ T₂ i, fun i ↦ (hT₁ i).inter (hT₂ i), rfl⟩, rfl⟩
    · simp [Set.iUnion_const]
    · intro _
      refine ⟨Set.univ, ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩,
        Set.univ, ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩, by simp⟩
    · intro _
      rw [measure_univ]
      exact ENNReal.one_ne_top
    · rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
      rw [hboxes S T hS hT, Measure.prod_prod]
  let R : (ι ⊕ ι → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun := fun z k ↦ match k with
        | Sum.inl i => Real.sin θ * z (Sum.inl i) + Real.cos θ * z (Sum.inr i)
        | Sum.inr i => Real.cos θ * z (Sum.inl i) - Real.sin θ * z (Sum.inr i)
      map_add' := fun z w ↦ funext fun k ↦ by cases k <;> simp <;> ring
      map_smul' := fun c z ↦ funext fun k ↦ by cases k <;> simp <;> ring }
  have hR_orth : ∀ z : ι ⊕ ι → ℝ, ∑ k : ι ⊕ ι, (R z k) ^ 2 = ∑ k : ι ⊕ ι, (z k) ^ 2 := fun z ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [R, LinearMap.coe_mk, AddHom.coe_mk]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (z (Sum.inl i)), sq_nonneg (z (Sum.inr i))]
  have hmp_R := measurePreserving_orth_gaussPi R hR_orth
  have hmp_einv : MeasurePreserving e.symm ((gaussPi ι).prod (gaussPi ι)) (gaussPi (ι ⊕ ι)) :=
    hmp_e.symm
  have hcomp := (hmp_e.comp hmp_R).comp hmp_einv
  have hfun : (((e : (ι ⊕ ι → ℝ) → (ι → ℝ) × (ι → ℝ)) ∘ (R : (ι ⊕ ι → ℝ) → (ι ⊕ ι → ℝ))) ∘
      (e.symm : (ι → ℝ) × (ι → ℝ) → (ι ⊕ ι → ℝ))) =
      fun p : (ι → ℝ) × (ι → ℝ) ↦
        (Real.sin θ • p.1 + Real.cos θ • p.2, Real.cos θ • p.1 - Real.sin θ • p.2) := by
    funext ⟨x, y⟩
    ext i <;> simp [e, R]
  rwa [hfun] at hcomp

/-- Any Euclidean-Lipschitz function is integrable under `gaussPi ι`. -/
theorem integrable_of_eucLipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) :
    Integrable f (gaussPi ι) := by
  have hdom := ((integrable_eucNorm_pow_gaussPi (ι := ι) 1).const_mul K).add
    (integrable_const |f 0|)
  refine hdom.mono' (continuous_of_eucLipschitz hK hlip).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h0 : |f x - f 0| ≤ K * eucNorm x := by simpa using hlip x 0
  have htri : |f x| ≤ |f x - f 0| + |f 0| := by
    simpa [sub_add_cancel] using abs_add_le (f x - f 0) (f 0)
  simpa [pow_one] using (show |f x| ≤ K * eucNorm x + |f 0| by linarith)

/-- `exp (s * (f x - c))` is integrable under `gaussPi ι` for any Euclidean-Lipschitz `f`. -/
theorem integrable_exp_of_eucLipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) (s c : ℝ) :
    Integrable (fun x ↦ Real.exp (s * (f x - c))) (gaussPi ι) := by
  refine ((integrable_exp_mul_eucNorm_gaussPi (ι := ι) (|s| * K)).const_mul
    (Real.exp (|s| * |f 0 - c|))).mono'
    (Real.continuous_exp.comp
      (continuous_const.mul
        ((continuous_of_eucLipschitz hK hlip).sub continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h0 : |f x - f 0| ≤ K * eucNorm x := by simpa using hlip x 0
  have htri : |f x - c| ≤ |f 0 - c| + K * eucNorm x := by
    have := abs_add_le (f x - f 0) (f 0 - c)
    have heq : (f x - f 0) + (f 0 - c) = f x - c := by ring
    rw [heq] at this; linarith
  calc s * (f x - c) ≤ |s * (f x - c)| := le_abs_self _
    _ = |s| * |f x - c| := abs_mul _ _
    _ ≤ |s| * (|f 0 - c| + K * eucNorm x) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
    _ = |s| * |f 0 - c| + |s| * K * eucNorm x := by ring

end ProductGaussian

end Papers.arxiv_2301_12925
