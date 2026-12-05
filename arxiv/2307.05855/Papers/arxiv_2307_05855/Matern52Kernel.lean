module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.RadialKernelMixtures
public import PaperLib.Analysis.SpecialFunctions.MaternKernel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Anisotropic Matérn `5/2` Gradient-Enhanced Kernel and Conditioning Bound

Formalization of the anisotropic Matérn `5/2` kernel (`Eq_kern_Mat5f2`, Section 6.2) of
André L. Marchildon and David W. Zingg, *A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes* (`arXiv:2307.05855v1`), under standard Lean axioms:

- Bridge to the canonical Matérn radial profile `Real.maternProfile (5 / 2)` via modified Bessel
  recurrence and half-integer formulas.
- Exact `HasDerivAt` first and mixed second partial derivatives across all `γ, x, y` (including
  `x = y`).
- Generalized preconditioner `Eq_Pmat_gen` (`precondMatrix γ = √(diag K_{∇,M5/2})`) and
  preconditioning congruence `P⁻¹ K_{∇,M5/2} P⁻¹ = K̃_{∇,M5/2}`.
- Gaussian scale-mixture positive semidefiniteness against `Real.maternMixingDensity (5 / 2)`,
  correlation-matrix verification (`IsCorrelationMatrix`), and `O(n_x d)` condition-number bound.

## Main declarations

- `Papers.arxiv_2307_05855.matern52Kernel`, `Papers.arxiv_2307_05855.matern52Kernel_def`,
  `Papers.arxiv_2307_05855.matern52Kernel_eq_maternProfile`,
  `Papers.arxiv_2307_05855.matern52Kernel_hasDerivAt_left`,
  `Papers.arxiv_2307_05855.matern52Kernel_hasDerivAt_right`,
  `Papers.arxiv_2307_05855.matern52KernelDerivLeft_hasDerivAt_right`.
- `Papers.arxiv_2307_05855.matern52GradKernelMatrix`,
  `Papers.arxiv_2307_05855.matern52PrecondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.precondMatrix_eq_sqrt_diag_matern52GradKernelMatrix`,
  `Papers.arxiv_2307_05855.precond_conj_matern52GradKernelMatrix`.
- `Papers.arxiv_2307_05855.posSemidef_matern52GradKernelMatrix`,
  `Papers.arxiv_2307_05855.posSemidef_matern52PrecondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.isCorrelationMatrix_matern52PrecondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.l2CondNumber_matern52PrecondGradCovMatrix_le`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`), Section 6.2 (`Eq_kern_Mat5f2`, l. 587–595).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
open MeasureTheory

namespace Papers.arxiv_2307_05855

private lemma scaledSqSum_symm_matern {d : ℕ} (γ x y : Fin d → ℝ) :
    (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) = ∑ i : Fin d, (γ i * (y i - x i)) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_scaledSqSum_matern {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ ∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2)
      (2 * (γ i) ^ 2 * (x i - y i)) (x i) := by
  have hterm (l : Fin d) : HasDerivAt (fun t ↦ (γ l * (Function.update x i t l - y l)) ^ 2)
      (if l = i then 2 * (γ i) ^ 2 * (x i - y i) else 0) (x i) := by
    by_cases hli : l = i
    · subst hli
      have h1 : HasDerivAt (fun t : ℝ ↦ γ l * (t - y l)) (γ l) (x l) := by
        simpa using ((hasDerivAt_id (x l)).sub_const (y l)).const_mul (γ l)
      refine ((h1.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [Function.update_self])).congr_deriv (by simp only [↓reduceIte]; ring)
    · have hc : (fun t ↦ (γ l * (Function.update x i t l - y l)) ^ 2) =
          fun _ ↦ (γ l * (x l - y l)) ^ 2 := by ext t; simp [Function.update_of_ne hli]
      rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hli]; exact hasDerivAt_const (x i) _
  have hs := HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
  convert hs using 1; ext t; simp [Finset.sum_apply]

private lemma hasDerivAt_neg_sq_diff_matern {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) :
    HasDerivAt (fun t ↦ -(γ i) ^ 2 * (x i - Function.update y j t i))
      (if i = j then (γ i) ^ 2 else 0) (y j) := by
  by_cases hij : i = j
  · subst hij
    have h1 : HasDerivAt (fun t : ℝ ↦ x i - t) (-1) (y i) :=
      ((hasDerivAt_const (y i) (x i)).sub (hasDerivAt_id (y i))).congr_deriv (by ring)
    simpa [Function.update_self] using h1.const_mul (-(γ i) ^ 2)
  · have hc : (fun t ↦ -(γ i) ^ 2 * (x i - Function.update y j t i)) =
        fun _ ↦ -(γ i) ^ 2 * (x i - y i) := by ext t; simp [Function.update_of_ne hij]
    rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hij]; exact hasDerivAt_const (y j) _

/-! ### Matérn `5/2` kernel and gradient-enhanced correlation matrix (`Eq_kern_Mat5f2`) -/

section Matern52Kernel

/-- Anisotropic Matérn `5/2` kernel `(1 + √3 r + r²) exp(-√3 r)` (`Eq_kern_Mat5f2`). -/
noncomputable def matern52Kernel {d : ℕ} (γ x y : Fin d → ℝ) : ℝ :=
  (1 + Real.sqrt 3 * Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) +
      Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) ^ 2) *
    Real.exp (-Real.sqrt 3 * Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2))

/-- Definitional expansion of `matern52Kernel`. -/
theorem matern52Kernel_def {d : ℕ} (γ x y : Fin d → ℝ) :
    matern52Kernel γ x y =
      (1 + Real.sqrt 3 * Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) +
          Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) ^ 2) *
        Real.exp (-Real.sqrt 3 * Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2)) := by rfl

/-- On the diagonal `x = y`, `matern52Kernel` equals `1`. -/
@[simp, grind =]
theorem matern52Kernel_self {d : ℕ} (γ x : Fin d → ℝ) : matern52Kernel γ x x = 1 := by
  simp [matern52Kernel_def]

/-- `matern52Kernel` is symmetric in `x` and `y`. -/
theorem matern52Kernel_symm {d : ℕ} (γ x y : Fin d → ℝ) :
    matern52Kernel γ x y = matern52Kernel γ y x := by
  simp only [matern52Kernel_def, scaledSqSum_symm_matern γ x y]

/-- `matern52Kernel` is strictly positive everywhere. -/
theorem matern52Kernel_pos {d : ℕ} (γ x y : Fin d → ℝ) : 0 < matern52Kernel γ x y := by
  rw [matern52Kernel_def]; positivity

/-- `matern52Kernel` is bounded above by `1`. -/
theorem matern52Kernel_le_one {d : ℕ} (γ x y : Fin d → ℝ) : matern52Kernel γ x y ≤ 1 := by
  rw [matern52Kernel_def]
  set r := Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2); set z := Real.sqrt 3 * r
  have hz : 0 ≤ z := by positivity
  have hz2 : z ^ 2 = 3 * r ^ 2 := by dsimp [z]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hexp : 1 + z + z ^ 2 / 2 ≤ Real.exp z := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hz 3
  have hpoly : 1 + Real.sqrt 3 * r + r ^ 2 ≤ Real.exp z := by
    have : 1 + Real.sqrt 3 * r + r ^ 2 = 1 + z + z ^ 2 / 3 := by dsimp [z]; linarith
    linarith [sq_nonneg z]
  simpa [← Real.exp_add, show -Real.sqrt 3 * r = -z by dsimp [z]; ring] using
    mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-z)).le

private lemma maternProfile_half_eq {s : ℝ} (hs : 0 ≤ s) :
    Real.maternProfile (1 / 2) s = Real.exp (-s) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [Real.maternProfile_zero]
  · rw [Real.maternProfile_of_ne_zero (1 / 2) hpos.ne', abs_of_pos hpos,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.Gamma_one_half_eq, Real.besselK_one_half hpos, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hpos).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma maternProfile_three_halves_eq {r : ℝ} (hr : 0 ≤ r) :
    Real.maternProfile (3 / 2) r = (1 + Real.sqrt 3 * r) * Real.exp (-Real.sqrt 3 * r) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [Real.maternProfile_zero]
  · set z := Real.sqrt 3 * r
    have hz : 0 < z := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hpos
    have h2 : (2 : ℝ) ^ ((1 : ℝ) - 3 / 2) = (Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        ← Real.sqrt_eq_rpow]
    have hG : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hz32 : z ^ (3 / 2 : ℝ) = z * Real.sqrt z := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [Real.maternProfile_of_ne_zero (3 / 2) hpos.ne', abs_of_pos hpos,
      show (2 : ℝ) * (3 / 2) = 3 by norm_num, h2, hG, hz32, Real.besselK_three_halves hz,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, show -Real.sqrt 3 * r = -z by ring]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hz).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', hz.ne']
    nlinarith [Real.sq_sqrt zero_le_two]

/-- Bridge from `matern52Kernel` to the canonical Matérn radial profile `Real.maternProfile (5 / 2)`
via the modified Bessel recurrence and half-integer formulas. -/
theorem matern52Kernel_eq_maternProfile {d : ℕ} (γ x y : Fin d → ℝ) :
    matern52Kernel γ x y =
      Real.maternProfile (5 / 2)
        (Real.sqrt (3 / 5) * Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2)) := by
  rw [matern52Kernel_def]
  set r := Real.sqrt (∑ i : Fin d, (γ i * (x i - y i)) ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i : Fin d, (γ i * (x i - y i)) ^ 2)) with hr0 | hrpos
  · rw [show r = 0 from hr0.symm]; simp [Real.maternProfile_zero]
  · set s := Real.sqrt (3 / 5) * r
    have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hrpos
    set z := Real.sqrt 3 * r
    have hz : 0 < z := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hrpos
    have hzs : Real.sqrt (2 * (5 / 2 : ℝ)) * s = z := by
      dsimp [s, z]; rw [show (2 : ℝ) * (5 / 2) = 5 by norm_num, ← mul_assoc,
        ← Real.sqrt_mul (by norm_num), show (5 : ℝ) * (3 / 5) = 3 by norm_num]
    have hbK : Real.besselK (5 / 2) z =
        Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * (1 + 3 / z + 3 / z ^ 2) := by
      have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hz
      rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
        sub_eq_iff_eq_add] at hrec
      rw [hrec, Real.besselK_one_half hz, Real.besselK_three_halves hz]
      field_simp [hz.ne']; ring
    have hG52 : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    have h2 : (2 : ℝ) ^ ((1 : ℝ) - 5 / 2) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 5 / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hz52 : z ^ (5 / 2 : ℝ) = z ^ 2 * Real.sqrt z := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    have hz2 : z ^ 2 = 3 * r ^ 2 := by dsimp [z]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [Real.maternProfile_of_ne_zero (5 / 2) hs.ne', abs_of_pos hs, hzs, h2, hG52, hz52, hbK,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, show -Real.sqrt 3 * r = -z by ring]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hz).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', hz.ne']
    nlinarith [Real.sq_sqrt zero_le_two, hz2]

/-- First partial derivative `∂k_{M5/2}(x, y)/∂x_i`. -/
noncomputable def matern52KernelDerivLeft {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) : ℝ :=
  -(γ i) ^ 2 * (x i - y i) * (1 + Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) *
    Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2))

/-- Definitional expansion of `matern52KernelDerivLeft`. -/
theorem matern52KernelDerivLeft_def {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) :
    matern52KernelDerivLeft γ x y i = -(γ i) ^ 2 * (x i - y i) *
      (1 + Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) *
      Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) := by rfl

/-- First partial derivative `∂k_{M5/2}(x, y)/∂y_j`. -/
noncomputable def matern52KernelDerivRight {d : ℕ} (γ x y : Fin d → ℝ) (j : Fin d) : ℝ :=
  (γ j) ^ 2 * (x j - y j) * (1 + Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) *
    Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2))

/-- Definitional expansion of `matern52KernelDerivRight`. -/
theorem matern52KernelDerivRight_def {d : ℕ} (γ x y : Fin d → ℝ) (j : Fin d) :
    matern52KernelDerivRight γ x y j = (γ j) ^ 2 * (x j - y j) *
      (1 + Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) *
      Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) := by rfl

/-- Mixed second partial derivative `∂²k_{M5/2}(x, y)/(∂x_i ∂y_j)`. -/
noncomputable def matern52KernelMixedDeriv {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) : ℝ :=
  ((if i = j then (γ i) ^ 2 *
      (1 + Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) else 0) -
    3 * (γ i) ^ 2 * (γ j) ^ 2 * (x i - y i) * (x j - y j)) *
    Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2))

/-- Definitional expansion of `matern52KernelMixedDeriv`. -/
theorem matern52KernelMixedDeriv_def {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) :
    matern52KernelMixedDeriv γ x y i j = ((if i = j then (γ i) ^ 2 *
        (1 + Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) else 0) -
      3 * (γ i) ^ 2 * (γ j) ^ 2 * (x i - y i) * (x j - y j)) *
      Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) := by rfl

private lemma radial_sqrt3_hasDerivAt {d : ℕ} {ψ χ : ℝ → ℝ}
    (hderiv : ∀ z > 0, HasDerivAt ψ (-z * χ z) z)
    (hquad : ∀ z ≥ 0, |ψ z - ψ 0| ≤ z ^ 2) (γ x y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt
      (fun t ↦ ψ (Real.sqrt 3 * Real.sqrt
        (∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2)))
      (-3 * (γ i) ^ 2 * (x i - y i) *
        χ (Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2))) (x i) := by
  set u : ℝ → ℝ := fun t ↦ ∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2
  have hu_at : u (x i) = ∑ l : Fin d, (γ l * (x l - y l)) ^ 2 := by
    simp [u, Function.update_eq_self]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ u (x i)) with hu0 | hupos
  · have hsum0 : ∑ l : Fin d, (γ l * (x l - y l)) ^ 2 = 0 := hu_at.symm.trans hu0.symm
    have hterm0 (l : Fin d) : γ l * (x l - y l) = 0 := (pow_eq_zero_iff two_ne_zero).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 l (Finset.mem_univ l))
    have hgi : (γ i) ^ 2 * (x i - y i) = 0 := by
      calc (γ i) ^ 2 * (x i - y i) = γ i * (γ i * (x i - y i)) := by ring
        _ = 0 := by rw [hterm0 i, mul_zero]
    rw [show -3 * (γ i) ^ 2 * (x i - y i) *
        χ (Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) = 0 by
      rw [show -3 * (γ i) ^ 2 * (x i - y i) = -3 * ((γ i) ^ 2 * (x i - y i)) by ring, hgi]; ring,
      hasDerivAt_iff_tendsto]
    have hut (t : ℝ) : u t = (γ i * (t - x i)) ^ 2 := by
      dsimp only [u]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero fun l hl ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1, hterm0 l, zero_pow two_ne_zero],
        add_zero, Function.update_self,
        show γ i * (t - y i) = γ i * (t - x i) + γ i * (x i - y i) by ring, hterm0 i, add_zero]
    refine squeeze_zero (g := fun t ↦ 3 * (γ i) ^ 2 * |t - x i|) (fun _ ↦ by positivity)
      (fun t ↦ ?_) (by simpa using (Continuous.tendsto (by fun_prop : Continuous
        fun t : ℝ ↦ 3 * (γ i) ^ 2 * |t - x i|) (x i)))
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, Function.update_eq_self, hsum0,
      Real.sqrt_zero, mul_zero]
    by_cases htx : t = x i
    · subst htx; simp [Function.update_eq_self, hsum0]
    · set z := Real.sqrt 3 * Real.sqrt (u t)
      have hz2 : z ^ 2 = 3 * (γ i) ^ 2 * |t - x i| ^ 2 := by
        dsimp [z]; rw [mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by rw [hut]; exact sq_nonneg _), hut, sq_abs]; ring
      have habs_pos : 0 < |t - x i| := abs_pos.mpr (sub_ne_zero.mpr htx)
      have hq := hquad z (by positivity); rw [hz2] at hq
      calc |t - x i|⁻¹ * |ψ z - ψ 0| ≤ |t - x i|⁻¹ * (3 * (γ i) ^ 2 * |t - x i| ^ 2) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ = 3 * (γ i) ^ 2 * |t - x i| := by field_simp [habs_pos.ne']
  · set r := Real.sqrt (u (x i)); have hr_pos : 0 < r := Real.sqrt_pos.mpr hupos
    have hsqd : HasDerivAt (fun t ↦ Real.sqrt (u t))
        ((2 * (γ i) ^ 2 * (x i - y i)) / (2 * r)) (x i) :=
      ((Real.hasDerivAt_sqrt hupos.ne').comp (x i)
        (hasDerivAt_scaledSqSum_matern γ x y i)).congr_deriv (by ring)
    refine ((hderiv (Real.sqrt 3 * r) (by positivity)).comp (x i)
      (hsqd.const_mul (Real.sqrt 3))).congr_deriv ?_
    have hr_eq : r = Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) := by dsimp [r]; rw [hu_at]
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← hr_eq]
    calc -(Real.sqrt 3 * r) * χ (Real.sqrt 3 * r) *
          (Real.sqrt 3 * (2 * (γ i) ^ 2 * (x i - y i) / (2 * r)))
        = -(Real.sqrt 3) ^ 2 * (γ i) ^ 2 * (x i - y i) * χ (Real.sqrt 3 * r) := by
          field_simp [hr_pos.ne']
      _ = -3 * (γ i) ^ 2 * (x i - y i) * χ (Real.sqrt 3 * r) := by rw [hs3]

private lemma matern_poly_quad {c z : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hz : 0 ≤ z) :
    |(1 + z + c * z ^ 2) * Real.exp (-z) - ((1 + 0 + c * 0 ^ 2) * Real.exp (-0))| ≤ z ^ 2 := by
  rw [show (1 + (0 : ℝ) + c * 0 ^ 2) * Real.exp (-0) = 1 by norm_num, abs_le]
  have hexp_pos := Real.exp_pos (-z)
  have hlow : 1 - z ^ 2 ≤ (1 + z + c * z ^ 2) * Real.exp (-z) := calc
    1 - z ^ 2 = (1 + z) * (1 - z) := by ring
    _ ≤ (1 + z) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-z)]) (by linarith)
    _ ≤ (1 + z + c * z ^ 2) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg z]) hexp_pos.le
  have hexp_z : 1 + z + z ^ 2 / 2 ≤ Real.exp z := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hz 3
  have hup : (1 + z + c * z ^ 2) * Real.exp (-z) ≤ 1 := by
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right
      (show 1 + z + c * z ^ 2 ≤ Real.exp z by nlinarith [sq_nonneg z]) hexp_pos.le
  exact ⟨by linarith, by linarith [sq_nonneg z]⟩

/-- Exact partial derivative `∂k_{M5/2}(x, y)/∂x_i` for all `γ, x, y` (including `x = y`). -/
theorem matern52Kernel_hasDerivAt_left {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ matern52Kernel γ (Function.update x i t) y)
      (matern52KernelDerivLeft γ x y i) (x i) := by
  let ψ₀ : ℝ → ℝ := fun z ↦ (1 + z + (1 / 3 : ℝ) * z ^ 2) * Real.exp (-z)
  let χ₀ : ℝ → ℝ := fun z ↦ (1 / 3 : ℝ) * (1 + z) * Real.exp (-z)
  have hψ₀ : ∀ z > 0, HasDerivAt ψ₀ (-z * χ₀ z) z := fun z _ ↦ by
    have hq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hp : HasDerivAt (fun w : ℝ ↦ 1 + w + (1 / 3 : ℝ) * w ^ 2) (1 + (2 / 3 : ℝ) * z) z :=
      (((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)).add
        (hq.const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
    exact (hp.mul (hasDerivAt_id z).neg.exp).congr_deriv (by dsimp [χ₀]; ring)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ((radial_sqrt3_hasDerivAt hψ₀
    (fun _ hz ↦ matern_poly_quad (by norm_num) (by norm_num) hz) γ x y i
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [matern52Kernel_def]; dsimp only [ψ₀]
    rw [show -Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2) =
      -(Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2)) by
      ring, mul_pow, hs3]
    ring
  · rw [matern52KernelDerivLeft_def]; dsimp only [χ₀]
    rw [show -Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) =
      -(Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2)) by ring]
    ring

/-- Exact partial derivative `∂k_{M5/2}(x, y)/∂y_j` for all `γ, x, y` (including `x = y`). -/
theorem matern52Kernel_hasDerivAt_right {d : ℕ} (γ x y : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun t ↦ matern52Kernel γ x (Function.update y j t))
      (matern52KernelDerivRight γ x y j) (y j) := by
  rw [show (fun t ↦ matern52Kernel γ x (Function.update y j t)) =
      fun t ↦ matern52Kernel γ (Function.update y j t) x from
      funext fun _ ↦ matern52Kernel_symm _ _ _]
  refine (matern52Kernel_hasDerivAt_left γ y x j).congr_deriv ?_
  rw [matern52KernelDerivLeft_def, matern52KernelDerivRight_def, scaledSqSum_symm_matern γ y x]
  ring

/-- Exact mixed second partial derivative `∂/∂y_j (∂k_{M5/2}(x, y)/∂x_i)` for all `γ, x, y`. -/
theorem matern52KernelDerivLeft_hasDerivAt_right {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) :
    HasDerivAt (fun t ↦ matern52KernelDerivLeft γ x (Function.update y j t) i)
      (matern52KernelMixedDeriv γ x y i j) (y j) := by
  let ψ₁ : ℝ → ℝ := fun z ↦ (1 + z) * Real.exp (-z)
  have hψ₁ : ∀ z > 0, HasDerivAt ψ₁ (-z * Real.exp (-z)) z := fun z _ ↦ by
    have hp : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z :=
      ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)).congr_deriv (by ring)
    exact (hp.mul (hasDerivAt_id z).neg.exp).congr_deriv (by dsimp; ring)
  have hrad_xy : HasDerivAt
      (fun t ↦ ψ₁ (Real.sqrt 3 * Real.sqrt
        (∑ l : Fin d, (γ l * (x l - Function.update y j t l)) ^ 2)))
      (3 * (γ j) ^ 2 * (x j - y j) *
        Real.exp (-Real.sqrt 3 * Real.sqrt (∑ l : Fin d, (γ l * (x l - y l)) ^ 2))) (y j) := by
    refine ((radial_sqrt3_hasDerivAt hψ₁ (fun _ hz ↦ by
        simpa [ψ₁] using matern_poly_quad (c := 0) le_rfl (by norm_num) hz) γ y x j
      ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rw [scaledSqSum_symm_matern γ x _])).congr_deriv ?_
    rw [scaledSqSum_symm_matern γ y x, neg_mul_eq_neg_mul]; ring
  refine ((hasDerivAt_neg_sq_diff_matern γ x y i j).mul hrad_xy).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.mul_apply, ψ₁]; rw [matern52KernelDerivLeft_def, neg_mul_eq_neg_mul]; ring
  · dsimp only [ψ₁]; rw [Function.update_eq_self, matern52KernelMixedDeriv_def, neg_mul_eq_neg_mul]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring

/-- Gradient-enhanced Matérn `5/2` kernel matrix `K_{∇,M5/2}(X; γ)`. -/
noncomputable def matern52GradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl a, Sum.inl b => matern52Kernel γ (X a) (X b)
    | Sum.inl a, Sum.inr (j, b) => matern52KernelDerivRight γ (X a) (X b) j
    | Sum.inr (i, a), Sum.inl b => matern52KernelDerivLeft γ (X a) (X b) i
    | Sum.inr (i, a), Sum.inr (j, b) => matern52KernelMixedDeriv γ (X a) (X b) i j

/-- Definitional expansion of `matern52GradKernelMatrix`. -/
theorem matern52GradKernelMatrix_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    matern52GradKernelMatrix X γ = Matrix.of fun u v ↦ match u, v with
      | Sum.inl a, Sum.inl b => matern52Kernel γ (X a) (X b)
      | Sum.inl a, Sum.inr (j, b) => matern52KernelDerivRight γ (X a) (X b) j
      | Sum.inr (i, a), Sum.inl b => matern52KernelDerivLeft γ (X a) (X b) i
      | Sum.inr (i, a), Sum.inr (j, b) => matern52KernelMixedDeriv γ (X a) (X b) i j := by rfl

private lemma matern52GradKernelMatrix_eq_radial {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) :
    matern52GradKernelMatrix X γ =
      radialGradMatrix
        (fun q ↦ (1 + Real.sqrt 3 * Real.sqrt q + Real.sqrt q ^ 2) *
          Real.exp (-Real.sqrt 3 * Real.sqrt q))
        (fun q ↦ (1 + Real.sqrt 3 * Real.sqrt q) * Real.exp (-Real.sqrt 3 * Real.sqrt q))
        (fun q ↦ 3 * Real.exp (-Real.sqrt 3 * Real.sqrt q)) X γ := by
  ext u v; rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩ <;>
    simp [matern52GradKernelMatrix_def, radialGradMatrix_def, matern52Kernel_def,
      matern52KernelDerivRight_def, matern52KernelDerivLeft_def, matern52KernelMixedDeriv_def]
  · ring
  · ring
  · by_cases hij : i = j <;> simp [hij] <;> ring

/-- Diagonal entries of `matern52GradKernelMatrix`. -/
theorem matern52GradKernelMatrix_diag {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (u : GradIdx n_x d) :
    matern52GradKernelMatrix X γ u u =
      match u with | Sum.inl _ => 1 | Sum.inr (i, _) => (γ i) ^ 2 := by
  rcases u with _ | ⟨_, _⟩ <;> simp [matern52GradKernelMatrix_def, matern52KernelMixedDeriv_def]

/-- For `γ ≥ 0`, `precondMatrix γ` coincides with `√(diag(K_{∇,M5/2}))` (`Eq_Pmat_gen`). -/
theorem precondMatrix_eq_sqrt_diag_matern52GradKernelMatrix {n_x d : ℕ}
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    precondMatrix (n_x := n_x) γ =
      Matrix.diagonal fun u ↦ Real.sqrt (matern52GradKernelMatrix X γ u u) :=
  precondMatrix_eq_sqrt_diag_of _ hγ (matern52GradKernelMatrix_diag X γ)

/-- Preconditioned gradient-enhanced Matérn `5/2` kernel matrix `K̃_{∇,M5/2}(X; γ)`. -/
noncomputable def matern52PrecondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  matern52GradKernelMatrix (scaledPoints X γ) (fun _ ↦ 1)

/-- Definitional expansion of `matern52PrecondGradKernelMatrix`. -/
theorem matern52PrecondGradKernelMatrix_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) :
    matern52PrecondGradKernelMatrix X γ =
      matern52GradKernelMatrix (scaledPoints X γ) (fun _ ↦ 1) := by rfl

/-- Preconditioning congruence `P⁻¹ * K_{∇,M5/2} * P⁻¹ = K̃_{∇,M5/2}` whenever `∀ j, γ j ≠ 0`. -/
theorem precond_conj_matern52GradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) :
    (precondMatrix (n_x := n_x) γ)⁻¹ * matern52GradKernelMatrix X γ *
        (precondMatrix (n_x := n_x) γ)⁻¹ =
      matern52PrecondGradKernelMatrix X γ := by
  rw [matern52PrecondGradKernelMatrix_def, matern52GradKernelMatrix_eq_radial,
    matern52GradKernelMatrix_eq_radial]
  exact precond_conj_radialGradMatrix _ _ _ X hγ

private lemma maternMixingDensity_shift {ν b : ℝ} (hν : 1 < ν) (hb : 0 < b) :
    2 * b * Real.maternMixingDensity ν (ν / (ν - 1) * b) * (ν / (ν - 1)) =
      Real.maternMixingDensity (ν - 1) b := by
  have hν1 : 0 < ν - 1 := sub_pos.mpr hν
  have hc : 0 < ν / (ν - 1) := by positivity
  rw [Real.maternMixingDensity_of_pos (by linarith) (mul_pos hc hb),
    Real.maternMixingDensity_of_pos hν1 hb]
  have hG : Real.Gamma ν = (ν - 1) * Real.Gamma (ν - 1) := by simpa using Real.Gamma_add_one hν1.ne'
  have hpow : (ν / (ν - 1) * b) ^ (-ν - 1) = (ν / (ν - 1)) ^ (-ν - 1) * b ^ (-ν - 1) :=
    Real.mul_rpow hc.le hb.le
  have hpow_c : (ν / (ν - 1)) ^ (-ν - 1) * (ν / (ν - 1)) = (ν / (ν - 1)) ^ (-ν) := by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  have hpow_b : b * b ^ (-ν - 1) = b ^ (-(ν - 1) - 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb]; congr 1; ring
  have hbase : (ν / 2) ^ ν * (ν / (ν - 1)) ^ (-ν) = ((ν - 1) / 2) ^ ν := by
    rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hν1.ne']
  have hnum : 2 * ((ν - 1) / 2) ^ ν = (ν - 1) * ((ν - 1) / 2) ^ (ν - 1) := by
    have hp : 0 < (ν - 1) / 2 := div_pos hν1 two_pos
    have hnu : ((ν - 1) / 2) ^ ν = ((ν - 1) / 2) ^ (1 + (ν - 1)) := by congr 1; ring
    rw [hnu, Real.rpow_add hp, Real.rpow_one]; ring
  have hexp : -(ν / 2) / (ν / (ν - 1) * b) = -((ν - 1) / 2) / b := by
    field_simp [hν1.ne', (by linarith : ν ≠ 0), hb.ne']
  rw [hpow, hexp]
  calc 2 * b * ((ν / 2) ^ ν / Real.Gamma ν * ((ν / (ν - 1)) ^ (-ν - 1) * b ^ (-ν - 1)) *
        Real.exp (-((ν - 1) / 2) / b)) * (ν / (ν - 1))
      = 2 * ((ν / 2) ^ ν * ((ν / (ν - 1)) ^ (-ν - 1) * (ν / (ν - 1)))) / Real.Gamma ν *
          (b * b ^ (-ν - 1)) * Real.exp (-((ν - 1) / 2) / b) := by ring
    _ = (ν - 1) * ((ν - 1) / 2) ^ (ν - 1) / ((ν - 1) * Real.Gamma (ν - 1)) *
          b ^ (-(ν - 1) - 1) * Real.exp (-((ν - 1) / 2) / b) := by
        rw [hpow_c, hbase, hnum, hG, hpow_b]
    _ = ((ν - 1) / 2) ^ (ν - 1) / Real.Gamma (ν - 1) * b ^ (-(ν - 1) - 1) *
          Real.exp (-((ν - 1) / 2) / b) := by rw [mul_div_mul_left _ _ hν1.ne']

private lemma matern52_scale_integral_one {q : ℝ} (hq : 0 ≤ q) :
    (1 + Real.sqrt 3 * Real.sqrt q) * Real.exp (-Real.sqrt 3 * Real.sqrt q) =
      ∫ a in Set.Ioi (0 : ℝ), (6 * a / 5) * Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) *
        Real.maternMixingDensity (5 / 2) a := by
  let g : ℝ → ℝ := fun a ↦
    (6 * a / 5) * Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) * Real.maternMixingDensity (5 / 2) a
  have hchg := (MeasureTheory.integral_comp_mul_left_Ioi' g 0 (b := (5 / 3 : ℝ)) (by norm_num)).symm
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hchg; change _ = ∫ a in Set.Ioi (0 : ℝ), g a
  rw [hchg]
  have hcongr : Set.EqOn (fun b : ℝ ↦ (5 / 3 : ℝ) * g ((5 / 3 : ℝ) * b))
      (fun b : ℝ ↦ Real.exp (-b * (Real.sqrt q) ^ 2) * Real.maternMixingDensity (3 / 2) b)
      (Set.Ioi 0) := fun b hb ↦ by
    rw [Set.mem_Ioi] at hb
    have hshift := maternMixingDensity_shift (by norm_num : (1 : ℝ) < 5 / 2) hb
    norm_num at hshift; dsimp only [g]
    rw [← hshift, Real.sq_sqrt hq,
      show -(1 / 2 : ℝ) * (6 * ((5 / 3) * b) / 5) * q = -b * q by ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← Real.maternProfile_eq_integral_exp_mul_maternMixingDensity (by norm_num) (Real.sqrt q),
    maternProfile_three_halves_eq (Real.sqrt_nonneg q)]

private lemma matern52_scale_integral_two {q : ℝ} (hq : 0 ≤ q) :
    3 * Real.exp (-Real.sqrt 3 * Real.sqrt q) =
      ∫ a in Set.Ioi (0 : ℝ), (6 * a / 5) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) *
        Real.maternMixingDensity (5 / 2) a := by
  let g : ℝ → ℝ := fun a ↦
    (6 * a / 5) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) * Real.maternMixingDensity (5 / 2) a
  have hchg := (MeasureTheory.integral_comp_mul_left_Ioi' g 0 (b := (5 : ℝ)) (by norm_num)).symm
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hchg; change _ = ∫ a in Set.Ioi (0 : ℝ), g a
  rw [hchg]
  have hcongr : Set.EqOn (fun b : ℝ ↦ (5 : ℝ) * g (5 * b)) (fun b : ℝ ↦ 3 *
      (Real.exp (-b * (Real.sqrt 3 * Real.sqrt q) ^ 2) * Real.maternMixingDensity (1 / 2) b))
      (Set.Ioi 0) := fun b hb ↦ by
    rw [Set.mem_Ioi] at hb
    have h1 := maternMixingDensity_shift (by norm_num : (1 : ℝ) < 5 / 2)
      (mul_pos (by norm_num : (0 : ℝ) < 3) hb)
    have h2 := maternMixingDensity_shift (by norm_num : (1 : ℝ) < 3 / 2) hb
    norm_num at h1 h2; dsimp only [g]
    rw [show (5 : ℝ) * b = 5 / 3 * (3 * b) by ring, ← h2, ← h1, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hq,
      show -(1 / 2 : ℝ) * (6 * (5 / 3 * (3 * b)) / 5) * q = -b * (3 * q) by ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ← Real.maternProfile_eq_integral_exp_mul_maternMixingDensity (by norm_num)
      (Real.sqrt 3 * Real.sqrt q),
    maternProfile_half_eq (mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg q)), neg_mul]

/-- Positive semidefiniteness of `matern52GradKernelMatrix` via Gaussian scale mixture against
`Real.maternMixingDensity (5 / 2)`. -/
theorem posSemidef_matern52GradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : (matern52GradKernelMatrix X γ).PosSemidef := by
  rw [matern52GradKernelMatrix_eq_radial]
  have hint (k : ℕ) (hk : k ≤ 2) (q : ℝ) (hq : 0 ≤ q) :
      Integrable (fun a ↦ (6 * a / 5) ^ k * Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) *
        Real.maternMixingDensity (5 / 2) a) (volume.restrict (Set.Ioi 0)) := by
    have hk' : (k : ℝ) < 5 / 2 := by
      rcases k with _ | _ | _ | k <;> [norm_num; norm_num; norm_num; omega]
    refine ((Real.integrableOn_rpow_mul_maternMixingDensity_Ioi (ν := 5 / 2) (s := (k : ℝ))
      (by norm_num) hk').const_mul ((6 / 5 : ℝ) ^ k)).mono'
      (((((measurable_id.const_mul 6).div_const 5).pow_const k).mul
        ((((measurable_id.const_mul 6).div_const 5).const_mul (-(1 / 2 : ℝ))).mul_const q).exp).mul
        (Real.measurable_maternMixingDensity (5 / 2))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [Set.mem_Ioi] at ha
    have hexp : Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hdens := Real.maternMixingDensity_nonneg (5 / 2) a
    rw [Real.norm_of_nonneg (by positivity), show (6 * a / 5) ^ k = (6 / 5 : ℝ) ^ k * a ^ k by
      rw [show 6 * a / 5 = (6 / 5 : ℝ) * a by ring, mul_pow], ← Real.rpow_natCast a k]
    calc (6 / 5 : ℝ) ^ k * a ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * (6 * a / 5) * q) *
          Real.maternMixingDensity (5 / 2) a
        ≤ (6 / 5 : ℝ) ^ k * a ^ (k : ℝ) * 1 * Real.maternMixingDensity (5 / 2) a := by gcongr
      _ = (6 / 5 : ℝ) ^ k * (a ^ (k : ℝ) * Real.maternMixingDensity (5 / 2) a) := by ring
  refine posSemidef_radialGradMatrix_of_mixture
    (μ := volume.restrict (Set.Ioi 0)) (scale := fun a ↦ 6 * a / 5)
    (w := Real.maternMixingDensity (5 / 2))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        rw [Set.mem_Ioi] at ha; positivity)
    (Filter.Eventually.of_forall fun a ↦ Real.maternMixingDensity_nonneg (5 / 2) a)
    hint ?_ (fun _ hq ↦ matern52_scale_integral_one hq)
    (fun _ hq ↦ matern52_scale_integral_two hq) X γ
  intro q hq
  have hprof := matern52Kernel_eq_maternProfile (d := 1) (fun _ ↦ 1) (fun _ ↦ Real.sqrt q) 0
  have hsum : (∑ _i : Fin 1, ((1 : ℝ) * (Real.sqrt q - 0)) ^ 2) = q := by simp [Real.sq_sqrt hq]
  have hprof' : (1 + Real.sqrt 3 * Real.sqrt q + Real.sqrt q ^ 2) *
      Real.exp (-Real.sqrt 3 * Real.sqrt q) = ∫ a in Set.Ioi (0 : ℝ),
        Real.exp (-a * (Real.sqrt (3 / 5) * Real.sqrt q) ^ 2) *
          Real.maternMixingDensity (5 / 2) a := by
    simpa [matern52Kernel_def, hsum, Real.sq_sqrt hq,
      Real.maternProfile_eq_integral_exp_mul_maternMixingDensity (by norm_num : (0 : ℝ) < 5 / 2)]
      using hprof
  rw [hprof']
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hq]; congr 2; ring

/-- Positive semidefiniteness of `matern52PrecondGradKernelMatrix`. -/
theorem posSemidef_matern52PrecondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : (matern52PrecondGradKernelMatrix X γ).PosSemidef := by
  rw [matern52PrecondGradKernelMatrix_def]
  exact posSemidef_matern52GradKernelMatrix (scaledPoints X γ) (fun _ ↦ 1)

/-- `matern52PrecondGradKernelMatrix X γ` is a correlation matrix for all `X` and `γ`. -/
theorem isCorrelationMatrix_matern52PrecondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : IsCorrelationMatrix (matern52PrecondGradKernelMatrix X γ) := by
  rw [isCorrelationMatrix_iff_posSemidef_and_isStandardized]
  refine ⟨posSemidef_matern52PrecondGradKernelMatrix X γ, fun u ↦ ?_⟩
  rw [matern52PrecondGradKernelMatrix_def, matern52GradKernelMatrix_diag]
  rcases u with _ | ⟨_, _⟩ <;> simp

/-- Trace-based `ℓ₂` condition-number bound for the preconditioned Matérn `5/2` gradient-enhanced
covariance matrix (`Sec. 6.2`). -/
theorem l2CondNumber_matern52PrecondGradCovMatrix_le {n_x d : ℕ} (hn : 1 ≤ n_x)
    {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0) (hκ : 1 < κ_max) (hη : etaKgtilTrace n_x d κ_max ≤ η)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (σ_K ^ 2 • (matern52PrecondGradKernelMatrix X γ +
      η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))).l2CondNumber ≤ κ_max :=
  l2CondNumber_gradIdx_correlationMatrix_le hn
    (isCorrelationMatrix_matern52PrecondGradKernelMatrix X γ) hσ hκ hη

end Matern52Kernel

end Papers.arxiv_2307_05855
