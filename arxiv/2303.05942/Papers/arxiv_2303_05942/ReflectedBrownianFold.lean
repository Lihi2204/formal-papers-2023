module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Papers.arxiv_2303_05942.BrownianKernelSpectral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Neumann Eigenfunctions and Reflected Brownian Motion Transition Density

Section 3 of Salminen and Vignat (`arXiv:2303.05942v1`, `main.tex:334-422`), covering the Neumann
Sturm–Liouville eigenfunctions on $[-1, 1]$ for $p_X$ and the reflection-folding proof of the
transition density `(ee1)` for reflected Brownian motion.

## Main declarations

* `Papers.«arxiv-2303.05942».eigenVal`, `Papers.«arxiv-2303.05942».normConst`,
  `Papers.«arxiv-2303.05942».eigenFn`: Neumann eigenvalues $\lambda_n = n^2 \pi^2 / 8$,
  normalizing constants $c_n$, and eigenfunctions $u_n(x) = c_n \cos(n \pi (x + 1)/2)$.
* `Papers.«arxiv-2303.05942».iteratedDeriv_two_eigenFn`,
  `Papers.«arxiv-2303.05942».deriv_eigenFn_neg_one_eq_zero`,
  `Papers.«arxiv-2303.05942».deriv_eigenFn_one_eq_zero`,
  `Papers.«arxiv-2303.05942».integral_eigenFn_mul_eigenFn`,
  `Papers.«arxiv-2303.05942».pX_eq_tsum_eigenFn`: Sturm–Liouville ODE, Neumann boundary
  conditions, $2\,dx$-orthonormality on $[-1, 1]$, and eigenfunction expansion of $p_X$.
* `Papers.«arxiv-2303.05942».foldInterval`,
  `Papers.«arxiv-2303.05942».hasDensity_foldInterval_preBrownian`,
  `Papers.«arxiv-2303.05942».hasDensity_foldInterval_brownian`: continuous $4$-periodic interval
  folding map onto $[-1, 1]$ and transition density `(ee1)` of reflected Brownian motion.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 3,
lines 334–348 and 385–422: `(ee1)` at line 339 and the Neumann Sturm–Liouville verification at
lines 387–420).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_05942

/-! ### 1. Neumann Eigenfunctions, Eigenvalues, and Sturm–Liouville Verification -/

/-- $n$-th Neumann eigenvalue $\lambda_n = n^2 \pi^2 / 8$ of $\frac{1}{2}\frac{d^2}{dx^2}$
on $[-1, 1]$. -/
def eigenVal (n : ℕ) : ℝ := (n : ℝ) ^ 2 * Real.pi ^ 2 / 8

/-- Definitional unfolding of `eigenVal`. -/
theorem eigenVal_def (n : ℕ) : eigenVal n = (n : ℝ) ^ 2 * Real.pi ^ 2 / 8 := by rfl

/-- Pointwise evaluation of `eigenVal`. -/
@[simp]
theorem eigenVal_apply (n : ℕ) : eigenVal n = (n : ℝ) ^ 2 * Real.pi ^ 2 / 8 := by rfl

/-- Orthonormalizing constant $c_n$ with respect to $2\,dx$ on $[-1, 1]$:
$c_0 = 1/2$ and $c_n = 1/\sqrt{2}$ for $n \ge 1$. -/
def normConst (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1 / Real.sqrt 2

/-- Definitional unfolding of `normConst`. -/
theorem normConst_def (n : ℕ) : normConst n = if n = 0 then 1 / 2 else 1 / Real.sqrt 2 := by rfl

/-- Pointwise evaluation of `normConst`. -/
@[simp]
theorem normConst_apply (n : ℕ) :
    normConst n = if n = 0 then 1 / 2 else 1 / Real.sqrt 2 := by rfl

/-- $n$-th Neumann eigenfunction $u_n(x) = c_n \cos(n \pi (x + 1)/2)$ on $[-1, 1]$. -/
def eigenFn (n : ℕ) (x : ℝ) : ℝ :=
  normConst n * Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)

/-- Definitional unfolding of `eigenFn`. -/
theorem eigenFn_def (n : ℕ) (x : ℝ) :
    eigenFn n x = normConst n * Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2) := by rfl

/-- Pointwise evaluation of `eigenFn`. -/
@[simp]
theorem eigenFn_apply (n : ℕ) (x : ℝ) :
    eigenFn n x = normConst n * Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2) := by rfl

private lemma hasDerivAt_half_pi_arg (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (n : ℝ) * Real.pi * (y + 1) / 2) ((n : ℝ) * Real.pi / 2) x := by
  simpa [mul_add, add_div] using
    (((hasDerivAt_id x).add_const (1 : ℝ)).const_mul ((n : ℝ) * Real.pi)).div_const 2

/-- First derivative of `eigenFn n` at every `x : ℝ`. -/
theorem hasDerivAt_eigenFn (n : ℕ) (x : ℝ) :
    HasDerivAt (eigenFn n)
      (-normConst n * ((n : ℝ) * Real.pi / 2) *
        Real.sin ((n : ℝ) * Real.pi * (x + 1) / 2)) x := by
  have hcos := (Real.hasDerivAt_cos ((n : ℝ) * Real.pi * (x + 1) / 2)).comp x
    (hasDerivAt_half_pi_arg n x)
  dsimp only [Function.comp_def] at hcos
  convert hcos.const_mul (normConst n) using 1
  · ext y; simp [eigenFn_apply]
  · ring

/-- Explicit formula for `deriv (eigenFn n) x`. -/
theorem deriv_eigenFn (n : ℕ) (x : ℝ) :
    deriv (eigenFn n) x =
      -normConst n * ((n : ℝ) * Real.pi / 2) *
        Real.sin ((n : ℝ) * Real.pi * (x + 1) / 2) :=
  (hasDerivAt_eigenFn n x).deriv

/-- Neumann boundary condition $u_n'(-1) = 0$. -/
theorem deriv_eigenFn_neg_one_eq_zero (n : ℕ) : deriv (eigenFn n) (-1) = 0 := by
  simp [deriv_eigenFn]

/-- Neumann boundary condition $u_n'(1) = 0$. -/
theorem deriv_eigenFn_one_eq_zero (n : ℕ) : deriv (eigenFn n) 1 = 0 := by
  rw [deriv_eigenFn, show (n : ℝ) * Real.pi * (1 + 1) / 2 = (n : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi]; ring

/-- Second derivative of `eigenFn n` at every `x : ℝ`. -/
theorem hasDerivAt_deriv_eigenFn (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (eigenFn n))
      (-normConst n * ((n : ℝ) * Real.pi / 2) ^ 2 *
        Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)) x := by
  have hsin := (Real.hasDerivAt_sin ((n : ℝ) * Real.pi * (x + 1) / 2)).comp x
    (hasDerivAt_half_pi_arg n x)
  dsimp only [Function.comp_def] at hsin
  rw [show deriv (eigenFn n) = fun y ↦ -normConst n * ((n : ℝ) * Real.pi / 2) *
      Real.sin ((n : ℝ) * Real.pi * (y + 1) / 2) from funext (deriv_eigenFn n)]
  convert hsin.const_mul (-normConst n * ((n : ℝ) * Real.pi / 2)) using 1; ring

/-- Corrected Sturm–Liouville eigenvalue differential equation
$\frac{1}{2} u_n''(x) = -\lambda_n u_n(x)$. -/
theorem iteratedDeriv_two_eigenFn (n : ℕ) (x : ℝ) :
    (1 / 2 : ℝ) * deriv^[2] (eigenFn n) x = -eigenVal n * eigenFn n x := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    (hasDerivAt_deriv_eigenFn n x).deriv, eigenVal_apply, eigenFn_apply]; ring

/-- Counterexample to the sign-omitted differential equation
$\frac{1}{2} u_n''(x) = \lambda_n u_n(x)$ at $n = 1$ and $x = -1$. -/
theorem erratum_eigenFn_ode_sign_counterexample :
    (1 / 2 : ℝ) * deriv^[2] (eigenFn 1) (-1) ≠ eigenVal 1 * eigenFn 1 (-1) := by
  rw [iteratedDeriv_two_eigenFn 1 (-1)]
  have hval : 0 < eigenVal 1 := by
    simp only [eigenVal_apply, Nat.cast_one]
    positivity
  have hfn : 0 < eigenFn 1 (-1) := by
    simp only [eigenFn_apply, normConst_apply, one_ne_zero, ite_false, Nat.cast_one]
    rw [show (1 : ℝ) * Real.pi * (-1 + 1) / 2 = 0 by ring, Real.cos_zero, mul_one]
    positivity
  nlinarith

/-- Vanishing integral `∫ x in (-1)..1, cos (k * π * (x + 1) / 2) = 0` for `k ≠ 0`. -/
theorem integral_cos_half_pi_mul_eq_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (-1 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2) = 0 := by
  have hk0 : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) Real.pi_ne_zero
  have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (2 / ((k : ℝ) * Real.pi)) *
        Real.sin ((k : ℝ) * Real.pi * (y + 1) / 2))
        (Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2)) x := fun x _ ↦ by
    have hsin := (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * (x + 1) / 2)).comp x
      (hasDerivAt_half_pi_arg k x)
    dsimp only [Function.comp_def] at hsin
    convert hsin.const_mul (2 / ((k : ℝ) * Real.pi)) using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  simp only [show (k : ℝ) * Real.pi * (1 + 1) / 2 = (k : ℝ) * Real.pi by ring,
    show (k : ℝ) * Real.pi * (-1 + 1) / 2 = 0 by ring, Real.sin_nat_mul_pi, Real.sin_zero]; ring

/-- Orthonormality $\int_{-1}^1 u_n(x) u_m(x)\,2\,dx = \delta_{nm}$ of the Neumann
eigenfunctions. -/
theorem integral_eigenFn_mul_eigenFn (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, eigenFn n x * eigenFn m x * 2 = if n = m then 1 else 0 := by
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]
    by_cases hn : n = 0
    · subst hn; simp [eigenFn_apply, normConst_apply]; norm_num
    · have hnorm : normConst n * normConst n * 2 = 1 := by
        simp only [normConst_apply, hn, ite_false]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
        field_simp; rw [hsq]
      rw [show (fun x : ℝ ↦ eigenFn n x * eigenFn n x * 2) =
          fun x : ℝ ↦ 1 / 2 + (1 / 2) * Real.cos (((2 * n : ℕ) : ℝ) * Real.pi * (x + 1) / 2) by
          ext x; simp only [eigenFn_apply, Nat.cast_mul, Nat.cast_ofNat]
          calc normConst n * Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2) *
                (normConst n * Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)) * 2
              = (normConst n * normConst n * 2) *
                  Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2) ^ 2 := by ring
            _ = 1 / 2 + (1 / 2) * Real.cos (2 * (n : ℝ) * Real.pi * (x + 1) / 2) := by
                  rw [hnorm, Real.cos_sq,
                    show 2 * ((n : ℝ) * Real.pi * (x + 1) / 2) =
                      2 * (n : ℝ) * Real.pi * (x + 1) / 2 by ring]
                  ring,
        intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_const (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        intervalIntegral.integral_const_mul,
        integral_cos_half_pi_mul_eq_zero (Nat.mul_ne_zero (by decide) hn)]
      simp; norm_num
  · simp only [hnm, ite_false]
    suffices h : ∀ a b : ℕ, a < b → ∫ x in (-1 : ℝ)..1, eigenFn a x * eigenFn b x * 2 = 0 by
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · exact h n m hlt
      · rw [show (fun x : ℝ ↦ eigenFn n x * eigenFn m x * 2) =
            fun x : ℝ ↦ eigenFn m x * eigenFn n x * 2 by ext x; ring]
        exact h m n hgt
    intro a b hab
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
    rw [show (fun x : ℝ ↦ eigenFn a x * eigenFn b x * 2) =
        fun x : ℝ ↦ (normConst a * normConst b) *
          (Real.cos (((b - a : ℕ) : ℝ) * Real.pi * (x + 1) / 2) +
            Real.cos (((a + b : ℕ) : ℝ) * Real.pi * (x + 1) / 2)) by
        ext x; simp only [eigenFn_apply, hcast, Nat.cast_add]
        set A : ℝ := (a : ℝ) * Real.pi * (x + 1) / 2
        set B : ℝ := (b : ℝ) * Real.pi * (x + 1) / 2
        rw [show ((b : ℝ) - (a : ℝ)) * Real.pi * (x + 1) / 2 = B - A by simp only [A, B]; ring,
          show ((a : ℝ) + (b : ℝ)) * Real.pi * (x + 1) / 2 = A + B by simp only [A, B]; ring,
          Real.cos_sub, Real.cos_add]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
      integral_cos_half_pi_mul_eq_zero (Nat.sub_ne_zero_of_lt hab),
      integral_cos_half_pi_mul_eq_zero (by omega)]; ring

/-- Eigenfunction expansion $p_X(t; x, y) = \sum_{n=0}^{\infty} e^{-\lambda_n t} u_n(x) u_n(y)$. -/
theorem pX_eq_tsum_eigenFn (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    pX t x y = ∑' n : ℕ, Real.exp (-eigenVal n * t) * eigenFn n x * eigenFn n y := by
  have hterm : ∀ n : ℕ,
      Real.exp (-eigenVal (n + 1) * t) * eigenFn (n + 1) x * eigenFn (n + 1) y =
        (1 / 2) * (Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) := fun n ↦ by
    simp only [eigenVal_apply, eigenFn_apply, normConst_apply, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false, Nat.cast_add, Nat.cast_one]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    field_simp; rw [hsq]
  have hsum : Summable fun n : ℕ ↦ Real.exp (-eigenVal n * t) * eigenFn n x * eigenFn n y := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_spectral_RBM_term x y ht).mul_left (1 / 2)).congr fun n ↦ (hterm n).symm
  rw [hsum.tsum_eq_zero_add, spectral_rep_RBM x y ht,
    show Real.exp (-eigenVal 0 * t) * eigenFn 0 x * eigenFn 0 y = 1 / 4 by
      simp [eigenVal_apply, eigenFn_apply, normConst_apply]; norm_num,
    tsum_congr hterm, tsum_mul_left]; ring

/-! ### 2. Interval Folding and Reflected Brownian Motion Density (`(ee1)`) -/

/-- Continuous $4$-periodic folding map $\mathbb{R} \to [-1, 1]$ implementing iterated reflection
at the endpoints $\{-1, +1\}$:
$\mathrm{foldInterval}(z) = 1 - |4\,\mathrm{fract}(z/4 + 1/4) - 2|$. -/
def foldInterval (z : ℝ) : ℝ := 1 - |Int.fract (z / 4 + 1 / 4) * 4 - 2|

/-- Definitional unfolding of `foldInterval`. -/
theorem foldInterval_def (z : ℝ) :
    foldInterval z = 1 - |Int.fract (z / 4 + 1 / 4) * 4 - 2| := by rfl

/-- Pointwise evaluation of `foldInterval`. -/
@[simp]
theorem foldInterval_apply (z : ℝ) :
    foldInterval z = 1 - |Int.fract (z / 4 + 1 / 4) * 4 - 2| := by rfl

/-- `foldInterval z` always lies in `[-1, 1]`. -/
theorem foldInterval_mem_Icc (z : ℝ) : foldInterval z ∈ Set.Icc (-1) 1 := by
  have h0 : 0 ≤ Int.fract (z / 4 + 1 / 4) := Int.fract_nonneg _
  have h1 : Int.fract (z / 4 + 1 / 4) < 1 := Int.fract_lt_one _
  have habs : |Int.fract (z / 4 + 1 / 4) * 4 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  rw [foldInterval_apply, Set.mem_Icc]
  constructor <;> linarith [abs_nonneg (Int.fract (z / 4 + 1 / 4) * 4 - 2)]

/-- `foldInterval` is `4`-periodic: `foldInterval (z + 4 * n) = foldInterval z` for `n : ℤ`. -/
theorem foldInterval_add_four_mul_int (z : ℝ) (n : ℤ) :
    foldInterval (z + 4 * (n : ℝ)) = foldInterval z := by
  simp only [foldInterval_apply]
  rw [show (z + 4 * (n : ℝ)) / 4 + 1 / 4 = (z / 4 + 1 / 4) + (n : ℝ) by ring,
    Int.fract_add_intCast]

/-- `foldInterval` fixes every point of `[-1, 1]`. -/
theorem foldInterval_eq_self {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) : foldInterval y = y := by
  rw [Set.mem_Icc] at hy; simp only [foldInterval_apply]
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]; linarith

/-- Reflection symmetry `foldInterval (2 - y) = y` for `y ∈ (-1, 1]`. -/
theorem foldInterval_two_sub {y : ℝ} (hy : y ∈ Set.Ioc (-1) 1) : foldInterval (2 - y) = y := by
  rw [Set.mem_Ioc] at hy; simp only [foldInterval_apply]
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith)]; linarith

/-- `foldInterval` is Borel measurable. -/
theorem measurable_foldInterval : Measurable foldInterval :=
  Measurable.const_sub
    (((measurable_fract.comp (by fun_prop : Measurable fun z : ℝ ↦ z / 4 + 1 / 4)).mul_const
      4).sub_const 2).norm 1

private lemma pairwise_disjoint_Ico_four (c : ℝ) :
    Pairwise fun n m : ℤ ↦
      Disjoint (Set.Ico (4 * (n : ℝ) + c) (4 * (n : ℝ) + c + 2))
        (Set.Ico (4 * (m : ℝ) + c) (4 * (m : ℝ) + c + 2)) := by
  intro n m hnm; rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by simp only [Set.mem_Ico] at hz1 hz2; linarith
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by simp only [Set.mem_Ico] at hz1 hz2; linarith

private lemma lintegral_gaussianPDF_foldInterval_preimage (x : ℝ) {t : ℝ≥0} (ht : 0 < t)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ z in foldInterval ⁻¹' A, gaussianPDF x t z =
      ∫⁻ y in A ∩ Set.Icc (-1) 1, ENNReal.ofReal (2 * pX t x y) := by
  have htR : (0 : ℝ) < (t : ℝ) := ht
  let I₁ : ℤ → Set ℝ := fun n ↦ Set.Ico (4 * (n : ℝ) + (-1)) (4 * (n : ℝ) + (-1) + 2)
  let I₂ : ℤ → Set ℝ := fun n ↦ Set.Ico (4 * (n : ℝ) + 1) (4 * (n : ℝ) + 1 + 2)
  have hS_univ : (⋃ n : ℤ, I₁ n) ∪ (⋃ n : ℤ, I₂ n) = Set.univ := by
    ext z; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_iUnion, I₁, I₂, Set.mem_Ico]
    have hk1 : (⌊(z + 1) / 2⌋ : ℝ) ≤ (z + 1) / 2 := Int.floor_le _
    have hk2 : (z + 1) / 2 < (⌊(z + 1) / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rcases Int.even_or_odd ⌊(z + 1) / 2⌋ with ⟨n, hk⟩ | ⟨n, hk⟩
    · rw [hk] at hk1 hk2; left; refine ⟨n, ?_, ?_⟩ <;> (push_cast at hk1 hk2; linarith)
    · rw [hk] at hk1 hk2; right; refine ⟨n, ?_, ?_⟩ <;> (push_cast at hk1 hk2; linarith)
  have hdisj₁₂ : Disjoint (⋃ n : ℤ, I₁ n) (⋃ n : ℤ, I₂ n) := by
    refine Set.disjoint_iUnion_left.mpr fun n ↦ Set.disjoint_iUnion_right.mpr fun m ↦
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [I₁, I₂, Set.mem_Ico] at hz1 hz2
    rcases le_or_gt n m with hnm | hmn
    · have : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hnm; linarith
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmn
      linarith
  have hpart : foldInterval ⁻¹' A =
      (⋃ n : ℤ, foldInterval ⁻¹' A ∩ I₁ n) ∪ (⋃ n : ℤ, foldInterval ⁻¹' A ∩ I₂ n) := by
    rw [← Set.inter_iUnion, ← Set.inter_iUnion, ← Set.inter_union_distrib_left, hS_univ,
      Set.inter_univ]
  have hterm₁ : ∀ n : ℤ, ∫⁻ z in foldInterval ⁻¹' A ∩ I₁ n, gaussianPDF x t z =
      ∫⁻ y in A ∩ Set.Icc (-1) 1, gaussianPDF x t (y + 4 * (n : ℝ)) := fun n ↦ by
    have hpre : (fun y : ℝ ↦ y + 4 * (n : ℝ)) ⁻¹' (foldInterval ⁻¹' A ∩ I₁ n) =
        A ∩ Set.Ico (-1) 1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, I₁, Set.mem_Ico]
      refine ⟨fun ⟨hA', h1, h2⟩ ↦ ?_, fun ⟨hA', h1, h2⟩ ↦ ?_⟩
      · rw [foldInterval_add_four_mul_int, foldInterval_eq_self ⟨by linarith, by linarith⟩] at hA'
        exact ⟨hA', by linarith, by linarith⟩
      · rw [foldInterval_add_four_mul_int, foldInterval_eq_self ⟨h1, h2.le⟩]
        exact ⟨hA', by linarith, by linarith⟩
    have hemp : ∫⁻ z in foldInterval ⁻¹' A ∩ I₁ n, gaussianPDF x t z =
        ∫⁻ y in (fun y : ℝ ↦ y + 4 * (n : ℝ)) ⁻¹' (foldInterval ⁻¹' A ∩ I₁ n),
          gaussianPDF x t (y + 4 * (n : ℝ)) := by
      conv_lhs => rw [← (measurePreserving_add_right (volume : Measure ℝ) (4 * (n : ℝ))).map_eq]
      exact setLIntegral_map ((measurable_foldInterval hA).inter measurableSet_Ico)
        (measurable_gaussianPDF x t) (by fun_prop)
    rw [hemp, hpre]
    exact Measure.restrict_congr_set
      (ae_eq_set_inter (Filter.Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
        (Ico_ae_eq_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)).symm) ▸ rfl
  have hterm₂ : ∀ n : ℤ, ∫⁻ z in foldInterval ⁻¹' A ∩ I₂ n, gaussianPDF x t z =
      ∫⁻ y in A ∩ Set.Icc (-1) 1, gaussianPDF x t (4 * (n : ℝ) + 2 - y) := fun n ↦ by
    let r : ℝ → ℝ := fun y ↦ 4 * (n : ℝ) + 2 - y
    have hr_mp : MeasurePreserving r volume volume := by
      rw [show r = (fun y : ℝ ↦ 4 * (n : ℝ) + 2 + y) ∘ Neg.neg from
        funext fun y ↦ by simp only [r, Function.comp_apply, sub_eq_add_neg]]
      exact (measurePreserving_add_left (volume : Measure ℝ) (4 * (n : ℝ) + 2)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hpre : r ⁻¹' (foldInterval ⁻¹' A ∩ I₂ n) = A ∩ Set.Ioc (-1) 1 := by
      ext y; simp only [r, Set.mem_preimage, Set.mem_inter_iff, I₂, Set.mem_Ico, Set.mem_Ioc]
      have hfold : foldInterval (4 * (n : ℝ) + 2 - y) = foldInterval (2 - y) := by
        rw [show 4 * (n : ℝ) + 2 - y = (2 - y) + 4 * (n : ℝ) by ring,
          foldInterval_add_four_mul_int]
      refine ⟨fun ⟨hA', h1, h2⟩ ↦ ?_, fun ⟨hA', h1, h2⟩ ↦ ?_⟩
      · rw [hfold, foldInterval_two_sub ⟨by linarith, by linarith⟩] at hA'
        exact ⟨hA', by linarith, by linarith⟩
      · rw [hfold, foldInterval_two_sub ⟨h1, h2⟩]; exact ⟨hA', by linarith, by linarith⟩
    have hemp : ∫⁻ z in foldInterval ⁻¹' A ∩ I₂ n, gaussianPDF x t z =
        ∫⁻ y in r ⁻¹' (foldInterval ⁻¹' A ∩ I₂ n), gaussianPDF x t (r y) := by
      conv_lhs => rw [← hr_mp.map_eq]
      exact setLIntegral_map ((measurable_foldInterval hA).inter measurableSet_Ico)
        (measurable_gaussianPDF x t) (by fun_prop)
    rw [hemp, hpre]
    exact Measure.restrict_congr_set
      (ae_eq_set_inter (Filter.Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
        (Ioc_ae_eq_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)).symm) ▸ rfl
  rw [hpart, lintegral_union
      (MeasurableSet.iUnion fun _ ↦ (measurable_foldInterval hA).inter measurableSet_Ico)
      (hdisj₁₂.mono (Set.iUnion_mono fun _ ↦ Set.inter_subset_right)
        (Set.iUnion_mono fun _ ↦ Set.inter_subset_right)),
    lintegral_iUnion (fun _ ↦ (measurable_foldInterval hA).inter measurableSet_Ico)
      ((pairwise_disjoint_Ico_four (-1)).mono fun _ _ h ↦
        h.mono Set.inter_subset_right Set.inter_subset_right),
    lintegral_iUnion (fun _ ↦ (measurable_foldInterval hA).inter measurableSet_Ico)
      ((pairwise_disjoint_Ico_four 1).mono fun _ _ h ↦
        h.mono Set.inter_subset_right Set.inter_subset_right),
    tsum_congr hterm₁, tsum_congr hterm₂,
    ← lintegral_tsum fun _ ↦ (by fun_prop : Measurable fun y ↦ gaussianPDF x t _).aemeasurable,
    ← lintegral_tsum fun _ ↦ (by fun_prop : Measurable fun y ↦ gaussianPDF x t _).aemeasurable,
    ← lintegral_add_left (Measurable.tsum fun _ ↦ by fun_prop)]
  refine setLIntegral_congr_fun (hA.inter measurableSet_Icc) fun y _ ↦ ?_
  have hpdf₁ : (∑' n : ℤ, gaussianPDF x t (y + 4 * (n : ℝ))) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ *
        ∑' n : ℤ, Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t))) := by
    simp_rw [gaussianPDF_def]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
    · simp_rw [gaussianPDFReal_def]; rw [tsum_mul_left]; congr 2
      rw [← (Equiv.neg ℤ).tsum_eq
        (f := fun n : ℤ ↦ Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)))]
      exact tsum_congr fun n ↦ by simp only [Equiv.neg_apply, Int.cast_neg]; congr 1; ring
    · exact ((summable_exp_four_shift (y - x) htR).mul_left (Real.sqrt (2 * Real.pi * t))⁻¹).congr
        fun n ↦ by simp only [gaussianPDFReal_def]; congr 2; ring
  have hpdf₂ : (∑' n : ℤ, gaussianPDF x t (4 * (n : ℝ) + 2 - y)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ *
        ∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by
    simp_rw [gaussianPDF_def]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
    · simp_rw [gaussianPDFReal_def]; rw [tsum_mul_left]; congr 2
      rw [← ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))).tsum_eq
        (f := fun n : ℤ ↦ Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)))]
      exact tsum_congr fun n ↦ by
        change Real.exp (-(4 * (n : ℝ) + 2 - y - x) ^ 2 / (2 * (t : ℝ))) =
          Real.exp (-(x + y + 4 * ((-n - 1 : ℤ) : ℝ) + 2) ^ 2 / (2 * (t : ℝ)))
        push_cast; congr 1; ring
    · exact ((summable_exp_four_shift (2 - y - x) htR).mul_left
        (Real.sqrt (2 * Real.pi * t))⁻¹).congr fun n ↦ by
        simp only [gaussianPDFReal_def]; congr 2; ring
  rw [hpdf₁, hpdf₂, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; rw [pX_apply,
    (summable_exp_sub_image x y htR).tsum_add (summable_exp_add_image x y htR)]
  ring

/-- Reflected Brownian motion transition density for any pre-Brownian motion `W` under `P`: for
`x : ℝ` and `t > 0`, the pushforward of `P` under `ω ↦ foldInterval (x + W t ω)` has density
`2 * pX t x y` with respect to Lebesgue measure restricted to `[-1, 1]`. -/
theorem hasDensity_foldInterval_preBrownian {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsPreBrownianReal W P)
    (x : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω ↦ foldInterval (x + W t ω)) =
      (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (2 * pX t x y) := by
  have hlaw : HasLaw (fun ω ↦ x + W t ω) (gaussianReal x t) P := by
    simpa [zero_add] using gaussianReal_const_add (hW.hasLaw_eval t) x
  have hae : AEMeasurable (fun ω ↦ foldInterval (x + W t ω)) P :=
    measurable_foldInterval.comp_aemeasurable ((hW.aemeasurable t).const_add x)
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hae hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA]
  change P {ω | foldInterval (x + W t ω) ∈ A} = _
  rw [hlaw.measure_eq (measurable_foldInterval hA)]
  change (gaussianReal x t) (foldInterval ⁻¹' A) = _
  rw [gaussianReal_apply x ht.ne' (foldInterval ⁻¹' A)]
  exact lintegral_gaussianPDF_foldInterval_preimage x ht hA

/-- Reflected Brownian motion transition density for any Brownian motion
`hW : IsBrownianReal W P`. -/
theorem hasDensity_foldInterval_brownian {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P)
    (x : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω ↦ foldInterval (x + W t ω)) =
      (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (2 * pX t x y) :=
  hasDensity_foldInterval_preBrownian hW.toIsPreBrownianReal x ht

end Papers.arxiv_2303_05942

end
end
