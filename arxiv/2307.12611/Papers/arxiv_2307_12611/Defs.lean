module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rodrigo López Pouso,
"Fourier series for nonperiodic functions",
arXiv:2307.12611 (v1), https://arxiv.org/abs/2307.12611.
Original paper copyright (c) 2023 Rodrigo López Pouso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Antiperiodic and Nonperiodic Real Fourier Series on `[-L, L]`

Formalizes the definitions, algebraic partial-sum reductions, `AddCircle` bridges,
Riemann--Lebesgue coefficient decay, convergence transfer theorems, and closed-form example
coefficients from Rodrigo López Pouso, *Fourier series for nonperiodic functions*
(`arXiv:2307.12611v1`).

## Main declarations

* **Classical Fourier series on `[-L, L]`**: `FourierSeries.symmFourierCosCoeff`,
  `FourierSeries.symmFourierSinCoeff`, `FourierSeries.symmFourierPartialSum`,
  `FourierSeries.symmFourierSeries`, `FourierSeries.circlePartialSum_liftIco_ofReal_eq`,
  `FourierSeries.re_circlePartialSum_liftIco_ofReal_eq`,
  `FourierSeries.tendsto_symmFourierCosCoeff_atTop`,
  `FourierSeries.tendsto_symmFourierSinCoeff_atTop`.
* **Antiperiodic Fourier series (`AS f`)**: `FourierSeries.endpointMean`,
  `FourierSeries.antiperiodicShift`, `FourierSeries.antiperiodicCosCoeff`,
  `FourierSeries.antiperiodicSinCoeff`, `FourierSeries.unshiftedAntiperiodicCosCoeff`,
  `FourierSeries.unshiftedAntiperiodicSinCoeff`, `FourierSeries.antiperiodicPartialSum`,
  `FourierSeries.antiperiodicSeries`,
  `FourierSeries.antiperiodicPartialSum_add_two_mul_sub_endpointMean`,
  `FourierSeries.antiperiodicPartialSum_endpoint_add`.
* **Auxiliary periodic reduction**: `FourierSeries.auxCosFun`, `FourierSeries.auxSinFun`,
  `FourierSeries.endpointMean_add_auxCosFun_add_auxSinFun`,
  `FourierSeries.auxCosFun_endpoint_eq`, `FourierSeries.auxSinFun_endpoint_eq`,
  `FourierSeries.antiperiodicCosCoeff_zero_eq_aux`,
  `FourierSeries.antiperiodicSinCoeff_zero_eq_aux`,
  `FourierSeries.antiperiodicCosCoeff_eq_aux`, `FourierSeries.antiperiodicSinCoeff_eq_aux`,
  `FourierSeries.symmFourierPartialSum_aux_mul_add_eq`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_of_aux`,
  `FourierSeries.tendsto_antiperiodicPartialSum_of_aux`.
* **Worked examples**: `FourierSeries.quadExample`, `FourierSeries.parabolaInit`, and exact
  coefficients for `id`, `quadExample`, and `parabolaInit`.

## Source correspondence

In `Fourier_antiperiodic-arxiv.tex` (`arXiv:2307.12611v1`):
* Equations `\label{sf}`, `\label{bn}` (Section 1):
  `FourierSeries.symmFourierCosCoeff`, `FourierSeries.symmFourierSinCoeff`,
  `FourierSeries.symmFourierPartialSum`, `FourierSeries.symmFourierSeries`.
* Equations `\label{sfc}`--`\label{asf1}`, Definition 2.2, and Equation
  `\label{asf2}` (Section 2): `FourierSeries.endpointMean`, `FourierSeries.antiperiodicShift`,
  `FourierSeries.antiperiodicCosCoeff`, `FourierSeries.antiperiodicSinCoeff`,
  `FourierSeries.antiperiodicPartialSum`, `FourierSeries.antiperiodicSeries`,
  `FourierSeries.auxCosFun`, `FourierSeries.auxSinFun`,
  `FourierSeries.symmFourierPartialSum_aux_mul_add_eq`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_of_aux`,
  `FourierSeries.tendsto_antiperiodicPartialSum_of_aux`.
* Worked examples in Sections 1--3: `FourierSeries.symmFourierSinCoeff_pi_id`,
  `FourierSeries.antiperiodicSinCoeff_pi_id`, `FourierSeries.antiperiodicCosCoeff_one_quadExample`,
  `FourierSeries.antiperiodicSinCoeff_one_quadExample`,
  `FourierSeries.symmFourierCosCoeff_one_quadExample`,
  `FourierSeries.symmFourierSinCoeff_one_quadExample`,
  `FourierSeries.antiperiodicCosCoeff_pi_parabolaInit`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2307_12611.FourierSeries

/-! ### 1. Classical Real Fourier Series on `[-L, L]` and `[-π, π]` -/

private lemma intervalIntegrable_ofReal {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t ↦ (f t : ℂ)) volume a b :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

private lemma intervalIntegrable_mul_cont {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : Continuous g) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b := hf.mul_continuousOn hg.continuousOn

/-- The `n`-th classical cosine Fourier coefficient `(1 / L) ∫_{-L}^L f(x) cos(n π x / L) dx`. -/
def symmFourierCosCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L, f x * Real.cos ((n : ℝ) * Real.pi * x / L)

lemma symmFourierCosCoeff_def (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : symmFourierCosCoeff L f n =
    (1 / L) * ∫ x in (-L)..L, f x * Real.cos ((n : ℝ) * Real.pi * x / L) := by rfl
@[simp, grind =] lemma symmFourierCosCoeff_zero_fun (L : ℝ) (n : ℕ) :
    symmFourierCosCoeff L 0 n = 0 := by simp [symmFourierCosCoeff]
lemma symmFourierCosCoeff_zero_right (L : ℝ) (f : ℝ → ℝ) :
    symmFourierCosCoeff L f 0 = (1 / L) * ∫ x in (-L)..L, f x := by simp [symmFourierCosCoeff]

/-- Specialization of `FourierSeries.symmFourierCosCoeff` to `[-π, π]`. -/
theorem symmFourierCosCoeff_pi (f : ℝ → ℝ) (n : ℕ) : symmFourierCosCoeff Real.pi f n =
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((n : ℝ) * x) := by
  rw [symmFourierCosCoeff_def]; congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [mul_right_comm (n : ℝ) Real.pi x, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- The `n`-th classical sine Fourier coefficient `(1 / L) ∫_{-L}^L f(x) sin(n π x / L) dx`. -/
def symmFourierSinCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L, f x * Real.sin ((n : ℝ) * Real.pi * x / L)

lemma symmFourierSinCoeff_def (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : symmFourierSinCoeff L f n =
    (1 / L) * ∫ x in (-L)..L, f x * Real.sin ((n : ℝ) * Real.pi * x / L) := by rfl
@[simp, grind =] lemma symmFourierSinCoeff_zero_fun (L : ℝ) (n : ℕ) :
    symmFourierSinCoeff L 0 n = 0 := by simp [symmFourierSinCoeff]
@[simp, grind =] lemma symmFourierSinCoeff_zero_right (L : ℝ) (f : ℝ → ℝ) :
    symmFourierSinCoeff L f 0 = 0 := by simp [symmFourierSinCoeff]

/-- Specialization of `FourierSeries.symmFourierSinCoeff` to `[-π, π]`. -/
theorem symmFourierSinCoeff_pi (f : ℝ → ℝ) (n : ℕ) : symmFourierSinCoeff Real.pi f n =
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((n : ℝ) * x) := by
  rw [symmFourierSinCoeff_def]; congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [mul_right_comm (n : ℝ) Real.pi x, mul_div_cancel_right₀ _ Real.pi_ne_zero]

lemma symmFourierCosCoeff_add {L : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L) (n : ℕ) :
    symmFourierCosCoeff L (fun x ↦ f x + g x) n =
      symmFourierCosCoeff L f n + symmFourierCosCoeff L g n := by
  simp only [symmFourierCosCoeff_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_mul_cont hf (by fun_prop))
    (intervalIntegrable_mul_cont hg (by fun_prop)), mul_add]

lemma symmFourierCosCoeff_sub {L : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L) (n : ℕ) :
    symmFourierCosCoeff L (fun x ↦ f x - g x) n =
      symmFourierCosCoeff L f n - symmFourierCosCoeff L g n := by
  simp only [symmFourierCosCoeff_def, sub_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_cont hf (by fun_prop))
    (intervalIntegrable_mul_cont hg (by fun_prop)), mul_sub]

lemma symmFourierCosCoeff_smul (L c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    symmFourierCosCoeff L (fun x ↦ c * f x) n = c * symmFourierCosCoeff L f n := by
  simp only [symmFourierCosCoeff_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

lemma symmFourierSinCoeff_add {L : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L) (n : ℕ) :
    symmFourierSinCoeff L (fun x ↦ f x + g x) n =
      symmFourierSinCoeff L f n + symmFourierSinCoeff L g n := by
  simp only [symmFourierSinCoeff_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_mul_cont hf (by fun_prop))
    (intervalIntegrable_mul_cont hg (by fun_prop)), mul_add]

lemma symmFourierSinCoeff_sub {L : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L) (n : ℕ) :
    symmFourierSinCoeff L (fun x ↦ f x - g x) n =
      symmFourierSinCoeff L f n - symmFourierSinCoeff L g n := by
  simp only [symmFourierSinCoeff_def, sub_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_cont hf (by fun_prop))
    (intervalIntegrable_mul_cont hg (by fun_prop)), mul_sub]

lemma symmFourierSinCoeff_smul (L c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    symmFourierSinCoeff L (fun x ↦ c * f x) n = c * symmFourierSinCoeff L f n := by
  simp only [symmFourierSinCoeff_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- Order-`N` classical real Fourier partial sum on `[-L, L]`. -/
def symmFourierPartialSum (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  symmFourierCosCoeff L f 0 / 2 + ∑ n ∈ Finset.Icc 1 N,
    (symmFourierCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L) +
      symmFourierSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L))

lemma symmFourierPartialSum_def (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L f N x = symmFourierCosCoeff L f 0 / 2 + ∑ n ∈ Finset.Icc 1 N,
      (symmFourierCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L)) := by rfl
@[simp, grind =] lemma symmFourierPartialSum_zero_fun (L : ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L 0 N x = 0 := by simp [symmFourierPartialSum]
@[simp, grind =] lemma symmFourierPartialSum_zero (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmFourierPartialSum L f 0 x = symmFourierCosCoeff L f 0 / 2 := by simp [symmFourierPartialSum]

lemma symmFourierPartialSum_succ (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L f (N + 1) x = symmFourierPartialSum L f N x +
      (symmFourierCosCoeff L f (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f (N + 1) * Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * x / L)) := by
  rw [symmFourierPartialSum_def, symmFourierPartialSum_def,
    show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring

lemma symmFourierPartialSum_eq_sum_range (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L f N x = symmFourierCosCoeff L f 0 / 2 + ∑ n ∈ Finset.range N,
      (symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [symmFourierPartialSum_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Specialization of `FourierSeries.symmFourierPartialSum` to `[-π, π]`. -/
theorem symmFourierPartialSum_pi (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum Real.pi f N x = symmFourierCosCoeff Real.pi f 0 / 2 +
      ∑ n ∈ Finset.Icc 1 N, (symmFourierCosCoeff Real.pi f n * Real.cos ((n : ℝ) * x) +
        symmFourierSinCoeff Real.pi f n * Real.sin ((n : ℝ) * x)) := by
  rw [symmFourierPartialSum_def]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [mul_right_comm (n : ℝ) Real.pi x, mul_div_cancel_right₀ _ Real.pi_ne_zero]

@[fun_prop] lemma continuous_symmFourierPartialSum (L : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    Continuous (symmFourierPartialSum L f N) := by
  rw [funext (symmFourierPartialSum_def L f N)]; fun_prop

lemma symmFourierPartialSum_add {L : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L (fun t ↦ f t + g t) N x =
      symmFourierPartialSum L f N x + symmFourierPartialSum L g N x := by
  simp only [symmFourierPartialSum_def, symmFourierCosCoeff_add hf hg,
    symmFourierSinCoeff_add hf hg, add_mul, Finset.sum_add_distrib, add_div]; ring

lemma symmFourierPartialSum_sub {L : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L)
    (hg : IntervalIntegrable g volume (-L) L) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L (fun t ↦ f t - g t) N x =
      symmFourierPartialSum L f N x - symmFourierPartialSum L g N x := by
  simp only [symmFourierPartialSum_def, symmFourierCosCoeff_sub hf hg,
    symmFourierSinCoeff_sub hf hg, sub_mul, sub_div]
  simp_rw [show ∀ a b c d : ℝ, a - b + (c - d) = (a + c) - (b + d) from fun _ _ _ _ ↦ by ring,
    Finset.sum_sub_distrib]; ring

lemma symmFourierPartialSum_smul (L c : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L (fun t ↦ c * f t) N x = c * symmFourierPartialSum L f N x := by
  simp only [symmFourierPartialSum_def, symmFourierCosCoeff_smul, symmFourierSinCoeff_smul,
    mul_assoc, ← mul_add, ← Finset.mul_sum]; ring

/-- The classical real Fourier series sum on `[-L, L]`. -/
def symmFourierSeries (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  symmFourierCosCoeff L f 0 / 2 + ∑' n : ℕ,
    (symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
      symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))

lemma symmFourierSeries_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmFourierSeries L f x = symmFourierCosCoeff L f 0 / 2 + ∑' n : ℕ,
      (symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L)) := by rfl
@[simp, grind =] lemma symmFourierSeries_zero_fun (L : ℝ) (x : ℝ) :
    symmFourierSeries L 0 x = 0 := by simp [symmFourierSeries]

/-- Specialization of `FourierSeries.symmFourierSeries` to `[-π, π]`. -/
theorem symmFourierSeries_pi (f : ℝ → ℝ) (x : ℝ) :
    symmFourierSeries Real.pi f x = symmFourierCosCoeff Real.pi f 0 / 2 + ∑' n : ℕ,
      (symmFourierCosCoeff Real.pi f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
        symmFourierSinCoeff Real.pi f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) := by
  rw [symmFourierSeries_def]; congr 1; exact tsum_congr fun n ↦ by
    rw [mul_right_comm (((n + 1 : ℕ) : ℝ)) Real.pi x, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- `2L`-periodicity of `FourierSeries.symmFourierPartialSum` for `L ≠ 0`. -/
theorem symmFourierPartialSum_periodic {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    Function.Periodic (symmFourierPartialSum L f N) (2 * L) := fun x ↦ by
  rw [symmFourierPartialSum_def, symmFourierPartialSum_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * Real.pi * (x + 2 * L) / L =
      (n : ℝ) * Real.pi * x / L + (n : ℝ) * (2 * Real.pi) by field_simp [hL],
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Every classical Fourier partial sum takes equal values at `-L` and `L` for `L ≠ 0`. -/
theorem symmFourierPartialSum_endpoint_eq {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    symmFourierPartialSum L f N (-L) = symmFourierPartialSum L f N L := by
  simpa [show -L + 2 * L = L by ring] using (symmFourierPartialSum_periodic hL f N (-L)).symm

/-- `2L`-periodicity of `FourierSeries.symmFourierSeries` for `L ≠ 0`. -/
theorem symmFourierSeries_periodic {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) :
    Function.Periodic (symmFourierSeries L f) (2 * L) := fun x ↦ by
  rw [symmFourierSeries_def, symmFourierSeries_def]; congr 1
  refine tsum_congr fun n ↦ ?_
  rw [show ((n + 1 : ℕ) : ℝ) * Real.pi * (x + 2 * L) / L =
      ((n + 1 : ℕ) : ℝ) * Real.pi * x / L + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by field_simp [hL],
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- `FourierSeries.symmFourierSeries` takes equal values at `-L` and `L` for `L ≠ 0`. -/
theorem symmFourierSeries_endpoint_eq {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) :
    symmFourierSeries L f (-L) = symmFourierSeries L f L := by
  simpa [show -L + 2 * L = L by ring] using (symmFourierSeries_periodic hL f (-L)).symm

/-- If the harmonic terms have sum `S - a_0 / 2`, then `symmFourierPartialSum L f N x → S` and
`symmFourierSeries L f x = S`. -/
theorem tendsto_symmFourierPartialSum_of_hasSum {L : ℝ} {f : ℝ → ℝ} {x S : ℝ}
    (h : HasSum (fun n : ℕ ↦
      symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))
      (S - symmFourierCosCoeff L f 0 / 2)) :
    Tendsto (fun N : ℕ ↦ symmFourierPartialSum L f N x) atTop (𝓝 S) ∧
      symmFourierSeries L f x = S := by
  refine ⟨?_, by rw [symmFourierSeries_def, h.tsum_eq, add_sub_cancel]⟩
  simp_rw [symmFourierPartialSum_eq_sum_range]
  simpa using h.tendsto_sum_nat.const_add (symmFourierCosCoeff L f 0 / 2)

/-- Equivalence between `HasSum` and `Tendsto` of `symmFourierPartialSum` when summable. -/
theorem hasSum_symmFourier_iff_tendsto {L : ℝ} {f : ℝ → ℝ} {x S : ℝ}
    (hsum : Summable fun n : ℕ ↦
      symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L)) :
    HasSum (fun n : ℕ ↦
        symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
          symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))
      (S - symmFourierCosCoeff L f 0 / 2) ↔
      Tendsto (fun N : ℕ ↦ symmFourierPartialSum L f N x) atTop (𝓝 S) := by
  rw [hsum.hasSum_iff_tendsto_nat]; simp_rw [symmFourierPartialSum_eq_sum_range]
  exact ⟨fun h ↦ by simpa using h.const_add (symmFourierCosCoeff L f 0 / 2),
    fun h ↦ by simpa using h.sub_const (symmFourierCosCoeff L f 0 / 2)⟩

/-- When the harmonic terms are summable and the partial sums tend to `S`,
`symmFourierSeries L f x = S`. -/
theorem symmFourierSeries_eq_of_tendsto_of_summable {L : ℝ} {f : ℝ → ℝ} {x S : ℝ}
    (hsum : Summable fun n : ℕ ↦
      symmFourierCosCoeff L f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) +
        symmFourierSinCoeff L f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))
    (htend : Tendsto (fun N : ℕ ↦ symmFourierPartialSum L f N x) atTop (𝓝 S)) :
    symmFourierSeries L f x = S :=
  (tendsto_symmFourierPartialSum_of_hasSum ((hasSum_symmFourier_iff_tendsto hsum).mpr htend)).2

private lemma fourier_coe_two_mul_parts {L : ℝ} (hL : L ≠ 0) (n : ℕ) (t : ℝ) :
    fourier (-(n : ℤ)) (t : AddCircle (2 * L)) = (Real.cos ((n : ℝ) * Real.pi * t / L) : ℂ) -
        Complex.I * (Real.sin ((n : ℝ) * Real.pi * t / L) : ℂ) ∧
      fourier (n : ℤ) (t : AddCircle (2 * L)) = (Real.cos ((n : ℝ) * Real.pi * t / L) : ℂ) +
        Complex.I * (Real.sin ((n : ℝ) * Real.pi * t / L) : ℂ) := by
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  refine ⟨?_, ?_⟩
  · rw [fourier_coe_apply,
      show 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ) =
        ((-((n : ℝ) * Real.pi * t / L) : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hLC],
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  · rw [fourier_coe_apply,
      show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ) =
        (((n : ℝ) * Real.pi * t / L : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hLC],
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma integral_ofReal_mul_cos_add_sin {L : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (s : ℂ) (n : ℕ) :
    (1 / L : ℂ) * ∫ x in (-L)..L, (((f x * Real.cos ((n : ℝ) * Real.pi * x / L) : ℝ) : ℂ) +
        s * ((f x * Real.sin ((n : ℝ) * Real.pi * x / L) : ℝ) : ℂ)) =
      (symmFourierCosCoeff L f n : ℂ) + s * (symmFourierSinCoeff L f n : ℂ) := by
  rw [intervalIntegral.integral_add
      (intervalIntegrable_ofReal (intervalIntegrable_mul_cont hf (by fun_prop)))
      ((intervalIntegrable_ofReal (intervalIntegrable_mul_cont hf (by fun_prop))).const_mul s),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, symmFourierCosCoeff_def, symmFourierSinCoeff_def]
  push_cast; ring

private lemma fourierCoeff_liftIco_ofReal_aux {L : ℝ} [h2L : Fact (0 < 2 * L)] {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (k : ℤ) (s : ℂ) (n : ℕ)
    (hk : ∀ x : ℝ, fourier (-k) (x : AddCircle (2 * L)) =
      (Real.cos ((n : ℝ) * Real.pi * x / L) : ℂ) + s * (Real.sin ((n : ℝ) * Real.pi * x / L) : ℂ)) :
    fourierCoeff (AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ))) k =
      ((symmFourierCosCoeff L f n : ℂ) + s * (symmFourierSinCoeff L f n : ℂ)) / 2 := by
  have hint : ∫ x in (-L)..(-L + 2 * L), fourier (-k) (x : AddCircle (2 * L)) •
        AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ)) (x : AddCircle (2 * L)) =
      ∫ x in (-L)..L, (((f x * Real.cos ((n : ℝ) * Real.pi * x / L) : ℝ) : ℂ) +
        s * ((f x * Real.sin ((n : ℝ) * Real.pi * x / L) : ℝ) : ℂ)) := by
    rw [show -L + 2 * L = L by ring]
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [h2L.out]) fun x hx ↦ ?_
    rw [AddCircle.liftIco_coe_apply ⟨hx.1.le, by linarith [hx.2]⟩, smul_eq_mul, hk x]
    push_cast; ring
  rw [fourierCoeff_eq_intervalIntegral _ _ (-L), Complex.real_smul, hint,
    show ((1 / (2 * L) : ℝ) : ℂ) = (1 / 2 : ℂ) * (1 / L : ℂ) by push_cast; ring, mul_assoc,
    integral_ofReal_mul_cos_add_sin hf s n]; ring

/-- Complex Fourier coefficient of `AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ))` at `n : ℕ`.
-/
theorem fourierCoeff_liftIco_ofReal_natCast {L : ℝ} (h2L : Fact (0 < 2 * L)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (n : ℕ) :
    fourierCoeff (AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ))) (n : ℤ) =
      ((symmFourierCosCoeff L f n : ℂ) - Complex.I * (symmFourierSinCoeff L f n : ℂ)) / 2 := by
  have hL : 0 < L := by linarith [h2L.out]
  simpa [sub_eq_add_neg] using fourierCoeff_liftIco_ofReal_aux hf (n : ℤ) (-Complex.I) n fun x ↦ by
    simpa [sub_eq_add_neg] using (fourier_coe_two_mul_parts hL.ne' n x).1

/-- Complex Fourier coefficient of `AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ))` at
`-(n : ℤ)`. -/
theorem fourierCoeff_liftIco_ofReal_neg_natCast {L : ℝ} (h2L : Fact (0 < 2 * L)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (n : ℕ) :
    fourierCoeff (AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ))) (-(n : ℤ)) =
      ((symmFourierCosCoeff L f n : ℂ) + Complex.I * (symmFourierSinCoeff L f n : ℂ)) / 2 := by
  have hL : 0 < L := by linarith [h2L.out]
  exact fourierCoeff_liftIco_ofReal_aux hf (-(n : ℤ)) Complex.I n fun x ↦ by
    simpa using (fourier_coe_two_mul_parts hL.ne' n x).2

/-- Exact complex equality between `AddCircle.circlePartialSum` of `AddCircle.liftIco` on
`AddCircle (2 * L)` and `FourierSeries.symmFourierPartialSum`. -/
theorem circlePartialSum_liftIco_ofReal_eq {L : ℝ} (h2L : Fact (0 < 2 * L)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (N : ℕ) (x : ℝ) :
    AddCircle.circlePartialSum N (AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ)))
        (x : AddCircle (2 * L)) = (symmFourierPartialSum L f N x : ℂ) := by
  have hL : 0 < L := by linarith [h2L.out]
  induction N with
  | zero =>
    have h0 := fourierCoeff_liftIco_ofReal_natCast h2L hf 0
    simp only [Nat.cast_zero, symmFourierSinCoeff_zero_right, Complex.ofReal_zero, mul_zero,
      sub_zero] at h0; simp [h0]
  | succ N ih =>
    rw [AddCircle.circlePartialSum_apply,
      show Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) = insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ← AddCircle.circlePartialSum_apply, ih, symmFourierPartialSum_succ,
      fourierCoeff_liftIco_ofReal_natCast h2L hf (N + 1),
      fourierCoeff_liftIco_ofReal_neg_natCast h2L hf (N + 1),
      (fourier_coe_two_mul_parts hL.ne' (N + 1) x).2,
      (fourier_coe_two_mul_parts hL.ne' (N + 1) x).1]
    simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(symmFourierSinCoeff L f (N + 1) : ℂ) *
      (Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * x / L) : ℂ) * Complex.I_sq

/-- Exact bridge from `AddCircle.circlePartialSum` on `AddCircle (2 * L)` to
`FourierSeries.symmFourierPartialSum` on `[-L, L]`. -/
theorem re_circlePartialSum_liftIco_ofReal_eq {L : ℝ} (h2L : Fact (0 < 2 * L)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (N : ℕ) (x : ℝ) :
    (AddCircle.circlePartialSum N (AddCircle.liftIco (2 * L) (-L) (fun t ↦ (f t : ℂ)))
        (x : AddCircle (2 * L))).re = symmFourierPartialSum L f N x := by
  rw [circlePartialSum_liftIco_ofReal_eq h2L hf N x, Complex.ofReal_re]

/-- Exact complex equality between `AddCircle.circlePartialSum` of `AddCircle.liftIoc` on
`AddCircle (2 * L)` and `FourierSeries.symmFourierPartialSum`. -/
theorem circlePartialSum_liftIoc_ofReal_eq {L : ℝ} (h2L : Fact (0 < 2 * L)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (N : ℕ) (x : ℝ) :
    AddCircle.circlePartialSum N (AddCircle.liftIoc (2 * L) (-L) (fun t ↦ (f t : ℂ)))
        (x : AddCircle (2 * L)) = (symmFourierPartialSum L f N x : ℂ) := by
  rw [← circlePartialSum_liftIco_ofReal_eq h2L hf N x, AddCircle.circlePartialSum_apply,
    AddCircle.circlePartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fourierCoeff_liftIoc_eq, fourierCoeff_liftIco_eq]

private lemma tendsto_symmFourierComplex_atTop {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) : Tendsto (fun n : ℕ ↦
      (symmFourierCosCoeff L f n : ℂ) - Complex.I * (symmFourierSinCoeff L f n : ℂ))
      atTop (𝓝 0) := by
  let g : ℝ → ℂ := Set.indicator (Ioc (-L) L) (fun x ↦ (f x : ℂ))
  have hw : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * L)) atTop (cocompact ℝ) :=
    (Tendsto.atTop_div_const (by positivity) tendsto_natCast_atTop_atTop).mono_right
      atTop_le_cocompact
  have hrl := ((Real.tendsto_integral_exp_smul_cocompact g).comp hw).const_smul (1 / L : ℝ)
  rw [smul_zero] at hrl; refine hrl.congr fun n ↦ ?_
  have hind : (fun v : ℝ ↦ Real.fourierChar (-(v * ((n : ℝ) / (2 * L)))) • g v) =
      Set.indicator (Ioc (-L) L)
        (fun v ↦ Real.fourierChar (-(v * ((n : ℝ) / (2 * L)))) • (f v : ℂ)) := by
    ext v; by_cases hv : v ∈ Ioc (-L) L <;> simp [g, hv]
  have hfun : (fun v : ℝ ↦ Real.fourierChar (-(v * ((n : ℝ) / (2 * L)))) • (f v : ℂ)) =
      fun v ↦ ((f v * Real.cos ((n : ℝ) * Real.pi * v / L) : ℝ) : ℂ) +
        (-Complex.I) * ((f v * Real.sin ((n : ℝ) * Real.pi * v / L) : ℝ) : ℂ) := by
    ext v; rw [Circle.smul_def, Real.fourierChar_apply,
      show (2 * Real.pi * -(v * ((n : ℝ) / (2 * L))) : ℝ) = -((n : ℝ) * Real.pi * v / L) by
        field_simp [hL.ne'],
      Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; push_cast; ring
  dsimp only [Function.comp_def]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L), Complex.real_smul, hfun]; push_cast
  simpa [sub_eq_add_neg] using integral_ofReal_mul_cos_add_sin hf (-Complex.I) n

/-- **Riemann--Lebesgue lemma** for classical cosine coefficients on `[-L, L]`. -/
theorem tendsto_symmFourierCosCoeff_atTop {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) : Tendsto (symmFourierCosCoeff L f) atTop (𝓝 0) :=
  ((Complex.continuous_re.tendsto 0).comp (tendsto_symmFourierComplex_atTop hL hf)).congr
    fun _ ↦ by simp

/-- **Riemann--Lebesgue lemma** for classical sine coefficients on `[-L, L]`. -/
theorem tendsto_symmFourierSinCoeff_atTop {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) : Tendsto (symmFourierSinCoeff L f) atTop (𝓝 0) := by
  have him := ((Complex.continuous_im.tendsto 0).comp
    (tendsto_symmFourierComplex_atTop hL hf)).neg
  rw [Complex.zero_im, neg_zero] at him; exact him.congr fun _ ↦ by simp

/-! ### 2. Antiperiodicity, Endpoint Mean `γ`, and Antiperiodic Fourier Series (`AS f`) -/

/-- The arithmetic mean `γ = (f(-L) + f(L)) / 2` of the endpoint values on `[-L, L]`. -/
def endpointMean (L : ℝ) (f : ℝ → ℝ) : ℝ := (f (-L) + f L) / 2

lemma endpointMean_def (L : ℝ) (f : ℝ → ℝ) : endpointMean L f = (f (-L) + f L) / 2 := by rfl
@[simp, grind =] lemma endpointMean_zero_fun (L : ℝ) : endpointMean L 0 = 0 := by
  simp [endpointMean]
@[simp] lemma endpointMean_const (L c : ℝ) : endpointMean L (fun _ ↦ c) = c := by
  rw [endpointMean_def]; ring
lemma endpointMean_eq_zero_iff {L : ℝ} {f : ℝ → ℝ} : endpointMean L f = 0 ↔ f (-L) = -f L := by
  rw [endpointMean_def]; constructor <;> intro h <;> linarith
lemma endpointMean_eq_zero_of_neg {L : ℝ} {f : ℝ → ℝ} (h : f (-L) = -f L) :
    endpointMean L f = 0 := endpointMean_eq_zero_iff.mpr h

/-- Vertical shift `F(x) = f(x) - (f(-L) + f(L)) / 2` making `F` antiperiodic on `[-L, L]`. -/
def antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - endpointMean L f

lemma antiperiodicShift_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicShift L f x = f x - endpointMean L f := by rfl
@[simp, grind =] lemma antiperiodicShift_zero_fun (L : ℝ) (x : ℝ) :
    antiperiodicShift L 0 x = 0 := by simp [antiperiodicShift]
@[simp] lemma antiperiodicShift_const (L c x : ℝ) :
    antiperiodicShift L (fun _ ↦ c) x = 0 := by simp [antiperiodicShift]

/-- The shifted function `F = antiperiodicShift L f` satisfies `F(-L) = -F(L)`. -/
theorem antiperiodicShift_neg_endpoint (L : ℝ) (f : ℝ → ℝ) :
    antiperiodicShift L f (-L) = -antiperiodicShift L f L := by
  simp only [antiperiodicShift_def, endpointMean_def]; ring

@[simp, grind =] lemma endpointMean_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) :
    endpointMean L (antiperiodicShift L f) = 0 :=
  endpointMean_eq_zero_of_neg (antiperiodicShift_neg_endpoint L f)
@[simp, grind =] lemma antiperiodicShift_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicShift L (antiperiodicShift L f) x = antiperiodicShift L f x := by
  simp [antiperiodicShift_def]
@[simp] lemma antiperiodicShift_add_const (L : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    antiperiodicShift L (fun t ↦ f t + c) x = antiperiodicShift L f x := by
  simp only [antiperiodicShift_def, endpointMean_def]; ring
@[simp] lemma antiperiodicShift_sub_const (L : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    antiperiodicShift L (fun t ↦ f t - c) x = antiperiodicShift L f x := by
  simp only [antiperiodicShift_def, endpointMean_def]; ring
lemma antiperiodicShift_of_endpoint_neg {L : ℝ} {f : ℝ → ℝ} (h : f (-L) = -f L) :
    antiperiodicShift L f = f := by
  ext x; rw [antiperiodicShift_def, endpointMean_eq_zero_of_neg h, sub_zero]

/-- The `n`-th antiperiodic cosine Fourier coefficient `α_n(f)` on `[-L, L]`. -/
def antiperiodicCosCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L,
    (f x - endpointMean L f) * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))

lemma antiperiodicCosCoeff_def (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : antiperiodicCosCoeff L f n =
    (1 / L) * ∫ x in (-L)..L, (f x - endpointMean L f) *
      Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) := by rfl

/-- The `n`-th antiperiodic sine Fourier coefficient `β_n(f)` on `[-L, L]`. -/
def antiperiodicSinCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L,
    (f x - endpointMean L f) * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))

lemma antiperiodicSinCoeff_def (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : antiperiodicSinCoeff L f n =
    (1 / L) * ∫ x in (-L)..L, (f x - endpointMean L f) *
      Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) := by rfl

/-- Unshifted `n`-th antiperiodic cosine coefficient on `[-L, L]`. -/
def unshiftedAntiperiodicCosCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L, f x * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))

lemma unshiftedAntiperiodicCosCoeff_def (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    unshiftedAntiperiodicCosCoeff L f n = (1 / L) * ∫ x in (-L)..L,
      f x * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) := by rfl

/-- Unshifted `n`-th antiperiodic sine coefficient on `[-L, L]`. -/
def unshiftedAntiperiodicSinCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L, f x * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))

lemma unshiftedAntiperiodicSinCoeff_def (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    unshiftedAntiperiodicSinCoeff L f n = (1 / L) * ∫ x in (-L)..L,
      f x * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) := by rfl

@[simp, grind =] lemma antiperiodicCosCoeff_zero_fun (L : ℝ) (n : ℕ) :
    antiperiodicCosCoeff L 0 n = 0 := by simp [antiperiodicCosCoeff]
@[simp, grind =] lemma antiperiodicSinCoeff_zero_fun (L : ℝ) (n : ℕ) :
    antiperiodicSinCoeff L 0 n = 0 := by simp [antiperiodicSinCoeff]
@[simp] lemma antiperiodicCosCoeff_const (L c : ℝ) (n : ℕ) :
    antiperiodicCosCoeff L (fun _ ↦ c) n = 0 := by simp [antiperiodicCosCoeff]
@[simp] lemma antiperiodicSinCoeff_const (L c : ℝ) (n : ℕ) :
    antiperiodicSinCoeff L (fun _ ↦ c) n = 0 := by simp [antiperiodicSinCoeff]
@[simp, grind =] lemma antiperiodicCosCoeff_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    antiperiodicCosCoeff L (antiperiodicShift L f) n = antiperiodicCosCoeff L f n := by
  simp [antiperiodicCosCoeff_def, antiperiodicShift_def]
@[simp, grind =] lemma antiperiodicSinCoeff_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    antiperiodicSinCoeff L (antiperiodicShift L f) n = antiperiodicSinCoeff L f n := by
  simp [antiperiodicSinCoeff_def, antiperiodicShift_def]

@[simp] lemma antiperiodicCosCoeff_add_const (L : ℝ) (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    antiperiodicCosCoeff L (fun x ↦ f x + c) n = antiperiodicCosCoeff L f n := by
  rw [antiperiodicCosCoeff_def, antiperiodicCosCoeff_def]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [show f x + c - endpointMean L (fun t ↦ f t + c) = f x - endpointMean L f by
      rw [endpointMean_def, endpointMean_def]; ring]

@[simp] lemma antiperiodicSinCoeff_add_const (L : ℝ) (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    antiperiodicSinCoeff L (fun x ↦ f x + c) n = antiperiodicSinCoeff L f n := by
  rw [antiperiodicSinCoeff_def, antiperiodicSinCoeff_def]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [show f x + c - endpointMean L (fun t ↦ f t + c) = f x - endpointMean L f by
      rw [endpointMean_def, endpointMean_def]; ring]

@[simp] lemma antiperiodicCosCoeff_sub_const (L : ℝ) (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    antiperiodicCosCoeff L (fun x ↦ f x - c) n = antiperiodicCosCoeff L f n := by
  simp [sub_eq_add_neg]
@[simp] lemma antiperiodicSinCoeff_sub_const (L : ℝ) (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    antiperiodicSinCoeff L (fun x ↦ f x - c) n = antiperiodicSinCoeff L f n := by
  simp [sub_eq_add_neg]

lemma antiperiodicCosCoeff_eq_unshifted_shift (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    antiperiodicCosCoeff L f n = unshiftedAntiperiodicCosCoeff L (antiperiodicShift L f) n := by
  rfl
lemma antiperiodicSinCoeff_eq_unshifted_shift (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    antiperiodicSinCoeff L f n = unshiftedAntiperiodicSinCoeff L (antiperiodicShift L f) n := by
  rfl

/-- When `f(-L) = -f(L)`, `antiperiodicCosCoeff` agrees with the unshifted cosine integral. -/
theorem antiperiodicCosCoeff_of_endpoint_neg {L : ℝ} {f : ℝ → ℝ} (h : f (-L) = -f L) (n : ℕ) :
    antiperiodicCosCoeff L f n = unshiftedAntiperiodicCosCoeff L f n := by
  rw [antiperiodicCosCoeff_eq_unshifted_shift, antiperiodicShift_of_endpoint_neg h]

/-- When `f(-L) = -f(L)`, `antiperiodicSinCoeff` agrees with the unshifted sine integral. -/
theorem antiperiodicSinCoeff_of_endpoint_neg {L : ℝ} {f : ℝ → ℝ} (h : f (-L) = -f L) (n : ℕ) :
    antiperiodicSinCoeff L f n = unshiftedAntiperiodicSinCoeff L f n := by
  rw [antiperiodicSinCoeff_eq_unshifted_shift, antiperiodicShift_of_endpoint_neg h]

private lemma antiperiodicArg_pi (n : ℕ) (x : ℝ) :
    (n : ℝ) * Real.pi * x / Real.pi + Real.pi * x / (2 * Real.pi) = (n : ℝ) * x + x / 2 := by
  have hpi := Real.pi_ne_zero; field_simp [hpi]

/-- Specialization of `FourierSeries.antiperiodicCosCoeff` to `[-π, π]`. -/
theorem antiperiodicCosCoeff_pi (f : ℝ → ℝ) (n : ℕ) :
    antiperiodicCosCoeff Real.pi f n = (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi,
      (f x - endpointMean Real.pi f) * Real.cos ((n : ℝ) * x + x / 2) := by
  rw [antiperiodicCosCoeff_def]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [antiperiodicArg_pi]

/-- Specialization of `FourierSeries.antiperiodicSinCoeff` to `[-π, π]`. -/
theorem antiperiodicSinCoeff_pi (f : ℝ → ℝ) (n : ℕ) :
    antiperiodicSinCoeff Real.pi f n = (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi,
      (f x - endpointMean Real.pi f) * Real.sin ((n : ℝ) * x + x / 2) := by
  rw [antiperiodicSinCoeff_def]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [antiperiodicArg_pi]

/-- Order-`N` antiperiodic Fourier partial sum on `[-L, L]`. -/
def antiperiodicPartialSum (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  endpointMean L f + ∑ n ∈ Finset.range (N + 1),
    (antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
      antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)))

lemma antiperiodicPartialSum_def (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    antiperiodicPartialSum L f N x = endpointMean L f + ∑ n ∈ Finset.range (N + 1),
      (antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f n *
          Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) := by rfl
@[simp, grind =] lemma antiperiodicPartialSum_zero_fun (L : ℝ) (N : ℕ) (x : ℝ) :
    antiperiodicPartialSum L 0 N x = 0 := by simp [antiperiodicPartialSum]
@[simp] lemma antiperiodicPartialSum_const (L c : ℝ) (N : ℕ) (x : ℝ) :
    antiperiodicPartialSum L (fun _ ↦ c) N x = c := by simp [antiperiodicPartialSum]
lemma antiperiodicPartialSum_zero (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicPartialSum L f 0 x = endpointMean L f +
      (antiperiodicCosCoeff L f 0 * Real.cos (Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f 0 * Real.sin (Real.pi * x / (2 * L))) := by
  simp [antiperiodicPartialSum]

lemma antiperiodicPartialSum_succ (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    antiperiodicPartialSum L f (N + 1) x = antiperiodicPartialSum L f N x +
      (antiperiodicCosCoeff L f (N + 1) *
          Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f (N + 1) *
          Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) := by
  rw [antiperiodicPartialSum_def, antiperiodicPartialSum_def,
    Finset.sum_range_succ _ (N + 1), add_assoc]

/-- Specialization of `FourierSeries.antiperiodicPartialSum` to `[-π, π]`. -/
theorem antiperiodicPartialSum_pi (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    antiperiodicPartialSum Real.pi f N x = endpointMean Real.pi f + ∑ n ∈ Finset.range (N + 1),
      (antiperiodicCosCoeff Real.pi f n * Real.cos ((n : ℝ) * x + x / 2) +
        antiperiodicSinCoeff Real.pi f n * Real.sin ((n : ℝ) * x + x / 2)) := by
  rw [antiperiodicPartialSum_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [antiperiodicArg_pi]

@[fun_prop] lemma continuous_antiperiodicPartialSum (L : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    Continuous (antiperiodicPartialSum L f N) := by
  rw [funext (antiperiodicPartialSum_def L f N)]; fun_prop

lemma antiperiodicPartialSum_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    antiperiodicPartialSum L (antiperiodicShift L f) N x =
      antiperiodicPartialSum L f N x - endpointMean L f := by simp [antiperiodicPartialSum_def]

/-- The antiperiodic Fourier series sum `AS f(x)` on `[-L, L]`. -/
def antiperiodicSeries (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  endpointMean L f + ∑' n : ℕ,
    (antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
      antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)))

lemma antiperiodicSeries_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicSeries L f x = endpointMean L f + ∑' n : ℕ,
      (antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f n *
          Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) := by rfl
@[simp, grind =] lemma antiperiodicSeries_zero_fun (L : ℝ) (x : ℝ) :
    antiperiodicSeries L 0 x = 0 := by simp [antiperiodicSeries]
@[simp] lemma antiperiodicSeries_const (L c x : ℝ) :
    antiperiodicSeries L (fun _ ↦ c) x = c := by simp [antiperiodicSeries]

/-- Specialization of `FourierSeries.antiperiodicSeries` to `[-π, π]`. -/
theorem antiperiodicSeries_pi (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicSeries Real.pi f x = endpointMean Real.pi f + ∑' n : ℕ,
      (antiperiodicCosCoeff Real.pi f n * Real.cos ((n : ℝ) * x + x / 2) +
        antiperiodicSinCoeff Real.pi f n * Real.sin ((n : ℝ) * x + x / 2)) := by
  rw [antiperiodicSeries_def]; congr 1; exact tsum_congr fun n ↦ by rw [antiperiodicArg_pi]

lemma antiperiodicSeries_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicSeries L (antiperiodicShift L f) x =
      antiperiodicSeries L f x - endpointMean L f := by simp [antiperiodicSeries_def]

private lemma antiperiodicTerm_add_two_mul {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    antiperiodicCosCoeff L f n *
        Real.cos ((n : ℝ) * Real.pi * (x + 2 * L) / L + Real.pi * (x + 2 * L) / (2 * L)) +
      antiperiodicSinCoeff L f n *
        Real.sin ((n : ℝ) * Real.pi * (x + 2 * L) / L + Real.pi * (x + 2 * L) / (2 * L)) =
    -(antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
      antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) :=
  by
  rw [show (n : ℝ) * Real.pi * (x + 2 * L) / L + Real.pi * (x + 2 * L) / (2 * L) =
      ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) + Real.pi + (n : ℝ) * (2 * Real.pi) by
    field_simp [hL]; ring, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Antiperiodicity of `FourierSeries.antiperiodicPartialSum` modulo `endpointMean L f` (`L ≠ 0`).
-/
theorem antiperiodicPartialSum_add_two_mul_sub_endpointMean {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ)
    (N : ℕ) (x : ℝ) : antiperiodicPartialSum L f N (x + 2 * L) - endpointMean L f =
      -(antiperiodicPartialSum L f N x - endpointMean L f) := by
  rw [antiperiodicPartialSum_def, antiperiodicPartialSum_def, add_sub_cancel_left,
    add_sub_cancel_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ antiperiodicTerm_add_two_mul hL f n x

/-- Endpoint sum identity `AS_N f(-L) + AS_N f(L) = f(-L) + f(L)` for `L ≠ 0`. -/
theorem antiperiodicPartialSum_endpoint_add {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    antiperiodicPartialSum L f N (-L) + antiperiodicPartialSum L f N L = f (-L) + f L := by
  have h := antiperiodicPartialSum_add_two_mul_sub_endpointMean hL f N (-L)
  rw [show -L + 2 * L = L by ring, endpointMean_def] at h; linarith

/-- Antiperiodicity of `FourierSeries.antiperiodicSeries` modulo `endpointMean L f` (`L ≠ 0`). -/
theorem antiperiodicSeries_add_two_mul_sub_endpointMean {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    antiperiodicSeries L f (x + 2 * L) - endpointMean L f =
      -(antiperiodicSeries L f x - endpointMean L f) := by
  rw [antiperiodicSeries_def, antiperiodicSeries_def, add_sub_cancel_left,
    add_sub_cancel_left, ← tsum_neg]
  exact tsum_congr fun n ↦ antiperiodicTerm_add_two_mul hL f n x

/-- Endpoint sum identity `AS f(-L) + AS f(L) = f(-L) + f(L)` for `L ≠ 0`. -/
theorem antiperiodicSeries_endpoint_add {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) :
    antiperiodicSeries L f (-L) + antiperiodicSeries L f L = f (-L) + f L := by
  have h := antiperiodicSeries_add_two_mul_sub_endpointMean hL f (-L)
  rw [show -L + 2 * L = L by ring, endpointMean_def] at h; linarith

/-- If the antiperiodic harmonic terms have sum `S - endpointMean L f`, then
`antiperiodicPartialSum L f N x → S` and `antiperiodicSeries L f x = S`. -/
theorem tendsto_antiperiodicPartialSum_of_hasSum {L : ℝ} {f : ℝ → ℝ} {x S : ℝ}
    (h : HasSum (fun n : ℕ ↦
      antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)))
      (S - endpointMean L f)) :
    Tendsto (fun N : ℕ ↦ antiperiodicPartialSum L f N x) atTop (𝓝 S) ∧
      antiperiodicSeries L f x = S := by
  refine ⟨?_, by rw [antiperiodicSeries_def, h.tsum_eq, add_sub_cancel]⟩
  simp_rw [antiperiodicPartialSum_def]
  simpa using ((tendsto_add_atTop_iff_nat 1).mpr h.tendsto_sum_nat).const_add (endpointMean L f)

/-- Equivalence between `HasSum` and `Tendsto` of `antiperiodicPartialSum` when summable. -/
theorem hasSum_antiperiodic_iff_tendsto {L : ℝ} {f : ℝ → ℝ} {x S : ℝ}
    (hsum : Summable fun n : ℕ ↦
      antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) :
    HasSum (fun n : ℕ ↦
        antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
          antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)))
      (S - endpointMean L f) ↔
      Tendsto (fun N : ℕ ↦ antiperiodicPartialSum L f N x) atTop (𝓝 S) := by
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  simp_rw [antiperiodicPartialSum_def]
  exact ⟨fun h ↦ by simpa using h.const_add (endpointMean L f),
    fun h ↦ by simpa using h.sub_const (endpointMean L f)⟩

/-- When the antiperiodic harmonic terms are summable and the partial sums tend to `S`,
`antiperiodicSeries L f x = S`. -/
theorem antiperiodicSeries_eq_of_tendsto_of_summable {L : ℝ} {f : ℝ → ℝ} {x S : ℝ}
    (hsum : Summable fun n : ℕ ↦
      antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)))
    (htend : Tendsto (fun N : ℕ ↦ antiperiodicPartialSum L f N x) atTop (𝓝 S)) :
    antiperiodicSeries L f x = S :=
  (tendsto_antiperiodicPartialSum_of_hasSum ((hasSum_antiperiodic_iff_tendsto hsum).mpr htend)).2

/-! ### 3. Auxiliary Periodic Functions `f_c, f_s` and Partial-Sum Reduction -/

/-- Auxiliary cosine-modulated periodic function `f_c(x) = (f(x) - γ) cos(π x / (2 L))`. -/
def auxCosFun (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - endpointMean L f) * Real.cos (Real.pi * x / (2 * L))

lemma auxCosFun_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    auxCosFun L f x = (f x - endpointMean L f) * Real.cos (Real.pi * x / (2 * L)) := by rfl

/-- Auxiliary sine-modulated periodic function `f_s(x) = (f(x) - γ) sin(π x / (2 L))`. -/
def auxSinFun (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - endpointMean L f) * Real.sin (Real.pi * x / (2 * L))

lemma auxSinFun_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    auxSinFun L f x = (f x - endpointMean L f) * Real.sin (Real.pi * x / (2 * L)) := by rfl

@[simp, grind =] lemma auxCosFun_zero_fun (L : ℝ) (x : ℝ) : auxCosFun L 0 x = 0 := by
  simp [auxCosFun]
@[simp, grind =] lemma auxSinFun_zero_fun (L : ℝ) (x : ℝ) : auxSinFun L 0 x = 0 := by
  simp [auxSinFun]
@[simp] lemma auxCosFun_const (L c x : ℝ) : auxCosFun L (fun _ ↦ c) x = 0 := by simp [auxCosFun]
@[simp] lemma auxSinFun_const (L c x : ℝ) : auxSinFun L (fun _ ↦ c) x = 0 := by simp [auxSinFun]
@[simp, grind =] lemma auxCosFun_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    auxCosFun L (antiperiodicShift L f) x = auxCosFun L f x := by
  simp [auxCosFun_def, antiperiodicShift_def]
@[simp, grind =] lemma auxSinFun_antiperiodicShift (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    auxSinFun L (antiperiodicShift L f) x = auxSinFun L f x := by
  simp [auxSinFun_def, antiperiodicShift_def]

lemma auxCosFun_of_endpoint_neg {L : ℝ} {f : ℝ → ℝ} (h : f (-L) = -f L) (x : ℝ) :
    auxCosFun L f x = f x * Real.cos (Real.pi * x / (2 * L)) := by
  rw [auxCosFun_def, endpointMean_eq_zero_of_neg h, sub_zero]
lemma auxSinFun_of_endpoint_neg {L : ℝ} {f : ℝ → ℝ} (h : f (-L) = -f L) (x : ℝ) :
    auxSinFun L f x = f x * Real.sin (Real.pi * x / (2 * L)) := by
  rw [auxSinFun_def, endpointMean_eq_zero_of_neg h, sub_zero]

lemma intervalIntegrable_auxCosFun {L : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L) :
    IntervalIntegrable (auxCosFun L f) volume (-L) L := by
  rw [funext (auxCosFun_def L f)]
  exact intervalIntegrable_mul_cont (hf.sub intervalIntegrable_const) (by fun_prop)

lemma intervalIntegrable_auxSinFun {L : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L) :
    IntervalIntegrable (auxSinFun L f) volume (-L) L := by
  rw [funext (auxSinFun_def L f)]
  exact intervalIntegrable_mul_cont (hf.sub intervalIntegrable_const) (by fun_prop)

/-- Pointwise reconstruction `γ + f_c(x) cos(π x / (2 L)) + f_s(x) sin(π x / (2 L)) = f(x)`. -/
theorem endpointMean_add_auxCosFun_add_auxSinFun (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    endpointMean L f + auxCosFun L f x * Real.cos (Real.pi * x / (2 * L)) +
      auxSinFun L f x * Real.sin (Real.pi * x / (2 * L)) = f x := by
  rw [auxCosFun_def, auxSinFun_def]
  linear_combination (f x - endpointMean L f) * Real.cos_sq_add_sin_sq (Real.pi * x / (2 * L))

lemma auxCosFun_neg_self {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) : auxCosFun L f (-L) = 0 := by
  rw [auxCosFun_def, show Real.pi * (-L) / (2 * L) = -(Real.pi / 2) by field_simp [hL.ne'],
    Real.cos_neg, Real.cos_pi_div_two, mul_zero]

lemma auxCosFun_self {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) : auxCosFun L f L = 0 := by
  rw [auxCosFun_def, show Real.pi * L / (2 * L) = Real.pi / 2 by field_simp [hL.ne'],
    Real.cos_pi_div_two, mul_zero]

/-- Periodic boundary matching `f_c(-L) = f_c(L)` (`= 0`) for `0 < L`. -/
theorem auxCosFun_endpoint_eq {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    auxCosFun L f (-L) = auxCosFun L f L := by rw [auxCosFun_neg_self hL, auxCosFun_self hL]

/-- Periodic boundary matching `f_s(-L) = f_s(L)` for `0 < L`. -/
theorem auxSinFun_endpoint_eq {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    auxSinFun L f (-L) = auxSinFun L f L := by
  rw [auxSinFun_def, auxSinFun_def, endpointMean_def,
    show Real.pi * (-L) / (2 * L) = -(Real.pi / 2) by field_simp [hL.ne'],
    show Real.pi * L / (2 * L) = Real.pi / 2 by field_simp [hL.ne'],
    Real.sin_neg, Real.sin_pi_div_two]; ring

private lemma sub_half_freq_eq {L : ℝ} (hL : 0 < L) (n : ℕ) (x : ℝ) :
    ((n + 1 : ℕ) : ℝ) * Real.pi * x / L - Real.pi * x / (2 * L) =
      (n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L) := by push_cast; field_simp [hL.ne']; ring

private lemma integral_four_half {a b : ℝ} {g f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : IntervalIntegrable f₁ volume a b) (h₂ : IntervalIntegrable f₂ volume a b)
    (h₃ : IntervalIntegrable f₃ volume a b) (h₄ : IntervalIntegrable f₄ volume a b)
    (heq : ∀ x, g x = (f₁ x + f₂ x + f₃ x + f₄ x) / 2) :
    ∫ x in a..b, g x = ((∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) +
      (∫ x in a..b, f₃ x) + (∫ x in a..b, f₄ x)) / 2 := by
  rw [← intervalIntegral.integral_add h₁ h₂, ← intervalIntegral.integral_add (h₁.add h₂) h₃,
    ← intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄, ← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun x _ ↦ heq x

/-- Expresses `antiperiodicCosCoeff L f n` via classical Fourier coefficients of `auxCosFun L f`
and `auxSinFun L f` for all `n : ℕ`. -/
theorem antiperiodicCosCoeff_eq_aux {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (n : ℕ) : antiperiodicCosCoeff L f n =
      (symmFourierCosCoeff L (auxCosFun L f) n + symmFourierCosCoeff L (auxCosFun L f) (n + 1) -
        symmFourierSinCoeff L (auxSinFun L f) n + symmFourierSinCoeff L (auxSinFun L f) (n + 1)) /
        2 := by
  have hfc := intervalIntegrable_auxCosFun hf; have hfs := intervalIntegrable_auxSinFun hf
  rw [antiperiodicCosCoeff_def, integral_four_half
    (intervalIntegrable_mul_cont hfc
      (by fun_prop : Continuous fun x ↦ Real.cos ((n : ℝ) * Real.pi * x / L)))
    (intervalIntegrable_mul_cont hfc
      (by fun_prop : Continuous fun x ↦ Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L)))
    ((intervalIntegrable_mul_cont hfs
      (by fun_prop : Continuous fun x ↦ Real.sin ((n : ℝ) * Real.pi * x / L))).neg)
    (intervalIntegrable_mul_cont hfs
      (by fun_prop : Continuous fun x ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))) fun x ↦ by
      dsimp only [Pi.neg_apply]; rw [auxCosFun_def, auxSinFun_def]
      have hsub := Real.cos_sub (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) (Real.pi * x / (2 * L))
      have hadd := Real.cos_add ((n : ℝ) * Real.pi * x / L) (Real.pi * x / (2 * L))
      rw [sub_half_freq_eq hL n x] at hsub
      linear_combination (f x - endpointMean L f) * (hsub + hadd) / 2]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, symmFourierCosCoeff_def,
    symmFourierSinCoeff_def]; ring

/-- Expresses `antiperiodicSinCoeff L f n` via classical Fourier coefficients of `auxCosFun L f`
and `auxSinFun L f` for all `n : ℕ`. -/
theorem antiperiodicSinCoeff_eq_aux {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (n : ℕ) : antiperiodicSinCoeff L f n =
      (symmFourierCosCoeff L (auxSinFun L f) n - symmFourierCosCoeff L (auxSinFun L f) (n + 1) +
        symmFourierSinCoeff L (auxCosFun L f) n + symmFourierSinCoeff L (auxCosFun L f) (n + 1)) /
        2 := by
  have hfc := intervalIntegrable_auxCosFun hf; have hfs := intervalIntegrable_auxSinFun hf
  rw [antiperiodicSinCoeff_def, integral_four_half
    (intervalIntegrable_mul_cont hfs
      (by fun_prop : Continuous fun x ↦ Real.cos ((n : ℝ) * Real.pi * x / L)))
    ((intervalIntegrable_mul_cont hfs
      (by fun_prop : Continuous fun x ↦ Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))).neg)
    (intervalIntegrable_mul_cont hfc
      (by fun_prop : Continuous fun x ↦ Real.sin ((n : ℝ) * Real.pi * x / L)))
    (intervalIntegrable_mul_cont hfc
      (by fun_prop : Continuous fun x ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / L))) fun x ↦ by
      dsimp only [Pi.neg_apply]; rw [auxCosFun_def, auxSinFun_def]
      have hsub := Real.sin_sub (((n + 1 : ℕ) : ℝ) * Real.pi * x / L) (Real.pi * x / (2 * L))
      have hadd := Real.sin_add ((n : ℝ) * Real.pi * x / L) (Real.pi * x / (2 * L))
      rw [sub_half_freq_eq hL n x] at hsub
      linear_combination (f x - endpointMean L f) * (hsub + hadd) / 2]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, symmFourierCosCoeff_def,
    symmFourierSinCoeff_def]; ring

/-- Specialization of `FourierSeries.antiperiodicCosCoeff_eq_aux` at `n = 0`. -/
theorem antiperiodicCosCoeff_zero_eq_aux {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) : antiperiodicCosCoeff L f 0 =
      (symmFourierCosCoeff L (auxCosFun L f) 0 + symmFourierCosCoeff L (auxCosFun L f) 1 +
        symmFourierSinCoeff L (auxSinFun L f) 1) / 2 := by
  rw [antiperiodicCosCoeff_eq_aux hL hf 0, symmFourierSinCoeff_zero_right]; ring

/-- Specialization of `FourierSeries.antiperiodicSinCoeff_eq_aux` at `n = 0`. -/
theorem antiperiodicSinCoeff_zero_eq_aux {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) : antiperiodicSinCoeff L f 0 =
      (symmFourierCosCoeff L (auxSinFun L f) 0 - symmFourierCosCoeff L (auxSinFun L f) 1 +
        symmFourierSinCoeff L (auxCosFun L f) 1) / 2 := by
  rw [antiperiodicSinCoeff_eq_aux hL hf 0, symmFourierSinCoeff_zero_right]; ring

private lemma harmonic_mul_aux_step (a b a' b' θ φ : ℝ) :
    (a * Real.cos θ + b * Real.sin θ) * Real.cos φ +
        (a' * Real.cos θ + b' * Real.sin θ) * Real.sin φ =
      ((a + b') / 2 * Real.cos (θ - φ) + (b - a') / 2 * Real.sin (θ - φ)) +
        ((a - b') / 2 * Real.cos (θ + φ) + (a' + b) / 2 * Real.sin (θ + φ)) := by
  rw [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]; ring

/-- **Exact finite-`N` partial-sum identity** relating the `(N + 1)`-th classical partial sums of
`auxCosFun L f` and `auxSinFun L f` to `antiperiodicPartialSum L f N`. -/
theorem symmFourierPartialSum_aux_mul_add_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L (auxCosFun L f) (N + 1) x * Real.cos (Real.pi * x / (2 * L)) +
        symmFourierPartialSum L (auxSinFun L f) (N + 1) x * Real.sin (Real.pi * x / (2 * L)) =
      (antiperiodicPartialSum L f N x - endpointMean L f) +
        ((symmFourierCosCoeff L (auxCosFun L f) (N + 1) -
            symmFourierSinCoeff L (auxSinFun L f) (N + 1)) / 2 *
            Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
          (symmFourierCosCoeff L (auxSinFun L f) (N + 1) +
            symmFourierSinCoeff L (auxCosFun L f) (N + 1)) / 2 *
            Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) := by
  induction N with
  | zero =>
    rw [symmFourierPartialSum_succ, symmFourierPartialSum_succ, symmFourierPartialSum_zero,
      symmFourierPartialSum_zero, antiperiodicPartialSum_zero, add_sub_cancel_left,
      antiperiodicCosCoeff_zero_eq_aux hL hf, antiperiodicSinCoeff_zero_eq_aux hL hf]
    have hstep := harmonic_mul_aux_step
      (symmFourierCosCoeff L (auxCosFun L f) 1) (symmFourierSinCoeff L (auxCosFun L f) 1)
      (symmFourierCosCoeff L (auxSinFun L f) 1) (symmFourierSinCoeff L (auxSinFun L f) 1)
      (((1 : ℕ) : ℝ) * Real.pi * x / L) (Real.pi * x / (2 * L))
    have hf0 := sub_half_freq_eq hL 0 x
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add] at hf0
    rw [hf0] at hstep; linear_combination hstep
  | succ N ih =>
    rw [symmFourierPartialSum_succ L (auxCosFun L f) (N + 1),
      symmFourierPartialSum_succ L (auxSinFun L f) (N + 1), antiperiodicPartialSum_succ L f N,
      antiperiodicCosCoeff_eq_aux hL hf (N + 1), antiperiodicSinCoeff_eq_aux hL hf (N + 1)]
    have hstep := harmonic_mul_aux_step
      (symmFourierCosCoeff L (auxCosFun L f) (N + 2))
      (symmFourierSinCoeff L (auxCosFun L f) (N + 2))
      (symmFourierCosCoeff L (auxSinFun L f) (N + 2))
      (symmFourierSinCoeff L (auxSinFun L f) (N + 2))
      (((N + 2 : ℕ) : ℝ) * Real.pi * x / L) (Real.pi * x / (2 * L))
    rw [sub_half_freq_eq hL (N + 1) x] at hstep; linear_combination ih + hstep

private def antiperiodicRem (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (symmFourierCosCoeff L (auxCosFun L f) (N + 1) -
      symmFourierSinCoeff L (auxSinFun L f) (N + 1)) / 2 *
      Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
    (symmFourierCosCoeff L (auxSinFun L f) (N + 1) +
      symmFourierSinCoeff L (auxCosFun L f) (N + 1)) / 2 *
      Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))

private def antiperiodicRemBound (L : ℝ) (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  |(symmFourierCosCoeff L (auxCosFun L f) (N + 1) -
      symmFourierSinCoeff L (auxSinFun L f) (N + 1)) / 2| +
    |(symmFourierCosCoeff L (auxSinFun L f) (N + 1) +
      symmFourierSinCoeff L (auxCosFun L f) (N + 1)) / 2|

private lemma tendsto_antiperiodicRemBound_atTop {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) : Tendsto (antiperiodicRemBound L f) atTop (𝓝 0) := by
  have hac := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_symmFourierCosCoeff_atTop hL (intervalIntegrable_auxCosFun hf))
  have hbs := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_symmFourierSinCoeff_atTop hL (intervalIntegrable_auxSinFun hf))
  have has := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_symmFourierCosCoeff_atTop hL (intervalIntegrable_auxSinFun hf))
  have hbc := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_symmFourierSinCoeff_atTop hL (intervalIntegrable_auxCosFun hf))
  unfold antiperiodicRemBound
  simpa using ((hac.sub hbs).div_const 2).abs.add (((has.add hbc).div_const 2).abs)

private lemma abs_antiperiodicRem_le (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    |antiperiodicRem L f N x| ≤ antiperiodicRemBound L f N := by
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

/-- **Uniform convergence transfer**: uniform convergence of the classical Fourier partial sums of
`auxCosFun L f` and `auxSinFun L f` on `s` implies uniform convergence of
`antiperiodicPartialSum L f` to `f` on `s`. -/
theorem tendstoUniformlyOn_antiperiodicPartialSum_of_aux {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) {s : Set ℝ}
    (hfc : TendstoUniformlyOn (fun m ↦ symmFourierPartialSum L (auxCosFun L f) m)
      (auxCosFun L f) atTop s)
    (hfs : TendstoUniformlyOn (fun m ↦ symmFourierPartialSum L (auxSinFun L f) m)
      (auxSinFun L f) atTop s) :
    TendstoUniformlyOn (fun N ↦ antiperiodicPartialSum L f N) f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hfc hfs ⊢
  intro ε hε
  filter_upwards [tendsto_add_atTop_nat 1 (hfc (ε / 3) (by positivity)),
    tendsto_add_atTop_nat 1 (hfs (ε / 3) (by positivity)),
    (Metric.tendsto_nhds.mp (tendsto_antiperiodicRemBound_atTop hL hf)) (ε / 3) (by positivity)]
    with N hN1 hN2 hN3 x hx
  rw [Real.dist_eq] at hN3 ⊢
  rw [sub_zero, abs_of_nonneg (by unfold antiperiodicRemBound; positivity)] at hN3
  have hN1x := hN1 x hx; rw [Real.dist_eq] at hN1x
  have hN2x := hN2 x hx; rw [Real.dist_eq] at hN2x
  set dc := (auxCosFun L f x - symmFourierPartialSum L (auxCosFun L f) (N + 1) x) *
    Real.cos (Real.pi * x / (2 * L))
  set ds := (auxSinFun L f x - symmFourierPartialSum L (auxSinFun L f) (N + 1) x) *
    Real.sin (Real.pi * x / (2 * L))
  have hdiff : f x - antiperiodicPartialSum L f N x = dc + ds + antiperiodicRem L f N x := by
    dsimp only [dc, ds]; unfold antiperiodicRem
    linear_combination -(endpointMean_add_auxCosFun_add_auxSinFun L f x) +
      symmFourierPartialSum_aux_mul_add_eq hL hf N x
  have hc_le : |dc| ≤ |auxCosFun L f x - symmFourierPartialSum L (auxCosFun L f) (N + 1) x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hs_le : |ds| ≤ |auxSinFun L f x - symmFourierPartialSum L (auxSinFun L f) (N + 1) x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [hdiff]
  linarith [abs_add_le (dc + ds) (antiperiodicRem L f N x), abs_add_le dc ds,
    abs_antiperiodicRem_le L f N x]

/-- **Pointwise convergence transfer**: if the classical Fourier partial sums of `auxCosFun L f`
and `auxSinFun L f` at `x` tend to `S_c` and `S_s`, then `antiperiodicPartialSum L f N x` tends to
`γ + S_c cos(π x / (2 L)) + S_s sin(π x / (2 L))`. -/
theorem tendsto_antiperiodicPartialSum_of_aux {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-L) L) {x S_c S_s : ℝ}
    (hfc : Tendsto (fun m ↦ symmFourierPartialSum L (auxCosFun L f) m x) atTop (𝓝 S_c))
    (hfs : Tendsto (fun m ↦ symmFourierPartialSum L (auxSinFun L f) m x) atTop (𝓝 S_s)) :
    Tendsto (fun N ↦ antiperiodicPartialSum L f N x) atTop
      (𝓝 (endpointMean L f + S_c * Real.cos (Real.pi * x / (2 * L)) +
        S_s * Real.sin (Real.pi * x / (2 * L)))) := by
  have hfc' := ((tendsto_add_atTop_iff_nat 1).mpr hfc).mul_const (Real.cos (Real.pi * x / (2 * L)))
  have hfs' := ((tendsto_add_atTop_iff_nat 1).mpr hfs).mul_const (Real.sin (Real.pi * x / (2 * L)))
  have hrem : Tendsto (fun N : ℕ ↦ antiperiodicRem L f N x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by rw [Real.norm_eq_abs]; exact abs_antiperiodicRem_le L f N x)
      (tendsto_antiperiodicRemBound_atTop hL hf)
  have hlim := ((tendsto_const_nhds (x := endpointMean L f)).add (hfc'.add hfs')).sub hrem
  rw [sub_zero, ← add_assoc] at hlim
  refine hlim.congr fun N ↦ ?_; unfold antiperiodicRem
  linear_combination symmFourierPartialSum_aux_mul_add_eq hL hf N x

/-! ### 4. Exact Coefficient Integrals for the Worked Examples -/

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
  ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
    (.of_forall fun u ↦ by rw [Pi.mul_apply]; ring) |>.congr_deriv (by ring)

private lemma integral_symm_odd (L : ℝ) {g : ℝ → ℝ} (hodd : ∀ x, g (-x) = -g x) :
    ∫ x in (-L)..L, g x = 0 := by
  have h : ∫ x in (-L)..L, g (-x) = ∫ x in (-L)..L, g x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  simp_rw [hodd, intervalIntegral.integral_neg] at h; linarith

private lemma integral_quad_cos {ω L a b c : ℝ} (hω : ω ≠ 0) {g φ : ℝ → ℝ}
    (hg : ∀ x, g x = a * x ^ 2 + b * x + c) (hφ : ∀ x, φ x = ω * x) :
    ∫ x in (-L)..L, g x * Real.cos (φ x) =
      a * (2 * (L ^ 2 / ω - 2 / ω ^ 3) * Real.sin (ω * L) + 4 * L * Real.cos (ω * L) / ω ^ 2) +
        c * (2 * Real.sin (ω * L) / ω) := by
  have hodd0 : ∫ x in (-L)..L, b * x * Real.cos (ω * x) = 0 :=
    integral_symm_odd L fun x ↦ by rw [mul_neg ω x, Real.cos_neg]; ring
  have hd : ∀ x ∈ uIcc (-L) L,
      HasDerivAt (fun u : ℝ ↦ (a * (u ^ 2 / ω - 2 / ω ^ 3) + c / ω) * Real.sin (ω * u) +
          (2 * a * u / ω ^ 2) * Real.cos (ω * u)) ((a * x ^ 2 + c) * Real.cos (ω * x)) x :=
    fun x _ ↦ (((((((hasDerivAt_sq x).div_const ω).sub_const (2 / ω ^ 3)).const_mul a).add_const
        (c / ω)).mul ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω))).add
      ((((hasDerivAt_id' x).const_mul (2 * a)).div_const (ω ^ 2)).mul
        ((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω)))).congr_deriv
      (by simp only [Function.comp_apply]; field_simp [hω]; ring)
  rw [intervalIntegral.integral_congr fun x _ ↦ show g x * Real.cos (φ x) =
        (a * x ^ 2 + c) * Real.cos (ω * x) + b * x * Real.cos (ω * x) by rw [hg x, hφ x]; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hodd0, add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    neg_sq, mul_neg ω L, Real.sin_neg, Real.cos_neg]; ring

private lemma integral_quad_sin {ω L a b c : ℝ} (hω : ω ≠ 0) {g φ : ℝ → ℝ}
    (hg : ∀ x, g x = a * x ^ 2 + b * x + c) (hφ : ∀ x, φ x = ω * x) :
    ∫ x in (-L)..L, g x * Real.sin (φ x) =
      b * (2 * Real.sin (ω * L) / ω ^ 2 - 2 * L * Real.cos (ω * L) / ω) := by
  have hodd0 : ∫ x in (-L)..L, (a * x ^ 2 + c) * Real.sin (ω * x) = 0 :=
    integral_symm_odd L fun x ↦ by rw [neg_sq, mul_neg ω x, Real.sin_neg]; ring
  have hd : ∀ x ∈ uIcc (-L) L,
      HasDerivAt (fun u : ℝ ↦ b * (Real.sin (ω * u) / ω ^ 2 - u * Real.cos (ω * u) / ω))
        (b * x * Real.sin (ω * x)) x := fun x _ ↦
    (((((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω)).div_const
        (ω ^ 2)).sub (((hasDerivAt_id' x).mul
        ((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω))).div_const
        ω)).const_mul b).congr_deriv (by simp only [Function.comp_apply]; field_simp [hω]; ring)
  rw [intervalIntegral.integral_congr fun x _ ↦ show g x * Real.sin (φ x) =
        (a * x ^ 2 + c) * Real.sin (ω * x) + b * x * Real.sin (ω * x) by rw [hg x, hφ x]; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hodd0, zero_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    mul_neg ω L, Real.sin_neg, Real.cos_neg]; ring

private lemma cos_nat_mul_pi_add_pi_div_two (n : ℕ) :
    Real.cos ((n : ℝ) * Real.pi + Real.pi / 2) = 0 := by
  rw [Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private lemma sin_nat_mul_pi_add_pi_div_two (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi + Real.pi / 2) = (-1 : ℝ) ^ n := by
  rw [Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

@[simp, grind =] theorem symmFourierCosCoeff_pi_id (n : ℕ) :
    symmFourierCosCoeff Real.pi id n = 0 := by
  rw [symmFourierCosCoeff_pi, integral_symm_odd Real.pi fun x ↦ by
    dsimp; rw [mul_neg, Real.cos_neg]; ring, mul_zero]

/-- Exact classical sine Fourier coefficients of `id` on `[-π, π]` for `n ≥ 1`. -/
theorem symmFourierSinCoeff_pi_id {n : ℕ} (hn : 1 ≤ n) :
    symmFourierSinCoeff Real.pi id n = 2 * (-1 : ℝ) ^ (n + 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [symmFourierSinCoeff_pi, integral_quad_sin (a := 0) (b := 1) (c := 0) hn0
      (fun x ↦ by dsimp; ring) (fun _ ↦ rfl), Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]
  field_simp [Real.pi_ne_zero, hn0]; ring

@[simp, grind =] theorem symmFourierPartialSum_pi_id_pi (N : ℕ) :
    symmFourierPartialSum Real.pi id N Real.pi = 0 := by
  rw [symmFourierPartialSum_pi, symmFourierCosCoeff_pi_id 0, zero_div, zero_add]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [symmFourierCosCoeff_pi_id n, Real.sin_nat_mul_pi, zero_mul, mul_zero, add_zero]

@[simp, grind =] theorem symmFourierPartialSum_pi_id_neg_pi (N : ℕ) :
    symmFourierPartialSum Real.pi id N (-Real.pi) = 0 := by
  rw [symmFourierPartialSum_endpoint_eq Real.pi_ne_zero, symmFourierPartialSum_pi_id_pi]

@[simp, grind =] theorem symmFourierSeries_pi_id_pi :
    symmFourierSeries Real.pi id Real.pi = 0 := by
  rw [symmFourierSeries_pi, symmFourierCosCoeff_pi_id 0, zero_div, zero_add]
  simp_rw [symmFourierCosCoeff_pi_id, Real.sin_nat_mul_pi, zero_mul, mul_zero, add_zero, tsum_zero]

@[simp, grind =] theorem symmFourierSeries_pi_id_neg_pi :
    symmFourierSeries Real.pi id (-Real.pi) = 0 := by
  rw [symmFourierSeries_endpoint_eq Real.pi_ne_zero, symmFourierSeries_pi_id_pi]

@[simp, grind =] theorem endpointMean_id (L : ℝ) : endpointMean L id = 0 := by
  rw [endpointMean_def]; dsimp; ring

@[simp, grind =] theorem antiperiodicCosCoeff_pi_id (n : ℕ) :
    antiperiodicCosCoeff Real.pi id n = 0 := by
  rw [antiperiodicCosCoeff_pi, endpointMean_id]; simp only [id_eq, sub_zero]
  rw [integral_symm_odd Real.pi fun x ↦ by
    rw [show (n : ℝ) * (-x) + (-x) / 2 = -((n : ℝ) * x + x / 2) by ring, Real.cos_neg]; ring,
    mul_zero]

/-- Exact antiperiodic sine Fourier coefficients of `id` on `[-π, π]`. -/
@[simp, grind =] theorem antiperiodicSinCoeff_pi_id (n : ℕ) :
    antiperiodicSinCoeff Real.pi id n =
      (8 / Real.pi) * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [antiperiodicSinCoeff_pi, endpointMean_id,
    integral_quad_sin (ω := (2 * (n : ℝ) + 1) / 2) (a := 0) (b := 1) (c := 0) (by positivity)
      (fun x ↦ by dsimp; ring) (fun x ↦ by ring),
    show ((2 * (n : ℝ) + 1) / 2) * Real.pi = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
    cos_nat_mul_pi_add_pi_div_two, sin_nat_mul_pi_add_pi_div_two]
  field_simp [Real.pi_ne_zero, h2n1]; ring

/-- The worked nonperiodic quadratic polynomial `quadExample(x) = x^2 + 2 x + 1` on `[-1, 1]`. -/
def quadExample (x : ℝ) : ℝ := x ^ 2 + 2 * x + 1

lemma quadExample_def (x : ℝ) : quadExample x = x ^ 2 + 2 * x + 1 := by rfl
@[fun_prop] lemma continuous_quadExample : Continuous quadExample := by
  rw [funext quadExample_def]; fun_prop
@[simp, grind =] theorem endpointMean_one_quadExample : endpointMean 1 quadExample = 2 := by
  rw [endpointMean_def, quadExample_def, quadExample_def]; norm_num

/-- Exact antiperiodic cosine Fourier coefficients of `quadExample` on `[-1, 1]`. -/
@[simp, grind =] theorem antiperiodicCosCoeff_one_quadExample (n : ℕ) :
    antiperiodicCosCoeff 1 quadExample n =
      -(32 / Real.pi ^ 3) * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 3 := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [antiperiodicCosCoeff_def, endpointMean_one_quadExample, div_one, one_mul,
    integral_quad_cos (ω := (2 * (n : ℝ) + 1) * Real.pi / 2) (a := 1) (b := 2) (c := -1)
      (by positivity) (fun x ↦ by rw [quadExample_def]; ring) (fun x ↦ by ring),
    show ((2 * (n : ℝ) + 1) * Real.pi / 2) * 1 = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
    cos_nat_mul_pi_add_pi_div_two, sin_nat_mul_pi_add_pi_div_two]
  field_simp [Real.pi_ne_zero, h2n1]; ring

/-- Exact antiperiodic sine Fourier coefficients of `quadExample` on `[-1, 1]`. -/
@[simp, grind =] theorem antiperiodicSinCoeff_one_quadExample (n : ℕ) :
    antiperiodicSinCoeff 1 quadExample n =
      (16 / Real.pi ^ 2) * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [antiperiodicSinCoeff_def, endpointMean_one_quadExample, div_one, one_mul,
    integral_quad_sin (ω := (2 * (n : ℝ) + 1) * Real.pi / 2) (a := 1) (b := 2) (c := -1)
      (by positivity) (fun x ↦ by rw [quadExample_def]; ring) (fun x ↦ by ring),
    show ((2 * (n : ℝ) + 1) * Real.pi / 2) * 1 = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
    cos_nat_mul_pi_add_pi_div_two, sin_nat_mul_pi_add_pi_div_two]
  field_simp [Real.pi_ne_zero, h2n1]; ring

@[simp, grind =] theorem symmFourierCosCoeff_one_quadExample_zero :
    symmFourierCosCoeff 1 quadExample 0 = 8 / 3 := by
  have hcube (x : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x :=
    ((hasDerivAt_sq x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
      (.of_forall fun u ↦ by rw [Pi.mul_apply]; ring) |>.congr_deriv (by ring)
  have hd : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3 + u ^ 2 + u) (quadExample x) x := fun x _ ↦
    ((((hcube x).div_const 3).add (hasDerivAt_sq x)).add (hasDerivAt_id' x)).congr_deriv
      (by rw [quadExample_def]; ring)
  rw [symmFourierCosCoeff_zero_right, div_one, one_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_quadExample.intervalIntegrable (-1) 1)]; norm_num

/-- Constant term `a_0 / 2 = 4 / 3` in the classical Fourier series of `quadExample` on `[-1, 1]`.
-/
theorem half_symmFourierCosCoeff_one_quadExample_zero :
    symmFourierCosCoeff 1 quadExample 0 / 2 = 4 / 3 := by
  rw [symmFourierCosCoeff_one_quadExample_zero]; norm_num

/-- Exact classical cosine Fourier coefficients of `quadExample` on `[-1, 1]` for `n ≥ 1`. -/
theorem symmFourierCosCoeff_one_quadExample {n : ℕ} (hn : 1 ≤ n) :
    symmFourierCosCoeff 1 quadExample n = (4 / Real.pi ^ 2) * (-1 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [symmFourierCosCoeff_def, div_one, one_mul,
    integral_quad_cos (ω := (n : ℝ) * Real.pi) (a := 1) (b := 2) (c := 1)
      (mul_ne_zero hn0 Real.pi_ne_zero) (fun x ↦ by rw [quadExample_def]; ring) (fun x ↦ by ring),
    mul_one, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  field_simp [Real.pi_ne_zero, hn0]; ring

/-- Exact classical sine Fourier coefficients of `quadExample` on `[-1, 1]` for `n ≥ 1`. -/
theorem symmFourierSinCoeff_one_quadExample {n : ℕ} (hn : 1 ≤ n) :
    symmFourierSinCoeff 1 quadExample n = -(4 / Real.pi) * (-1 : ℝ) ^ n / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [symmFourierSinCoeff_def, div_one, one_mul,
    integral_quad_sin (ω := (n : ℝ) * Real.pi) (a := 1) (b := 2) (c := 1)
      (mul_ne_zero hn0 Real.pi_ne_zero) (fun x ↦ by rw [quadExample_def]; ring) (fun x ↦ by ring),
    mul_one, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  field_simp [Real.pi_ne_zero, hn0]; ring

/-- Normalized quadratic initial datum `parabolaInit(x) = (x / π)^2` on `[-π, π]`. -/
def parabolaInit (x : ℝ) : ℝ := (x / Real.pi) ^ 2

lemma parabolaInit_def (x : ℝ) : parabolaInit x = (x / Real.pi) ^ 2 := by rfl
@[fun_prop] lemma continuous_parabolaInit : Continuous parabolaInit := by
  rw [funext parabolaInit_def]; fun_prop
@[simp, grind =] theorem endpointMean_pi_parabolaInit : endpointMean Real.pi parabolaInit = 1 := by
  rw [endpointMean_def, parabolaInit_def, parabolaInit_def]; field_simp [Real.pi_ne_zero]; ring

/-- Exact antiperiodic cosine Fourier coefficients of `parabolaInit` on `[-π, π]`. -/
@[simp, grind =] theorem antiperiodicCosCoeff_pi_parabolaInit (n : ℕ) :
    antiperiodicCosCoeff Real.pi parabolaInit n =
      -(32 / Real.pi ^ 3) * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 3 := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [antiperiodicCosCoeff_pi, endpointMean_pi_parabolaInit,
    integral_quad_cos (ω := (2 * (n : ℝ) + 1) / 2) (a := 1 / Real.pi ^ 2) (b := 0) (c := -1)
      (by positivity) (fun x ↦ by rw [parabolaInit_def]; ring) (fun x ↦ by ring),
    show ((2 * (n : ℝ) + 1) / 2) * Real.pi = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
    cos_nat_mul_pi_add_pi_div_two, sin_nat_mul_pi_add_pi_div_two]
  field_simp [Real.pi_ne_zero, h2n1]; ring

@[simp, grind =] theorem antiperiodicSinCoeff_pi_parabolaInit (n : ℕ) :
    antiperiodicSinCoeff Real.pi parabolaInit n = 0 := by
  rw [antiperiodicSinCoeff_pi, endpointMean_pi_parabolaInit,
    integral_symm_odd Real.pi fun x ↦ by
      rw [parabolaInit_def, parabolaInit_def, neg_div, neg_sq,
        show (n : ℝ) * (-x) + (-x) / 2 = -((n : ℝ) * x + x / 2) by ring, Real.sin_neg]; ring,
    mul_zero]

end Papers.arxiv_2307_12611.FourierSeries

end
end
