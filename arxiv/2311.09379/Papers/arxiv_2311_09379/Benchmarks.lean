module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
   Jean-Christophe Nave, Kai Schneider, "A Characteristic Mapping Method for Vlasov-Poisson with
   Extreme Resolution Properties", arXiv:2311.09379, https://arxiv.org/abs/2311.09379v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, "A Characteristic Mapping Method for Vlasov--Poisson
with Extreme Resolution Properties", arXiv:2311.09379 (v2), https://arxiv.org/abs/2311.09379v2
(Commun. Comput. Phys., 35 (2024), pp. 905-937, DOI: 10.4208/cicp.OA-2024-0012).
Original paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09379/README.md.
-/

public import Papers.arxiv_2311_09379.VlasovPoisson

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Numerical Benchmarks, Recurrence Time, and Convergence Order (`arXiv:2311.09379v2`)

Formalization of Section 5 of Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, *A Characteristic Mapping Method for Vlasov–Poisson
with Extreme Resolution Properties*, `arXiv:2311.09379v2`.

## Main declarations

- **Experimental order of convergence**: `paperEOC`,
  `paperEOC_algebraic_eq_neg`, `paperEOC_cubic_eq_neg_three`,
  `paperEOC_cubic_lt_zero`, `paperEOC_lt_zero_of_lt`,
  `experimentalOrderOfConvergence`,
  `experimentalOrderOfConvergence_eq_neg_paperEOC`,
  `experimentalOrderOfConvergence_algebraic`,
  `experimentalOrderOfConvergence_cubic`, and
  `experimentalOrderOfConvergence_pos_of_lt`.
- **Landau damping initial condition, exact moments, and initial Poisson potential**:
  `landauDampingInit`, `linearLandauInit`,
  `nonlinearLandauInit`, `landauDampingInit_pos`,
  `linearLandauInit_pos`, `nonlinearLandauInit_pos`,
  `landauDampingInit_periodic`, `chargeDensityReal_landauDampingInit`,
  `fluxDensityReal_landauDampingInit`,
  `totalMassReal_landauDampingInit`,
  `totalMomentumReal_landauDampingInit`,
  `kineticEnergyReal_landauDampingInit`, `landauInitPotential`,
  `landauInitPotential_integral_eq_zero`,
  `electricField_landauInitPotential`,
  `landauInitPotential_poisson_eq`,
  `potentialEnergy_landauInitPotential`, and
  `half_integral_chargeDensityReal_mul_landauInitPotential`.
- **Velocity-space filamentation, recurrence time, and quadrature aliasing**:
  `recurrenceTime`, `recurrenceTime_grid`,
  `recurrenceTime_grid_strictMonoOn`, `recurrenceTime_grid_strictMono`,
  `freeStreamDist`, `chargeDensityReal_freeStream_landau`,
  `tendsto_chargeDensityReal_freeStream_landau`,
  `cos_freeStream_mul_recurrenceTime`,
  `cos_freeStream_recurrenceTime`,
  `freeStreamDist_landau_zero_origin_recurrenceTime`,
  `freeStreamDist_landau_symm_grid_recurrenceTime`,
  `quadrature_freeStream_landau_zero_origin_recurrenceTime`, and
  `quadrature_freeStream_landau_symm_grid_recurrenceTime`.
- **Two-stream instability initial condition and exact moments**:
  `twoStreamInit`, `twoStreamTableInit`,
  `twoStreamInit_pos`, `twoStreamTableInit_pos`,
  `twoStreamInit_periodic`, `chargeDensityReal_twoStreamInit`,
  `fluxDensityReal_twoStreamInit`, `totalMassReal_twoStreamInit`,
  `totalMomentumReal_twoStreamInit`, and
  `kineticEnergyReal_twoStreamInit`.

## Source correspondence

- `\label{eq-def:EOC}` (eq. (35), lines 487–492) and Tables 4, 5, 7, 8:
  `paperEOC`, `experimentalOrderOfConvergence`, `paperEOC_algebraic_eq_neg`,
  `experimentalOrderOfConvergence_algebraic`.
- `\label{eq:landau_damping_inicond}` (eq. (36), lines 496–524) and `\label{tabl:landaudamping}`:
  `landauDampingInit`, `linearLandauInit`, `nonlinearLandauInit`,
  `chargeDensityReal_landauDampingInit`, `totalMassReal_landauDampingInit`,
  `kineticEnergyReal_landauDampingInit`, `landauInitPotential`,
  `potentialEnergy_landauInitPotential`.
- Section 5.1.1 (`\label{subsec:linear_landau_damping}`, lines 644–656):
  `recurrenceTime`, `recurrenceTime_grid`, `recurrenceTime_grid_strictMono`,
  `freeStreamDist`, `chargeDensityReal_freeStream_landau`,
  `tendsto_chargeDensityReal_freeStream_landau`,
  `cos_freeStream_recurrenceTime`, `freeStreamDist_landau_symm_grid_recurrenceTime`,
  `quadrature_freeStream_landau_symm_grid_recurrenceTime`.
- Section 5.2 (eq. (37), lines 825–853) and `\label{tabl:2stream}`:
  `twoStreamInit`, `twoStreamTableInit`, `chargeDensityReal_twoStreamInit`,
  `totalMassReal_twoStreamInit`, `totalMomentumReal_twoStreamInit`,
  `kineticEnergyReal_twoStreamInit`.

## Formalization Notes

- **Experimental order of convergence formula (Section 5, eq. (35), lines
  487–492 of `arXiv:2311.09379v2`)**: Line 489 defines
  $\mathrm{EOC}(N) = \log(\|f - f_{2N}\| / \|f - f_N\|) / \log 2$, which inverts the numerator and
  denominator relative to the positive-order convention
  $\log(\|f - f_N\| / \|f - f_{2N}\|) / \log 2$. For any algebraically decaying error sequence
  $\mathrm{err}(N) = C N^{-p}$ with $C > 0$ and $N > 0$, the literal formula evaluates to $-p$
  (for instance, $-3 < 0$ at $p = 3$ and $N = 32$; `paperEOC_algebraic_eq_neg`,
  `paperEOC_cubic_eq_neg_three`), whereas Tables 4, 5, 7, and 8 report positive orders
  $\approx 3$ matching the repaired formula `experimentalOrderOfConvergence`
  (`experimentalOrderOfConvergence_algebraic`).
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2311_09379

/-! ### Section 1: Experimental Order of Convergence (EOC) and Discrepancy Repair -/

/-- Literal experimental order of convergence formula from the source paper:
$\mathrm{EOC}(N) = \log(\mathrm{err}(2N) / \mathrm{err}(N)) / \log 2$. -/
noncomputable def paperEOC (err : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log (err (2 * N) / err N) / Real.log 2

lemma paperEOC_def (err : ℕ → ℝ) :
    paperEOC err = fun N ↦ Real.log (err (2 * N) / err N) / Real.log 2 := by rfl

@[simp, grind =] lemma paperEOC_apply (err : ℕ → ℝ) (N : ℕ) :
    paperEOC err N = Real.log (err (2 * N) / err N) / Real.log 2 := by rfl

/-- Repaired experimental order of convergence following the standard positive-order convention:
$\mathrm{EOC}(N) = \log(\mathrm{err}(N) / \mathrm{err}(2N)) / \log 2$. -/
noncomputable def experimentalOrderOfConvergence (err : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log (err N / err (2 * N)) / Real.log 2

lemma experimentalOrderOfConvergence_def (err : ℕ → ℝ) :
    experimentalOrderOfConvergence err =
      fun N ↦ Real.log (err N / err (2 * N)) / Real.log 2 := by rfl

@[simp, grind =] lemma experimentalOrderOfConvergence_apply (err : ℕ → ℝ) (N : ℕ) :
    experimentalOrderOfConvergence err N = Real.log (err N / err (2 * N)) / Real.log 2 := by rfl

private lemma rpow_two_mul_nat_div {C p : ℝ} {N : ℕ} (hC : 0 < C) (hN : 0 < N) :
    (C * ((2 * N : ℕ) : ℝ) ^ (-p)) / (C * (N : ℝ) ^ (-p)) = (2 : ℝ) ^ (-p) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) hNpos.le]
  have hNrpow : (N : ℝ) ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hNpos (-p)).ne'
  field_simp [hC.ne', hNrpow]

/-- Counterexample showing that for an algebraically decaying error sequence
$\mathrm{err}(N) = C N^{-p}$ with $C > 0$ and $N > 0$, the literal source formula `paperEOC`
evaluates to $-p$ rather than $p$. -/
theorem paperEOC_algebraic_eq_neg {C p : ℝ} {N : ℕ} (hC : 0 < C) (hN : 0 < N) :
    paperEOC (fun n ↦ C * (n : ℝ) ^ (-p)) N = -p := by
  rw [paperEOC_apply, rpow_two_mul_nat_div hC hN, Real.log_rpow zero_lt_two (-p)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Concrete third-order counterexample ($p = 3$, $C = 1$, $N = 32$): `paperEOC` yields `-3`. -/
theorem paperEOC_cubic_eq_neg_three :
    paperEOC (fun N ↦ (N : ℝ) ^ (-3 : ℝ)) 32 = -3 := by
  simpa using paperEOC_algebraic_eq_neg (C := 1) (p := 3) (N := 32) one_pos (by norm_num)

/-- Concrete third-order sign discrepancy ($p = 3$, $C = 1$, $N = 32$): `paperEOC` is strictly
negative. -/
theorem paperEOC_cubic_lt_zero :
    paperEOC (fun N ↦ (N : ℝ) ^ (-3 : ℝ)) 32 < 0 := by
  rw [paperEOC_cubic_eq_neg_three]
  norm_num

/-- Whenever the error strictly decreases while remaining positive (`0 < err (2 * N) < err N`),
the literal formula `paperEOC` is strictly negative. -/
theorem paperEOC_lt_zero_of_lt {err : ℕ → ℝ} {N : ℕ}
    (h2N : 0 < err (2 * N)) (hlt : err (2 * N) < err N) :
    paperEOC err N < 0 := by
  rw [paperEOC_apply]
  have hdiv_pos : 0 < err (2 * N) / err N := div_pos h2N (h2N.trans hlt)
  have hdiv_lt : err (2 * N) / err N < 1 := (div_lt_one (h2N.trans hlt)).mpr hlt
  have hnum : Real.log (err (2 * N) / err N) < 0 := Real.log_neg hdiv_pos hdiv_lt
  have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_neg_of_neg_of_pos hnum hden

/-- For positive errors, the repaired order `experimentalOrderOfConvergence` is the exact negation
of `paperEOC`. -/
theorem experimentalOrderOfConvergence_eq_neg_paperEOC {err : ℕ → ℝ} {N : ℕ}
    (hN : 0 < err N) (h2N : 0 < err (2 * N)) :
    experimentalOrderOfConvergence err N = -paperEOC err N := by
  rw [experimentalOrderOfConvergence_apply, paperEOC_apply,
    Real.log_div hN.ne' h2N.ne', Real.log_div h2N.ne' hN.ne']
  ring

/-- For an algebraically decaying error sequence $\mathrm{err}(N) = C N^{-p}$ with $C > 0$ and
$N > 0$, `experimentalOrderOfConvergence` recovers the exact convergence order $p$. -/
theorem experimentalOrderOfConvergence_algebraic {C p : ℝ} {N : ℕ} (hC : 0 < C) (hN : 0 < N) :
    experimentalOrderOfConvergence (fun n ↦ C * (n : ℝ) ^ (-p)) N = p := by
  have h1 : 0 < C * (N : ℝ) ^ (-p) := mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have h2 : 0 < C * ((2 * N : ℕ) : ℝ) ^ (-p) :=
    mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) hN)) _)
  rw [experimentalOrderOfConvergence_eq_neg_paperEOC h1 h2,
    paperEOC_algebraic_eq_neg hC hN, neg_neg]

/-- Concrete third-order recovery ($p = 3$, $C = 1$, $N = 32$): `experimentalOrderOfConvergence`
evaluates to `3`. -/
theorem experimentalOrderOfConvergence_cubic :
    experimentalOrderOfConvergence (fun N ↦ (N : ℝ) ^ (-3 : ℝ)) 32 = 3 := by
  simpa using experimentalOrderOfConvergence_algebraic
    (C := 1) (p := 3) (N := 32) one_pos (by norm_num)

/-- Whenever the error strictly decreases while remaining positive (`0 < err (2 * N) < err N`),
`experimentalOrderOfConvergence` is strictly positive. -/
theorem experimentalOrderOfConvergence_pos_of_lt {err : ℕ → ℝ} {N : ℕ}
    (h2N : 0 < err (2 * N)) (hlt : err (2 * N) < err N) :
    0 < experimentalOrderOfConvergence err N := by
  rw [experimentalOrderOfConvergence_eq_neg_paperEOC (h2N.trans hlt) h2N]
  exact neg_pos.mpr (paperEOC_lt_zero_of_lt h2N hlt)

/-! ### Private Trigonometric and Gaussian Integral Helpers -/

private lemma hasDerivAt_const_mul_id (k x : ℝ) : HasDerivAt (fun y ↦ k * y) k x := by
  convert (hasDerivAt_id' x).const_mul k using 1
  ring

private lemma integral_cos_mul_two_pi_div {k : ℝ} (hk : k ≠ 0) :
    ∫ x in 0..(2 * Real.pi / k), Real.cos (k * x) = 0 := by
  let A : ℝ → ℝ := fun x ↦ Real.sin (k * x) / k
  have hA : ∀ x ∈ Set.uIcc 0 (2 * Real.pi / k), HasDerivAt A (Real.cos (k * x)) x :=
    fun x _ ↦ by
      have hs : HasDerivAt (fun y ↦ Real.sin (k * y) / k) ((Real.cos (k * x) * k) / k) x :=
        ((Real.hasDerivAt_sin (k * x)).comp x (hasDerivAt_const_mul_id k x)).div_const k
      convert hs using 1
      field_simp [hk]
  have hc : Continuous (fun x ↦ Real.cos (k * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA (hc.intervalIntegrable 0 _)]
  simp [A, mul_div_cancel₀ _ hk]

private lemma integral_sin_mul_sq_two_pi_div {k : ℝ} (hk : k ≠ 0) :
    ∫ x in 0..(2 * Real.pi / k), Real.sin (k * x) ^ 2 = Real.pi / k := by
  let A : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (k * x) * Real.cos (k * x) / (2 * k)
  have hA : ∀ x ∈ Set.uIcc 0 (2 * Real.pi / k), HasDerivAt A (Real.sin (k * x) ^ 2) x :=
    fun x _ ↦ by
      have hs : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
        (Real.hasDerivAt_sin (k * x)).comp x (hasDerivAt_const_mul_id k x)
      have hcos : HasDerivAt (fun y ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
        (Real.hasDerivAt_cos (k * x)).comp x (hasDerivAt_const_mul_id k x)
      have hd : HasDerivAt A
          (1 / 2 - (Real.cos (k * x) * k * Real.cos (k * x) +
            Real.sin (k * x) * (-Real.sin (k * x) * k)) / (2 * k)) x :=
        ((hasDerivAt_id x).div_const 2).sub ((hs.mul hcos).div_const (2 * k))
      convert hd using 1
      field_simp [hk]
      nlinarith [Real.sin_sq_add_cos_sq (k * x)]
  have hc : Continuous (fun x ↦ Real.sin (k * x) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA (hc.intervalIntegrable 0 _)]
  dsimp only [A]
  rw [mul_div_cancel₀ _ hk, mul_zero, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma integral_cos_mul_sq_two_pi_div {k : ℝ} (hk : k ≠ 0) :
    ∫ x in 0..(2 * Real.pi / k), Real.cos (k * x) ^ 2 = Real.pi / k := by
  let B : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (k * x) * Real.cos (k * x) / (2 * k)
  have hB : ∀ x ∈ Set.uIcc 0 (2 * Real.pi / k), HasDerivAt B (Real.cos (k * x) ^ 2) x :=
    fun x _ ↦ by
      have hs : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
        (Real.hasDerivAt_sin (k * x)).comp x (hasDerivAt_const_mul_id k x)
      have hcos : HasDerivAt (fun y ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
        (Real.hasDerivAt_cos (k * x)).comp x (hasDerivAt_const_mul_id k x)
      have hd : HasDerivAt B
          (1 / 2 + (Real.cos (k * x) * k * Real.cos (k * x) +
            Real.sin (k * x) * (-Real.sin (k * x) * k)) / (2 * k)) x :=
        ((hasDerivAt_id x).div_const 2).add ((hs.mul hcos).div_const (2 * k))
      convert hd using 1
      field_simp [hk]
      nlinarith [Real.sin_sq_add_cos_sq (k * x)]
  have hc : Continuous (fun x ↦ Real.cos (k * x) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB (hc.intervalIntegrable 0 _)]
  dsimp only [B]
  rw [mul_div_cancel₀ _ hk, mul_zero, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma integral_one_add_mul_cos_two_pi_div (ε : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∫ x in 0..(2 * Real.pi / k), (1 + ε * Real.cos (k * x)) = 2 * Real.pi / k := by
  have hc : Continuous (fun x ↦ ε * Real.cos (k * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 _)
      (hc.intervalIntegrable 0 _),
    intervalIntegral.integral_const_mul, integral_cos_mul_two_pi_div hk, mul_zero, add_zero]
  simp

private lemma integrable_exp_neg_half_sq : Integrable fun v : ℝ ↦ Real.exp (-v ^ 2 / 2) := by
  have heq : (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) = fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
    funext fun v ↦ by ring_nf
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_exp_neg_half_sq :
    ∫ v : ℝ, Real.exp (-v ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have heq : (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) = fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
    funext fun v ↦ by ring_nf
  rw [heq, integral_gaussian (1 / 2)]
  congr 1
  ring

private lemma integrable_mul_exp_neg_half_sq :
    Integrable fun v : ℝ ↦ v * Real.exp (-v ^ 2 / 2) := by
  have heq : (fun v : ℝ ↦ v * Real.exp (-v ^ 2 / 2)) =
      fun v : ℝ ↦ v * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := funext fun v ↦ by ring_nf
  rw [heq]
  exact integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integrable_sq_mul_exp_neg_half_sq :
    Integrable fun v : ℝ ↦ v ^ 2 * Real.exp (-v ^ 2 / 2) := by
  have hdom : Integrable (fun v : ℝ ↦ 4 * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
  have hexp_le : v ^ 2 / 4 ≤ Real.exp (v ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (v ^ 2 / 4)]
  have hv2_le : v ^ 2 ≤ 4 * Real.exp (v ^ 2 / 4) := by linarith
  have hexp_split : Real.exp (-v ^ 2 / 2) =
      Real.exp (-v ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) (Real.exp_pos _).le), hexp_split]
  calc
    v ^ 2 * (Real.exp (-v ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * v ^ 2))
        ≤ (4 * Real.exp (v ^ 2 / 4)) *
            (Real.exp (-v ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) := by
          gcongr
    _ = 4 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          have h1 : Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) = 1 := by
            rw [← Real.exp_add, show v ^ 2 / 4 + -v ^ 2 / 4 = 0 from by ring, Real.exp_zero]
          calc
            (4 * Real.exp (v ^ 2 / 4)) *
                (Real.exp (-v ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) =
              4 * (Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2 / 4)) *
                Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by ring
            _ = 4 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by rw [h1, mul_one]

private lemma integral_odd_eq_zero {g : ℝ → ℝ} (hodd : ∀ v, g (-v) = -g v) :
    ∫ v : ℝ, g v = 0 := by
  have hneg : ∫ v : ℝ, g (-v) = ∫ v : ℝ, g v := integral_neg_eq_self g volume
  simp_rw [hodd, integral_neg] at hneg
  linarith

private lemma integral_sq_mul_exp_neg_half_sq :
    ∫ v : ℝ, v ^ 2 * Real.exp (-v ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 * Real.exp (-v ^ 2 / 2) - Real.exp (-v ^ 2 / 2)
  let G : ℝ → ℝ := fun v ↦ -v * Real.exp (-v ^ 2 / 2)
  have hG : ∀ v : ℝ, HasDerivAt G (f v) v := fun v ↦ by
    have hpow : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / 2) (-v) v := by
      convert (((hasDerivAt_pow 2 v).neg).div_const 2) using 1
      ring
    have hexp :
        HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2 / 2)) (-v * Real.exp (-v ^ 2 / 2)) v := by
      convert hpow.exp using 1
      ring
    have hneg : HasDerivAt (fun w : ℝ ↦ -w) (-1) v := (hasDerivAt_id v).neg
    convert hneg.mul hexp using 1
    simp only [f]
    ring
  have hf_int : Integrable f := integrable_sq_mul_exp_neg_half_sq.sub integrable_exp_neg_half_sq
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, f v) atTop (𝓝 (∫ v : ℝ, f v)) :=
    intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
  have hI_eq : ∀ R : ℝ, ∫ v in (-R)..R, f v = -2 * R * Real.exp (-R ^ 2 / 2) := fun R ↦ by
    have hcont : Continuous f :=
      ((continuous_id.pow 2).mul (Real.continuous_exp.comp (by fun_prop))).sub
        (Real.continuous_exp.comp (by fun_prop))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hG v)
      (hcont.intervalIntegrable _ _)]
    simp only [G, neg_sq, neg_neg]
    ring
  have htend_zero : Tendsto (fun R : ℝ ↦ -2 * R * Real.exp (-R ^ 2 / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_id)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 : R ^ 2 / 2 ≤ Real.exp (R ^ 2 / 2) := by linarith [Real.add_one_le_exp (R ^ 2 / 2)]
    have hR2 : 0 < R ^ 2 / 2 := by positivity
    have hexp_inv : Real.exp (-R ^ 2 / 2) ≤ 2 / R ^ 2 := by
      rw [show -R ^ 2 / 2 = -(R ^ 2 / 2) from by ring, Real.exp_neg]
      have hle := inv_anti₀ hR2 h1
      rwa [inv_div] at hle
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hR,
      abs_of_pos (Real.exp_pos _)]
    calc
      2 * R * Real.exp (-R ^ 2 / 2) ≤ 2 * R * (2 / R ^ 2) := by gcongr
      _ = 4 / R := by field_simp [hR.ne']; norm_num
  have hf_zero : ∫ v : ℝ, f v = 0 :=
    tendsto_nhds_unique htend_int (by simpa only [← hI_eq] using htend_zero)
  have hsub : ∫ v : ℝ, f v =
      (∫ v : ℝ, v ^ 2 * Real.exp (-v ^ 2 / 2)) - ∫ v : ℝ, Real.exp (-v ^ 2 / 2) :=
    integral_sub integrable_sq_mul_exp_neg_half_sq integrable_exp_neg_half_sq
  linarith [hf_zero, hsub, integral_exp_neg_half_sq]

private lemma integrable_cos_mul_exp_neg_half_sq (a : ℝ) :
    Integrable fun v : ℝ ↦ Real.cos (a * v) * Real.exp (-v ^ 2 / 2) := by
  refine integrable_exp_neg_half_sq.mono' (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |Real.cos (a * v)| * Real.exp (-v ^ 2 / 2) ≤ 1 * Real.exp (-v ^ 2 / 2) := by
      gcongr; exact Real.abs_cos_le_one _
    _ = Real.exp (-v ^ 2 / 2) := one_mul _

private lemma integrable_sin_mul_exp_neg_half_sq (a : ℝ) :
    Integrable fun v : ℝ ↦ Real.sin (a * v) * Real.exp (-v ^ 2 / 2) := by
  refine integrable_exp_neg_half_sq.mono' (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |Real.sin (a * v)| * Real.exp (-v ^ 2 / 2) ≤ 1 * Real.exp (-v ^ 2 / 2) := by
      gcongr; exact Real.abs_sin_le_one _
    _ = Real.exp (-v ^ 2 / 2) := one_mul _

private lemma integral_cos_mul_exp_neg_half_sq (a : ℝ) :
    ∫ v : ℝ, Real.cos (a * v) * Real.exp (-v ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * Real.exp (-a ^ 2 / 2) := by
  have hf := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (a : ℂ)
  have hint_c : Integrable (fun v : ℝ ↦
      Complex.exp (Complex.I * (a : ℂ) * (v : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2)) := by
    have heq : (fun v : ℝ ↦
        Complex.exp (Complex.I * (a : ℂ) * (v : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2)) =
        fun v : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2 + (Complex.I * (a : ℂ)) * v + 0) :=
      funext fun v ↦ by rw [← Complex.exp_add]; congr 1; ring
    rw [heq]
    exact integrable_cexp_quadratic (b := (1 / 2 : ℂ)) (by norm_num) (Complex.I * (a : ℂ)) 0
  have hre := congr_arg RCLike.re hf
  rw [← integral_re hint_c] at hre
  simp only [RCLike.re_to_complex] at hre
  have hlhs : (fun v : ℝ ↦
      (Complex.exp (Complex.I * (a : ℂ) * (v : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2)).re) =
      fun v : ℝ ↦ Real.cos (a * v) * Real.exp (-v ^ 2 / 2) := funext fun v ↦ by
    have hmul : Complex.I * (a : ℂ) * (v : ℂ) = ((a * v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp2 : Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2) = ((Real.exp (-v ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hmul, Complex.exp_mul_I, hexp2]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring
  have hrhs : (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(a : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)))).re =
      Real.sqrt (2 * Real.pi) * Real.exp (-a ^ 2 / 2) := by
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, hhalf, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    have h2 : Complex.exp (-(a : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) =
        ((Real.exp (-a ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [hlhs, hrhs] at hre

private lemma integral_sq_mul_exp_neg_half_sq_shift (v₀ : ℝ) :
    ∫ v : ℝ, v ^ 2 * Real.exp (-(v - v₀) ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * (1 + v₀ ^ 2) := by
  have hshift : ∫ v : ℝ, v ^ 2 * Real.exp (-(v - v₀) ^ 2 / 2) =
      ∫ u : ℝ, (u + v₀) ^ 2 * Real.exp (-u ^ 2 / 2) := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun u : ℝ ↦ u ^ 2 * Real.exp (-(u - v₀) ^ 2 / 2)) v₀).symm
  let g₁ : ℝ → ℝ := fun u ↦ u ^ 2 * Real.exp (-u ^ 2 / 2)
  let g₂ : ℝ → ℝ := fun u ↦ (2 * v₀) * (u * Real.exp (-u ^ 2 / 2))
  let g₃ : ℝ → ℝ := fun u ↦ v₀ ^ 2 * Real.exp (-u ^ 2 / 2)
  have hexpand : (fun u : ℝ ↦ (u + v₀) ^ 2 * Real.exp (-u ^ 2 / 2)) =
      fun u ↦ (g₁ u + g₂ u) + g₃ u :=
    funext fun u ↦ by simp only [g₁, g₂, g₃]; ring
  have h1 : Integrable g₁ := integrable_sq_mul_exp_neg_half_sq
  have h2 : Integrable g₂ := integrable_mul_exp_neg_half_sq.const_mul (2 * v₀)
  have h12 : Integrable (fun u ↦ g₁ u + g₂ u) := h1.add h2
  have h3 : Integrable g₃ := integrable_exp_neg_half_sq.const_mul (v₀ ^ 2)
  have hodd : ∫ u : ℝ, u * Real.exp (-u ^ 2 / 2) = 0 :=
    integral_odd_eq_zero fun u ↦ by simp only [neg_sq]; ring
  rw [hshift, hexpand, integral_add h12 h3, integral_add h1 h2]
  simp only [g₁, g₂, g₃, integral_const_mul, integral_sq_mul_exp_neg_half_sq,
    hodd, integral_exp_neg_half_sq]
  ring

/-! ### Section 2: Landau Damping Initial Condition, Moments, and Potential Energy -/

/-- Perturbed Maxwellian initial distribution for Landau damping:
$f_0(x, v) = (1 + \varepsilon \cos(k x)) \frac{1}{\sqrt{2\pi}} e^{-v^2 / 2}$. -/
noncomputable def landauDampingInit (ε k x v : ℝ) : ℝ :=
  (1 + ε * Real.cos (k * x)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-v ^ 2 / 2)

lemma landauDampingInit_def (ε k : ℝ) :
    landauDampingInit ε k = fun x v ↦
      (1 + ε * Real.cos (k * x)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by
  rfl

@[simp, grind =] lemma landauDampingInit_apply (ε k x v : ℝ) :
    landauDampingInit ε k x v =
      (1 + ε * Real.cos (k * x)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by
  rfl

/-- Linear Landau damping initial distribution ($\varepsilon = 0.05$, $k = 0.5$). -/
noncomputable def linearLandauInit (x v : ℝ) : ℝ := landauDampingInit 0.05 0.5 x v

lemma linearLandauInit_def :
    linearLandauInit = fun x v ↦ landauDampingInit 0.05 0.5 x v := by rfl

@[simp, grind =] lemma linearLandauInit_apply (x v : ℝ) :
    linearLandauInit x v = landauDampingInit 0.05 0.5 x v := by rfl

/-- Nonlinear Landau damping initial distribution ($\varepsilon = 0.5$, $k = 0.5$). -/
noncomputable def nonlinearLandauInit (x v : ℝ) : ℝ := landauDampingInit 0.5 0.5 x v

lemma nonlinearLandauInit_def :
    nonlinearLandauInit = fun x v ↦ landauDampingInit 0.5 0.5 x v := by rfl

@[simp, grind =] lemma nonlinearLandauInit_apply (x v : ℝ) :
    nonlinearLandauInit x v = landauDampingInit 0.5 0.5 x v := by rfl

private lemma one_add_mul_cos_pos {ε : ℝ} (hε : |ε| < 1) (θ : ℝ) :
    0 < 1 + ε * Real.cos θ := by
  have hbd : |ε * Real.cos θ| < 1 := by
    rw [abs_mul]
    calc
      |ε| * |Real.cos θ| ≤ |ε| * 1 := by gcongr; exact Real.abs_cos_le_one θ
      _ < 1 := by linarith
  linarith [(abs_lt.mp hbd).1]

/-- Strict positivity of `landauDampingInit` everywhere on phase space when $|\varepsilon| < 1$. -/
theorem landauDampingInit_pos {ε k : ℝ} (hε : |ε| < 1) (x v : ℝ) :
    0 < landauDampingInit ε k x v := by
  rw [landauDampingInit_apply]
  have h1 : 0 < 1 + ε * Real.cos (k * x) := one_add_mul_cos_pos hε (k * x)
  have h2 : 0 < 1 / Real.sqrt (2 * Real.pi) :=
    div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  have h3 : 0 < Real.exp (-v ^ 2 / 2) := Real.exp_pos _
  exact mul_pos (mul_pos h1 h2) h3

/-- Strict positivity of `linearLandauInit` everywhere on phase space. -/
theorem linearLandauInit_pos (x v : ℝ) : 0 < linearLandauInit x v := by
  rw [linearLandauInit_apply]
  exact landauDampingInit_pos (by norm_num) x v

/-- Strict positivity of `nonlinearLandauInit` everywhere on phase space. -/
theorem nonlinearLandauInit_pos (x v : ℝ) : 0 < nonlinearLandauInit x v := by
  rw [nonlinearLandauInit_apply]
  exact landauDampingInit_pos (by norm_num) x v

/-- Spatial $(2\pi / k)$-periodicity of `landauDampingInit` for $k \ne 0$. -/
theorem landauDampingInit_periodic {ε k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    Function.Periodic (fun x ↦ landauDampingInit ε k x v) (2 * Real.pi / k) := fun x ↦ by
  simp only [landauDampingInit_apply]
  rw [mul_add, mul_div_cancel₀ _ hk, Real.cos_add_two_pi]

/-- Spatial evenness of `landauDampingInit` in $x$. -/
theorem landauDampingInit_neg_x (ε k x v : ℝ) :
    landauDampingInit ε k (-x) v = landauDampingInit ε k x v := by
  simp only [landauDampingInit_apply, mul_neg, Real.cos_neg]

/-- Velocity evenness of `landauDampingInit` in $v$. -/
theorem landauDampingInit_neg_v (ε k x v : ℝ) :
    landauDampingInit ε k x (-v) = landauDampingInit ε k x v := by
  simp only [landauDampingInit_apply, neg_sq]

/-- Exact initial electron charge density $\rho_{\mathbb{R}}(x, 0) = 1 + \varepsilon \cos(k x)$
for `landauDampingInit`. -/
theorem chargeDensityReal_landauDampingInit (ε k x : ℝ) :
    chargeDensityReal (fun x v _ ↦ landauDampingInit ε k x v) x 0 = 1 + ε * Real.cos (k * x) := by
  rw [chargeDensityReal_apply]
  simp only [landauDampingInit_apply, mul_assoc]
  rw [integral_const_mul, integral_const_mul, integral_exp_neg_half_sq]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]

/-- Exact initial momentum flux density $j_{\mathbb{R}}(x, 0) = 0$ for `landauDampingInit`. -/
theorem fluxDensityReal_landauDampingInit (ε k x : ℝ) :
    fluxDensityReal (fun x v _ ↦ landauDampingInit ε k x v) x 0 = 0 := by
  rw [fluxDensityReal_apply]
  exact integral_odd_eq_zero fun v ↦ by simp only [landauDampingInit_neg_v]; ring

/-- Exact initial total mass $\mathcal{M}_{\mathbb{R}}(0) = 2\pi / k$ for `landauDampingInit`
($k > 0$). -/
theorem totalMassReal_landauDampingInit {ε k : ℝ} (hk : 0 < k) :
    totalMassReal (2 * Real.pi / k) (fun x v _ ↦ landauDampingInit ε k x v) 0 =
      2 * Real.pi / k := by
  rw [totalMassReal_apply]
  simp_rw [chargeDensityReal_landauDampingInit]
  exact integral_one_add_mul_cos_two_pi_div ε hk.ne'

/-- Exact initial total momentum $\mathcal{P}_{\mathbb{R}}(0) = 0$ for `landauDampingInit`
on any spatial interval $[0, L_x]$ (and in particular $L_x = 2\pi / k$). -/
theorem totalMomentumReal_landauDampingInit (ε k Lx : ℝ) :
    totalMomentumReal Lx (fun x v _ ↦ landauDampingInit ε k x v) 0 = 0 := by
  rw [totalMomentumReal_apply]
  simp_rw [fluxDensityReal_landauDampingInit]
  simp

/-- Exact initial kinetic energy $\mathcal{E}_{\mathrm{kin}, \mathbb{R}}(0) = \pi / k$ for
`landauDampingInit` ($k > 0$). -/
theorem kineticEnergyReal_landauDampingInit {ε k : ℝ} (hk : 0 < k) :
    kineticEnergyReal (2 * Real.pi / k) (fun x v _ ↦ landauDampingInit ε k x v) 0 =
      Real.pi / k := by
  rw [kineticEnergyReal_apply]
  have hinner : ∀ v : ℝ,
      (∫ x in 0..(2 * Real.pi / k), landauDampingInit ε k x v * |v| ^ 2) =
        (2 * Real.pi / k) * (1 / Real.sqrt (2 * Real.pi)) * (v ^ 2 * Real.exp (-v ^ 2 / 2)) :=
    fun v ↦ by
      have heq : (fun x ↦ landauDampingInit ε k x v * |v| ^ 2) =
          fun x ↦ (1 + ε * Real.cos (k * x)) *
            ((1 / Real.sqrt (2 * Real.pi)) * (v ^ 2 * Real.exp (-v ^ 2 / 2))) :=
        funext fun x ↦ by simp only [landauDampingInit_apply, sq_abs]; ring
      rw [heq, intervalIntegral.integral_mul_const,
        integral_one_add_mul_cos_two_pi_div ε hk.ne']
      ring
  simp_rw [hinner, integral_const_mul, integral_sq_mul_exp_neg_half_sq]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq, hk.ne']

/-- Exact initial Poisson potential $\phi_0(x) = -(\varepsilon / k^2) \cos(k x)$ solving the
1D periodic Poisson equation for `landauDampingInit`. -/
noncomputable def landauInitPotential (ε k x : ℝ) : ℝ := -(ε / k ^ 2) * Real.cos (k * x)

lemma landauInitPotential_def (ε k : ℝ) :
    landauInitPotential ε k = fun x ↦ -(ε / k ^ 2) * Real.cos (k * x) := by rfl

@[simp, grind =] lemma landauInitPotential_apply (ε k x : ℝ) :
    landauInitPotential ε k x = -(ε / k ^ 2) * Real.cos (k * x) := by rfl

/-- Spatial $(2\pi / k)$-periodicity of `landauInitPotential` for $k \ne 0$. -/
theorem landauInitPotential_periodic {ε k : ℝ} (hk : k ≠ 0) :
    Function.Periodic (landauInitPotential ε k) (2 * Real.pi / k) := fun x ↦ by
  simp only [landauInitPotential_apply]
  rw [mul_add, mul_div_cancel₀ _ hk, Real.cos_add_two_pi]

/-- Zero spatial mean $\int_0^{2\pi / k} \phi_0(x)\,\mathrm{d}x = 0$ of `landauInitPotential` for
$k > 0$. -/
theorem landauInitPotential_integral_eq_zero {ε k : ℝ} (hk : 0 < k) :
    ∫ x in 0..(2 * Real.pi / k), landauInitPotential ε k x = 0 := by
  simp only [landauInitPotential_apply, intervalIntegral.integral_const_mul,
    integral_cos_mul_two_pi_div hk.ne', mul_zero]

private lemma deriv_landauInitPotential {ε k : ℝ} (hk : k ≠ 0) :
    deriv (landauInitPotential ε k) = fun x ↦ (ε / k) * Real.sin (k * x) := by
  ext x
  have hcos : HasDerivAt (fun y ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x (hasDerivAt_const_mul_id k x)
  have hd : HasDerivAt (landauInitPotential ε k)
      (-(ε / k ^ 2) * (-Real.sin (k * x) * k)) x :=
    hcos.const_mul (-(ε / k ^ 2))
  rw [hd.deriv]
  field_simp [hk]

/-- Exact initial electric field $E_0(x) = -(\varepsilon / k) \sin(k x)$ associated with
`landauInitPotential` for $k \ne 0$. -/
theorem electricField_landauInitPotential {ε k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    electricField (fun y _ ↦ landauInitPotential ε k y) x 0 = -(ε / k) * Real.sin (k * x) := by
  rw [electricField_apply]
  change -deriv (landauInitPotential ε k) x = _
  rw [deriv_landauInitPotential hk]
  ring

/-- Pointwise 1D Poisson equation $\partial_{xx}\phi_0 + 1 - \rho_{\mathbb{R}} = 0$ satisfied by
`landauInitPotential` and `landauDampingInit` for $k > 0$. -/
theorem landauInitPotential_poisson_eq {ε k : ℝ} (hk : 0 < k) (x : ℝ) :
    deriv (deriv (landauInitPotential ε k)) x + 1 -
      chargeDensityReal (fun y v _ ↦ landauDampingInit ε k y v) x 0 = 0 := by
  rw [deriv_landauInitPotential hk.ne', chargeDensityReal_landauDampingInit]
  have hsin : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x (hasDerivAt_const_mul_id k x)
  have hd : HasDerivAt (fun y ↦ (ε / k) * Real.sin (k * y))
      ((ε / k) * (Real.cos (k * x) * k)) x := hsin.const_mul (ε / k)
  rw [hd.deriv]
  field_simp [hk.ne']
  ring

/-- Exact initial potential energy
$\mathcal{E}_{\mathrm{pot}}(0) = \frac{\pi \varepsilon^2}{2 k^3}$ for `landauInitPotential`
($k > 0$). -/
theorem potentialEnergy_landauInitPotential {ε k : ℝ} (hk : 0 < k) :
    potentialEnergy (2 * Real.pi / k) (fun x _ ↦ landauInitPotential ε k x) 0 =
      Real.pi * ε ^ 2 / (2 * k ^ 3) := by
  rw [potentialEnergy_apply]
  have heq : (fun x ↦ |electricField (fun y _ ↦ landauInitPotential ε k y) x 0| ^ 2) =
      fun x ↦ (ε / k) ^ 2 * Real.sin (k * x) ^ 2 := funext fun x ↦ by
    rw [electricField_landauInitPotential hk.ne' x, sq_abs]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_sin_mul_sq_two_pi_div hk.ne']
  field_simp [hk.ne']

/-- On the exact Landau damping initial condition ($k > 0$),
$\frac{1}{2} \int_0^{2\pi / k} \rho_{\mathbb{R}}(x, 0)\,\phi_0(x)\,\mathrm{d}x
= -\frac{\pi \varepsilon^2}{2 k^3} = -\mathcal{E}_{\mathrm{pot}}(0)$. -/
theorem half_integral_chargeDensityReal_mul_landauInitPotential {ε k : ℝ} (hk : 0 < k) :
    (1 / 2) * ∫ x in 0..(2 * Real.pi / k),
      chargeDensityReal (fun y v _ ↦ landauDampingInit ε k y v) x 0 *
        landauInitPotential ε k x =
      -(Real.pi * ε ^ 2 / (2 * k ^ 3)) := by
  have heq : (fun x ↦
      chargeDensityReal (fun y v _ ↦ landauDampingInit ε k y v) x 0 * landauInitPotential ε k x) =
      fun x ↦ -(ε / k ^ 2) * Real.cos (k * x) - (ε ^ 2 / k ^ 2) * Real.cos (k * x) ^ 2 :=
    funext fun x ↦ by
      rw [chargeDensityReal_landauDampingInit, landauInitPotential_apply]
      ring
  have hc1 : Continuous (fun x ↦ -(ε / k ^ 2) * Real.cos (k * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hc2 : Continuous (fun x ↦ (ε ^ 2 / k ^ 2) * Real.cos (k * x) ^ 2) :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 _) (hc2.intervalIntegrable 0 _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_two_pi_div hk.ne', integral_cos_mul_sq_two_pi_div hk.ne']
  field_simp [hk.ne']
  ring

/-- Benchmark sign witness on the exact Landau damping initial condition ($k > 0$,
$\varepsilon \ne 0$):
$\mathcal{E}_{\mathrm{pot}}(0) \ne \frac{1}{2} \int_0^{2\pi / k}
\rho_{\mathbb{R}}(x, 0)\,\phi_0(x)\,\mathrm{d}x$. -/
theorem potentialEnergy_ne_half_integral_landauInit {ε k : ℝ} (hk : 0 < k) (hε : ε ≠ 0) :
    potentialEnergy (2 * Real.pi / k) (fun x _ ↦ landauInitPotential ε k x) 0 ≠
      (1 / 2) * ∫ x in 0..(2 * Real.pi / k),
        chargeDensityReal (fun y v _ ↦ landauDampingInit ε k y v) x 0 *
          landauInitPotential ε k x := by
  rw [potentialEnergy_landauInitPotential hk,
    half_integral_chargeDensityReal_mul_landauInitPotential hk]
  have hpos : 0 < Real.pi * ε ^ 2 / (2 * k ^ 3) := by positivity
  linarith

/-- Exact initial moments and energies for the linear Landau damping benchmark
(`linearLandauInit`, $\varepsilon = 0.05$, $k = 0.5$, $L_x = 4\pi$). -/
theorem linearLandauInit_moments :
    totalMassReal (4 * Real.pi) (fun x v _ ↦ linearLandauInit x v) 0 = 4 * Real.pi ∧
      totalMomentumReal (4 * Real.pi) (fun x v _ ↦ linearLandauInit x v) 0 = 0 ∧
      kineticEnergyReal (4 * Real.pi) (fun x v _ ↦ linearLandauInit x v) 0 = 2 * Real.pi ∧
      potentialEnergy (4 * Real.pi) (fun x _ ↦ landauInitPotential 0.05 0.5 x) 0 =
        Real.pi / 100 := by
  have hLx : (2 * Real.pi / (0.5 : ℝ)) = 4 * Real.pi := by norm_num; ring
  have hk : (0 : ℝ) < 0.5 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [linearLandauInit_def, hLx] using
      totalMassReal_landauDampingInit (ε := 0.05) hk
  · simpa [linearLandauInit_def] using
      totalMomentumReal_landauDampingInit 0.05 0.5 (4 * Real.pi)
  · have hk' := kineticEnergyReal_landauDampingInit (ε := 0.05) hk
    have hrhs : Real.pi / (0.5 : ℝ) = 2 * Real.pi := by ring
    simpa [linearLandauInit_def, hLx, hrhs] using hk'
  · have hp := potentialEnergy_landauInitPotential (ε := 0.05) hk
    have hrhs : Real.pi * (0.05 : ℝ) ^ 2 / (2 * (0.5 : ℝ) ^ 3) = Real.pi / 100 := by ring
    simpa [hLx, hrhs] using hp

/-- Exact initial moments and energies for the nonlinear Landau damping benchmark
(`nonlinearLandauInit`, $\varepsilon = 0.5$, $k = 0.5$, $L_x = 4\pi$). -/
theorem nonlinearLandauInit_moments :
    totalMassReal (4 * Real.pi) (fun x v _ ↦ nonlinearLandauInit x v) 0 = 4 * Real.pi ∧
      totalMomentumReal (4 * Real.pi) (fun x v _ ↦ nonlinearLandauInit x v) 0 = 0 ∧
      kineticEnergyReal (4 * Real.pi) (fun x v _ ↦ nonlinearLandauInit x v) 0 = 2 * Real.pi ∧
      potentialEnergy (4 * Real.pi) (fun x _ ↦ landauInitPotential 0.5 0.5 x) 0 = Real.pi := by
  have hLx : (2 * Real.pi / (0.5 : ℝ)) = 4 * Real.pi := by norm_num; ring
  have hk : (0 : ℝ) < 0.5 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [nonlinearLandauInit_def, hLx] using
      totalMassReal_landauDampingInit (ε := 0.5) hk
  · simpa [nonlinearLandauInit_def] using
      totalMomentumReal_landauDampingInit 0.5 0.5 (4 * Real.pi)
  · have hk' := kineticEnergyReal_landauDampingInit (ε := 0.5) hk
    have hrhs : Real.pi / (0.5 : ℝ) = 2 * Real.pi := by ring
    simpa [nonlinearLandauInit_def, hLx, hrhs] using hk'
  · have hp := potentialEnergy_landauInitPotential (ε := 0.5) hk
    have hrhs : Real.pi * (0.5 : ℝ) ^ 2 / (2 * (0.5 : ℝ) ^ 3) = Real.pi := by ring
    simpa [hLx, hrhs] using hp

/-! ### Section 3: Velocity-Space Filamentation, Recurrence Time, and Quadrature Aliasing -/

/-- Recurrence time $\tau_{\mathrm{rec}} = 2\pi / (k \Delta v)$ for a periodic spatial wave number
$k$ and uniform velocity grid spacing $\Delta v$. -/
noncomputable def recurrenceTime (k dv : ℝ) : ℝ :=
  2 * Real.pi / (k * dv)

lemma recurrenceTime_def (k dv : ℝ) :
    recurrenceTime k dv = 2 * Real.pi / (k * dv) := by rfl

@[simp, grind =] lemma recurrenceTime_apply (k dv : ℝ) :
    recurrenceTime k dv = 2 * Real.pi / (k * dv) := by rfl

/-- Positivity of `recurrenceTime` when $k > 0$ and $\Delta v > 0$. -/
theorem recurrenceTime_pos {k dv : ℝ} (hk : 0 < k) (hdv : 0 < dv) :
    0 < recurrenceTime k dv := by
  rw [recurrenceTime_apply]
  positivity

/-- Uniform velocity-grid recurrence time scaling $\tau_{\mathrm{rec}} = \pi N_f / (k L_v)$
for $\Delta v = 2 L_v / N_f$ ($k > 0$, $L_v > 0$, $N_f > 0$), independent of the coarse map grid
size $N_c$. -/
theorem recurrenceTime_grid {k Lv : ℝ} {Nf : ℕ}
    (hk : 0 < k) (hLv : 0 < Lv) (hNf : 0 < Nf) :
    recurrenceTime k (2 * Lv / (Nf : ℝ)) = Real.pi * (Nf : ℝ) / (k * Lv) := by
  rw [recurrenceTime_apply]
  have hNfp : (Nf : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNf).ne'
  field_simp [hk.ne', hLv.ne', hNfp]

/-- Strict monotonicity of the velocity-grid recurrence time in the fine sampling resolution
$N_f \ge 1$. -/
theorem recurrenceTime_grid_strictMonoOn {k Lv : ℝ} (hk : 0 < k) (hLv : 0 < Lv) :
    StrictMonoOn (fun Nf : ℕ ↦ recurrenceTime k (2 * Lv / (Nf : ℝ))) {Nf : ℕ | 0 < Nf} := by
  intro Nf₁ hNf₁ Nf₂ hNf₂ hlt
  dsimp only
  rw [recurrenceTime_grid hk hLv hNf₁, recurrenceTime_grid hk hLv hNf₂]
  have hcast : (Nf₁ : ℝ) < (Nf₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hkl : 0 < k * Lv := mul_pos hk hLv
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcast Real.pi_pos) hkl

/-- Increasing the fine velocity sampling resolution $N_f$ strictly increases `recurrenceTime`
regardless of the coarse map grid size. -/
theorem recurrenceTime_grid_strictMono {k Lv : ℝ} {Nf₁ Nf₂ : ℕ}
    (hk : 0 < k) (hLv : 0 < Lv) (hNf₁ : 0 < Nf₁) (hlt : Nf₁ < Nf₂) :
    recurrenceTime k (2 * Lv / (Nf₁ : ℝ)) < recurrenceTime k (2 * Lv / (Nf₂ : ℝ)) :=
  recurrenceTime_grid_strictMonoOn hk hLv hNf₁ (hNf₁.trans hlt) hlt

/-- Increasing the velocity grid spacing $\Delta v$ strictly decreases `recurrenceTime`. -/
theorem recurrenceTime_antitone_dv {k dv₁ dv₂ : ℝ}
    (hk : 0 < k) (hdv₁ : 0 < dv₁) (hlt : dv₁ < dv₂) :
    recurrenceTime k dv₂ < recurrenceTime k dv₁ := by
  simp only [recurrenceTime_apply]
  exact div_lt_div_of_pos_left (by positivity) (mul_pos hk hdv₁)
    (mul_lt_mul_of_pos_left hlt hk)

/-- Free-streaming evolution $f(x, v, t) = f_0(x - v t, v)$ obtained by pulling back `f₀` along
the free-streaming backward characteristic map. -/
def freeStreamDist (f₀ : ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ :=
  f₀ (x - v * t) v

lemma freeStreamDist_def (f₀ : ℝ → ℝ → ℝ) :
    freeStreamDist f₀ = fun x v t ↦ f₀ (x - v * t) v := by rfl

@[simp, grind =] lemma freeStreamDist_apply (f₀ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    freeStreamDist f₀ x v t = f₀ (x - v * t) v := by rfl

/-- Exact continuous phase-mixing damping: under free-streaming evolution of `landauDampingInit`,
the whole-line charge density decays as
$\rho_{\mathbb{R}}(x, t) = 1 + \varepsilon \cos(k x) e^{-k^2 t^2 / 2}$. -/
theorem chargeDensityReal_freeStream_landau (ε k x t : ℝ) :
    chargeDensityReal (freeStreamDist (landauDampingInit ε k)) x t =
      1 + ε * Real.cos (k * x) * Real.exp (-(k ^ 2 * t ^ 2) / 2) := by
  rw [chargeDensityReal_apply]
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have htrig : ∀ v : ℝ, Real.cos (k * (x - v * t)) =
      Real.cos (k * x) * Real.cos ((k * t) * v) +
        Real.sin (k * x) * Real.sin ((k * t) * v) := fun v ↦ by
    rw [show k * (x - v * t) = k * x - (k * t) * v from by ring, Real.cos_sub]
  let g₁ : ℝ → ℝ := fun v ↦ c * Real.exp (-v ^ 2 / 2)
  let g₂ : ℝ → ℝ := fun v ↦
    (ε * Real.cos (k * x) * c) * (Real.cos ((k * t) * v) * Real.exp (-v ^ 2 / 2))
  let g₃ : ℝ → ℝ := fun v ↦
    (ε * Real.sin (k * x) * c) * (Real.sin ((k * t) * v) * Real.exp (-v ^ 2 / 2))
  have heq : (fun v : ℝ ↦ freeStreamDist (landauDampingInit ε k) x v t) =
      fun v ↦ (g₁ v + g₂ v) + g₃ v :=
    funext fun v ↦ by
      simp only [freeStreamDist_apply, landauDampingInit_apply, htrig v, c, g₁, g₂, g₃]
      ring
  have h1 : Integrable g₁ := integrable_exp_neg_half_sq.const_mul c
  have h2 : Integrable g₂ := (integrable_cos_mul_exp_neg_half_sq (k * t)).const_mul _
  have h12 : Integrable (fun v ↦ g₁ v + g₂ v) := h1.add h2
  have h3 : Integrable g₃ := (integrable_sin_mul_exp_neg_half_sq (k * t)).const_mul _
  have hsin_zero : ∫ v : ℝ, Real.sin ((k * t) * v) * Real.exp (-v ^ 2 / 2) = 0 :=
    integral_odd_eq_zero fun v ↦ by simp only [mul_neg, Real.sin_neg, neg_sq]; ring
  rw [heq, integral_add h12 h3, integral_add h1 h2]
  simp only [g₁, g₂, g₃, integral_const_mul, integral_exp_neg_half_sq,
    integral_cos_mul_exp_neg_half_sq (k * t), hsin_zero]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq_eq : -(k * t) ^ 2 / 2 = -(k ^ 2 * t ^ 2) / 2 := by ring
  dsimp only [c]
  rw [hsq_eq]
  field_simp [hsq]
  ring

/-- Uniform Gaussian decay bound on the continuous free-streaming density perturbation:
$|\rho_{\mathbb{R}}(x, t) - 1| \le |\varepsilon| e^{-k^2 t^2 / 2}$. -/
theorem chargeDensityReal_freeStream_landau_sub_one_le (ε k x t : ℝ) :
    |chargeDensityReal (freeStreamDist (landauDampingInit ε k)) x t - 1| ≤
      |ε| * Real.exp (-(k ^ 2 * t ^ 2) / 2) := by
  rw [chargeDensityReal_freeStream_landau]
  have hsub : 1 + ε * Real.cos (k * x) * Real.exp (-(k ^ 2 * t ^ 2) / 2) - 1 =
      (ε * Real.cos (k * x)) * Real.exp (-(k ^ 2 * t ^ 2) / 2) := by ring
  rw [hsub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |ε| * |Real.cos (k * x)| * Real.exp (-(k ^ 2 * t ^ 2) / 2)
        ≤ |ε| * 1 * Real.exp (-(k ^ 2 * t ^ 2) / 2) := by
          gcongr; exact Real.abs_cos_le_one _
    _ = |ε| * Real.exp (-(k ^ 2 * t ^ 2) / 2) := by rw [mul_one]

/-- Exponential damping to spatial homogeneity: for $k \ne 0$, the exact continuous free-streaming
charge density converges to `1` as $t \to \infty$. -/
theorem tendsto_chargeDensityReal_freeStream_landau (ε : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    Tendsto (fun t ↦ chargeDensityReal (freeStreamDist (landauDampingInit ε k)) x t)
      atTop (𝓝 1) := by
  have harg : Tendsto (fun t : ℝ ↦ -(k ^ 2 * t ^ 2) / 2) atTop atBot := by
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have hk2 : 0 < k ^ 2 / 2 := by positivity
    have hmul : Tendsto (fun t : ℝ ↦ (k ^ 2 / 2) * t ^ 2) atTop atTop :=
      ht2.const_mul_atTop hk2
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ by
      dsimp only [Function.comp_def]; ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(k ^ 2 * t ^ 2) / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hlim : Tendsto (fun t ↦ 1 + ε * Real.cos (k * x) * Real.exp (-(k ^ 2 * t ^ 2) / 2))
      atTop (𝓝 (1 + ε * Real.cos (k * x) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (ε * Real.cos (k * x)))
  simp only [mul_zero, add_zero] at hlim
  simpa only [chargeDensityReal_freeStream_landau] using hlim

/-- Discrete velocity-grid phase invariance at integer multiples $t = m \tau_{\mathrm{rec}}$ of
the recurrence time: on any uniform velocity grid $v_j = v_0 + j \Delta v$, the spatial phase
$\cos(k(x - v_j t))$ is independent of the node index $j$. -/
theorem cos_freeStream_mul_recurrenceTime {k dv : ℝ} (hk : k ≠ 0) (hdv : dv ≠ 0)
    (v₀ x : ℝ) (j m : ℕ) :
    Real.cos (k * (x - (v₀ + (j : ℝ) * dv) * ((m : ℝ) * recurrenceTime k dv))) =
      Real.cos (k * (x - v₀ * ((m : ℝ) * recurrenceTime k dv))) := by
  rw [recurrenceTime_apply]
  have hangle :
      k * (x - (v₀ + (j : ℝ) * dv) * ((m : ℝ) * (2 * Real.pi / (k * dv)))) =
        k * (x - v₀ * ((m : ℝ) * (2 * Real.pi / (k * dv)))) -
          ((j * m : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [Nat.cast_mul]
    field_simp [hk, hdv]
    ring
  rw [hangle, Real.cos_sub_nat_mul_two_pi]

/-- Discrete velocity-grid phase invariance at $t = \tau_{\mathrm{rec}}$ on `Fin Nf`:
$\cos(k(x - (v_0 + j \Delta v) \tau_{\mathrm{rec}})) = \cos(k(x - v_0 \tau_{\mathrm{rec}}))$
for every node $j \in \mathrm{Fin}\, N_f$. -/
theorem cos_freeStream_recurrenceTime {k dv : ℝ} (hk : 0 < k) (hdv : 0 < dv)
    (v₀ x : ℝ) {Nf : ℕ} (j : Fin Nf) :
    Real.cos (k * (x - (v₀ + (j : ℝ) * dv) * recurrenceTime k dv)) =
      Real.cos (k * (x - v₀ * recurrenceTime k dv)) := by
  simpa only [Nat.cast_one, one_mul] using
    cos_freeStream_mul_recurrenceTime hk.ne' hdv.ne' v₀ x (j : ℕ) 1

/-- Exact free-streaming distribution recurrence on a zero-origin uniform velocity grid
$v_j = j \Delta v$ at $t = m \tau_{\mathrm{rec}}$: at every grid node $j \in \mathrm{Fin}\, N_f$,
the evolved distribution equals the initial distribution $f_0(x, v_j)$. -/
theorem freeStreamDist_landau_zero_origin_mul_recurrenceTime {ε k dv : ℝ}
    (hk : 0 < k) (hdv : 0 < dv) {Nf : ℕ} (x : ℝ) (j : Fin Nf) (m : ℕ) :
    freeStreamDist (landauDampingInit ε k) x ((j : ℝ) * dv) ((m : ℝ) * recurrenceTime k dv) =
      landauDampingInit ε k x ((j : ℝ) * dv) := by
  simp only [freeStreamDist_apply, landauDampingInit_apply]
  have hcos := cos_freeStream_mul_recurrenceTime hk.ne' hdv.ne' 0 x (j : ℕ) m
  simp only [zero_add, zero_mul, sub_zero] at hcos
  rw [hcos]

/-- Specialization of `freeStreamDist_landau_zero_origin_mul_recurrenceTime` to
$t = \tau_{\mathrm{rec}}$. -/
theorem freeStreamDist_landau_zero_origin_recurrenceTime {ε k dv : ℝ}
    (hk : 0 < k) (hdv : 0 < dv) {Nf : ℕ} (x : ℝ) (j : Fin Nf) :
    freeStreamDist (landauDampingInit ε k) x ((j : ℝ) * dv) (recurrenceTime k dv) =
      landauDampingInit ε k x ((j : ℝ) * dv) := by
  simpa only [Nat.cast_one, one_mul] using
    freeStreamDist_landau_zero_origin_mul_recurrenceTime hk hdv x j 1

/-- Exact free-streaming distribution recurrence on a symmetric uniform velocity grid
$v_j = -L_v + j (2 L_v / N_f)$ with even $N_f > 0$ at $t = m \tau_{\mathrm{rec}}$: at every grid
node $j \in \mathrm{Fin}\, N_f$, the evolved distribution equals the initial distribution
$f_0(x, v_j)$. -/
theorem freeStreamDist_landau_symm_grid_mul_recurrenceTime {ε k Lv : ℝ}
    (hk : 0 < k) (hLv : 0 < Lv) {Nf : ℕ} (hNf : 0 < Nf) (heven : Even Nf)
    (x : ℝ) (j : Fin Nf) (m : ℕ) :
    freeStreamDist (landauDampingInit ε k) x (-Lv + (j : ℝ) * (2 * Lv / (Nf : ℝ)))
        ((m : ℝ) * recurrenceTime k (2 * Lv / (Nf : ℝ))) =
      landauDampingInit ε k x (-Lv + (j : ℝ) * (2 * Lv / (Nf : ℝ))) := by
  simp only [freeStreamDist_apply, landauDampingInit_apply]
  have hdv : 0 < 2 * Lv / (Nf : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr hNf)
  have hcos := cos_freeStream_mul_recurrenceTime hk.ne' hdv.ne' (-Lv) x (j : ℕ) m
  rw [hcos, recurrenceTime_grid hk hLv hNf]
  obtain ⟨r, rfl⟩ := heven
  have hangle :
      k * (x - (-Lv) * ((m : ℝ) * (Real.pi * ((r + r : ℕ) : ℝ) / (k * Lv)))) =
        k * x + ((m * r : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [Nat.cast_mul, Nat.cast_add]
    field_simp [hk.ne', hLv.ne']
    ring
  rw [hangle, Real.cos_add_nat_mul_two_pi]

/-- Specialization of `freeStreamDist_landau_symm_grid_mul_recurrenceTime` to
$t = \tau_{\mathrm{rec}}$. -/
theorem freeStreamDist_landau_symm_grid_recurrenceTime {ε k Lv : ℝ}
    (hk : 0 < k) (hLv : 0 < Lv) {Nf : ℕ} (hNf : 0 < Nf) (heven : Even Nf)
    (x : ℝ) (j : Fin Nf) :
    freeStreamDist (landauDampingInit ε k) x (-Lv + (j : ℝ) * (2 * Lv / (Nf : ℝ)))
        (recurrenceTime k (2 * Lv / (Nf : ℝ))) =
      landauDampingInit ε k x (-Lv + (j : ℝ) * (2 * Lv / (Nf : ℝ))) := by
  simpa only [Nat.cast_one, one_mul] using
    freeStreamDist_landau_symm_grid_mul_recurrenceTime hk hLv hNf heven x j 1

/-- Quadrature-aliasing theorem on a zero-origin uniform velocity grid $v_j = j \Delta v$: any
quadrature rule $\sum_j w_j f(x, v_j, t)$ at $t = m \tau_{\mathrm{rec}}$ reproduces the exact
undamped $t = 0$ initial quadrature sum. -/
theorem quadrature_freeStream_landau_zero_origin_recurrenceTime {ε k dv : ℝ}
    (hk : 0 < k) (hdv : 0 < dv) {Nf : ℕ} (w : Fin Nf → ℝ) (x : ℝ) (m : ℕ) :
    (∑ j : Fin Nf, w j *
        freeStreamDist (landauDampingInit ε k) x ((j : ℝ) * dv) ((m : ℝ) * recurrenceTime k dv)) =
      ∑ j : Fin Nf, w j * landauDampingInit ε k x ((j : ℝ) * dv) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [freeStreamDist_landau_zero_origin_mul_recurrenceTime hk hdv x j m]

/-- Quadrature-aliasing theorem on a symmetric uniform velocity grid
$v_j = -L_v + j (2 L_v / N_f)$ with even $N_f > 0$: any quadrature rule $\sum_j w_j f(x, v_j, t)$
at $t = m \tau_{\mathrm{rec}}$ reproduces the exact undamped $t = 0$ initial quadrature sum. -/
theorem quadrature_freeStream_landau_symm_grid_recurrenceTime {ε k Lv : ℝ}
    (hk : 0 < k) (hLv : 0 < Lv) {Nf : ℕ} (hNf : 0 < Nf) (heven : Even Nf)
    (w : Fin Nf → ℝ) (x : ℝ) (m : ℕ) :
    (∑ j : Fin Nf, w j *
        freeStreamDist (landauDampingInit ε k) x (-Lv + (j : ℝ) * (2 * Lv / (Nf : ℝ)))
          ((m : ℝ) * recurrenceTime k (2 * Lv / (Nf : ℝ)))) =
      ∑ j : Fin Nf, w j *
        landauDampingInit ε k x (-Lv + (j : ℝ) * (2 * Lv / (Nf : ℝ))) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [freeStreamDist_landau_symm_grid_mul_recurrenceTime hk hLv hNf heven x j m]

/-! ### Section 4: Two-Stream Instability Initial Condition and Exact Moments / Energies -/

/-- Counter-propagating two-stream instability initial distribution:
$f_0(x, v) = (1 + \varepsilon \cos(k x)) \frac{1}{2\sqrt{2\pi}}
(e^{-(v - v_0)^2 / 2} + e^{-(v + v_0)^2 / 2})$. -/
noncomputable def twoStreamInit (ε k v₀ x v : ℝ) : ℝ :=
  (1 + ε * Real.cos (k * x)) * (1 / (2 * Real.sqrt (2 * Real.pi))) *
    (Real.exp (-(v - v₀) ^ 2 / 2) + Real.exp (-(v + v₀) ^ 2 / 2))

lemma twoStreamInit_def (ε k v₀ : ℝ) :
    twoStreamInit ε k v₀ = fun x v ↦
      (1 + ε * Real.cos (k * x)) * (1 / (2 * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-(v - v₀) ^ 2 / 2) + Real.exp (-(v + v₀) ^ 2 / 2)) := by rfl

@[simp, grind =] lemma twoStreamInit_apply (ε k v₀ x v : ℝ) :
    twoStreamInit ε k v₀ x v =
      (1 + ε * Real.cos (k * x)) * (1 / (2 * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-(v - v₀) ^ 2 / 2) + Real.exp (-(v + v₀) ^ 2 / 2)) := by rfl

/-- Benchmark parameterization of the two-stream instability initial distribution
($\varepsilon = 0.05$, $k = 0.2$, $v_0 = 3$). -/
noncomputable def twoStreamTableInit (x v : ℝ) : ℝ :=
  twoStreamInit 0.05 0.2 3 x v

lemma twoStreamTableInit_def :
    twoStreamTableInit = fun x v ↦ twoStreamInit 0.05 0.2 3 x v := by rfl

@[simp, grind =] lemma twoStreamTableInit_apply (x v : ℝ) :
    twoStreamTableInit x v = twoStreamInit 0.05 0.2 3 x v := by rfl

/-- Strict positivity of `twoStreamInit` everywhere on phase space when $|\varepsilon| < 1$. -/
theorem twoStreamInit_pos {ε k v₀ : ℝ} (hε : |ε| < 1) (x v : ℝ) :
    0 < twoStreamInit ε k v₀ x v := by
  rw [twoStreamInit_apply]
  have h1 : 0 < 1 + ε * Real.cos (k * x) := one_add_mul_cos_pos hε (k * x)
  have h2 : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) :=
    div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  have h3 : 0 < Real.exp (-(v - v₀) ^ 2 / 2) + Real.exp (-(v + v₀) ^ 2 / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  exact mul_pos (mul_pos h1 h2) h3

/-- Strict positivity of `twoStreamTableInit` everywhere on phase space. -/
theorem twoStreamTableInit_pos (x v : ℝ) : 0 < twoStreamTableInit x v := by
  rw [twoStreamTableInit_apply]
  exact twoStreamInit_pos (by norm_num) x v

/-- Spatial $(2\pi / k)$-periodicity of `twoStreamInit` for $k \ne 0$. -/
theorem twoStreamInit_periodic {ε k v₀ : ℝ} (hk : k ≠ 0) (v : ℝ) :
    Function.Periodic (fun x ↦ twoStreamInit ε k v₀ x v) (2 * Real.pi / k) := fun x ↦ by
  dsimp only
  rw [twoStreamInit_apply, twoStreamInit_apply,
    show k * (x + 2 * Real.pi / k) = k * x + 2 * Real.pi by field_simp [hk],
    Real.cos_add_two_pi]

/-- Spatial evenness of `twoStreamInit` in $x$. -/
theorem twoStreamInit_neg_x (ε k v₀ x v : ℝ) :
    twoStreamInit ε k v₀ (-x) v = twoStreamInit ε k v₀ x v := by
  simp only [twoStreamInit_apply, mul_neg, Real.cos_neg]

/-- Velocity evenness of `twoStreamInit` in $v$. -/
theorem twoStreamInit_neg_v (ε k v₀ x v : ℝ) :
    twoStreamInit ε k v₀ x (-v) = twoStreamInit ε k v₀ x v := by
  rw [twoStreamInit_apply, twoStreamInit_apply]
  have h1 : -(-v - v₀) ^ 2 / 2 = -(v + v₀) ^ 2 / 2 := by ring
  have h2 : -(-v + v₀) ^ 2 / 2 = -(v - v₀) ^ 2 / 2 := by ring
  rw [h1, h2, add_comm (Real.exp (-(v + v₀) ^ 2 / 2))]

/-- Exact initial electron charge density $\rho_{\mathbb{R}}(x, 0) = 1 + \varepsilon \cos(k x)$
for `twoStreamInit`. -/
theorem chargeDensityReal_twoStreamInit (ε k v₀ x : ℝ) :
    chargeDensityReal (fun x v _ ↦ twoStreamInit ε k v₀ x v) x 0 = 1 + ε * Real.cos (k * x) := by
  rw [chargeDensityReal_apply]
  simp only [twoStreamInit_apply, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  have hsub : Integrable fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2 / 2) := by
    simpa only [show ∀ v : ℝ, -(v - v₀) ^ 2 / 2 = -((v - v₀) ^ 2) / 2 from fun _ ↦ rfl] using
      integrable_exp_neg_half_sq.comp_sub_right v₀
  have hadd : Integrable fun v : ℝ ↦ Real.exp (-(v + v₀) ^ 2 / 2) := by
    simpa only [show ∀ v : ℝ, -(v + v₀) ^ 2 / 2 = -((v + v₀) ^ 2) / 2 from fun _ ↦ rfl] using
      integrable_exp_neg_half_sq.comp_add_right v₀
  have hint1 : ∫ v : ℝ, Real.exp (-(v - v₀) ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) v₀,
      integral_exp_neg_half_sq]
  have hint2 : ∫ v : ℝ, Real.exp (-(v + v₀) ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) v₀,
      integral_exp_neg_half_sq]
  rw [integral_add hsub hadd, hint1, hint2]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]
  ring

/-- Exact initial momentum flux density $j_{\mathbb{R}}(x, 0) = 0$ for `twoStreamInit`. -/
theorem fluxDensityReal_twoStreamInit (ε k v₀ x : ℝ) :
    fluxDensityReal (fun x v _ ↦ twoStreamInit ε k v₀ x v) x 0 = 0 := by
  rw [fluxDensityReal_apply]
  exact integral_odd_eq_zero fun v ↦ by simp only [twoStreamInit_neg_v]; ring

/-- Exact initial total mass $\mathcal{M}_{\mathbb{R}}(0) = 2\pi / k$ for `twoStreamInit`
($k > 0$). -/
theorem totalMassReal_twoStreamInit {ε k v₀ : ℝ} (hk : 0 < k) :
    totalMassReal (2 * Real.pi / k) (fun x v _ ↦ twoStreamInit ε k v₀ x v) 0 =
      2 * Real.pi / k := by
  rw [totalMassReal_apply]
  simp_rw [chargeDensityReal_twoStreamInit]
  exact integral_one_add_mul_cos_two_pi_div ε hk.ne'

/-- Exact initial total momentum $\mathcal{P}_{\mathbb{R}}(0) = 0$ for `twoStreamInit`
on any spatial interval $[0, L_x]$ (and in particular $L_x = 2\pi / k$). -/
theorem totalMomentumReal_twoStreamInit (ε k v₀ Lx : ℝ) :
    totalMomentumReal Lx (fun x v _ ↦ twoStreamInit ε k v₀ x v) 0 = 0 := by
  rw [totalMomentumReal_apply]
  simp_rw [fluxDensityReal_twoStreamInit]
  simp

/-- Exact initial kinetic energy
$\mathcal{E}_{\mathrm{kin}, \mathbb{R}}(0) = \frac{\pi}{k}(1 + v_0^2)$ for `twoStreamInit`
($k > 0$). -/
theorem kineticEnergyReal_twoStreamInit {ε k v₀ : ℝ} (hk : 0 < k) :
    kineticEnergyReal (2 * Real.pi / k) (fun x v _ ↦ twoStreamInit ε k v₀ x v) 0 =
      (Real.pi / k) * (1 + v₀ ^ 2) := by
  rw [kineticEnergyReal_apply]
  have hinner : ∀ v : ℝ,
      (∫ x in 0..(2 * Real.pi / k), twoStreamInit ε k v₀ x v * |v| ^ 2) =
        (2 * Real.pi / k) * (1 / (2 * Real.sqrt (2 * Real.pi))) *
          (v ^ 2 * Real.exp (-(v - v₀) ^ 2 / 2) + v ^ 2 * Real.exp (-(v + v₀) ^ 2 / 2)) :=
    fun v ↦ by
      have heq : (fun x ↦ twoStreamInit ε k v₀ x v * |v| ^ 2) =
          fun x ↦ (1 + ε * Real.cos (k * x)) *
            ((1 / (2 * Real.sqrt (2 * Real.pi))) *
              (v ^ 2 * Real.exp (-(v - v₀) ^ 2 / 2) + v ^ 2 * Real.exp (-(v + v₀) ^ 2 / 2))) :=
        funext fun x ↦ by simp only [twoStreamInit_apply, sq_abs]; ring
      rw [heq, intervalIntegral.integral_mul_const,
        integral_one_add_mul_cos_two_pi_div ε hk.ne']
      ring
  have hint_shift : ∀ w : ℝ, Integrable fun v : ℝ ↦ v ^ 2 * Real.exp (-(v - w) ^ 2 / 2) :=
    fun w ↦ by
      have hsub := integrable_sq_mul_exp_neg_half_sq.comp_sub_right w
      have hmul := (integrable_mul_exp_neg_half_sq.comp_sub_right w).const_mul (2 * w)
      have hbase := (integrable_exp_neg_half_sq.comp_sub_right w).const_mul (w ^ 2)
      have heq : (fun v : ℝ ↦ v ^ 2 * Real.exp (-(v - w) ^ 2 / 2)) =
          fun v : ℝ ↦ ((v - w) ^ 2 * Real.exp (-(v - w) ^ 2 / 2) +
            (2 * w) * ((v - w) * Real.exp (-(v - w) ^ 2 / 2))) +
            w ^ 2 * Real.exp (-(v - w) ^ 2 / 2) :=
        funext fun v ↦ by ring
      rw [heq]
      exact (hsub.add hmul).add hbase
  have h1 : Integrable fun v : ℝ ↦ v ^ 2 * Real.exp (-(v - v₀) ^ 2 / 2) := hint_shift v₀
  have h2 : Integrable fun v : ℝ ↦ v ^ 2 * Real.exp (-(v + v₀) ^ 2 / 2) := by
    simpa only [sub_neg_eq_add] using hint_shift (-v₀)
  have hint1 : ∫ v : ℝ, v ^ 2 * Real.exp (-(v - v₀) ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * (1 + v₀ ^ 2) :=
    integral_sq_mul_exp_neg_half_sq_shift v₀
  have hint2 : ∫ v : ℝ, v ^ 2 * Real.exp (-(v + v₀) ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * (1 + v₀ ^ 2) := by
    simpa only [sub_neg_eq_add, neg_sq] using integral_sq_mul_exp_neg_half_sq_shift (-v₀)
  simp_rw [hinner, integral_const_mul]
  rw [integral_add h1 h2, hint1, hint2]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq, hk.ne']
  ring

/-- Exact initial moments and kinetic energy for the two-stream instability benchmark
(`twoStreamTableInit`, $\varepsilon = 0.05$, $k = 0.2$, $v_0 = 3$, $L_x = 10\pi$). -/
theorem twoStreamTableInit_moments :
    totalMassReal (10 * Real.pi) (fun x v _ ↦ twoStreamTableInit x v) 0 = 10 * Real.pi ∧
      totalMomentumReal (10 * Real.pi) (fun x v _ ↦ twoStreamTableInit x v) 0 = 0 ∧
      kineticEnergyReal (10 * Real.pi) (fun x v _ ↦ twoStreamTableInit x v) 0 = 50 * Real.pi := by
  have hLx : (2 * Real.pi / (0.2 : ℝ)) = 10 * Real.pi := by ring
  have hk : (0 : ℝ) < 0.2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa [twoStreamTableInit_def, hLx] using
      totalMassReal_twoStreamInit (ε := 0.05) (v₀ := 3) hk
  · simpa [twoStreamTableInit_def] using
      totalMomentumReal_twoStreamInit 0.05 0.2 3 (10 * Real.pi)
  · have hk' := kineticEnergyReal_twoStreamInit (ε := 0.05) (v₀ := 3) hk
    have hrhs : (Real.pi / (0.2 : ℝ)) * (1 + (3 : ℝ) ^ 2) = 50 * Real.pi := by ring
    simpa [twoStreamTableInit_def, hLx, hrhs] using hk'

end Papers.arxiv_2311_09379
