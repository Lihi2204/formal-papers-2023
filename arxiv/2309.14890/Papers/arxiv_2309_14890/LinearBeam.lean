module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2309_14890.StepSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Revival for the Linear Beam Equation (Section 2)

Formalizes the periodic Riemann problem for $u_{tt} + u_{xxxx} = 0$ on $[0, 2\pi]$
(`arXiv:2309.14890`, Section 2, `fkoqy.tex:231-435, 636-645`):
`beamTermI`, `beamTermII`, `beamII`, `beamPartialSum`, `beamDtPartialSum`, `summable_beamTermII`,
`beamPartialSum_pde_periodic`, `lemma_beam_solut_initial`, `beamTermI_pi_mul_odd_div_two`,
`beamFIntegral_eq_branch`, `beamHIntegral_eq_branch`, `beamHIntegral_branch_one`,
`beamHIntegral_eq_beamH`, `beamHLiteral_ne_beamHIntegral_j1`, `beamHLiteral_ne_beamHIntegral_j2`,
`beamTermII_eq_double_integral`, `beamII_eq_sub_beamHIntegral_add_slope`, `thm_beam`,
`contDiff_one_beamII`, `contDiff_one_beamHIntegral_on`, and `contDiffOn_one_beamH`.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

/-! ### 1. Solution Components and Lemma 2.1 (`\label{beam-solut}`) -/

/-- The $n$-th Fourier mode of the cosine-dispersive series component $\mathrm{I}(t, x)$. -/
def beamTermI (t x : ℝ) (n : ℕ) : ℝ :=
  -(4 / Real.pi) * (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / (2 * n + 1 : ℝ)) *
    Real.sin ((2 * n + 1 : ℝ) * x)

theorem beamTermI_def : beamTermI = fun (t x : ℝ) (n : ℕ) ↦ -(4 / Real.pi) *
    (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / (2 * n + 1 : ℝ)) *
    Real.sin ((2 * n + 1 : ℝ) * x) := by rfl

theorem beamTermI_apply (t x : ℝ) (n : ℕ) : beamTermI t x n = -(4 / Real.pi) *
    (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / (2 * n + 1 : ℝ)) *
    Real.sin ((2 * n + 1 : ℝ) * x) := by rfl

/-- The $n$-th Fourier mode of the sine-dispersive series component $\mathrm{II}(t, x)$. -/
def beamTermII (t x : ℝ) (n : ℕ) : ℝ :=
  -(4 / Real.pi) * (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) *
    Real.sin ((2 * n + 1 : ℝ) * x) / ((2 * n + 1 : ℕ) : ℝ) ^ 3)

theorem beamTermII_def : beamTermII = fun (t x : ℝ) (n : ℕ) ↦ -(4 / Real.pi) *
    (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) *
      Real.sin ((2 * n + 1 : ℝ) * x) / ((2 * n + 1 : ℕ) : ℝ) ^ 3) := by rfl

theorem beamTermII_apply (t x : ℝ) (n : ℕ) : beamTermII t x n = -(4 / Real.pi) *
    (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) *
      Real.sin ((2 * n + 1 : ℝ) * x) / ((2 * n + 1 : ℕ) : ℝ) ^ 3) := by rfl

/-- The sine-dispersive Fourier series component $\mathrm{II}(t, x)$ for the linear beam
equation. -/
def beamII (t x : ℝ) : ℝ := ∑' n : ℕ, beamTermII t x n

theorem beamII_def : beamII = fun (t x : ℝ) ↦ ∑' n : ℕ, beamTermII t x n := by rfl
theorem beamII_apply (t x : ℝ) : beamII t x = ∑' n : ℕ, beamTermII t x n := by rfl

private lemma summable_four_div_pi_odd_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ ↦ (4 / Real.pi) / ((2 * n + 1 : ℕ) : ℝ) ^ k) := by
  refine (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk)).const_smul
    (4 / Real.pi)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hle : ((n + 1 : ℕ) : ℝ) ^ k ≤ ((2 * n + 1 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)) k
  simpa [smul_eq_mul, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle) (by positivity)

private lemma abs_four_div_pi_mul_trig_div_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (n k : ℕ) : |-(4 / Real.pi) * (a * b / ((2 * n + 1 : ℕ) : ℝ) ^ k)| ≤
      (4 / Real.pi) / ((2 * n + 1 : ℕ) : ℝ) ^ k := by
  rw [abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) Real.pi_pos), abs_div, abs_mul,
    abs_of_pos (pow_pos (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)) k), mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa [mul_one] using
    mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) zero_le_one) (by positivity)

/-- Absolute summability of `beamTermII t x` for all `t, x : ℝ`. -/
theorem summable_beamTermII (t x : ℝ) : Summable (beamTermII t x) :=
  Summable.of_norm_bounded (summable_four_div_pi_odd_pow (by decide : 1 < 3)) fun n ↦ by
    rw [beamTermII_apply, Real.norm_eq_abs]
    exact abs_four_div_pi_mul_trig_div_pow_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) n 3

/-- Truncated $M$-mode Fourier partial sum $u_M(t, x)$ of the linear beam series. -/
def beamPartialSum (M : ℕ) (t x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, (beamTermI t x n + beamTermII t x n)

theorem beamPartialSum_def : beamPartialSum = fun (M : ℕ) (t x : ℝ) ↦
    ∑ n ∈ Finset.range M, (beamTermI t x n + beamTermII t x n) := by rfl

theorem beamPartialSum_apply (M : ℕ) (t x : ℝ) : beamPartialSum M t x =
    ∑ n ∈ Finset.range M, (beamTermI t x n + beamTermII t x n) := by rfl

/-- Truncated $M$-mode time-derivative partial sum $\partial_t u_M(t, x)$. -/
def beamDtPartialSum (M : ℕ) (t x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, deriv (fun s ↦ beamTermI s x n + beamTermII s x n) t

theorem beamDtPartialSum_def : beamDtPartialSum = fun (M : ℕ) (t x : ℝ) ↦
    ∑ n ∈ Finset.range M, deriv (fun s ↦ beamTermI s x n + beamTermII s x n) t := by rfl

theorem beamDtPartialSum_apply (M : ℕ) (t x : ℝ) : beamDtPartialSum M t x =
    ∑ n ∈ Finset.range M, deriv (fun s ↦ beamTermI s x n + beamTermII s x n) t := by rfl

private lemma deriv_mul_cos_linear (c a : ℝ) :
    deriv (fun s : ℝ ↦ c * Real.cos (a * s)) = fun s : ℝ ↦ -(c * a) * Real.sin (a * s) := by
  ext s; simpa [mul_assoc, mul_comm, mul_left_comm] using
    (((Real.hasDerivAt_cos (a * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul a)).const_mul c).deriv

private lemma deriv_mul_sin_linear (c a : ℝ) :
    deriv (fun s : ℝ ↦ c * Real.sin (a * s)) = fun s : ℝ ↦ (c * a) * Real.cos (a * s) := by
  ext s; simpa [mul_assoc, mul_comm, mul_left_comm] using
    (((Real.hasDerivAt_sin (a * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul a)).const_mul c).deriv

private lemma periodic_beamPartialSum_x (M : ℕ) (t : ℝ) :
    Function.Periodic (fun y : ℝ ↦ beamPartialSum M t y) (2 * Real.pi) := fun y ↦ by
  simp only [beamPartialSum_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (2 * (n : ℝ) + 1) * (y + 2 * Real.pi) =
      (2 * (n : ℝ) + 1) * y + ((2 * n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  simp only [beamTermI_apply, beamTermII_apply, harg, Real.sin_add_nat_mul_two_pi]

private lemma iteratedDeriv_eq_of_periodic {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (j : ℕ) : iteratedDeriv j f 0 = iteratedDeriv j f (2 * Real.pi) := by
  have hcomp := congrFun (iteratedDeriv_comp_add_const (n := j) (f := f) (s := 2 * Real.pi)) 0
  rwa [zero_add, show (fun y : ℝ ↦ f (y + 2 * Real.pi)) = f from funext hper] at hcomp

/-- `beamPartialSum M` is smooth in `t` and `x`, satisfies $u_{tt} + u_{xxxx} = 0$, and satisfies
all $2\pi$-periodic boundary conditions on $[0, 2\pi]$. -/
theorem beamPartialSum_pde_periodic (M : ℕ) (t x : ℝ) :
    (ContDiff ℝ ⊤ fun s ↦ beamPartialSum M s x) ∧
    (ContDiff ℝ ⊤ fun y ↦ beamPartialSum M t y) ∧
    (iteratedDeriv 2 (fun s ↦ beamPartialSum M s x) t +
      iteratedDeriv 4 (fun y ↦ beamPartialSum M t y) x = 0) ∧
    (∀ j : ℕ, iteratedDeriv j (fun y ↦ beamPartialSum M t y) 0 =
      iteratedDeriv j (fun y ↦ beamPartialSum M t y) (2 * Real.pi)) ∧
    (∀ j : ℕ, iteratedDeriv j (fun y ↦ deriv (fun s ↦ beamPartialSum M s y) t) 0 =
      iteratedDeriv j (fun y ↦ deriv (fun s ↦ beamPartialSum M s y) t) (2 * Real.pi)) := by
  have h_t (n : ℕ) : ContDiff ℝ ⊤ fun s ↦ beamTermI s x n + beamTermII s x n := by
    simp only [beamTermI_apply, beamTermII_apply]; fun_prop
  have h_x (n : ℕ) : ContDiff ℝ ⊤ fun y ↦ beamTermI t y n + beamTermII t y n := by
    simp only [beamTermI_apply, beamTermII_apply]; fun_prop
  refine ⟨by simpa [beamPartialSum_apply] using ContDiff.sum fun n _ ↦ h_t n,
    by simpa [beamPartialSum_apply] using ContDiff.sum fun n _ ↦ h_x n, ?_,
    fun j ↦ iteratedDeriv_eq_of_periodic (periodic_beamPartialSum_x M t) j,
    fun j ↦ iteratedDeriv_eq_of_periodic (fun y ↦ by
      rw [show (fun s ↦ beamPartialSum M s (y + 2 * Real.pi)) = fun s ↦ beamPartialSum M s y from
        funext fun s ↦ periodic_beamPartialSum_x M s y]) j⟩
  rw [show (fun s ↦ beamPartialSum M s x) = ∑ n ∈ Finset.range M, fun s ↦
        beamTermI s x n + beamTermII s x n from funext fun s ↦ by simp [beamPartialSum_apply],
    show (fun y ↦ beamPartialSum M t y) = ∑ n ∈ Finset.range M, fun y ↦
        beamTermI t y n + beamTermII t y n from funext fun y ↦ by simp [beamPartialSum_apply],
    iteratedDeriv_sum fun n _ ↦ ((h_t n).of_le le_top).contDiffAt,
    iteratedDeriv_sum fun n _ ↦ ((h_x n).of_le le_top).contDiffAt, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  let m : ℝ := (2 * n + 1 : ℕ)
  have hm : (2 * (n : ℝ) + 1) = m := by dsimp [m]; push_cast; ring
  change iteratedDeriv 2 ((fun s ↦ beamTermI s x n) + fun s ↦ beamTermII s x n) t +
    iteratedDeriv 4 ((fun y ↦ beamTermI t y n) + fun y ↦ beamTermII t y n) x = 0
  rw [show (fun s ↦ beamTermI s x n) = fun s ↦ (-(4 / Real.pi) / m * Real.sin (m * x)) *
        Real.cos (m ^ 2 * s) from funext fun s ↦ by simp only [beamTermI_apply, hm]; ring,
    show (fun s ↦ beamTermII s x n) = fun s ↦ (-(4 / Real.pi) / m ^ 3 * Real.sin (m * x)) *
        Real.sin (m ^ 2 * s) from funext fun s ↦ by simp only [beamTermII_apply, hm]; ring,
    show (fun y ↦ beamTermI t y n) = fun y ↦ (-(4 / Real.pi) * (Real.cos (m ^ 2 * t) / m)) *
        Real.sin (m * y) from funext fun y ↦ by simp only [beamTermI_apply, hm]; ring,
    show (fun y ↦ beamTermII t y n) = fun y ↦ (-(4 / Real.pi) * Real.sin (m ^ 2 * t) / m ^ 3) *
        Real.sin (m * y) from funext fun y ↦ by simp only [beamTermII_apply, hm]; ring,
    iteratedDeriv_add (by fun_prop : ContDiff ℝ 2 _).contDiffAt
      (by fun_prop : ContDiff ℝ 2 _).contDiffAt,
    iteratedDeriv_add (by fun_prop : ContDiff ℝ 4 _).contDiffAt
      (by fun_prop : ContDiff ℝ 4 _).contDiffAt]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_mul_cos_linear, deriv_mul_sin_linear]
  ring

private lemma symmFourierPartialSum_stepDatum_eq (M : ℕ) (x : ℝ) :
    symmFourierPartialSum (periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ))) (2 * M) x =
      ((∑ n ∈ Finset.range M, beamTermI 0 x n : ℝ) : ℂ) := by
  have hev (m : ℤ) : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (2 * m) = 0 := by
    rw [periodicFourierCoeff_stepDatum]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by omega⟩ h
  have hodd (m : ℤ) : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (2 * m + 1) =
      2 * Complex.I / (Real.pi * ((2 * m + 1 : ℤ) : ℂ)) := by
    rw [periodicFourierCoeff_stepDatum]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨m, rfl⟩)
  induction M with
  | zero => simp [symmFourierPartialSum_apply, periodicFourierCoeff_stepDatum]
  | succ M ih =>
      rw [Finset.sum_range_succ, Complex.ofReal_add, ← ih]; simp only [symmFourierPartialSum_apply]
      have hset : Finset.Icc (-((2 * (M + 1) : ℕ) : ℤ)) ((2 * (M + 1) : ℕ) : ℤ) =
          insert (2 * (M + 1 : ℤ)) (insert (2 * (-(M + 1 : ℤ))) (insert (2 * (M : ℤ) + 1)
            (insert (-(2 * (M : ℤ) + 1))
              (Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ))))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset]
      repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
      rw [hev, hev, hodd, show -(2 * (M : ℤ) + 1) = 2 * (-(M : ℤ) - 1) + 1 by ring, hodd]
      simp only [zero_mul, zero_add]
      let mC : ℂ := 2 * (M : ℂ) + 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hmC : mC ≠ 0 := by dsimp [mC]; exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
      rw [show ((2 * (M : ℤ) + 1 : ℤ) : ℂ) = mC by dsimp [mC]; push_cast; rfl,
        show ((2 * (-(M : ℤ) - 1) + 1 : ℤ) : ℂ) = -mC by dsimp [mC]; push_cast; ring]
      have hdiff : (2 * Complex.I / (Real.pi * mC)) * Complex.exp (Complex.I * mC * (x : ℂ)) +
          (2 * Complex.I / (Real.pi * -mC)) * Complex.exp (Complex.I * -mC * (x : ℂ)) =
          (beamTermI 0 x M : ℂ) := by
        rw [show Complex.I * mC * (x : ℂ) = (mC * (x : ℂ)) * Complex.I by ring,
          show Complex.I * -mC * (x : ℂ) = (-(mC * (x : ℂ))) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        simp only [beamTermI_apply, mul_zero, Real.cos_zero]
        push_cast; rw [show (2 * (M : ℂ) + 1) = mC from rfl]; field_simp [hpi, hmC]
        linear_combination (4 * Complex.sin (mC * (x : ℂ))) * Complex.I_sq
      linear_combination hdiff

private lemma continuousAt_stepDatum_of_ne_int_mul_pi {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ (m : ℝ) * Real.pi) : ContinuousAt (fun y : ℝ ↦ (stepDatum y : ℂ)) x := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋; let x' : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hx0 : 0 ≤ x' := by
    linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))]
  have hx2pi : x' < 2 * Real.pi := by
    linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]
  have hloc (a b c : ℝ) (ha : a < x') (hb : x' < b) (hc : ∀ y ∈ Set.Ioo a b, stepDatum y = c) :
      ContinuousAt (fun y : ℝ ↦ (stepDatum y : ℂ)) x := by
    have hev : (fun y : ℝ ↦ (stepDatum y : ℂ)) =ᶠ[𝓝 x] fun _ ↦ (c : ℂ) := by
      filter_upwards [(isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
        ⟨ha, hb⟩] with y hy
      rw [← show stepDatum (y - (k : ℝ) * (2 * Real.pi)) = stepDatum y from by
        simpa [zsmul_eq_mul] using periodic_stepDatum.sub_zsmul_eq k (x := y),
        hc _ (by simpa using hy)]
    exact continuousAt_const.congr hev.symm
  have hx_ne_pi : x' ≠ Real.pi :=
    fun hpi ↦ hx (2 * k + 1) (by dsimp [x'] at hpi; push_cast; linarith)
  rcases lt_or_gt_of_ne hx_ne_pi with hlt | hgt
  · have hx_ne0 : x' ≠ 0 := fun h0 ↦ hx (2 * k) (by dsimp [x'] at h0; push_cast; linarith)
    exact hloc 0 Real.pi (-1) (lt_of_le_of_ne hx0 hx_ne0.symm) hlt
      fun _ hy ↦ stepDatum_of_mem_Ico_zero_pi ⟨hy.1.le, hy.2⟩
  · exact hloc Real.pi (2 * Real.pi) 1 hgt hx2pi
      fun _ hy ↦ stepDatum_of_mem_Ico_pi_two_pi ⟨hy.1.le, hy.2⟩

/-- At $t = 0$, `beamII 0 x = 0`, partial sums of `beamTermI` and `beamDtPartialSum M 0 x` match the
Fourier series of `stepDatum` and converge to `dirichletMidpoint` (and `stepDatum x` off
$\mathbb{Z}\pi$). -/
theorem lemma_beam_solut_initial (x : ℝ) :
    beamII 0 x = 0 ∧
    (∀ M : ℕ, (∑ n ∈ Finset.range M, beamTermI 0 x n) =
      (symmFourierPartialSum (periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)))
        (2 * M) x).re) ∧
    HasOneSidedSum (fun n ↦ beamTermI 0 x n + beamTermII 0 x n)
      (dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x).re ∧
    ((∀ m : ℤ, x ≠ (m : ℝ) * Real.pi) →
      HasOneSidedSum (fun n ↦ beamTermI 0 x n + beamTermII 0 x n) (stepDatum x)) ∧
    (∀ M : ℕ, beamDtPartialSum M 0 x =
      ∑ n ∈ Finset.range M,
        -(4 / Real.pi) * (Real.sin ((2 * n + 1 : ℝ) * x) / (2 * n + 1 : ℝ))) ∧
    Tendsto (fun M ↦ beamDtPartialSum M 0 x) atTop
      (𝓝 (dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x).re) ∧
    ((∀ m : ℤ, x ≠ (m : ℝ) * Real.pi) →
      Tendsto (fun M ↦ beamDtPartialSum M 0 x) atTop (𝓝 (stepDatum x))) := by
  have hpart (M : ℕ) : (∑ n ∈ Finset.range M, beamTermI 0 x n) =
      (symmFourierPartialSum (periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)))
        (2 * M) x).re := by rw [symmFourierPartialSum_stepDatum_eq, Complex.ofReal_re]
  have htend_four : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, beamTermI 0 x n) atTop
      (𝓝 (dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x).re) := by
    have hdj := (hasSymmFourierSum_iff _ _ _).mp (hasSymmFourierSum_periodicFourierCoeff
      (fun y ↦ by simp [periodic_stepDatum y]) boundedVariationOn_complex_stepDatum x)
    exact (Complex.continuous_re.continuousAt.tendsto.comp (hdj.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩))).congr fun M ↦ (hpart M).symm
  have hdt (M : ℕ) : beamDtPartialSum M 0 x = ∑ n ∈ Finset.range M,
      -(4 / Real.pi) * (Real.sin ((2 * n + 1 : ℝ) * x) / (2 * n + 1 : ℝ)) := by
    rw [beamDtPartialSum_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m : ℝ := (2 * n + 1 : ℕ)
    have hm : (2 * (n : ℝ) + 1) = m := by dsimp [m]; push_cast; ring
    have hm_ne : m ≠ 0 := by dsimp [m]; positivity
    have h1 : (fun s ↦ beamTermI s x n) = fun s ↦
        (-(4 / Real.pi) / m * Real.sin (m * x)) * Real.cos (m ^ 2 * s) :=
      funext fun s ↦ by simp only [beamTermI_apply, hm]; ring
    have h2 : (fun s ↦ beamTermII s x n) = fun s ↦
        (-(4 / Real.pi) / m ^ 3 * Real.sin (m * x)) * Real.sin (m ^ 2 * s) :=
      funext fun s ↦ by simp only [beamTermII_apply, hm]; ring
    rw [show (fun s ↦ beamTermI s x n + beamTermII s x n) = (fun s ↦ beamTermI s x n) +
        fun s ↦ beamTermII s x n from rfl, deriv_add (by rw [h1]; fun_prop)
        (by rw [h2]; fun_prop), h1, h2, deriv_mul_cos_linear, deriv_mul_sin_linear]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add, hm]; field_simp [hm_ne]
  have hsum_init : HasOneSidedSum (fun n ↦ beamTermI 0 x n + beamTermII 0 x n)
      (dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x).re := (hasOneSidedSum_iff _ _).mpr <|
    htend_four.congr fun M ↦ Finset.sum_congr rfl fun n _ ↦ by simp [beamTermII_apply]
  have hdt_tend : Tendsto (fun M ↦ beamDtPartialSum M 0 x) atTop
      (𝓝 (dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x).re) := htend_four.congr fun M ↦ by
    rw [hdt M]; exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [beamTermI_apply, mul_zero, Real.cos_zero]; ring
  have hmid (hx : ∀ m : ℤ, x ≠ (m : ℝ) * Real.pi) :
      (dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x).re = stepDatum x := by
    rw [dirichletMidpoint_of_continuousAt (continuousAt_stepDatum_of_ne_int_mul_pi hx),
      Complex.ofReal_re]
  exact ⟨by simp [beamII_apply, beamTermII_apply], hpart, hsum_init,
    fun hx ↦ hmid hx ▸ hsum_init, hdt, hdt_tend, fun hx ↦ hmid hx ▸ hdt_tend⟩

/-- At $t_k^0 = \pi (2k + 1) / 2$, every mode of $\mathrm{I}$ vanishes. -/
theorem beamTermI_pi_mul_odd_div_two (k : ℕ) (x : ℝ) (n : ℕ) :
    beamTermI (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2) x n = 0 := by
  have hcos0 : Real.cos (Real.pi / 2 + (k : ℝ) * Real.pi) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, neg_zero]
  rw [beamTermI_apply, show ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2) =
      (Real.pi / 2 + (k : ℝ) * Real.pi) + (((n ^ 2 + n) * (2 * k + 1) : ℕ) : ℝ) * (2 * Real.pi)
      by push_cast; ring, Real.cos_add_nat_mul_two_pi, hcos0]
  simp

/-! ### 2. Piecewise Primitives $F$ and $H$, and Disproof of Printed `(2.13)` -/

private lemma intervalIntegrable_boxSum (q : ℕ) (b : ℕ → ℝ) (u v : ℝ) :
    IntervalIntegrable (fun z ↦ ∑ j ∈ Finset.range (2 * q), b j * boxFun j q z) volume u v := by
  let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * q), b j * boxFun j q z
  have hg_meas : Measurable g := Finset.measurable_sum _ fun j _ ↦ by
    refine Measurable.const_mul ?_ _; simp only [boxFun_def]
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_Ici.inter measurableSet_Iio))
      measurable_const measurable_const
  have hg_int (a c : ℝ) (hac : a ≤ c) : IntervalIntegrable g volume a c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hg_meas.aestronglyMeasurable
      (M := ∑ j ∈ Finset.range (2 * q), |b j|) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _; rw [abs_mul, boxFun_apply]; split_ifs <;> simp [abs_nonneg]
  exact (le_total u v).elim (hg_int u v) fun hvu ↦ (hg_int v u hvu).symm

private lemma beamFIntegral_sub_step {q j : ℕ} (hj : j < 2 * q) (b : ℕ → ℝ) {y : ℝ}
    (hy1 : Real.pi * (j : ℝ) / (q : ℝ) ≤ y) (hy2 : y ≤ Real.pi * ((j : ℝ) + 1) / (q : ℝ)) :
    beamFIntegral q b y = beamFIntegral q b (Real.pi * (j : ℝ) / (q : ℝ)) +
      b j * (y - Real.pi * (j : ℝ) / (q : ℝ)) := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_boxSum q b 0 (Real.pi * (j : ℝ) / (q : ℝ)))
    (intervalIntegrable_boxSum q b (Real.pi * (j : ℝ) / (q : ℝ)) y)
  have hne : ∀ᵐ z ∂volume, z ≠ y :=
    ae_iff.mpr (by rw [show {z : ℝ | ¬z ≠ y} = {y} by ext; simp]; exact measure_singleton y)
  have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (Real.pi * (j : ℝ) / (q : ℝ)) y →
      (∑ m ∈ Finset.range (2 * q), b m * boxFun m q z) = b j := by
    rw [Set.uIoc_of_le hy1]; filter_upwards [hne] with z hzy hz
    exact sum_mul_boxFun_eq hj b ⟨hz.1.le, (lt_of_le_of_ne hz.2 hzy).trans_le hy2⟩
  rw [beamFIntegral_apply, ← hadj, ← beamFIntegral_apply, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm _ (b j)]

private lemma beamFIntegral_node {q j : ℕ} (hq : 0 < q) (hj : j ≤ 2 * q) (b : ℕ → ℝ) :
    beamFIntegral q b (Real.pi * (j : ℝ) / (q : ℝ)) =
      (Real.pi / (q : ℝ)) * ∑ m ∈ Finset.range j, b m := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  induction j with
  | zero => simp [beamFIntegral_apply]
  | succ j ih =>
      rw [Nat.cast_succ, beamFIntegral_sub_step (by omega) b (div_le_div_of_nonneg_right
        (by nlinarith [Real.pi_pos]) hqR.le) le_rfl, ih (by omega), Finset.sum_range_succ,
        mul_add _ _ (b j)]
      congr 1; field_simp [hqR.ne']; ring

/-- Closed-form branch formula for $F(y)$ (`fkoqy.tex:398-403`) on $[\pi j / q, \pi (j + 1) / q]$
for $0 \le j < 2q$. -/
theorem beamFIntegral_eq_branch {q j : ℕ} (hq : 0 < q) (hj : j < 2 * q) (b : ℕ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    beamFIntegral q b y = b j * y + (Real.pi / (q : ℝ)) * (∑ m ∈ Finset.range j, b m) -
      (Real.pi / (q : ℝ)) * (j : ℝ) * b j := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [beamFIntegral_sub_step hj b hy.1 hy.2, beamFIntegral_node hq hj.le b]
  field_simp [hqR.ne']; ring

private lemma continuous_beamFIntegral (q : ℕ) (b : ℕ → ℝ) : Continuous (beamFIntegral q b) := by
  simpa only [beamFIntegral_def] using
    intervalIntegral.continuous_primitive (intervalIntegrable_boxSum q b) 0

private lemma integral_beamFIntegral_subinterval {q j : ℕ} (hq : 0 < q) (hj : j < 2 * q)
    (b : ℕ → ℝ) {x : ℝ} (hx1 : Real.pi * (j : ℝ) / (q : ℝ) ≤ x)
    (hx2 : x ≤ Real.pi * ((j : ℝ) + 1) / (q : ℝ)) :
    ∫ y in (Real.pi * (j : ℝ) / (q : ℝ))..x, beamFIntegral q b y =
      (1 / 2 : ℝ) * b j * (x ^ 2 - (Real.pi * (j : ℝ) / (q : ℝ)) ^ 2) +
        beamHLinearCoeff q b j * (x - Real.pi * (j : ℝ) / (q : ℝ)) := by
  have hcongr : ∀ y ∈ Set.uIcc (Real.pi * (j : ℝ) / (q : ℝ)) x,
      beamFIntegral q b y = b j * y + beamHLinearCoeff q b j := fun y hy ↦ by
    rw [Set.uIcc_of_le hx1] at hy
    rw [beamFIntegral_eq_branch hq hj b ⟨hy.1, hy.2.trans hx2⟩, beamHLinearCoeff_apply]; ring
  have hderiv : ∀ y ∈ Set.uIcc (Real.pi * (j : ℝ) / (q : ℝ)) x,
      HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * b j * z ^ 2 + beamHLinearCoeff q b j * z)
        (b j * y + beamHLinearCoeff q b j) y := fun y _ ↦
    (((hasDerivAt_pow 2 y).const_mul ((1 / 2 : ℝ) * b j)).add
      ((hasDerivAt_id y).const_mul (beamHLinearCoeff q b j))).congr_deriv (by ring)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun y : ℝ ↦
      b j * y + beamHLinearCoeff q b j).intervalIntegrable _ _)]; ring

private lemma beamHIntegral_node {q j : ℕ} (hq : 0 < q) (hj : j ≤ 2 * q) (b : ℕ → ℝ) :
    beamHIntegral q b (Real.pi * (j : ℝ) / (q : ℝ)) = (Real.pi ^ 2 / (q : ℝ) ^ 2) *
      ∑ m ∈ Finset.range j, ((∑ i ∈ Finset.range m, b i) + b m / 2) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  induction j with
  | zero => simp [beamHIntegral_apply]
  | succ j ih =>
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_beamFIntegral q b).intervalIntegrable (μ := volume) 0
          (Real.pi * (j : ℝ) / (q : ℝ)))
        ((continuous_beamFIntegral q b).intervalIntegrable (μ := volume)
          (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ)))
      rw [beamHIntegral_apply, Nat.cast_succ, ← hadj, ← beamHIntegral_apply, ih (by omega),
        Finset.sum_range_succ, mul_add _ _ ((∑ i ∈ Finset.range j, b i) + b j / 2),
        integral_beamFIntegral_subinterval hq (by omega) b (div_le_div_of_nonneg_right
          (by nlinarith [Real.pi_pos]) hqR.le) le_rfl, beamHLinearCoeff_apply]
      congr 1; field_simp [hqR.ne']; ring

/-- Branch formula for $H(x) = \int_0^x F(y)\,dy$ on $[\pi j / q, \pi (j + 1) / q]$ for
$0 \le j < 2q$. -/
theorem beamHIntegral_eq_branch {q j : ℕ} (hq : 0 < q) (hj : j < 2 * q) (b : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    beamHIntegral q b x = if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
      else (1 / 2 : ℝ) * b j * x ^ 2 + beamHLinearCoeff q b j * x + beamHConstCoeff q b j := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_beamFIntegral q b).intervalIntegrable (μ := volume) 0
      (Real.pi * (j : ℝ) / (q : ℝ)))
    ((continuous_beamFIntegral q b).intervalIntegrable (μ := volume)
      (Real.pi * (j : ℝ) / (q : ℝ)) x)
  rw [beamHIntegral_apply, ← hadj, ← beamHIntegral_apply, beamHIntegral_node hq hj.le b,
    integral_beamFIntegral_subinterval hq hj b hx.1 hx.2]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [beamHLinearCoeff_apply]
  · have hIco : ∑ m ∈ Finset.range j, ((∑ i ∈ Finset.range m, b i) + b m / 2) =
        b 0 / 2 + ∑ m ∈ Finset.Ico 1 j, ((∑ i ∈ Finset.range m, b i) + b m / 2) := by
      simpa [add_comm] using Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hj0)
        (fun m ↦ (∑ i ∈ Finset.range m, b i) + b m / 2)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0, hIco, beamHConstCoeff_apply,
      beamHLinearCoeff_apply]; field_simp [hqR.ne']; ring

/-- On $[\pi / q, 2\pi / q]$, `beamHIntegral` matches the special `j = 1` branch formula at
`fkoqy.tex:410`. -/
theorem beamHIntegral_branch_one {q : ℕ} (hq : 0 < q) (b : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / (q : ℝ)) (2 * Real.pi / (q : ℝ))) :
    beamHIntegral q b x = (1 / 2 : ℝ) * b 1 * x ^ 2 + (Real.pi / (q : ℝ)) * (b 0 - b 1) * x +
      (Real.pi ^ 2 / (2 * (q : ℝ) ^ 2)) * (b 1 - b 0) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [beamHIntegral_eq_branch hq (by omega : 1 < 2 * q) b ⟨by simpa using hx.1, by
    rw [show Real.pi * (((1 : ℕ) : ℝ) + 1) / (q : ℝ) = 2 * Real.pi / (q : ℝ) by ring]; exact hx.2⟩]
  simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, beamHLinearCoeff_apply, beamHConstCoeff_apply,
    Finset.range_one, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, zero_add, one_pow,
    one_mul]
  field_simp [hqR.ne']; ring

private lemma mem_Ico_floor_subinterval {q : ℕ} (hq : 0 < q) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (2 * Real.pi)) : ⌊x * (q : ℝ) / Real.pi⌋₊ < 2 * q ∧
      x ∈ Set.Ico (Real.pi * (⌊x * (q : ℝ) / Real.pi⌋₊ : ℝ) / (q : ℝ))
        (Real.pi * ((⌊x * (q : ℝ) / Real.pi⌋₊ : ℝ) + 1) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnn : 0 ≤ x * (q : ℝ) / Real.pi := div_nonneg (mul_nonneg hx.1 hqR.le) Real.pi_pos.le
  refine ⟨(Nat.floor_lt hnn).mpr ((div_lt_iff₀ Real.pi_pos).mpr (by push_cast; nlinarith [hx.2])),
    (div_le_iff₀ hqR).mpr (by linarith [(le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hnn)]),
    (lt_div_iff₀ hqR).mpr
      (by linarith [(div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (x * (q : ℝ) / Real.pi))])⟩

/-- For every `0 < q`, `b : ℕ → ℝ`, and `x ∈ [0, 2π]`, `beamHIntegral q b x = beamH q b x`. -/
theorem beamHIntegral_eq_beamH {q : ℕ} (hq : 0 < q) (b : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) : beamHIntegral q b x = beamH q b x := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have hmem : 2 * Real.pi ∈ Set.Icc (Real.pi * ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ))
        (Real.pi * (((2 * q - 1 : ℕ) : ℝ) + 1) / (q : ℝ)) := by
      rw [show ((2 * q - 1 : ℕ) : ℝ) + 1 = 2 * (q : ℝ) by
        exact_mod_cast (show 2 * q - 1 + 1 = 2 * q by omega)]
      refine ⟨(div_le_iff₀ hqR).mpr ?_, by rw [show Real.pi * (2 * (q : ℝ)) / (q : ℝ) =
        2 * Real.pi by field_simp [hqR.ne']]⟩
      have : ((2 * q - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : 2 * q - 1 ≤ 2 * q)
      nlinarith [Real.pi_pos]
    rw [beamHIntegral_eq_branch hq (by omega : 2 * q - 1 < 2 * q) b hmem, beamH_apply,
      beamBranchIndex_two_pi hq]
  · obtain ⟨hj_lt, hx_mem⟩ := mem_Ico_floor_subinterval hq ⟨hx.1, hx_lt⟩
    rw [beamHIntegral_eq_branch hq hj_lt b ⟨hx_mem.1, hx_mem.2.le⟩, beamH_apply,
      beamBranchIndex_of_mem_Ico hj_lt hx_mem]

private lemma stepSinEvenCoeff_2_1_2 (j₀ : ℕ) (hj₀ : j₀ < 3) :
    stepSinEvenCoeff 2 1 2 j₀ = if j₀ ≤ 1 then -1 else 1 := by
  have hpow (m : ℕ) : Complex.exp (Complex.I * Real.pi * m / 2) = Complex.I ^ m := by
    rw [show Complex.I * Real.pi * m / 2 = (m : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_mul_I]; simp
  have hterm (j : ℕ) : ((2 * (2 : ℂ))⁻¹ * ∑ r ∈ Finset.range (2 * 2),
        (Real.sin ((r : ℝ) ^ 2 * (Real.pi * 1 / 2)) : ℂ) *
          Complex.exp (Complex.I * Real.pi * j * r / 2)) =
      (4 : ℂ)⁻¹ * (Complex.I ^ j + Complex.I ^ (3 * j)) := by
    rw [show 2 * 2 = 4 by rfl]; simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show Real.sin ((2 : ℝ) ^ 2 * (Real.pi * 1 / 2)) = 0 by
        rw [show (2 : ℝ) ^ 2 * (Real.pi * 1 / 2) = 2 * Real.pi by ring]; simp,
      show Real.sin ((3 : ℝ) ^ 2 * (Real.pi * 1 / 2)) = 1 by
        rw [show (3 : ℝ) ^ 2 * (Real.pi * 1 / 2) = Real.pi / 2 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_nat_mul_two_pi]; simp]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, Real.sin_zero, Complex.ofReal_zero,
      zero_add, one_pow, one_mul, mul_one, Real.sin_pi_div_two, Complex.ofReal_one, add_zero]
    rw [show Complex.I * Real.pi * j * 3 / 2 = Complex.I * Real.pi * ((3 * j : ℕ) : ℂ) / 2 by
      push_cast; ring, hpow j, hpow (3 * j)]; norm_num
  rw [stepSinEvenCoeff_apply]; simp only [Nat.cast_one, Nat.cast_ofNat]; simp_rw [hterm]
  rw [show 2 * 2 = 4 by rfl]; simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 by omega with rfl | rfl | rfl <;>
    simp [pow_succ] <;> norm_num

private lemma beamHLiteral_ne_helper (j : ℕ) (hj : j = 1 ∨ j = 2) {x : ℝ}
    (hx : x = ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 4) :
    beamHLiteral 2 (stepSinEvenCoeff 2 1 2) x ≠
      beamHIntegral 2 (stepSinEvenCoeff 2 1 2) x := by
  subst hx
  rcases hj with rfl | rfl
  · have hx_Icc : ((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 4 ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by positivity, by norm_num; linarith [Real.pi_pos]⟩
    have hx_Ico : ((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 4 ∈
        Set.Ico (Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
          (Real.pi * (((1 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) :=
      ⟨by norm_num; linarith [Real.pi_pos], by norm_num; linarith [Real.pi_pos]⟩
    rw [beamHIntegral_eq_beamH (by decide : 0 < 2) _ hx_Icc, beamHLiteral_apply, beamH_apply,
      beamBranchIndex_of_mem_Ico (by decide : 1 < 2 * 2) hx_Ico]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    intro heq
    have hlin : beamHLiteralLinearCoeff 2 (stepSinEvenCoeff 2 1 2) 1 *
        (((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 4) =
        beamHLinearCoeff 2 (stepSinEvenCoeff 2 1 2) 1 *
          (((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 4) := by linarith
    simp only [beamHLiteralLinearCoeff_apply, beamHLinearCoeff_apply, Finset.range_one,
      Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, one_mul,
      Nat.cast_ofNat] at hlin
    rw [stepSinEvenCoeff_2_1_2 0 (by decide), stepSinEvenCoeff_2_1_2 1 (by decide)] at hlin
    norm_num at hlin
  · have hx_Icc : ((2 * 2 + 1 : ℕ) : ℝ) * Real.pi / 4 ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by positivity, by norm_num; linarith [Real.pi_pos]⟩
    have hx_Ico : ((2 * 2 + 1 : ℕ) : ℝ) * Real.pi / 4 ∈
        Set.Ico (Real.pi * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
          (Real.pi * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) :=
      ⟨by norm_num; linarith [Real.pi_pos], by norm_num; linarith [Real.pi_pos]⟩
    rw [beamHIntegral_eq_beamH (by decide : 0 < 2) _ hx_Icc, beamHLiteral_apply, beamH_apply,
      beamBranchIndex_of_mem_Ico (by decide : 2 < 2 * 2) hx_Ico]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    intro heq
    have hlin : beamHLiteralLinearCoeff 2 (stepSinEvenCoeff 2 1 2) 2 *
        (((2 * 2 + 1 : ℕ) : ℝ) * Real.pi / 4) =
        beamHLinearCoeff 2 (stepSinEvenCoeff 2 1 2) 2 *
          (((2 * 2 + 1 : ℕ) : ℝ) * Real.pi / 4) := by linarith
    simp only [beamHLiteralLinearCoeff_apply, beamHLinearCoeff_apply, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
      one_mul, sub_self, add_zero, Nat.cast_ofNat] at hlin
    rw [stepSinEvenCoeff_2_1_2 0 (by decide), stepSinEvenCoeff_2_1_2 1 (by decide),
      stepSinEvenCoeff_2_1_2 2 (by decide)] at hlin
    norm_num at hlin

/-- Concrete counterexample to the literal printed $h_1$ formula at `j = 1`
($q = 2, p = 1, x = 3\pi/4$). -/
theorem beamHLiteral_ne_beamHIntegral_j1 :
    beamHLiteral 2 (stepSinEvenCoeff 2 1 2) (3 * Real.pi / 4) ≠
      beamHIntegral 2 (stepSinEvenCoeff 2 1 2) (3 * Real.pi / 4) :=
  beamHLiteral_ne_helper 1 (.inl rfl) (by norm_num)

/-- Concrete counterexample to the literal printed $h_1$ formula strictly past the `j = 1` branch,
at `j = 2` ($q = 2, p = 1, x = 5\pi/4$). -/
theorem beamHLiteral_ne_beamHIntegral_j2 :
    beamHLiteral 2 (stepSinEvenCoeff 2 1 2) (5 * Real.pi / 4) ≠
      beamHIntegral 2 (stepSinEvenCoeff 2 1 2) (5 * Real.pi / 4) :=
  beamHLiteral_ne_helper 2 (.inr rfl) (by norm_num)

/-! ### 3. Equations `(2.11)`–`(2.12)`, Theorem 2.6, and $C^1$ Regularity -/

/-- Representation of `beamTermII t x n` as a double integral of the order-1 sine mode plus a linear
slope term. -/
theorem beamTermII_eq_double_integral (n : ℕ) (t x : ℝ) :
    beamTermII t x n = -(∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / (2 * n + 1 : ℝ)) *
          Real.sin ((2 * n + 1 : ℝ) * z)) +
      -(4 / Real.pi) * (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) /
        ((2 * n + 1 : ℕ) : ℝ) ^ 2) * x := by
  let m : ℝ := (2 * n + 1 : ℕ)
  have hm : (2 * (n : ℝ) + 1) = m := by dsimp [m]; push_cast; ring
  have hm_ne : m ≠ 0 := by dsimp [m]; positivity
  have hfun : (fun y : ℝ ↦ ∫ z in (0 : ℝ)..y, -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / (2 * n + 1 : ℝ)) *
          Real.sin ((2 * n + 1 : ℝ) * z)) =
      fun y : ℝ ↦ -(4 / Real.pi) * (Real.sin (m ^ 2 * t) / m ^ 2) * (1 - Real.cos (m * y)) := by
    ext y; have hcomp := intervalIntegral.integral_comp_mul_left Real.sin hm_ne (a := 0) (b := y)
    rw [mul_zero, integral_sin, Real.cos_zero] at hcomp
    simp only [hm, show ((2 * n + 1 : ℕ) : ℝ) = m from rfl]
    rw [intervalIntegral.integral_const_mul, hcomp, smul_eq_mul]; field_simp [hm_ne]
  have hcomp_cos := intervalIntegral.integral_comp_mul_left Real.cos hm_ne (a := 0) (b := x)
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero] at hcomp_cos
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const ((by fun_prop :
        Continuous fun y : ℝ ↦ Real.cos (m * y)).intervalIntegrable (μ := volume) 0 x),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hcomp_cos, smul_eq_mul,
    beamTermII_apply]
  simp only [hm, show ((2 * n + 1 : ℕ) : ℝ) = m from rfl]; field_simp [hm_ne]; ring

/-- At rational time $t^* = \pi p / q$ ($0 < q$) and for every $x \in [0, 2\pi]$,
$\mathrm{II}(t^*, x) = -H(x) + C(t^*) x$. -/
theorem beamII_eq_sub_beamHIntegral_add_slope (p : ℕ) {q : ℕ} (hq : 0 < q) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    beamII (Real.pi * (p : ℝ) / (q : ℝ)) x =
      -beamHIntegral q (stepSinEvenCoeff 2 p q) x +
        beamSlopeC (Real.pi * (p : ℝ) / (q : ℝ)) * x := by
  let t : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
  let f : ℕ → ℝ → ℝ := fun n z ↦ -(4 / Real.pi) *
    (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / (2 * n + 1 : ℝ)) * Real.sin ((2 * n + 1 : ℝ) * z)
  let S : ℕ → ℝ → ℝ := fun M z ↦ ∑ n ∈ Finset.range M, f n z
  let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * q), stepSinEvenCoeff 2 p q j * boxFun j q z
  obtain ⟨B, hB⟩ := exists_bound_partialSum_stepSinEven (by decide : 1 ≤ 2) even_two p hq
  have hf_cont (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  have hS_cont (M : ℕ) : Continuous (S M) := by dsimp [S]; fun_prop
  have hpart (M : ℕ) : ∑ n ∈ Finset.range M, beamTermII t x n =
      -(∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, S M z) + (-(4 / Real.pi) *
        ∑ n ∈ Finset.range M,
          Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) * x := by
    rw [Finset.sum_congr rfl fun n _ ↦ beamTermII_eq_double_integral n t x,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg Neg.neg ?_) (by rw [Finset.mul_sum, Finset.sum_mul])
    rw [← intervalIntegral.integral_finsetSum fun n _ ↦ (intervalIntegral.continuous_primitive
      (fun a b ↦ (hf_cont n).intervalIntegrable a b) 0).intervalIntegrable 0 x]
    exact intervalIntegral.integral_congr fun y _ ↦
      (intervalIntegral.integral_finsetSum (fun n _ ↦ (hf_cont n).intervalIntegrable 0 y)).symm
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hae_lim_all : ∀ᵐ z ∂volume, z ∈ Set.Ioc 0 (2 * Real.pi) →
      Tendsto (fun M ↦ S M z) atTop (𝓝 (g z)) := by
    let P : Set ℝ :=
      ↑((Finset.range (2 * q + 1)).image (fun j : ℕ ↦ Real.pi * (j : ℝ) / (q : ℝ)))
    have hae_not : ∀ᵐ z ∂volume, z ∉ P := mem_ae_iff.mpr
      (by simpa [Set.compl_ofPred] using (Finset.finite_toSet _).measure_zero volume)
    refine hae_not.mono fun z hzP hz ↦ ?_
    have hz_lt : z < 2 * Real.pi := lt_of_le_of_ne hz.2 fun h_eq ↦ hzP
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨2 * q, Finset.mem_range.mpr (by omega), by
        push_cast; field_simp [hqR.ne']; rw [mul_comm, h_eq]⟩))
    obtain ⟨hj₀_lt, hz_Ico⟩ := mem_Ico_floor_subinterval hq ⟨hz.1.le, hz_lt⟩
    let j₀ : ℕ := ⌊z * (q : ℝ) / Real.pi⌋₊
    have hconv := beam_le1_sin_even (by decide : 2 ≤ 2) even_two p hq hj₀_lt
      ⟨lt_of_le_of_ne hz_Ico.1 fun h_eq ↦ hzP (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j₀, Finset.mem_range.mpr (by omega), h_eq⟩)), hz_Ico.2⟩
    rw [hasOneSidedSum_iff] at hconv; simpa [S, f, g, t, Nat.cast_two] using hconv
  have hinner_lim (y : ℝ) (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
      Tendsto (fun M ↦ ∫ z in (0 : ℝ)..y, S M z) atTop
        (𝓝 (beamFIntegral q (stepSinEvenCoeff 2 p q) y)) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc 0 y)) (F := S) (f := g) (bound := fun _ ↦ B)
      (fun M ↦ (hS_cont M).aestronglyMeasurable) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun M ↦ ae_of_all _ fun z ↦ by simpa [S, f, Real.norm_eq_abs] using hB M z)
      (by rw [ae_restrict_iff' measurableSet_Ioc]
          exact hae_lim_all.mono fun z hz hzy ↦ hz ⟨hzy.1, hzy.2.trans hy.2⟩)
    simp_rw [← intervalIntegral.integral_of_le hy.1] at hdom
    simpa only [beamFIntegral_apply, g] using hdom
  have houter_lim : Tendsto (fun M ↦ ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, S M z) atTop
      (𝓝 (beamHIntegral q (stepSinEvenCoeff 2 p q) x)) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc 0 x)) (F := fun M y ↦ ∫ z in (0 : ℝ)..y, S M z)
      (f := beamFIntegral q (stepSinEvenCoeff 2 p q)) (bound := fun _ ↦ B * (2 * Real.pi))
      (fun M ↦ (intervalIntegral.continuous_primitive (fun a b ↦ (hS_cont M).intervalIntegrable a b)
        0).aestronglyMeasurable) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun M ↦ by
        rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun y hy ↦ ?_
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
          (C := B) (f := S M) fun z _ ↦ by simpa [S, f, Real.norm_eq_abs] using hB M z
        rw [sub_zero, Real.norm_eq_abs, abs_of_pos hy.1] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left (hy.2.trans hx.2)
          (le_trans (abs_nonneg _) (hB 0 0))))
      (by rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun y hy ↦ hinner_lim y ⟨hy.1.le, hy.2.trans hx.2⟩)
    simp_rw [← intervalIntegral.integral_of_le hx.1] at hdom
    simpa only [beamHIntegral_apply] using hdom
  refine tendsto_nhds_unique
    (by rw [beamII_apply]; exact (summable_beamTermII t x).hasSum.tendsto_sum_nat)
    ((houter_lim.neg.add (by rw [beamSlopeC_apply]; exact
      ((summable_beamSlopeC_term t).hasSum.tendsto_sum_nat.const_mul
        (-(4 / Real.pi))).mul_const x)).congr fun M ↦ (hpart M).symm)

/-- At rational time $t^* = \pi p / q$ ($0 < q$) and on every open subinterval
$(\pi j_0 / q, \pi (j_0 + 1) / q)$ ($j_0 < 2q$), the linear beam series converges one-sidedly to
$\sum_{j=0}^{2q-1} a_j(p/q) \sigma^{j,q}(x) - H(x) + C(t^*) x$. -/
theorem thm_beam (p : ℕ) {q j₀ : ℕ} (hq : 0 < q) (hj₀ : j₀ < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    HasOneSidedSum (fun n : ℕ ↦ beamTermI (Real.pi * (p : ℝ) / (q : ℝ)) x n +
        beamTermII (Real.pi * (p : ℝ) / (q : ℝ)) x n)
      (∑ j ∈ Finset.range (2 * q), stepCosCoeff 2 p q j * boxFun j q x -
        beamH q (stepSinEvenCoeff 2 p q) x + beamSlopeC (Real.pi * (p : ℝ) / (q : ℝ)) * x) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx_Icc : x ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨le_trans (by positivity) hx.1.le, le_trans hx.2.le ((div_le_iff₀ hqR).mpr (by
      have : ((j₀ : ℝ) + 1) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ 2 * q)
      nlinarith [Real.pi_pos]))⟩
  have hII_eq := beamII_eq_sub_beamHIntegral_add_slope p hq hx_Icc
  rw [beamHIntegral_eq_beamH hq _ hx_Icc] at hII_eq
  have hII : HasOneSidedSum (fun n ↦ beamTermII (Real.pi * (p : ℝ) / (q : ℝ)) x n)
      (beamII (Real.pi * (p : ℝ) / (q : ℝ)) x) := by
    rw [beamII_apply]
    exact HasSum.hasOneSidedSum (summable_beamTermII (Real.pi * (p : ℝ) / (q : ℝ)) x).hasSum
  have hsum := (beam_le1_cos (by decide : 2 ≤ 2) p hq hj₀ hx).add hII
  rw [hII_eq, show (∑ j ∈ Finset.range (2 * q), stepCosCoeff 2 p q j * boxFun j q x) +
      (-beamH q (stepSinEvenCoeff 2 p q) x + beamSlopeC (Real.pi * (p : ℝ) / (q : ℝ)) * x) =
      ∑ j ∈ Finset.range (2 * q), stepCosCoeff 2 p q j * boxFun j q x -
        beamH q (stepSinEvenCoeff 2 p q) x +
        beamSlopeC (Real.pi * (p : ℝ) / (q : ℝ)) * x by ring] at hsum
  simpa only [beamTermI_apply] using hsum

/-- For EVERY $t \in \mathbb{R}$, $x \mapsto \mathrm{II}(t, x)$ is $C^1$ on $\mathbb{R}$
(`fkoqy.tex:644`: when $f = 0$, the solution retains a $C^1$ profile for all $t$). -/
theorem contDiff_one_beamII (t : ℝ) : ContDiff ℝ 1 (beamII t) := by
  let u : ℕ → ℝ := fun n ↦ (4 / Real.pi) / ((2 * n + 1 : ℕ) : ℝ) ^ 2
  have hu : Summable u := summable_four_div_pi_odd_pow one_lt_two
  let g : ℕ → ℝ → ℝ := fun n x ↦ beamTermII t x n
  let g' : ℕ → ℝ → ℝ := fun n x ↦ -(4 / Real.pi) * (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) *
    Real.cos ((2 * n + 1 : ℝ) * x) / ((2 * n + 1 : ℕ) : ℝ) ^ 2)
  have hg_deriv (n : ℕ) (x : ℝ) : HasDerivAt (g n) (g' n x) x := by
    let m : ℝ := (2 * n + 1 : ℕ)
    have hm : (2 * (n : ℝ) + 1) = m := by dsimp [m]; push_cast; ring
    have hm_ne : m ≠ 0 := by dsimp [m]; positivity
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (m * y)) (Real.cos (m * x) * m) x :=
      (Real.hasDerivAt_sin (m * x)).comp x (by simpa using (hasDerivAt_id x).const_mul m)
    refine ((hsin.const_mul (-(4 / Real.pi) * Real.sin (m ^ 2 * t) / m ^ 3)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [g]; rw [beamTermII_apply, hm,
        show ((2 * n + 1 : ℕ) : ℝ) = m from rfl]; ring)).congr_deriv
      (by dsimp [g']; simp only [hm, show ((2 * n + 1 : ℕ) : ℝ) = m from rfl]; field_simp [hm_ne])
  have hg'_bound (n : ℕ) (x : ℝ) : ‖g' n x‖ ≤ u n := by
    rw [Real.norm_eq_abs]; dsimp [g', u]
    exact abs_four_div_pi_mul_trig_div_pow_le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) n 2
  have hderiv_all (x : ℝ) : HasDerivAt (beamII t) (∑' n : ℕ, g' n x) x := by
    simpa [beamII_def, g] using hasDerivAt_tsum hu hg_deriv hg'_bound (summable_beamTermII t 0) x
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hderiv_all x).differentiableAt, ?_⟩
  rw [show deriv (beamII t) = fun x : ℝ ↦ ∑' n : ℕ, g' n x from funext fun x ↦ (hderiv_all x).deriv]
  exact continuous_tsum (fun n ↦ by dsimp [g']; fun_prop) hu hg'_bound

/-- The piecewise primitive $H(x) = \int_0^x F(y)\,dy$ is $C^1$ on $\mathbb{R}$ (`fkoqy.tex:434`).
-/
theorem contDiff_one_beamHIntegral_on (q : ℕ) (b : ℕ → ℝ) : ContDiff ℝ 1 (beamHIntegral q b) := by
  have hcontF := continuous_beamFIntegral q b
  have hderiv (x : ℝ) : HasDerivAt (beamHIntegral q b) (beamFIntegral q b x) x := by
    rw [beamHIntegral_def]
    exact intervalIntegral.integral_hasDerivAt_right (hcontF.intervalIntegrable 0 x)
      hcontF.stronglyMeasurable.stronglyMeasurableAtFilter hcontF.continuousAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  rwa [show deriv (beamHIntegral q b) = beamFIntegral q b from funext fun x ↦ (hderiv x).deriv]

/-- On $[0, 2\pi]$, `beamH q b` agrees with `beamHIntegral q b` and is therefore $C^1$. -/
theorem contDiffOn_one_beamH {q : ℕ} (hq : 0 < q) (b : ℕ → ℝ) :
    ContDiffOn ℝ 1 (beamH q b) (Set.Icc 0 (2 * Real.pi)) :=
  (contDiff_one_beamHIntegral_on q b).contDiffOn.congr fun _ hx ↦
    (beamHIntegral_eq_beamH hq b hx).symm

end

end Papers.arxiv_2309_14890
