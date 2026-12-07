module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v3),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03683.AblowitzLadik
public import Papers.arxiv_2312_03683.PeriodicAttractor
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proximity Estimates Between the Periodic DNLS and Ablowitz–Ladik Lattices

Formalization of Section 5.3 (Theorem 5.1, `proximityT`, Estimates I and II) and Section 5.4
(spatially averaged distances `D_a`, `D_{a,r}`, and the smallness regime) of
Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v3`), establishing:

- the difference balance law and differential inequality for `Y(t) = u(t) - φ(t)` and the
  `ε`-regularized integral comparison bound `perL2Norm_diff_le_integral`;
- the Bernoulli envelope `proxB` together with its positivity, strict upper bound, asymptotic
  limit, and exact antiderivatives `proxF1Exact` and `proxF2`;
- counterexamples to the literal Estimate I: `theorem_5_1_F1_paper_neg` (showing the paper's
  printed `F₁` is strictly negative for all `t ≥ 0`) and
  `theorem_5_1_est1_missing_h_counterexample` (showing missing lattice-spacing factors `h` break
  the literal bound even with the corrected `F₁`);
- the repaired Estimate I (`theorem_5_1_estimate_I_repaired`, its `h = k = 1` specialization, and
  the `u 0 = 0` boundary case `theorem_5_1_estimate_I_of_u0_eq_zero`) and Estimate II
  (`theorem_5_1_estimate_II_gen` and its `k = 1` specialization), plus a concrete non-vacuity
  witness `theorem_5_1_nonvacuous`;
- the spatially averaged distance `avgDist`, its Estimate II corollary, the smallness-regime
  inequalities `proxAlpha_smallness_terms_lt_one`, and the localized averaged distance
  `localAvgDist` with monotonicity bounds.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate
open Filter Topology Set

/-! ### Difference Balance Law and Integral Comparison -/

private lemma hasDerivWithinAt_norm_sq_complex_diff {z : ℝ → ℂ} {dz : ℂ} {I : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z dz I t) :
    HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2) (2 * (dz * conj (z t)).re) I t := by
  have hre : HasDerivWithinAt (fun s ↦ (z s).re) dz.re I t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have him : HasDerivWithinAt (fun s ↦ (z s).im) dz.im I t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hsq : (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ (z s).re ^ 2 + (z s).im ^ 2 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Difference balance law for `Y(t) = u(t) - φ(t)` where `u` solves the periodic DNLS equation
`perDNLSVF k γ δ` and `φ` solves the periodic Ablowitz–Ladik lattice `perALVF k`. -/
theorem hasDerivWithinAt_perL2Norm_sq_diff {N : ℕ} [NeZero N] {k γ δ h : ℝ} (hh : 0 ≤ h)
    {u φ : ℝ → PerSpace N} {I : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (perDNLSVF k γ δ (u t)) I t)
    (hφ : HasDerivWithinAt φ (perALVF k (φ t)) I t) :
    HasDerivWithinAt (fun s ↦ perL2Norm h (u s - φ s) ^ 2)
      (2 * (γ * h * ∑ n : ZMod N, (u t n * conj ((u t - φ t) n)).re +
        h * ((Complex.I * (δ : ℂ) - 1) *
          ∑ n : ZMod N, cubicNL (u t n) * conj ((u t - φ t) n)).im +
        h * (∑ n : ZMod N,
          ((‖φ t n‖ ^ 2 : ℝ) : ℂ) * (φ t (n - 1) + φ t (n + 1)) *
            conj ((u t - φ t) n)).im)) I t := by
  have hfun : (fun s ↦ perL2Norm h (u s - φ s) ^ 2) =
      fun s ↦ h * ∑ n : ZMod N, ‖(u s - φ s) n‖ ^ 2 := by
    ext s
    exact perL2Norm_sq hh (u s - φ s)
  rw [hfun]
  have hdiff : HasDerivWithinAt (fun s ↦ u s - φ s)
      (perDNLSVF k γ δ (u t) - perALVF k (φ t)) I t := hu.sub hφ
  have hterm : ∀ n : ZMod N,
      HasDerivWithinAt (fun s ↦ ‖(u s - φ s) n‖ ^ 2)
        (2 * ((perDNLSVF k γ δ (u t) n - perALVF k (φ t) n) *
          conj ((u t - φ t) n)).re) I t := by
    intro n
    have hcoord : HasDerivWithinAt (fun s ↦ (u s - φ s) n)
        (perDNLSVF k γ δ (u t) n - perALVF k (φ t) n) I t := by
      simpa [Function.comp_def] using
        ((EuclideanSpace.proj n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdiff
    exact hasDerivWithinAt_norm_sq_complex_diff hcoord
  have hsum := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun n _ ↦ hterm n).const_mul h
  convert hsum using 1
  have hpt : ∀ n : ZMod N,
      ((perDNLSVF k γ δ (u t) n - perALVF k (φ t) n) * conj ((u t - φ t) n)).re =
        (Complex.I * perLaplacian k (u t - φ t) n * conj ((u t - φ t) n)).re +
          γ * (u t n * conj ((u t - φ t) n)).re +
          ((Complex.I * (δ : ℂ) - 1) * (cubicNL (u t n) * conj ((u t - φ t) n))).im +
          (((‖φ t n‖ ^ 2 : ℝ) : ℂ) * (φ t (n - 1) + φ t (n + 1)) *
            conj ((u t - φ t) n)).im := by
    intro n
    have hlap : perLaplacian k (u t) n - perLaplacian k (φ t) n =
        perLaplacian k (u t - φ t) n := by
      simp only [perLaplacian_apply, PiLp.sub_apply]
      ring
    have hexp : (perDNLSVF k γ δ (u t) n - perALVF k (φ t) n) * conj ((u t - φ t) n) =
        Complex.I * perLaplacian k (u t - φ t) n * conj ((u t - φ t) n) +
          (γ : ℂ) * (u t n * conj ((u t - φ t) n)) +
          (Complex.I + (δ : ℂ)) * (cubicNL (u t n) * conj ((u t - φ t) n)) -
          Complex.I * (((‖φ t n‖ ^ 2 : ℝ) : ℂ) * (φ t (n - 1) + φ t (n + 1)) *
            conj ((u t - φ t) n)) := by
      simp only [perDNLSVF_apply, perALVF_apply]
      linear_combination Complex.I * hlap * conj ((u t - φ t) n)
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have him2 : ((Complex.I * (δ : ℂ) - 1) *
      ∑ n : ZMod N, cubicNL (u t n) * conj ((u t - φ t) n)).im =
      ∑ n : ZMod N,
        ((Complex.I * (δ : ℂ) - 1) * (cubicNL (u t n) * conj ((u t - φ t) n))).im := by
    rw [Finset.mul_sum, Complex.im_sum]
  rw [him2, Complex.im_sum]
  simp_rw [← Finset.mul_sum, hpt, Finset.sum_add_distrib,
    sum_re_I_mul_perLaplacian_mul_conj k (u t - φ t), zero_add, ← Finset.mul_sum]
  ring

private lemma h_sum_norm_mul_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (a b : ZMod N → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    h * ∑ n : ZMod N, a n * b n ≤
      Real.sqrt (h * ∑ n : ZMod N, a n ^ 2) * Real.sqrt (h * ∑ n : ZMod N, b n ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N)) a b
  have hlhs_nn : 0 ≤ ∑ n : ZMod N, a n * b n :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha n) (hb n)
  have h1 : ∑ n : ZMod N, a n * b n ≤
      Real.sqrt (∑ n : ZMod N, a n ^ 2) * Real.sqrt (∑ n : ZMod N, b n ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  calc h * ∑ n : ZMod N, a n * b n
      ≤ h * (Real.sqrt (∑ n : ZMod N, a n ^ 2) * Real.sqrt (∑ n : ZMod N, b n ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hh
    _ = (Real.sqrt h * Real.sqrt (∑ n : ZMod N, a n ^ 2)) *
          (Real.sqrt h * Real.sqrt (∑ n : ZMod N, b n ^ 2)) := by
        have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh
        nlinarith
    _ = Real.sqrt (h * ∑ n : ZMod N, a n ^ 2) * Real.sqrt (h * ∑ n : ZMod N, b n ^ 2) := by
        rw [Real.sqrt_mul hh, Real.sqrt_mul hh]

private lemma norm_sq_coord_le_inv_mul_perL2Norm_sq {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (v : PerSpace N) (n : ZMod N) :
    ‖v n‖ ^ 2 ≤ h⁻¹ * perL2Norm h v ^ 2 := by
  rw [perL2Norm_sq hh.le, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  exact Finset.single_le_sum (f := fun m : ZMod N ↦ ‖v m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)

/-- Pointwise upper bound for the right-hand side of the difference balance law:
`γ h ∑ Re(u_n conj(Y_n)) + h Im((i δ - 1) ∑ |u_n|² u_n conj(Y_n)) +
  h Im(∑ |φ_n|² (φ_{n-1} + φ_{n+1}) conj(Y_n))
  ≤ (γ ‖u‖_{ℓ²_per} + √(δ² + 1) h⁻¹ ‖u‖_{ℓ²_per}³ + 2 h⁻¹ ‖φ‖_{ℓ²_per}³) ‖Y‖_{ℓ²_per}`. -/
theorem diff_norm_sq_deriv_le {N : ℕ} [NeZero N] {γ δ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h)
    (u φ : PerSpace N) :
    γ * h * ∑ n : ZMod N, (u n * conj ((u - φ) n)).re +
      h * ((Complex.I * (δ : ℂ) - 1) *
        ∑ n : ZMod N, cubicNL (u n) * conj ((u - φ) n)).im +
      h * (∑ n : ZMod N,
        ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj ((u - φ) n)).im ≤
      (γ * perL2Norm h u +
        Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h u ^ 3 +
        2 * h⁻¹ * perL2Norm h φ ^ 3) * perL2Norm h (u - φ) := by
  set Y : PerSpace N := u - φ
  have h1 : γ * h * ∑ n : ZMod N, (u n * conj (Y n)).re ≤
      γ * perL2Norm h u * perL2Norm h Y := by
    have hsum : ∑ n : ZMod N, (u n * conj (Y n)).re ≤ ∑ n : ZMod N, ‖u n‖ * ‖Y n‖ := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      calc (u n * conj (Y n)).re ≤ ‖u n * conj (Y n)‖ := Complex.re_le_norm _
        _ = ‖u n‖ * ‖Y n‖ := by rw [norm_mul, Complex.norm_conj]
    have hcs := h_sum_norm_mul_le hh.le (fun n ↦ ‖u n‖) (fun n ↦ ‖Y n‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [← perL2Norm_def, ← perL2Norm_def] at hcs
    have hmul : h * ∑ n : ZMod N, (u n * conj (Y n)).re ≤ perL2Norm h u * perL2Norm h Y :=
      (mul_le_mul_of_nonneg_left hsum hh.le).trans hcs
    have := mul_le_mul_of_nonneg_left hmul hγ
    linarith
  have h2 : h * ((Complex.I * (δ : ℂ) - 1) *
      ∑ n : ZMod N, cubicNL (u n) * conj (Y n)).im ≤
      Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h u ^ 3 * perL2Norm h Y := by
    have hnorm_fac : ‖Complex.I * (δ : ℂ) - 1‖ = Real.sqrt (δ ^ 2 + 1) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]
      ring
    have him : ((Complex.I * (δ : ℂ) - 1) *
        ∑ n : ZMod N, cubicNL (u n) * conj (Y n)).im ≤
        Real.sqrt (δ ^ 2 + 1) * ∑ n : ZMod N, ‖u n‖ ^ 2 * (‖u n‖ * ‖Y n‖) := by
      calc ((Complex.I * (δ : ℂ) - 1) * ∑ n : ZMod N, cubicNL (u n) * conj (Y n)).im
          ≤ ‖(Complex.I * (δ : ℂ) - 1) * ∑ n : ZMod N, cubicNL (u n) * conj (Y n)‖ :=
            Complex.im_le_norm _
        _ = Real.sqrt (δ ^ 2 + 1) * ‖∑ n : ZMod N, cubicNL (u n) * conj (Y n)‖ := by
            rw [norm_mul, hnorm_fac]
        _ ≤ Real.sqrt (δ ^ 2 + 1) * ∑ n : ZMod N, ‖cubicNL (u n) * conj (Y n)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (δ ^ 2 + 1) * ∑ n : ZMod N, ‖u n‖ ^ 2 * (‖u n‖ * ‖Y n‖) := by
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [cubicNL_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg _), Complex.norm_conj, mul_assoc]
    have hsum2 : ∑ n : ZMod N, ‖u n‖ ^ 2 * (‖u n‖ * ‖Y n‖) ≤
        h⁻¹ * perL2Norm h u ^ 2 * ∑ n : ZMod N, ‖u n‖ * ‖Y n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (norm_sq_coord_le_inv_mul_perL2Norm_sq hh u n)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs := h_sum_norm_mul_le hh.le (fun n ↦ ‖u n‖) (fun n ↦ ‖Y n‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [← perL2Norm_def, ← perL2Norm_def] at hcs
    calc h * ((Complex.I * (δ : ℂ) - 1) * ∑ n : ZMod N, cubicNL (u n) * conj (Y n)).im
        ≤ h * (Real.sqrt (δ ^ 2 + 1) * ∑ n : ZMod N, ‖u n‖ ^ 2 * (‖u n‖ * ‖Y n‖)) :=
          mul_le_mul_of_nonneg_left him hh.le
      _ ≤ h * (Real.sqrt (δ ^ 2 + 1) *
            (h⁻¹ * perL2Norm h u ^ 2 * ∑ n : ZMod N, ‖u n‖ * ‖Y n‖)) := by
          gcongr
      _ = Real.sqrt (δ ^ 2 + 1) * (h⁻¹ * perL2Norm h u ^ 2) *
            (h * ∑ n : ZMod N, ‖u n‖ * ‖Y n‖) := by ring
      _ ≤ Real.sqrt (δ ^ 2 + 1) * (h⁻¹ * perL2Norm h u ^ 2) *
            (perL2Norm h u * perL2Norm h Y) := by
          gcongr
      _ = Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h u ^ 3 * perL2Norm h Y := by ring
  have h3 : h * (∑ n : ZMod N,
      ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj (Y n)).im ≤
      2 * h⁻¹ * perL2Norm h φ ^ 3 * perL2Norm h Y := by
    have him : (∑ n : ZMod N,
        ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj (Y n)).im ≤
        ∑ n : ZMod N, ‖φ n‖ ^ 2 * ((‖φ (n - 1)‖ + ‖φ (n + 1)‖) * ‖Y n‖) := by
      calc (∑ n : ZMod N, ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj (Y n)).im
          ≤ ‖∑ n : ZMod N, ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj (Y n)‖ :=
            Complex.im_le_norm _
        _ ≤ ∑ n : ZMod N, ‖((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj (Y n)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n : ZMod N, ‖φ n‖ ^ 2 * ((‖φ (n - 1)‖ + ‖φ (n + 1)‖) * ‖Y n‖) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg _), Complex.norm_conj, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)) (sq_nonneg _)
    have hsum3 : ∑ n : ZMod N, ‖φ n‖ ^ 2 * ((‖φ (n - 1)‖ + ‖φ (n + 1)‖) * ‖Y n‖) ≤
        h⁻¹ * perL2Norm h φ ^ 2 *
          (∑ n : ZMod N, ‖φ (n - 1)‖ * ‖Y n‖ + ∑ n : ZMod N, ‖φ (n + 1)‖ * ‖Y n‖) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hdist : (‖φ (n - 1)‖ + ‖φ (n + 1)‖) * ‖Y n‖ =
          ‖φ (n - 1)‖ * ‖Y n‖ + ‖φ (n + 1)‖ * ‖Y n‖ := add_mul _ _ _
      rw [hdist]
      exact mul_le_mul_of_nonneg_right (norm_sq_coord_le_inv_mul_perL2Norm_sq hh φ n)
        (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hshift_sub : ∑ n : ZMod N, ‖φ (n - 1)‖ ^ 2 = ∑ n : ZMod N, ‖φ n‖ ^ 2 := by
      refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun n ↦ rfl
    have hshift_add : ∑ n : ZMod N, ‖φ (n + 1)‖ ^ 2 = ∑ n : ZMod N, ‖φ n‖ ^ 2 := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun n ↦ rfl
    have hcs_sub : h * ∑ n : ZMod N, ‖φ (n - 1)‖ * ‖Y n‖ ≤ perL2Norm h φ * perL2Norm h Y := by
      have hcs := h_sum_norm_mul_le hh.le (fun n ↦ ‖φ (n - 1)‖) (fun n ↦ ‖Y n‖)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      rwa [hshift_sub, ← perL2Norm_def, ← perL2Norm_def] at hcs
    have hcs_add : h * ∑ n : ZMod N, ‖φ (n + 1)‖ * ‖Y n‖ ≤ perL2Norm h φ * perL2Norm h Y := by
      have hcs := h_sum_norm_mul_le hh.le (fun n ↦ ‖φ (n + 1)‖) (fun n ↦ ‖Y n‖)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      rwa [hshift_add, ← perL2Norm_def, ← perL2Norm_def] at hcs
    calc h * (∑ n : ZMod N,
            ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) * conj (Y n)).im
        ≤ h * ∑ n : ZMod N, ‖φ n‖ ^ 2 * ((‖φ (n - 1)‖ + ‖φ (n + 1)‖) * ‖Y n‖) :=
          mul_le_mul_of_nonneg_left him hh.le
      _ ≤ h * (h⁻¹ * perL2Norm h φ ^ 2 *
            (∑ n : ZMod N, ‖φ (n - 1)‖ * ‖Y n‖ + ∑ n : ZMod N, ‖φ (n + 1)‖ * ‖Y n‖)) :=
          mul_le_mul_of_nonneg_left hsum3 hh.le
      _ = (h⁻¹ * perL2Norm h φ ^ 2) *
            (h * ∑ n : ZMod N, ‖φ (n - 1)‖ * ‖Y n‖ +
              h * ∑ n : ZMod N, ‖φ (n + 1)‖ * ‖Y n‖) := by ring
      _ ≤ (h⁻¹ * perL2Norm h φ ^ 2) *
            (perL2Norm h φ * perL2Norm h Y + perL2Norm h φ * perL2Norm h Y) := by
          gcongr
      _ = 2 * h⁻¹ * perL2Norm h φ ^ 3 * perL2Norm h Y := by ring
  linarith

/-- `ε`-regularized integral comparison estimate for `‖u(t) - φ(t)‖_{ℓ²_per}`: for any
continuous upper bound `g` on the differential-inequality right-hand side on `[0, t]`,
`‖u(t) - φ(t)‖_{ℓ²_per} ≤ ‖u(0) - φ(0)‖_{ℓ²_per} + ∫ s in 0..t, g s`. -/
theorem perL2Norm_diff_le_integral {N : ℕ} [NeZero N] {k γ δ h : ℝ}
    (hγ : 0 ≤ γ) (hh : 0 < h) {u φ : ℝ → PerSpace N} {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s)
    (hφ : ∀ s ∈ Icc 0 t, HasDerivWithinAt φ (perALVF k (φ s)) (Icc 0 t) s)
    (hg_cont : ContinuousOn g (Icc 0 t))
    (hg_le : ∀ s ∈ Icc 0 t,
      γ * perL2Norm h (u s) +
        Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h (u s) ^ 3 +
        2 * h⁻¹ * perL2Norm h (φ s) ^ 3 ≤ g s) :
    perL2Norm h (u t - φ t) ≤ perL2Norm h (u 0 - φ 0) + ∫ s in (0 : ℝ)..t, g s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let f : ℝ → ℝ := fun s ↦ Real.sqrt (perL2Norm h (u s - φ s) ^ 2 + ε ^ 2)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hg_int : ∀ s ∈ Icc 0 t, IntervalIntegrable g MeasureTheory.volume 0 s := fun s hs ↦
    (hg_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hG_cont : ContinuousOn G (Icc 0 t) := by
    have hint_on : MeasureTheory.IntegrableOn g (uIcc 0 t) MeasureTheory.volume := by
      rw [uIcc_of_le ht]
      exact hg_cont.integrableOn_Icc
    simpa [uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval hint_on
  have hf_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt f
        ((γ * h * ∑ n : ZMod N, (u s n * conj ((u s - φ s) n)).re +
          h * ((Complex.I * (δ : ℂ) - 1) *
            ∑ n : ZMod N, cubicNL (u s n) * conj ((u s - φ s) n)).im +
          h * (∑ n : ZMod N,
            ((‖φ s n‖ ^ 2 : ℝ) : ℂ) * (φ s (n - 1) + φ s (n + 1)) *
              conj ((u s - φ s) n)).im) / f s)
        (Icc 0 t) s := by
    intro s hs
    have hq := (hasDerivWithinAt_perL2Norm_sq_diff hh.le (hu s hs) (hφ s hs)).add_const (ε ^ 2)
    have hpos : perL2Norm h (u s - φ s) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hsqrt := hq.sqrt hpos
    convert hsqrt using 1
    dsimp only [f]
    ring
  have hG_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt G (g s) (interior (Icc 0 t)) s := by
    intro s hs
    have hs_ioo : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
    have hmem : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs_ioo.1 hs_ioo.2
    have hcont_at : ContinuousAt g s := hg_cont.continuousAt hmem
    have hmeas : StronglyMeasurableAtFilter g (𝓝 s) MeasureTheory.volume := by
      rw [← nhdsWithin_eq_nhds.mpr hmem]
      exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    exact (intervalIntegral.integral_hasDerivAt_right (hg_int s (interior_subset hs))
      hmeas hcont_at).hasDerivWithinAt
  have hsub_anti : AntitoneOn (fun s ↦ f s - G s) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (ContinuousOn.sub (fun s hs ↦ (hf_deriv s hs).continuousWithinAt) hG_cont)
      (fun s hs ↦ ((hf_deriv s (interior_subset hs)).mono interior_subset).sub (hG_deriv s hs))
      (fun s hs ↦ by
        have hs' : s ∈ Icc 0 t := interior_subset hs
        have hf_pos : 0 < f s := Real.sqrt_pos.mpr (by positivity)
        have hY_le_f : perL2Norm h (u s - φ s) ≤ f s := by
          calc perL2Norm h (u s - φ s)
              = Real.sqrt (perL2Norm h (u s - φ s) ^ 2) :=
                (Real.sqrt_sq (perL2Norm_nonneg h _)).symm
            _ ≤ Real.sqrt (perL2Norm h (u s - φ s) ^ 2 + ε ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hg_nn : 0 ≤ g s := le_trans (by
          have h1 := perL2Norm_nonneg h (u s)
          have h2 := perL2Norm_nonneg h (φ s)
          positivity) (hg_le s hs')
        have hnum_le : γ * h * ∑ n : ZMod N, (u s n * conj ((u s - φ s) n)).re +
            h * ((Complex.I * (δ : ℂ) - 1) *
              ∑ n : ZMod N, cubicNL (u s n) * conj ((u s - φ s) n)).im +
            h * (∑ n : ZMod N,
              ((‖φ s n‖ ^ 2 : ℝ) : ℂ) * (φ s (n - 1) + φ s (n + 1)) *
                conj ((u s - φ s) n)).im ≤ g s * f s := by
          calc _ ≤ (γ * perL2Norm h (u s) +
                  Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h (u s) ^ 3 +
                  2 * h⁻¹ * perL2Norm h (φ s) ^ 3) * perL2Norm h (u s - φ s) :=
                diff_norm_sq_deriv_le hγ hh (u s) (φ s)
            _ ≤ g s * perL2Norm h (u s - φ s) :=
                mul_le_mul_of_nonneg_right (hg_le s hs') (perL2Norm_nonneg h _)
            _ ≤ g s * f s := mul_le_mul_of_nonneg_left hY_le_f hg_nn
        have hdiv_le : _ / f s ≤ g s := (div_le_iff₀ hf_pos).mpr hnum_le
        linarith)
  have hle : f t - G t ≤ f 0 - G 0 := hsub_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hYt_le : perL2Norm h (u t - φ t) ≤ f t := by
    calc perL2Norm h (u t - φ t)
        = Real.sqrt (perL2Norm h (u t - φ t) ^ 2) :=
          (Real.sqrt_sq (perL2Norm_nonneg h _)).symm
      _ ≤ f t := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hf0_le : f 0 ≤ perL2Norm h (u 0 - φ 0) + ε := by
    have hnn : 0 ≤ perL2Norm h (u 0 - φ 0) + ε := add_nonneg (perL2Norm_nonneg h _) hε.le
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith [perL2Norm_nonneg h (u 0 - φ 0), hε])
  linarith

/-! ### Bernoulli Envelope `proxB` and Explicit Antiderivatives `proxF1Exact`, `proxF2` -/

/-- Explicit Bernoulli envelope function `B(s)` bounding `‖u(s)‖_{ℓ²_per}²` along periodic DNLS
solutions. -/
noncomputable def proxB (γ δ : ℝ) (N : ℕ) (h ν s : ℝ) : ℝ :=
  γ / (γ * Real.exp (-2 * γ * s) * ν +
    (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * s)))

lemma proxB_def (γ δ : ℝ) (N : ℕ) (h ν s : ℝ) :
    proxB γ δ N h ν s =
      γ / (γ * Real.exp (-2 * γ * s) * ν +
        (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * s))) := by rfl

/-- Equivalent positive-exponent representation of `proxB`:
`B(s) = γ exp(2 γ s) / ((exp(2 γ s) - 1) β + γ ν)` where `β = -δ / (N h)`. -/
theorem proxB_eq_exp_div {γ δ h ν s : ℝ} {N : ℕ} :
    proxB γ δ N h ν s =
      γ * Real.exp (2 * γ * s) /
        ((Real.exp (2 * γ * s) - 1) * (-δ / ((N : ℝ) * h)) + γ * ν) := by
  rw [proxB_def]
  have he : Real.exp (-2 * γ * s) * Real.exp (2 * γ * s) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hepos : Real.exp (2 * γ * s) ≠ 0 := (Real.exp_pos _).ne'
  rw [← mul_div_mul_right _ _ hepos]
  congr 1
  linear_combination (γ * ν - (-δ / ((N : ℝ) * h))) * he

/-- Positivity of `proxB` for all `s : ℝ` whenever `γ > 0`, `δ < 0`, `h > 0`, `ν > 0`, and
`-δ / (N h) < γ ν`. -/
theorem proxB_pos {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    (hβ : -δ / ((N : ℝ) * h) < γ * ν) (s : ℝ) :
    0 < proxB γ δ N h ν s := by
  rw [proxB_eq_exp_div]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < -δ / ((N : ℝ) * h) := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hnum : 0 < γ * Real.exp (2 * γ * s) := mul_pos hγ (Real.exp_pos _)
  have hden : 0 < (Real.exp (2 * γ * s) - 1) * (-δ / ((N : ℝ) * h)) + γ * ν := by
    have : (Real.exp (2 * γ * s) - 1) * (-δ / ((N : ℝ) * h)) + γ * ν =
        Real.exp (2 * γ * s) * (-δ / ((N : ℝ) * h)) + (γ * ν - -δ / ((N : ℝ) * h)) := by ring
    rw [this]
    exact add_pos (mul_pos (Real.exp_pos _) hβpos) (sub_pos.mpr hβ)
  exact div_pos hnum hden

/-- Strict upper bound `0 < proxB γ δ N h ν s < A_*² N h` for all `s : ℝ` when
`-δ / (N h) < γ ν`. -/
theorem proxB_lt_bound {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    (hβ : -δ / ((N : ℝ) * h) < γ * ν) (s : ℝ) :
    proxB γ δ N h ν s < criticalAmp γ δ ^ 2 * ((N : ℝ) * h) := by
  rw [proxB_def, criticalAmp_sq hγ hδ]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNh : (0 : ℝ) < (N : ℝ) * h := mul_pos hN hh
  have hβpos : 0 < -δ / ((N : ℝ) * h) := div_pos (neg_pos.mpr hδ) hNh
  have hden_gt : -δ / ((N : ℝ) * h) <
      γ * Real.exp (-2 * γ * s) * ν + (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * s)) := by
    have he : 0 < Real.exp (-2 * γ * s) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hβ he
    linarith
  have hdiv := div_lt_div_of_pos_left hγ hβpos hden_gt
  refine hdiv.trans_eq ?_
  have hδne : δ ≠ 0 := hδ.ne
  have hNhne : (N : ℝ) * h ≠ 0 := hNh.ne'
  field_simp [hδne, hNhne]

/-- Asymptotic limit `lim_{s → ∞} B(s) = A_*² N h`. -/
theorem tendsto_proxB {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) :
    Tendsto (proxB γ δ N h ν) atTop (𝓝 (criticalAmp γ δ ^ 2 * ((N : ℝ) * h))) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNh : (0 : ℝ) < (N : ℝ) * h := mul_pos hN hh
  have hβpos : 0 < -δ / ((N : ℝ) * h) := div_pos (neg_pos.mpr hδ) hNh
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-2 * γ * s)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ (-2 * γ) * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp hneg
  have hden : Tendsto (fun s : ℝ ↦
      γ * Real.exp (-2 * γ * s) * ν + (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * s)))
      atTop (𝓝 (-δ / ((N : ℝ) * h))) := by
    have h1 : Tendsto (fun s : ℝ ↦ γ * Real.exp (-2 * γ * s) * ν) atTop (𝓝 (γ * 0 * ν)) :=
      (hexp.const_mul γ).mul_const ν
    have h2 : Tendsto (fun s : ℝ ↦ (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * s)))
        atTop (𝓝 ((-δ / ((N : ℝ) * h)) * (1 - 0))) :=
      (tendsto_const_nhds.sub hexp).const_mul _
    simpa using h1.add h2
  have hlim : Tendsto (proxB γ δ N h ν) atTop (𝓝 (γ / (-δ / ((N : ℝ) * h)))) :=
    tendsto_const_nhds.div hden hβpos.ne'
  convert hlim using 2
  rw [criticalAmp_sq hγ hδ]
  have hδne : δ ≠ 0 := hδ.ne
  have hNhne : (N : ℝ) * h ≠ 0 := hNh.ne'
  field_simp [hδne, hNhne]

/-- Equivalence between the subcritical initial-power condition `P_a[u₀] < A_*²` and the
parameter inequality `β < γ ν` where `β = -δ / (N h)` and `ν = ‖u₀‖_{ℓ²_per}^{-2}`. -/
theorem avgPower_lt_criticalAmp_sq_iff_beta_lt_gamma_nu {N : ℕ} [NeZero N]
    {γ δ h : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) {u₀ : PerSpace N} (hu0 : u₀ ≠ 0) :
    avgPower u₀ < criticalAmp γ δ ^ 2 ↔
      -δ / ((N : ℝ) * h) < γ * (perL2Norm h u₀ ^ 2)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNh : (0 : ℝ) < (N : ℝ) * h := mul_pos hN hh
  have hP0 : 0 < avgPower u₀ := by
    rw [avgPower_eq_norm_sq_div]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hu0)) hN
  rw [criticalAmp_sq hγ hδ, perL2Norm_sq_eq_mul_avgPower hh.le]
  have h1 : avgPower u₀ < -γ / δ ↔ avgPower u₀ * (-δ) < γ := by
    rw [show -γ / δ = γ / (-δ) by field_simp [hδ.ne], lt_div_iff₀ (neg_pos.mpr hδ)]
  have h2 : -δ / ((N : ℝ) * h) < γ * ((N : ℝ) * h * avgPower u₀)⁻¹ ↔
      avgPower u₀ * (-δ) < γ := by
    rw [div_lt_iff₀ hNh]
    have hsimp : γ * ((N : ℝ) * h * avgPower u₀)⁻¹ * ((N : ℝ) * h) = γ * (avgPower u₀)⁻¹ := by
      have hNhne : (N : ℝ) * h ≠ 0 := hNh.ne'
      have hP0ne : avgPower u₀ ≠ 0 := hP0.ne'
      field_simp [hNhne, hP0ne]
    rw [hsimp, ← div_eq_mul_inv, lt_div_iff₀ hP0, mul_comm (-δ)]
  exact h1.trans h2.symm

/-- Exact antiderivative `F₁(t) = ∫₀ᵗ √(B(s)) ds`. -/
noncomputable def proxF1Exact (γ β ν t : ℝ) : ℝ :=
  (Real.sqrt (β * γ))⁻¹ *
    Real.log
      ((Real.sqrt β * Real.exp (γ * t) + Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν)) /
        (Real.sqrt (γ * ν) + Real.sqrt β))

lemma proxF1Exact_def (γ β ν t : ℝ) :
    proxF1Exact γ β ν t =
      (Real.sqrt (β * γ))⁻¹ *
        Real.log
          ((Real.sqrt β * Real.exp (γ * t) + Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν)) /
            (Real.sqrt (γ * ν) + Real.sqrt β)) := by rfl

@[simp]
theorem proxF1Exact_zero {γ β ν : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hν : 0 < ν) :
    proxF1Exact γ β ν 0 = 0 := by
  rw [proxF1Exact_def]
  have hden : Real.sqrt (γ * ν) + Real.sqrt β ≠ 0 := by positivity
  simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, zero_add, mul_one]
  rw [add_comm (Real.sqrt β), div_self hden, Real.log_one, mul_zero]

/-- Literal printed expression for `F₁(t)` from the source paper, which differs from the exact
antiderivative `proxF1Exact` by a sign error and an exponent sign error. -/
noncomputable def proxF1Paper (γ β ν t : ℝ) : ℝ :=
  (Real.sqrt (β * γ))⁻¹ *
    Real.log
      ((Real.sqrt (γ * ν) - Real.sqrt β) /
        (Real.sqrt β * Real.exp (-γ * t) + Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν)))

lemma proxF1Paper_def (γ β ν t : ℝ) :
    proxF1Paper γ β ν t =
      (Real.sqrt (β * γ))⁻¹ *
        Real.log
          ((Real.sqrt (γ * ν) - Real.sqrt β) /
            (Real.sqrt β * Real.exp (-γ * t) +
              Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν))) := by rfl

/-- Exact antiderivative `F₂(t) = ∫₀ᵗ B(s)^{3/2} ds`. -/
noncomputable def proxF2 (γ β ν t : ℝ) : ℝ :=
  (β ^ (3 / 2 : ℝ))⁻¹ *
    (Real.sqrt γ * Real.arsinh (Real.sqrt β * Real.exp (γ * t) / Real.sqrt (ν * γ - β)) -
      Real.sqrt (β * γ) * Real.exp (γ * t) / Real.sqrt (β * (Real.exp (2 * γ * t) - 1) + γ * ν) -
      Real.sqrt γ * Real.arsinh (Real.sqrt β / Real.sqrt (ν * γ - β)) +
      Real.sqrt β / Real.sqrt ν)

lemma proxF2_def (γ β ν t : ℝ) :
    proxF2 γ β ν t =
      (β ^ (3 / 2 : ℝ))⁻¹ *
        (Real.sqrt γ * Real.arsinh (Real.sqrt β * Real.exp (γ * t) / Real.sqrt (ν * γ - β)) -
          Real.sqrt (β * γ) * Real.exp (γ * t) /
            Real.sqrt (β * (Real.exp (2 * γ * t) - 1) + γ * ν) -
          Real.sqrt γ * Real.arsinh (Real.sqrt β / Real.sqrt (ν * γ - β)) +
          Real.sqrt β / Real.sqrt ν) := by rfl

@[simp]
theorem proxF2_zero {γ β ν : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hν : 0 < ν) :
    proxF2 γ β ν 0 = 0 := by
  rw [proxF2_def]
  simp only [mul_zero, Real.exp_zero, sub_self, mul_one, zero_add]
  have hfrac : Real.sqrt (β * γ) / Real.sqrt (γ * ν) = Real.sqrt β / Real.sqrt ν := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hγ.le]
    have hγs : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    field_simp [hγs]
  rw [hfrac]
  ring

private lemma proxQ_pos {γ β ν : ℝ} (hβ : 0 < β) (hlt : β < γ * ν) (t : ℝ) :
    0 < (Real.exp (2 * γ * t) - 1) * β + γ * ν := by
  have heq : (Real.exp (2 * γ * t) - 1) * β + γ * ν =
      Real.exp (2 * γ * t) * β + (γ * ν - β) := by ring
  rw [heq]
  exact add_pos (mul_pos (Real.exp_pos _) hβ) (sub_pos.mpr hlt)

private lemma continuous_proxB {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hδ : δ < 0) (hh : 0 < h) (hβ : -δ / ((N : ℝ) * h) < γ * ν) :
    Continuous (proxB γ δ N h ν) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < -δ / ((N : ℝ) * h) := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hfun : proxB γ δ N h ν = fun s ↦
      γ * Real.exp (2 * γ * s) /
        ((Real.exp (2 * γ * s) - 1) * (-δ / ((N : ℝ) * h)) + γ * ν) := by
    ext s
    exact proxB_eq_exp_div
  rw [hfun]
  have hexp : Continuous (fun s : ℝ ↦ Real.exp (2 * γ * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul hexp).div
    (((hexp.sub continuous_const).mul continuous_const).add continuous_const)
    fun s ↦ (proxQ_pos hβpos hβ s).ne'

private lemma hasDerivAt_proxQ (γ β ν t : ℝ) :
    HasDerivAt (fun s ↦ (Real.exp (2 * γ * s) - 1) * β + γ * ν)
      (2 * γ * β * Real.exp (2 * γ * t)) t := by
  have h1 : HasDerivAt (fun s ↦ 2 * γ * s) (2 * γ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * γ)
  have h2 := ((h1.exp.sub_const 1).mul_const β).add_const (γ * ν)
  convert h2 using 1
  ring

/-- Derivative of `proxF1Exact` equals `√(proxB)`. -/
theorem hasDerivAt_proxF1Exact {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) (hν : 0 < ν)
    (hβ : -δ / ((N : ℝ) * h) < γ * ν) (t : ℝ) :
    HasDerivAt (proxF1Exact γ (-δ / ((N : ℝ) * h)) ν)
      (Real.sqrt (proxB γ δ N h ν t)) t := by
  set β : ℝ := -δ / ((N : ℝ) * h)
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < β := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hQpos : 0 < (Real.exp (2 * γ * t) - 1) * β + γ * ν := proxQ_pos hβpos hβ t
  set Q : ℝ := (Real.exp (2 * γ * t) - 1) * β + γ * ν
  have hfun : proxF1Exact γ β ν = fun s ↦
      (Real.sqrt (β * γ))⁻¹ *
        Real.log
          ((Real.sqrt β * Real.exp (γ * s) +
              Real.sqrt ((Real.exp (2 * γ * s) - 1) * β + γ * ν)) /
            (Real.sqrt (γ * ν) + Real.sqrt β)) := by
    ext s
    exact proxF1Exact_def γ β ν s
  rw [hfun]
  have hγs : HasDerivAt (fun s ↦ γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  have hexp1 : HasDerivAt (fun s ↦ Real.sqrt β * Real.exp (γ * s))
      (Real.sqrt β * (Real.exp (γ * t) * γ)) t :=
    hγs.exp.const_mul (Real.sqrt β)
  have hsqrtQ : HasDerivAt (fun s ↦ Real.sqrt ((Real.exp (2 * γ * s) - 1) * β + γ * ν))
      (1 / (2 * Real.sqrt Q) * (2 * γ * β * Real.exp (2 * γ * t))) t :=
    (Real.hasDerivAt_sqrt hQpos.ne').comp t (hasDerivAt_proxQ γ β ν t)
  have hnum : HasDerivAt
      (fun s ↦ Real.sqrt β * Real.exp (γ * s) +
        Real.sqrt ((Real.exp (2 * γ * s) - 1) * β + γ * ν))
      (Real.sqrt β * (Real.exp (γ * t) * γ) +
        1 / (2 * Real.sqrt Q) * (2 * γ * β * Real.exp (2 * γ * t))) t :=
    hexp1.add hsqrtQ
  set c : ℝ := Real.sqrt (γ * ν) + Real.sqrt β
  have hcpos : 0 < c := by positivity
  have hApos : 0 < Real.sqrt β * Real.exp (γ * t) + Real.sqrt Q := by positivity
  have hdiv : HasDerivAt
      (fun s ↦ Real.log ((Real.sqrt β * Real.exp (γ * s) +
        Real.sqrt ((Real.exp (2 * γ * s) - 1) * β + γ * ν)) / c))
      (((Real.sqrt β * (Real.exp (γ * t) * γ) +
          1 / (2 * Real.sqrt Q) * (2 * γ * β * Real.exp (2 * γ * t))) / c) /
        ((Real.sqrt β * Real.exp (γ * t) + Real.sqrt Q) / c)) t :=
    (hnum.div_const c).log (div_pos hApos hcpos).ne'
  have hd := hdiv.const_mul (Real.sqrt (β * γ))⁻¹
  convert hd using 1
  have hB_eq : proxB γ δ N h ν t = γ * Real.exp (2 * γ * t) / Q := by
    rw [proxB_eq_exp_div]
  rw [hB_eq, Real.sqrt_div (mul_pos hγ (Real.exp_pos _)).le, Real.sqrt_mul hγ.le]
  have hexp2 : Real.exp (2 * γ * t) = Real.exp (γ * t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp2, Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_mul hβpos.le]
  have hβs : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβpos.le
  have hγs_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hQs : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  have hβne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβpos).ne'
  have hγne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hAne : Real.sqrt β * Real.exp (γ * t) + Real.sqrt Q ≠ 0 := hApos.ne'
  have hcne : c ≠ 0 := hcpos.ne'
  field_simp [hQs, hβne, hγne, hAne, hcne]
  linear_combination Real.sqrt β * Real.sqrt Q * hγs_sq +
    Real.exp (γ * t) * (γ * hβs + Real.sqrt β ^ 2 * hγs_sq)

/-- Exact integral identity `∫ s in 0..t, √(proxB s) = proxF1Exact γ β ν t`. -/
theorem integral_sqrt_proxB_eq_proxF1Exact {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) (hν : 0 < ν)
    (hβ : -δ / ((N : ℝ) * h) < γ * ν) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.sqrt (proxB γ δ N h ν s) =
      proxF1Exact γ (-δ / ((N : ℝ) * h)) ν t := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < -δ / ((N : ℝ) * h) := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hint : IntervalIntegrable (fun s ↦ Real.sqrt (proxB γ δ N h ν s))
      MeasureTheory.volume 0 t :=
    (continuous_proxB hδ hh hβ).sqrt.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_proxF1Exact hγ hδ hh hν hβ s) hint,
    proxF1Exact_zero hγ hβpos hν, sub_zero]

/-- Derivative of `proxF2` equals `proxB ^ (3 / 2 : ℝ)`. -/
theorem hasDerivAt_proxF2 {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    (hβ : -δ / ((N : ℝ) * h) < γ * ν) (t : ℝ) :
    HasDerivAt (proxF2 γ (-δ / ((N : ℝ) * h)) ν)
      (proxB γ δ N h ν t ^ (3 / 2 : ℝ)) t := by
  set β : ℝ := -δ / ((N : ℝ) * h)
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < β := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hdiff_pos : 0 < ν * γ - β := by linarith
  have hQpos : 0 < β * (Real.exp (2 * γ * t) - 1) + γ * ν := by
    have := proxQ_pos hβpos hβ t
    linarith
  set Q : ℝ := β * (Real.exp (2 * γ * t) - 1) + γ * ν
  set c : ℝ := Real.sqrt (ν * γ - β)
  have hcpos : 0 < c := Real.sqrt_pos.mpr hdiff_pos
  have hc_sq : c ^ 2 = ν * γ - β := Real.sq_sqrt hdiff_pos.le
  have hfun : proxF2 γ β ν = fun s ↦
      (β ^ (3 / 2 : ℝ))⁻¹ *
        (Real.sqrt γ * Real.arsinh (Real.sqrt β * Real.exp (γ * s) / c) -
          Real.sqrt (β * γ) * Real.exp (γ * s) /
            Real.sqrt (β * (Real.exp (2 * γ * s) - 1) + γ * ν) -
          Real.sqrt γ * Real.arsinh (Real.sqrt β / c) +
          Real.sqrt β / Real.sqrt ν) := by
    ext s
    exact proxF2_def γ β ν s
  rw [hfun]
  have hγs : HasDerivAt (fun s ↦ γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  have hexp_s : HasDerivAt (fun s ↦ Real.exp (γ * s)) (Real.exp (γ * t) * γ) t := hγs.exp
  have hu : HasDerivAt (fun s ↦ Real.sqrt β * Real.exp (γ * s) / c)
      (Real.sqrt β * (Real.exp (γ * t) * γ) / c) t :=
    (hexp_s.const_mul (Real.sqrt β)).div_const c
  have harsinh : HasDerivAt (fun s ↦ Real.sqrt γ * Real.arsinh (Real.sqrt β * Real.exp (γ * s) / c))
      (Real.sqrt γ *
        ((Real.sqrt (1 + (Real.sqrt β * Real.exp (γ * t) / c) ^ 2))⁻¹ *
          (Real.sqrt β * (Real.exp (γ * t) * γ) / c))) t :=
    ((Real.hasDerivAt_arsinh _).comp t hu).const_mul (Real.sqrt γ)
  have hQ_deriv : HasDerivAt (fun s ↦ β * (Real.exp (2 * γ * s) - 1) + γ * ν)
      (2 * γ * β * Real.exp (2 * γ * t)) t := by
    have hq := hasDerivAt_proxQ γ β ν t
    convert hq using 1
    ext s
    ring
  have hsqrtQ : HasDerivAt (fun s ↦ Real.sqrt (β * (Real.exp (2 * γ * s) - 1) + γ * ν))
      (1 / (2 * Real.sqrt Q) * (2 * γ * β * Real.exp (2 * γ * t))) t :=
    (Real.hasDerivAt_sqrt hQpos.ne').comp t hQ_deriv
  have hterm2 := (hexp_s.const_mul (Real.sqrt (β * γ))).div hsqrtQ (Real.sqrt_pos.mpr hQpos).ne'
  have hbrack := ((harsinh.sub hterm2).sub_const
    (Real.sqrt γ * Real.arsinh (Real.sqrt β / c))).add_const (Real.sqrt β / Real.sqrt ν)
  have hd := hbrack.const_mul (β ^ (3 / 2 : ℝ))⁻¹
  convert hd using 1
  have h1u : Real.sqrt (1 + (Real.sqrt β * Real.exp (γ * t) / c) ^ 2) = Real.sqrt Q / c := by
    have he2 : Real.exp (γ * t) ^ 2 = Real.exp (2 * γ * t) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hinside : 1 + (Real.sqrt β * Real.exp (γ * t) / c) ^ 2 = Q / c ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hβpos.le, he2]
      have hc2ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hcpos).ne'
      field_simp [hc2ne]
      dsimp only [Q]
      linarith [hc_sq]
    rw [hinside, Real.sqrt_div hQpos.le, Real.sqrt_sq hcpos.le]
  rw [h1u]
  have hrpow_B : proxB γ δ N h ν t ^ (3 / 2 : ℝ) =
      γ * Real.sqrt γ * Real.exp (γ * t) ^ 3 / (Q * Real.sqrt Q) := by
    have hBpos : 0 < proxB γ δ N h ν t := proxB_pos hγ hδ hh hβ t
    have hr32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hr32, Real.rpow_add hBpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hB_eq : proxB γ δ N h ν t = γ * Real.exp (γ * t) ^ 2 / Q := by
      rw [proxB_eq_exp_div]
      have he2 : Real.exp (2 * γ * t) = Real.exp (γ * t) ^ 2 := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [he2]
      congr 1
      dsimp only [Q, β]
      rw [he2]
      ring
    rw [hB_eq, Real.sqrt_div (by positivity), Real.sqrt_mul hγ.le,
      Real.sqrt_sq (Real.exp_pos _).le, div_mul_div_comm]
    ring
  have hrpow_β : β ^ (3 / 2 : ℝ) = β * Real.sqrt β := by
    have hr32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hr32, Real.rpow_add hβpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hQ_fold : β * (Real.exp (2 * γ * t) - 1) + γ * ν = Q := rfl
  rw [hrpow_B, hrpow_β, Real.sqrt_mul hβpos.le, hQ_fold]
  have he2 : Real.exp (2 * γ * t) = Real.exp (γ * t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [he2, Real.sq_sqrt hQpos.le]
  have hQs : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  have hQne : Q ≠ 0 := hQpos.ne'
  have hβne : β ≠ 0 := hβpos.ne'
  have hβsne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβpos).ne'
  have hcne : c ≠ 0 := hcpos.ne'
  field_simp [hQs, hQne, hβne, hβsne, hcne]
  have hsqQ : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQpos.le
  have hQdef : Q = β * (Real.exp (γ * t) ^ 2 - 1) + γ * ν := by
    dsimp only [Q]
    rw [he2]
  nlinarith [hsqQ, hQdef]

/-- Exact integral identity `∫ s in 0..t, proxB s ^ (3 / 2 : ℝ) = proxF2 γ β ν t`. -/
theorem integral_proxB_rpow_eq_proxF2 {γ δ h ν : ℝ} {N : ℕ} [NeZero N]
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) (hν : 0 < ν)
    (hβ : -δ / ((N : ℝ) * h) < γ * ν) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, proxB γ δ N h ν s ^ (3 / 2 : ℝ) =
      proxF2 γ (-δ / ((N : ℝ) * h)) ν t := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < -δ / ((N : ℝ) * h) := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hcont : Continuous (fun s ↦ proxB γ δ N h ν s ^ (3 / 2 : ℝ)) :=
    (continuous_proxB hδ hh hβ).rpow_const fun s ↦ Or.inl (proxB_pos hγ hδ hh hβ s).ne'
  have hint : IntervalIntegrable (fun s ↦ proxB γ δ N h ν s ^ (3 / 2 : ℝ))
      MeasureTheory.volume 0 t := hcont.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_proxF2 hγ hδ hh hβ s) hint,
    proxF2_zero hγ hβpos hν, sub_zero]

/-! ### Counterexamples to Literal Estimate I -/

/-- The printed formula `proxF1Paper` is strictly negative for all `t ≥ 0` whenever
`γ > 0`, `β > 0`, and `β < γ ν`. -/
theorem theorem_5_1_F1_paper_neg {γ β ν t : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hlt : β < γ * ν) (ht : 0 ≤ t) :
    proxF1Paper γ β ν t < 0 := by
  rw [proxF1Paper_def]
  have hfac : 0 < (Real.sqrt (β * γ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hβ hγ))
  have hnum_pos : 0 < Real.sqrt (γ * ν) - Real.sqrt β :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hβ.le hlt)
  have hexp_ge : 1 ≤ Real.exp (2 * γ * t) := Real.one_le_exp (by positivity)
  have hQ_ge : γ * ν ≤ (Real.exp (2 * γ * t) - 1) * β + γ * ν := by
    have : 0 ≤ (Real.exp (2 * γ * t) - 1) * β := mul_nonneg (sub_nonneg.mpr hexp_ge) hβ.le
    linarith
  have hsqrt_ge : Real.sqrt (γ * ν) ≤ Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν) :=
    Real.sqrt_le_sqrt hQ_ge
  have hterm_pos : 0 < Real.sqrt β * Real.exp (-γ * t) :=
    mul_pos (Real.sqrt_pos.mpr hβ) (Real.exp_pos _)
  have hden_gt : Real.sqrt (γ * ν) - Real.sqrt β <
      Real.sqrt β * Real.exp (-γ * t) + Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν) := by
    have hβs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    linarith
  have hden_pos : 0 < Real.sqrt β * Real.exp (-γ * t) +
      Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν) := lt_trans hnum_pos hden_gt
  have hfrac_lt : (Real.sqrt (γ * ν) - Real.sqrt β) /
      (Real.sqrt β * Real.exp (-γ * t) +
        Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν)) < 1 :=
    (div_lt_one hden_pos).mpr hden_gt
  have hfrac_pos : 0 < (Real.sqrt (γ * ν) - Real.sqrt β) /
      (Real.sqrt β * Real.exp (-γ * t) +
        Real.sqrt ((Real.exp (2 * γ * t) - 1) * β + γ * ν)) :=
    div_pos hnum_pos hden_pos
  exact mul_neg_of_pos_of_neg hfac (Real.log_neg hfrac_pos hfrac_lt)

/-- Concrete failure at `t = 0` of the literal Estimate I using `proxF1Paper`: for every
nonzero subcritical initial datum `u₀`, the right-hand side at `t = 0` is strictly smaller
than `‖u₀ - φ₀‖_{ℓ²_per}`. -/
theorem theorem_5_1_est1_F1_paper_counterexample {N : ℕ} [NeZero N] {γ δ h : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) {u₀ : PerSpace N} (hu0 : u₀ ≠ 0)
    (hlt : avgPower u₀ < criticalAmp γ δ ^ 2) (φ₀ : PerSpace N) :
    let β : ℝ := -δ / ((N : ℝ) * h)
    let ν : ℝ := (perL2Norm h u₀ ^ 2)⁻¹
    perL2Norm h (u₀ - φ₀) + γ * proxF1Paper γ β ν 0 +
      Real.sqrt (δ ^ 2 + 1) * proxF2 γ β ν 0 +
      2 * (Real.exp (alConservedN h 1 φ₀) - 1) ^ (3 / 2 : ℝ) * (0 : ℝ) <
      perL2Norm h (u₀ - φ₀) := by
  intro β ν
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβpos : 0 < β := div_pos (neg_pos.mpr hδ) (mul_pos hN hh)
  have hνpos : 0 < ν := inv_pos.mpr (by
    rw [perL2Norm_sq_eq_mul_avgPower hh.le, avgPower_eq_norm_sq_div]
    have hnorm : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    positivity)
  have hβlt : β < γ * ν :=
    (avgPower_lt_criticalAmp_sq_iff_beta_lt_gamma_nu hγ hδ hh hu0).mp hlt
  have hneg : proxF1Paper γ β ν 0 < 0 := theorem_5_1_F1_paper_neg hγ hβpos hβlt le_rfl
  rw [proxF2_zero hγ hβpos hνpos, mul_zero, mul_zero, add_zero, add_zero]
  nlinarith

/-- Even after replacing `proxF1Paper` with `proxF1Exact`, the literal Estimate I without the
missing `h⁻¹` factor on `F₂` and `√h` / `h⁻¹` factors in the third term fails on the
non-degenerate periodic lattice `N = 2`, `L = 1/100`, `h = 2 L / N = 1/100`, `γ = 1/100`,
`δ = -1/1000`, `u₀ = φ₀ = (1, 1)` for every `k > 0` (including both the standing discretization
parameter `k = 1 / h² = 10000` and `k = 1`) at small `t > 0`. -/
theorem theorem_5_1_est1_missing_h_counterexample {k : ℝ} (hk : 0 < k) :
    let L : ℝ := 1 / 100
    let h : ℝ := 2 * L / (2 : ℕ)
    let γ : ℝ := 1 / 100
    let δ : ℝ := -(1 / 1000)
    let u₀ : PerSpace 2 := WithLp.toLp 2 fun _ : ZMod 2 ↦ (1 : ℂ)
    let u : ℝ → PerSpace 2 :=
      fun t ↦ perDNLSFlow (N := 2) k γ δ (by norm_num) (by norm_num) t u₀
    let φ : ℝ → PerSpace 2 := fun t ↦ perALFlow (N := 2) k hk t u₀
    let β : ℝ := -δ / ((2 : ℕ) * h)
    let ν : ℝ := (perL2Norm h u₀ ^ 2)⁻¹
    avgPower u₀ < criticalAmp γ δ ^ 2 ∧
      ∃ t ≥ 0,
        perL2Norm h (u 0 - φ 0) + γ * proxF1Exact γ β ν t +
          Real.sqrt (δ ^ 2 + 1) * proxF2 γ β ν t +
          2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ) * t <
          perL2Norm h (u t - φ t) := by
  intro L h γ δ u₀ u φ β ν
  have hh_val : h = 1 / 100 := by norm_num [h, L]
  have hh : 0 < h := by rw [hh_val]; norm_num
  have hγ : 0 < γ := by norm_num [γ]
  have hδ : δ < 0 := by norm_num [δ]
  have hu0_val : ∀ n : ZMod 2, u₀ n = 1 := fun _ ↦ rfl
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ n : ZMod 2, f n = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  have havg : avgPower u₀ = 1 := by rw [avgPower_def, hsum2, hu0_val]; norm_num
  have hcrit : criticalAmp γ δ ^ 2 = 10 := by rw [criticalAmp_sq hγ hδ]; norm_num [γ, δ]
  refine ⟨by linarith, ?_⟩
  have hnorm0_sq : perL2Norm h u₀ ^ 2 = 1 / 50 := by
    rw [perL2Norm_sq hh.le, hsum2, hu0_val, hh_val]; norm_num
  have hν_val : ν = 50 := by dsimp only [ν]; rw [hnorm0_sq]; norm_num
  have hβ_val : β = 1 / 20 := by dsimp only [β]; rw [hh_val]; norm_num [δ]
  have hνpos : 0 < ν := by rw [hν_val]; norm_num
  have hβlt : -δ / ((2 : ℕ) * h) < γ * ν := by
    change β < γ * ν; rw [hβ_val, hν_val]; norm_num [γ]
  have hu0_eq : u 0 = u₀ := perDNLSFlow_zero k γ δ hγ hδ u₀
  have hφ0_eq : φ 0 = u₀ := perALFlow_zero k hk u₀
  let rhs : ℝ → ℝ := fun t ↦
    γ * proxF1Exact γ β ν t + Real.sqrt (δ ^ 2 + 1) * proxF2 γ β ν t +
      2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ) * t
  let q : ℝ → ℝ := fun t ↦ -((u t - φ t) 0).im
  let F : ℝ → ℝ := fun t ↦ (1 / 10 : ℝ) * q t - rhs t
  have hq_deriv : HasDerivAt q 1 0 := by
    have hu_d := perDNLSFlow_hasDerivAt (N := 2) k γ δ hγ hδ u₀ le_rfl
    have hφ_d := perALFlow_hasDerivAt (N := 2) k hk u₀ le_rfl
    rw [perDNLSFlow_zero] at hu_d
    rw [perALFlow_zero] at hφ_d
    have hdiff_d : HasDerivAt (fun s ↦ u s - φ s) (perDNLSVF k γ δ u₀ - perALVF k u₀) 0 :=
      hu_d.sub hφ_d
    have hcoord : HasDerivAt (fun s ↦ (u s - φ s) 0)
        (perDNLSVF k γ δ u₀ 0 - perALVF k u₀ 0) 0 := by
      simpa [Function.comp_def] using
        ((EuclideanSpace.proj (0 : ZMod 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
          0 hdiff_d
    have him : HasDerivAt (fun s ↦ ((u s - φ s) 0).im)
        ((perDNLSVF k γ δ u₀ 0 - perALVF k u₀ 0).im) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcoord
    have hneg : HasDerivAt q (-((perDNLSVF k γ δ u₀ 0 - perALVF k u₀ 0).im)) 0 := him.neg
    convert hneg using 1
    have hval : perDNLSVF k γ δ u₀ 0 - perALVF k u₀ 0 = (((γ + δ : ℝ) : ℂ)) - Complex.I := by
      rw [perDNLSVF_apply, perALVF_apply, perLaplacian_apply, cubicNL_def, hu0_val]
      simp only [norm_one, one_pow, Complex.ofReal_one, mul_one]
      push_cast
      ring
    rw [hval, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
    ring
  have hB0 : proxB γ δ 2 h ν 0 = 1 / 50 := by rw [proxB_def, hν_val, hh_val]; norm_num [γ, δ]
  let R0 : ℝ := γ * Real.sqrt (proxB γ δ 2 h ν 0) +
    Real.sqrt (δ ^ 2 + 1) * proxB γ δ 2 h ν 0 ^ (3 / 2 : ℝ) +
    2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ)
  have hrhs_deriv : HasDerivAt rhs R0 0 := by
    have h1 := (hasDerivAt_proxF1Exact (N := 2) hγ hδ hh hνpos hβlt 0).const_mul γ
    have h2 := (hasDerivAt_proxF2 (N := 2) hγ hδ hh hβlt 0).const_mul (Real.sqrt (δ ^ 2 + 1))
    have h3 : HasDerivAt (fun t ↦ 2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ) * t)
        (2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul
        (2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ))
    exact (h1.add h2).add h3
  have hF_deriv : HasDerivAt F (1 / 10 - R0) 0 := by
    have hd := (hq_deriv.const_mul (1 / 10 : ℝ)).sub hrhs_deriv
    convert hd using 1
    ring
  have hR0_lt : R0 < 1 / 10 := by
    have hterm1 : γ * Real.sqrt (proxB γ δ 2 h ν 0) ≤ 1 / 500 := by
      have hsq : Real.sqrt (proxB γ δ 2 h ν 0) ≤ 1 / 5 := by
        rw [hB0, ← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 5 by norm_num)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hsq hγ.le
      norm_num [γ] at hmul ⊢
      exact hmul
    have hterm2 : Real.sqrt (δ ^ 2 + 1) * proxB γ δ 2 h ν 0 ^ (3 / 2 : ℝ) ≤ 2 / 125 := by
      have hsq : Real.sqrt (δ ^ 2 + 1) ≤ 2 := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
        exact Real.sqrt_le_sqrt (by norm_num [δ])
      have hp : proxB γ δ 2 h ν 0 ^ (3 / 2 : ℝ) ≤ 1 / 125 := by
        rw [hB0]
        calc (1 / 50 : ℝ) ^ (3 / 2 : ℝ)
            ≤ (1 / 25 : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 1 / 125 := by
              rw [show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num)]
              norm_num
      have hp_nn : 0 ≤ proxB γ δ 2 h ν 0 ^ (3 / 2 : ℝ) :=
        Real.rpow_nonneg (by rw [hB0]; norm_num) _
      calc Real.sqrt (δ ^ 2 + 1) * proxB γ δ 2 h ν 0 ^ (3 / 2 : ℝ)
          ≤ 2 * proxB γ δ 2 h ν 0 ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hsq hp_nn
        _ ≤ 2 * (1 / 125) := by linarith
        _ = 2 / 125 := by norm_num
    have hN0_le : alConservedN h 1 (φ 0) ≤ 1 / 50 := by
      rw [hφ0_eq, alConservedN_def, hsum2, hu0_val, hh_val]
      simp only [norm_one, one_pow, div_one]
      have hlog : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      norm_num at hlog ⊢
      linarith
    have hexp_le : Real.exp (alConservedN h 1 (φ 0)) - 1 ≤ 1 / 36 := by
      have h1 : Real.exp (alConservedN h 1 (φ 0)) ≤ Real.exp (1 / 50) :=
        Real.exp_le_exp.mpr hN0_le
      have h2 : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50)) := by
        linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
      have h3 : (49 / 50 : ℝ) * Real.exp (1 / 50) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1 / 50)).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hN0_nn : 0 ≤ alConservedN h 1 (φ 0) := by
      rw [hφ0_eq, alConservedN_def, hsum2, hu0_val]
      simp only [norm_one, one_pow, div_one]
      exact mul_nonneg hh.le (add_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by norm_num)))
    have hterm3 : 2 * (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ) ≤ 2 / 216 := by
      have hr : (Real.exp (alConservedN h 1 (φ 0)) - 1) ^ (3 / 2 : ℝ) ≤
          (1 / 36 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr (Real.one_le_exp hN0_nn)) hexp_le (by norm_num)
      have hv : (1 / 36 : ℝ) ^ (3 / 2 : ℝ) = 1 / 216 := by
        rw [show (1 / 36 : ℝ) = (1 / 6 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hv] at hr
      linarith
    dsimp only [R0]
    linarith
  have hF0 : F 0 = 0 := by
    have hβpos : 0 < β := by rw [hβ_val]; norm_num
    dsimp only [F, q, rhs]
    rw [hu0_eq, hφ0_eq, sub_self, PiLp.zero_apply, Complex.zero_im, neg_zero, mul_zero,
      proxF1Exact_zero hγ hβpos hνpos, proxF2_zero hγ hβpos hνpos]
    ring
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (F t - F 0)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 10 - R0)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hF_deriv).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    have hslope : slope F 0 = fun t : ℝ ↦ t⁻¹ * (F t - F 0) := by
      ext t
      rw [slope_def_field, sub_zero, div_eq_inv_mul]
    rwa [hslope] at h
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (F t - F 0) :=
    htend.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, hFt_pos⟩ := (hev2.and hev1).exists
  have hFt : 0 < F t := by
    rw [hF0, sub_zero] at hFt_pos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos)).mp hFt_pos
  refine ⟨t, ht_pos.le, ?_⟩
  have hnorm_zero : perL2Norm h (u 0 - φ 0) = 0 := by
    rw [hu0_eq, hφ0_eq, sub_self, perL2Norm_def]
    simp
  rw [hnorm_zero, zero_add]
  have hnorm_ge : (1 / 10 : ℝ) * q t ≤ perL2Norm h (u t - φ t) := by
    have hq_le : q t ≤ ‖(u t - φ t) 0‖ := by
      dsimp only [q]
      calc -((u t - φ t) 0).im ≤ |((u t - φ t) 0).im| := neg_le_abs _
        _ ≤ ‖(u t - φ t) 0‖ := Complex.abs_im_le_norm _
    have hsq_le : h * ‖(u t - φ t) 0‖ ^ 2 ≤ h * ∑ n : ZMod 2, ‖(u t - φ t) n‖ ^ 2 := by
      rw [hsum2]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖(u t - φ t) 1‖]) hh.le
    calc (1 / 10 : ℝ) * q t
        ≤ (1 / 10 : ℝ) * ‖(u t - φ t) 0‖ := by linarith
      _ = Real.sqrt (h * ‖(u t - φ t) 0‖ ^ 2) := by
          rw [Real.sqrt_mul hh.le, Real.sqrt_sq (norm_nonneg _), hh_val,
            show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ perL2Norm h (u t - φ t) := by
          rw [perL2Norm_def]
          exact Real.sqrt_le_sqrt hsq_le
  dsimp only [F, rhs] at hFt
  linarith

/-! ### Repaired Estimate I and Estimate II (Theorem 5.1) -/

private lemma rpow_three_halves_eq_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num

private lemma al_cube_bound_of_sol {N : ℕ} [NeZero N] {h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    {φ : ℝ → PerSpace N}
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t)
    {s : ℝ} (hs : 0 ≤ s) :
    2 * h⁻¹ * perL2Norm h (φ s) ^ 3 ≤
      2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
        (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ) := by
  have hφ_sq := lemma_5_1_al_norm_bound_gen hh hk hφ hs
  have hN0_nn : 0 ≤ h⁻¹ * alConservedN h k (φ 0) := by
    rw [alConservedN_def, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
    exact Finset.sum_nonneg fun n _ ↦ Real.log_nonneg (by
      have : 0 ≤ ‖φ 0 n‖ ^ 2 / k := div_nonneg (sq_nonneg _) hk.le
      linarith)
  have hexp_nn : 0 ≤ Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp hN0_nn)
  have h1 : perL2Norm h (φ s) ^ 3 ≤
      (k * h * (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1)) ^ (3 / 2 : ℝ) := by
    rw [← rpow_three_halves_eq_cube (perL2Norm_nonneg h _)]
    exact Real.rpow_le_rpow (sq_nonneg _) hφ_sq (by norm_num)
  have hsplit : (k * h * (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1)) ^ (3 / 2 : ℝ) =
      k ^ (3 / 2 : ℝ) * (h * Real.sqrt h) *
        (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hk.le hh.le) hexp_nn, Real.mul_rpow hk.le hh.le]
    have hh32 : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hh32]
  calc 2 * h⁻¹ * perL2Norm h (φ s) ^ 3
      ≤ 2 * h⁻¹ * (k ^ (3 / 2 : ℝ) * (h * Real.sqrt h) *
          (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ)) := by
        rw [← hsplit]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
          (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ) := by
        have hhne : h ≠ 0 := hh.ne'
        field_simp [hhne]

/-- Repaired Theorem 5.1 Estimate I for general `h > 0` and `k > 0`: restores the exact
antiderivative `proxF1Exact`, the missing `h⁻¹` factor on `proxF2`, and the `k^{3/2} √h` and
`h⁻¹` scaling factors in the Ablowitz–Ladik contribution. -/
theorem theorem_5_1_estimate_I_repaired {N : ℕ} [NeZero N] {k γ δ h : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    {u φ : ℝ → PerSpace N}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF k γ δ (u t)) (Ici 0) t)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t)
    (hu0 : u 0 ≠ 0) (hlt : avgPower (u 0) < criticalAmp γ δ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    let β : ℝ := -δ / ((N : ℝ) * h)
    let ν : ℝ := (perL2Norm h (u 0) ^ 2)⁻¹
    perL2Norm h (u t - φ t) ≤
      perL2Norm h (u 0 - φ 0) +
        γ * proxF1Exact γ β ν t +
        Real.sqrt (δ ^ 2 + 1) * h⁻¹ * proxF2 γ β ν t +
        2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
          (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ) * t := by
  intro β ν
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hνpos : 0 < ν := inv_pos.mpr (by
    rw [perL2Norm_sq_eq_mul_avgPower hh.le, avgPower_eq_norm_sq_div]
    have hnorm : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    positivity)
  have hβlt : β < γ * ν :=
    (avgPower_lt_criticalAmp_sq_iff_beta_lt_gamma_nu hγ hδ hh hu0).mp hlt
  set C : ℝ := 2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
    (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ)
  let g : ℝ → ℝ := fun s ↦
    γ * Real.sqrt (proxB γ δ N h ν s) +
      Real.sqrt (δ ^ 2 + 1) * h⁻¹ * proxB γ δ N h ν s ^ (3 / 2 : ℝ) + C
  have hB_cont : Continuous (proxB γ δ N h ν) := continuous_proxB hδ hh hβlt
  have hg_cont : Continuous g :=
    ((continuous_const.mul hB_cont.sqrt).add
      (continuous_const.mul (hB_cont.rpow_const fun s ↦
        Or.inl (proxB_pos hγ hδ hh hβlt s).ne'))).add continuous_const
  have hg_le : ∀ s ∈ Icc 0 t,
      γ * perL2Norm h (u s) +
        Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h (u s) ^ 3 +
        2 * h⁻¹ * perL2Norm h (φ s) ^ 3 ≤ g s := by
    intro s hs
    have hu_Icc : ∀ r ∈ Icc 0 s, HasDerivWithinAt u (perDNLSVF k γ δ (u r)) (Icc 0 s) r :=
      fun r hr ↦ (hu r hr.1).mono fun x hx ↦ hx.1
    have hbern : perL2Norm h (u s) ^ 2 ≤ proxB γ δ N h ν s := by
      simpa [proxB_def, ν] using perL2Norm_sq_le_bernoulli_bound hγ hδ hh hs.1 hu_Icc hu0
    have hu1 : perL2Norm h (u s) ≤ Real.sqrt (proxB γ δ N h ν s) := by
      rw [← Real.sqrt_sq (perL2Norm_nonneg h _)]
      exact Real.sqrt_le_sqrt hbern
    have hu3 : perL2Norm h (u s) ^ 3 ≤ proxB γ δ N h ν s ^ (3 / 2 : ℝ) := by
      rw [← rpow_three_halves_eq_cube (perL2Norm_nonneg h _)]
      exact Real.rpow_le_rpow (sq_nonneg _) hbern (by norm_num)
    have hφ3 : 2 * h⁻¹ * perL2Norm h (φ s) ^ 3 ≤ C := al_cube_bound_of_sol hh hk hφ hs.1
    dsimp only [g]
    have h1 := mul_le_mul_of_nonneg_left hu1 hγ.le
    have h2 := mul_le_mul_of_nonneg_left hu3 (by positivity : 0 ≤ Real.sqrt (δ ^ 2 + 1) * h⁻¹)
    linarith
  have hcomp := perL2Norm_diff_le_integral hγ.le hh ht
    (fun s hs ↦ (hu s hs.1).mono fun x hx ↦ hx.1)
    (fun s hs ↦ (hφ s hs.1).mono fun x hx ↦ hx.1)
    hg_cont.continuousOn hg_le
  have hint1 : IntervalIntegrable (fun s ↦ γ * Real.sqrt (proxB γ δ N h ν s))
      MeasureTheory.volume 0 t := (continuous_const.mul hB_cont.sqrt).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.sqrt (δ ^ 2 + 1) * h⁻¹ * proxB γ δ N h ν s ^ (3 / 2 : ℝ))
      MeasureTheory.volume 0 t :=
    (continuous_const.mul (hB_cont.rpow_const fun s ↦
      Or.inl (proxB_pos hγ hδ hh hβlt s).ne')).intervalIntegrable 0 t
  have hint3 : IntervalIntegrable (fun _ : ℝ ↦ C) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have hint_eq : ∫ s in (0 : ℝ)..t, g s =
      γ * proxF1Exact γ β ν t + Real.sqrt (δ ^ 2 + 1) * h⁻¹ * proxF2 γ β ν t + C * t := by
    dsimp only [g]
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t C,
      integral_sqrt_proxB_eq_proxF1Exact hγ hδ hh hνpos hβlt t,
      integral_proxB_rpow_eq_proxF2 hγ hδ hh hνpos hβlt t]
  rw [hint_eq] at hcomp
  linarith

/-- Specialization of repaired Estimate I to `h = 1`, `k = 1`, matching the structure of
the paper's Estimate I with the corrected `proxF1Exact`. -/
theorem theorem_5_1_estimate_I_h_one_k_one {N : ℕ} [NeZero N] {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) {u φ : ℝ → PerSpace N}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF 1 γ δ (u t)) (Ici 0) t)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF 1 (φ t)) (Ici 0) t)
    (hu0 : u 0 ≠ 0) (hlt : avgPower (u 0) < criticalAmp γ δ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    let β : ℝ := -δ / (N : ℝ)
    let ν : ℝ := (perL2Norm 1 (u 0) ^ 2)⁻¹
    perL2Norm 1 (u t - φ t) ≤
      perL2Norm 1 (u 0 - φ 0) +
        γ * proxF1Exact γ β ν t +
        Real.sqrt (δ ^ 2 + 1) * proxF2 γ β ν t +
        2 * (Real.exp (alConservedN 1 1 (φ 0)) - 1) ^ (3 / 2 : ℝ) * t := by
  have hrep := theorem_5_1_estimate_I_repaired zero_lt_one hγ hδ zero_lt_one hu hφ hu0 hlt ht
  simpa only [mul_one, inv_one, one_mul, Real.one_rpow, Real.sqrt_one] using hrep

/-- Boundary case `u 0 = 0` of Theorem 5.1 Estimate I: since `u(t) = 0` for all `t ≥ 0`,
`F₁` and `F₂` vanish and the distance bound reduces directly to the Ablowitz–Ladik term. -/
theorem theorem_5_1_estimate_I_of_u0_eq_zero {N : ℕ} [NeZero N] {k γ δ h : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    {u φ : ℝ → PerSpace N}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF k γ δ (u t)) (Ici 0) t)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t)
    (hu0 : u 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    perL2Norm h (u t - φ t) ≤
      perL2Norm h (u 0 - φ 0) +
        2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
          (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ) * t := by
  have hP0 : avgPower (u t) = 0 :=
    avgPower_eq_zero_of_zero hδ ht (fun s hs ↦ (hu s hs.1).mono fun _ h ↦ h.1) hu0
  have hut : u t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
    (by simpa [avgPower_eq_norm_sq_div] using hP0)).resolve_right
    (Nat.cast_ne_zero.mpr (NeZero.ne N))))
  have h0_vf : perDNLSVF (N := N) k γ δ 0 = 0 := by
    ext n; simp [perDNLSVF_apply, perLaplacian_apply, cubicNL_zero]
  set C : ℝ := 2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
    (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ)
  have hcomp := perL2Norm_diff_le_integral (δ := δ) (u := fun _ : ℝ ↦ (0 : PerSpace N)) (φ := φ)
    hγ.le hh ht
    (fun s _ ↦ by simpa [h0_vf] using hasDerivWithinAt_const s (Icc 0 t) (0 : PerSpace N))
    (fun s hs ↦ (hφ s hs.1).mono fun _ h ↦ h.1) continuousOn_const
    (fun s hs ↦ by
      have hn0 : perL2Norm h (0 : PerSpace N) = 0 := by
        rw [perL2Norm_eq_sqrt_mul_norm hh.le, norm_zero, mul_zero]
      simpa [hn0, C] using al_cube_bound_of_sol hh hk hφ hs.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t C] at hcomp
  simpa [hu0, hut, perL2Norm_def] using hcomp

/-- Linear growth rate `α` from Estimate II (valid for `k = 1` and general `h > 0`). -/
noncomputable def proxAlpha (γ δ : ℝ) (N : ℕ) [NeZero N] (h : ℝ) (φ₀ : PerSpace N) : ℝ :=
  γ * criticalAmp γ δ * Real.sqrt ((N : ℝ) * h) +
    Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * criticalAmp γ δ ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) +
    2 * Real.sqrt h * (Real.exp (h⁻¹ * alConservedN h 1 φ₀) - 1) ^ (3 / 2 : ℝ)

lemma proxAlpha_def (γ δ : ℝ) (N : ℕ) [NeZero N] (h : ℝ) (φ₀ : PerSpace N) :
    proxAlpha γ δ N h φ₀ =
      γ * criticalAmp γ δ * Real.sqrt ((N : ℝ) * h) +
        Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * criticalAmp γ δ ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) +
        2 * Real.sqrt h * (Real.exp (h⁻¹ * alConservedN h 1 φ₀) - 1) ^ (3 / 2 : ℝ) := by rfl

/-- Parameter-generalized Theorem 5.1 Estimate II (for all `k > 0`, `h > 0`, and all initial
data `u 0` with `avgPower (u 0) ≤ criticalAmp γ δ ^ 2`, including `u 0 = 0`). -/
theorem theorem_5_1_estimate_II_gen {N : ℕ} [NeZero N] {k γ δ h : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    {u φ : ℝ → PerSpace N}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF k γ δ (u t)) (Ici 0) t)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t)
    (hle : avgPower (u 0) ≤ criticalAmp γ δ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    perL2Norm h (u t - φ t) ≤
      perL2Norm h (u 0 - φ 0) +
        (γ * criticalAmp γ δ * Real.sqrt ((N : ℝ) * h) +
          Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * criticalAmp γ δ ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) +
          2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
            (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ)) * t := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set A : ℝ := criticalAmp γ δ
  have hA : 0 ≤ A := criticalAmp_nonneg γ δ
  set αk : ℝ :=
    γ * A * Real.sqrt ((N : ℝ) * h) +
      Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * A ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) +
      2 * k ^ (3 / 2 : ℝ) * Real.sqrt h *
        (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) ^ (3 / 2 : ℝ)
  have hg_le : ∀ s ∈ Icc 0 t,
      γ * perL2Norm h (u s) +
        Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h (u s) ^ 3 +
        2 * h⁻¹ * perL2Norm h (φ s) ^ 3 ≤ αk := by
    intro s hs
    have hu_Icc : ∀ r ∈ Icc 0 s, HasDerivWithinAt u (perDNLSVF k γ δ (u r)) (Icc 0 s) r :=
      fun r hr ↦ (hu r hr.1).mono fun x hx ↦ hx.1
    have hP_le : avgPower (u s) ≤ A ^ 2 :=
      (avgPower_le_max_criticalAmp_sq hγ hδ hs.1 hu_Icc).trans (max_le hle le_rfl)
    have hu_sq : perL2Norm h (u s) ^ 2 ≤ (A * Real.sqrt ((N : ℝ) * h)) ^ 2 := by
      rw [perL2Norm_sq_eq_mul_avgPower hh.le, mul_pow, Real.sq_sqrt (mul_pos hN hh).le]
      nlinarith [mul_pos hN hh]
    have hu1 : perL2Norm h (u s) ≤ A * Real.sqrt ((N : ℝ) * h) := by
      rw [← Real.sqrt_sq (perL2Norm_nonneg h _),
        ← Real.sqrt_sq (mul_nonneg hA (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hu_sq
    have hu3 : h⁻¹ * perL2Norm h (u s) ^ 3 ≤ Real.sqrt h * A ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have hcub : perL2Norm h (u s) ^ 3 ≤ (A * Real.sqrt ((N : ℝ) * h)) ^ 3 :=
        pow_le_pow_left₀ (perL2Norm_nonneg h _) hu1 3
      have hcalc : h⁻¹ * (A * Real.sqrt ((N : ℝ) * h)) ^ 3 =
          Real.sqrt h * A ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
        have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN.le
        have hsqh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
        rw [hN32, mul_pow, Real.sqrt_mul hN.le, mul_pow,
          show Real.sqrt (N : ℝ) ^ 3 = Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) by ring,
          show Real.sqrt h ^ 3 = Real.sqrt h ^ 2 * Real.sqrt h by ring, hsqN, hsqh]
        have hhne : h ≠ 0 := hh.ne'
        field_simp [hhne]
      calc h⁻¹ * perL2Norm h (u s) ^ 3
          ≤ h⁻¹ * (A * Real.sqrt ((N : ℝ) * h)) ^ 3 :=
            mul_le_mul_of_nonneg_left hcub (inv_nonneg.mpr hh.le)
        _ = Real.sqrt h * A ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := hcalc
    have hφ3 := al_cube_bound_of_sol hh hk hφ hs.1
    have hterm1 : γ * perL2Norm h (u s) ≤ γ * A * Real.sqrt ((N : ℝ) * h) := by
      have := mul_le_mul_of_nonneg_left hu1 hγ.le
      linarith
    have hterm2 : Real.sqrt (δ ^ 2 + 1) * h⁻¹ * perL2Norm h (u s) ^ 3 ≤
        Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * A ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hu3 (Real.sqrt_nonneg (δ ^ 2 + 1))
      linarith
    dsimp only [αk]
    linarith
  have hcomp := perL2Norm_diff_le_integral hγ.le hh ht
    (fun s hs ↦ (hu s hs.1).mono fun x hx ↦ hx.1)
    (fun s hs ↦ (hφ s hs.1).mono fun x hx ↦ hx.1)
    continuousOn_const hg_le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t αk] at hcomp
  exact hcomp

/-- Exact `k = 1` specialization of Theorem 5.1 Estimate II, matching the linear growth bound
`‖u(t) - φ(t)‖_{ℓ²_per} ≤ ‖u(0) - φ(0)‖_{ℓ²_per} + proxAlpha γ δ N h (φ 0) * t` for all
subcritical initial data `u 0` (including `u 0 = 0`) and all `t ≥ 0`. -/
theorem theorem_5_1_estimate_II_k_one {N : ℕ} [NeZero N] {γ δ h : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    {u φ : ℝ → PerSpace N}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF 1 γ δ (u t)) (Ici 0) t)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF 1 (φ t)) (Ici 0) t)
    (hlt : avgPower (u 0) < criticalAmp γ δ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    perL2Norm h (u t - φ t) ≤ perL2Norm h (u 0 - φ 0) + proxAlpha γ δ N h (φ 0) * t := by
  have hgen := theorem_5_1_estimate_II_gen zero_lt_one hγ hδ hh hu hφ hlt.le ht
  simpa only [proxAlpha_def, Real.one_rpow, mul_one] using hgen

/-- Non-vacuity witness: concrete non-degenerate parameters `N = 4`, `L = 2`, `h = 2 L / N = 1`,
`k = 1`, `γ = 1/4`, `δ = -1`, and nonzero initial data `u₀`, `φ₀` jointly satisfying every
hypothesis of Lemma 5.1 and Theorem 5.1 Estimates I and II. -/
theorem theorem_5_1_nonvacuous :
    let h : ℝ := 2 * (2 : ℝ) / (4 : ℕ)
    let k : ℝ := 1
    let γ : ℝ := 1 / 4
    let δ : ℝ := -1
    let u₀ : PerSpace 4 := WithLp.toLp 2 fun n : ZMod 4 ↦ if n = 0 then ((1 / 2 : ℝ) : ℂ) else 0
    let φ₀ : PerSpace 4 := WithLp.toLp 2 fun n : ZMod 4 ↦ if n = 1 then (1 : ℂ) else 0
    0 < h ∧ 0 < k ∧ 0 < γ ∧ δ < 0 ∧ u₀ ≠ 0 ∧ φ₀ ≠ 0 ∧
      avgPower u₀ < criticalAmp γ δ ^ 2 ∧
      ∀ t ≥ 0,
        perL2Norm h (perDNLSFlow (N := 4) k γ δ (by norm_num) (by norm_num) t u₀ -
          perALFlow (N := 4) k (by norm_num) t φ₀) ≤
          perL2Norm h (u₀ - φ₀) + proxAlpha γ δ 4 h φ₀ * t := by
  intro h k γ δ u₀ φ₀
  have hh_val : h = 1 := by norm_num [h]
  have hh : 0 < h := by rw [hh_val]; norm_num
  have hk : 0 < k := by norm_num [k]
  have hγ : 0 < γ := by norm_num [γ]
  have hδ : δ < 0 := by norm_num [δ]
  have hu0 : u₀ ≠ 0 := fun h ↦ by
    simpa [u₀] using congr_fun (congr_arg WithLp.ofLp h) (0 : ZMod 4)
  have hφ0 : φ₀ ≠ 0 := fun h ↦ by
    simpa [φ₀] using congr_fun (congr_arg WithLp.ofLp h) (1 : ZMod 4)
  have havg : avgPower u₀ = 1 / 16 := by
    have hsum : ∑ n : ZMod 4, ‖u₀ n‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [Finset.sum_eq_single (0 : ZMod 4) (fun n _ hn ↦ by simp [u₀, hn]) (by simp)]
      simp [u₀]; norm_num
    rw [avgPower_def, hsum]; norm_num
  have hcrit : criticalAmp γ δ ^ 2 = 1 / 4 := by rw [criticalAmp_sq hγ hδ]; norm_num [γ, δ]
  have hlt : avgPower u₀ < criticalAmp γ δ ^ 2 := by linarith
  refine ⟨hh, hk, hγ, hδ, hu0, hφ0, hlt, fun t ht ↦ ?_⟩
  let u : ℝ → PerSpace 4 := fun s ↦ perDNLSFlow (N := 4) k γ δ hγ hδ s u₀
  let φ : ℝ → PerSpace 4 := fun s ↦ perALFlow (N := 4) k hk s φ₀
  simpa [u, φ, perDNLSFlow_zero, perALFlow_zero] using theorem_5_1_estimate_II_k_one hγ hδ hh
    (u := u) (φ := φ)
    (fun s hs ↦ (perDNLSFlow_hasDerivAt k γ δ hγ hδ u₀ hs).hasDerivWithinAt)
    (fun s hs ↦ (perALFlow_hasDerivAt k hk φ₀ hs).hasDerivWithinAt)
    (by simpa [u, perDNLSFlow_zero] using hlt) ht

/-! ### Subsection 5.4: Spatially Averaged Distances and Smallness Regime -/

/-- Spatially averaged distance `D_a(u, φ) = (N h)^{-1/2} ‖u - φ‖_{ℓ²_per}`. -/
noncomputable def avgDist {N : ℕ} [NeZero N] (h : ℝ) (u φ : PerSpace N) : ℝ :=
  (Real.sqrt ((N : ℝ) * h))⁻¹ * perL2Norm h (u - φ)

lemma avgDist_def {N : ℕ} [NeZero N] (h : ℝ) (u φ : PerSpace N) :
    avgDist h u φ = (Real.sqrt ((N : ℝ) * h))⁻¹ * perL2Norm h (u - φ) := by rfl

lemma avgDist_nonneg {N : ℕ} [NeZero N] (h : ℝ) (u φ : PerSpace N) :
    0 ≤ avgDist h u φ :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (perL2Norm_nonneg h _)

/-- Spatially averaged distance bound deduced from Theorem 5.1 Estimate II (`k = 1`). -/
theorem avgDist_le_estimate_II {N : ℕ} [NeZero N] {γ δ h : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    {u φ : ℝ → PerSpace N}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF 1 γ δ (u t)) (Ici 0) t)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF 1 (φ t)) (Ici 0) t)
    (hlt : avgPower (u 0) < criticalAmp γ δ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    avgDist h (u t) (φ t) ≤
      avgDist h (u 0) (φ 0) + (Real.sqrt ((N : ℝ) * h))⁻¹ * proxAlpha γ δ N h (φ 0) * t := by
  rw [avgDist_def, avgDist_def]
  have hfac : 0 ≤ (Real.sqrt ((N : ℝ) * h))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (theorem_5_1_estimate_II_k_one hγ hδ hh hu hφ hlt ht) hfac
  linarith

/-- Smallness condition from Section 5.4: when
`γ³ < min (-δ / (N h), -δ³ / ((δ² + 1) h N³))`, both DNLS-driven terms in `proxAlpha` are
strictly less than `1`. -/
theorem proxAlpha_smallness_terms_lt_one {N : ℕ} [NeZero N] {γ δ h : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    (hsmall : γ ^ 3 < min (-δ / ((N : ℝ) * h)) (-δ ^ 3 / ((δ ^ 2 + 1) * h * (N : ℝ) ^ 3))) :
    γ * criticalAmp γ δ * Real.sqrt ((N : ℝ) * h) < 1 ∧
      Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * criticalAmp γ δ ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) < 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNh : (0 : ℝ) < (N : ℝ) * h := mul_pos hN hh
  have h1_lt : γ ^ 3 < -δ / ((N : ℝ) * h) := lt_of_lt_of_le hsmall (min_le_left _ _)
  have h2_lt : γ ^ 3 < -δ ^ 3 / ((δ ^ 2 + 1) * h * (N : ℝ) ^ 3) :=
    lt_of_lt_of_le hsmall (min_le_right _ _)
  have hA_sq : criticalAmp γ δ ^ 2 = -γ / δ := criticalAmp_sq hγ hδ
  have hA_nn : 0 ≤ criticalAmp γ δ := criticalAmp_nonneg γ δ
  constructor
  · set T₁ : ℝ := γ * criticalAmp γ δ * Real.sqrt ((N : ℝ) * h)
    have hT1_nn : 0 ≤ T₁ := by positivity
    have hT1_sq : T₁ ^ 2 < 1 := by
      have heq : T₁ ^ 2 = γ ^ 3 * ((N : ℝ) * h) / (-δ) := by
        dsimp only [T₁]; rw [mul_pow, mul_pow, hA_sq, Real.sq_sqrt hNh.le]; field_simp [hδ.ne]
      rw [heq, div_lt_one (neg_pos.mpr hδ)]; exact (lt_div_iff₀ hNh).mp h1_lt
    nlinarith [sq_nonneg (1 - T₁)]
  · set T₂ : ℝ :=
      Real.sqrt (δ ^ 2 + 1) * Real.sqrt h * criticalAmp γ δ ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ)
    have hT2_nn : 0 ≤ T₂ := by positivity
    have hT2_sq : T₂ ^ 2 < 1 := by
      have hN3 : ((N : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN.le]; norm_num
      have hA6 : (criticalAmp γ δ ^ 3) ^ 2 = (-γ / δ) ^ 3 := by
        rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hA_sq]
      have hden_pos : 0 < (δ ^ 2 + 1) * h * (N : ℝ) ^ 3 := by positivity
      have hnegδ3 : 0 < -δ ^ 3 := by nlinarith [sq_pos_of_neg hδ]
      have heq : T₂ ^ 2 = γ ^ 3 * ((δ ^ 2 + 1) * h * (N : ℝ) ^ 3) / (-δ ^ 3) := by
        dsimp only [T₂]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le, hA6, hN3]
        field_simp [hδ.ne]
      rw [heq, div_lt_one hnegδ3]; exact (lt_div_iff₀ hden_pos).mp h2_lt
    nlinarith [sq_nonneg (1 - T₂)]

/-- Localized spatially averaged distance `D_{a,r}(S; u, φ)` over a subset `S : Finset (ZMod N)`
of lattice nodes. -/
noncomputable def localAvgDist {N : ℕ} (h : ℝ) (S : Finset (ZMod N))
    (u φ : PerSpace N) : ℝ :=
  (Real.sqrt (h * (S.card : ℝ)))⁻¹ * Real.sqrt (h * ∑ n ∈ S, ‖u n - φ n‖ ^ 2)

lemma localAvgDist_def {N : ℕ} (h : ℝ) (S : Finset (ZMod N))
    (u φ : PerSpace N) :
    localAvgDist h S u φ =
      (Real.sqrt (h * (S.card : ℝ)))⁻¹ * Real.sqrt (h * ∑ n ∈ S, ‖u n - φ n‖ ^ 2) := by rfl

/-- Monotonicity of the localized norm relative to the full `ℓ²_per`-norm:
`D_{a,r}(S; u, φ) ≤ (h |S|)^{-1/2} ‖u - φ‖_{ℓ²_per}`. -/
theorem localAvgDist_le_perL2Norm {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (S : Finset (ZMod N)) (u φ : PerSpace N) :
    localAvgDist h S u φ ≤ (Real.sqrt (h * (S.card : ℝ)))⁻¹ * perL2Norm h (u - φ) := by
  rw [localAvgDist_def, perL2Norm_def]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hh))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_le_univ_sum_of_nonneg fun n ↦ sq_nonneg _

/-- Comparison of the localized averaged distance with the global averaged distance:
for `h > 0` and nonempty `S`, `D_{a,r}(S; u, φ) ≤ √(N / |S|) D_a(u, φ)`. -/
theorem localAvgDist_le_avgDist {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    {S : Finset (ZMod N)} (hS : S.Nonempty) (u φ : PerSpace N) :
    localAvgDist h S u φ ≤ Real.sqrt ((N : ℝ) / (S.card : ℝ)) * avgDist h u φ := by
  refine (localAvgDist_le_perL2Norm hh.le S u φ).trans_eq ?_
  rw [avgDist_def, ← mul_assoc]; congr 1
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [Real.sqrt_div hN.le, Real.sqrt_mul hh.le, Real.sqrt_mul hN.le]
  field_simp [(Real.sqrt_pos.mpr hN).ne', (Real.sqrt_pos.mpr hh).ne',
    (Real.sqrt_pos.mpr hScard).ne']

end Papers.arxiv_2312_03683
